//! The directory and the page writer for a request over a stored answer (`BER7` / `BEP7`).
//!
//! Two architectural upgrades over `BER6` / `BEP6`:
//! 1. **Lazy Directory Overlay (`DirOverlay`)**: incremental commits borrow `last: &Root` and
//!    record only sparse deltas (`file_deltas`, `place_deltas`, `finding_deltas`, `unit_deltas`),
//!    never cloning untouched `last.files` / `last.places` / `last.findings` / `last.units` maps.
//!    Untouched radix file shards (15 of 16 on a 1-file edit), untouched `places`, and untouched
//!    `summary` carry their keys forward with zero reads, zero allocations, and zero hashing.
//! 2. **Parallel `PageJob` Encoding (`PageJob::run_in`)**: the main thread partitions lightweight
//!    borrowed edit descriptors (`PageEdits`) per dirty page with zero per-entry `SVec<u8>` heap
//!    allocations and zero serial `reader_changes` merging. All row/cell/cause/record/reader
//!    merging, `BEP7` dictionary building, SoA `READERS` encoding, and BLAKE3 hashing run in
//!    parallel across worker threads inside `PageJob::run_in(alloc, scratch)` using each worker's
//!    reusable bump `Frame`.

use core::alloc::Allocator;

use blaze_own::{BTreeMap, BTreeSet};

use super::bep7::{self, EntrySource, PAGE_FLAG_COMPACT, READER_HEAD_V7, RowBlooms};
use super::{
    Alloc, CAUSES, CELL, CELLS, CELL_ID, CapVec, Cause, Cell, CellId, ContentId, DropWith, Encoded, Erased,
    FILES, FILE_MEMBER, FILE_PLACE, FILE_SHARDS, FILE_SHARD_MAGIC, FilePlace, Gen, Got, ID, Kept, Key, Kind,
    LinearGuard, MOST_BITS, NAME, Name, OWED_CELL, OWED_CELLS, OWED_TASK, OWED_TASKS, PAGE_BYTES, PLACES_MAGIC,
    PageBuf, PageDelta, PageMetadata, PagesError, PagesPlant, Phase, Planned, RADIX_FLAT_MAX_BITS,
    RADIX_LEAF_PAGES, RADIX_SHARD_BYTES, RADIX_SHARD_MAGIC, READERS, RECORDS, ROOT_FLAG_COMPACT,
    ROOT_FLAG_RADIX, ROOT_HEAD, ROOT_MAGIC, ROOT_PAGE, ROWS, RadixShard, Rd, RecordIndex, Root, Row, SECTIONS,
    SMap, SUMMARY_MAGIC, SVec, SharedAlloc, Stage, VerifiedPage, bits_kept_partitioned, content_key,
    content_page_of, decode_radix_shard, guarded_column, job_buffer, put_cell_id, put_flat_name, put_id,
    put_name, put_phase, readers_page_of, view,
};
use crate::overlay::ModBloom;
use crate::task_table::{CellNo, TaskId, TaskTable};
use crate::{Ask, RowFacts, StoredPages, Work};

fn put_plan(out: &mut SVec<'_, u8>, plan: &Planned) {
    put_name(out, plan.name);
    put_phase(out, plan.phase);
    put_id(out, &plan.source);
    put_name(out, plan.file);
}

/// The standing key and plan fields certified by a member's actual last row.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Claim {
    pub(super) key: Key,
    pub(super) phase: Phase,
    pub(super) source: ContentId,
}

pub(super) fn claim(row: &Row<'_>, file: Name, owed: bool) -> Option<Claim> {
    (!owed && row.file == file).then_some(Claim { key: row.key, phase: row.phase, source: row.source })
}

fn file_capacity(count: usize, count_width: usize) -> Option<usize> {
    count.checked_mul(FILE_MEMBER)?
        .checked_add(NAME)?
        .checked_add(count_width)
        .filter(|&n| isize::try_from(n).is_ok())
}

/// Bound speculative space from stored counts to one target page per buffer.
/// Writers still append every decoded element and reserve local edits in full.
pub(super) fn wire_reserve<T>(count: usize) -> usize {
    let bytes = usize::try_from(PAGE_BYTES).unwrap_or(usize::MAX);
    count.min(bytes / core::mem::size_of::<T>().max(1))
}

// File edits share the map's allocator. Keep each record guarded until its
// map slot exists, including on early exits while validating old members.
struct FileEdits<'a, K: Ord> {
    entries: SMap<'a, K, Option<CapVec<u8>>>,
}

impl<'a, K: Ord> FileEdits<'a, K> {
    fn new_in(alloc: SharedAlloc<'a>) -> Self {
        Self { entries: SMap::new_in(alloc) }
    }

    fn slot(&mut self, key: K) -> &mut Option<CapVec<u8>> {
        let alloc = self.entries.allocator().local();
        let slot = self.entries.entry(key).or_insert(None);
        blaze_own::take_option(slot).drop_with(alloc);
        slot
    }
}

impl<K: Ord> Drop for FileEdits<'_, K> {
    fn drop(&mut self) {
        let alloc = self.entries.allocator().local();
        for slot in self.entries.values_mut() {
            blaze_own::take_option(slot).drop_with(alloc);
        }
    }
}

fn file_record<'a>(
    file: Name,
    bits: u8,
    replacement: Option<usize>,
    old_members: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<LinearGuard<CapVec<u8>, impl FnOnce(CapVec<u8>)>, PagesError> {
    let overflow = || PagesError::Total { page: content_page_of(file, bits), field: "file members" };
    let count = replacement.unwrap_or(old_members.len() / bep7::FILE_MEMBER_V7);
    let wire_count = PagesError::wire_u32(content_page_of(file, bits), "file members", count)?.to_le_bytes();
    let capacity = file_capacity(count, wire_count.len()).ok_or_else(overflow)?;
    let initial = if replacement.is_some() { capacity } else { wire_reserve::<u8>(capacity) };
    let mut record = guarded_column(initial, alloc.local());
    with alloc = alloc.local() {
        put_flat_name(&mut record, file);
        record.extend_from_slice(&wire_count);
    }
    Ok(record)
}

pub(super) fn put_member(bytes: &mut CapVec<u8>, name: Name, claim: Option<Claim>) using alloc: Alloc<'_> {
    put_flat_name(bytes, name);
    bytes.push(u8::from(claim.is_some()));
    match claim {
        Some(claim) => {
            bytes.extend_from_slice(&claim.key.0.0);
            bytes.push(claim.phase.stage.wire_byte());
            bytes.extend_from_slice(&claim.phase.wave.to_le_bytes());
            bytes.extend_from_slice(&claim.source.0);
        }
        None => bytes.extend_from_slice(&[0; ID + 3 + ID]),
    }
}

pub(super) fn file_digest(bytes: &[u8]) -> ContentId {
    ContentId::of("blaze-engine stored file plan 2", bytes)
}

/// Fingerprint of today's sorted plans, compared to the digest made from the stored
/// members' actual keys. A hand-built row under a different key cannot certify a plan.
pub fn plan_digest(file: Name, plans: &[Planned], tools: &crate::Tools, alloc: SharedAlloc<'_>) -> ContentId {
    // This public fingerprint also accepts plans too large to persist. A
    // wider count keeps their digest input distinct from every wire record
    // (the extra four bytes cannot equal a whole file member).
    let narrow = u32::try_from(plans.len()).map(u32::to_le_bytes);
    let wide = plans.len().to_le_bytes();
    let count: &[u8] = match &narrow {
        Ok(bytes) => bytes,
        Err(_) => &wide,
    };
    // Also bound the extra file names a mixed group would append. A group
    // larger than an addressable record can never certify a persisted plan.
    let Some(capacity) = file_capacity(plans.len(), count.len())
        .filter(|n| {
            plans.len().checked_mul(NAME).and_then(|extra| n.checked_add(extra))
                .map_or(false, |total| isize::try_from(total).is_ok())
                || plans.iter().all(|plan| plan.file == file)
        })
    else {
        let mut pair = guarded_column(ID * 2, alloc.local());
        for half in plans.chunks((plans.len() / 2 + plans.len() % 2).max(1)) {
            let digest = plan_digest(file, half, tools, alloc);
            with alloc = alloc.local() { pair.extend_from_slice(&digest.0) };
        }
        return ContentId::of("blaze-engine oversized file plan 1", &pair);
    };
    let mut bytes = guarded_column(capacity, alloc.local());
    with alloc = alloc.local() {
        put_flat_name(&mut bytes, file);
        bytes.extend_from_slice(count);
        let mut mixed = false;
        for plan in plans {
            mixed |= plan.file != file;
            put_member(
                &mut bytes,
                plan.name,
                Some(Claim { key: tools.key(plan.name, &plan.source), phase: plan.phase, source: plan.source }),
            );
        }
        // The stored representation encodes the common file only once. A mixed
        // group must never certify a standing file, even if all task keys match.
        if mixed {
            for plan in plans {
                put_flat_name(&mut bytes, plan.file);
            }
            return ContentId::of("blaze-engine mixed file plan 1", &bytes);
        }
        file_digest(&bytes)
    }
}

fn put_count(bytes: &mut SVec<'_, u8>, value: usize) -> Result<(), PagesError> {
    bep7::put_u32(bytes, value).map_err(|field| PagesError::Total { page: ROOT_PAGE, field })
}

fn directory_capacity(head: usize, sections: &[(usize, usize)]) -> Result<usize, PagesError> {
    let overflow = PagesError::Total { page: ROOT_PAGE, field: "directory capacity" };
    let mut bytes = head;
    for &(count, width) in sections {
        bytes = count.checked_mul(width).and_then(|n| bytes.checked_add(n)).ok_or(overflow)?;
    }
    PagesError::wire_value::<isize>(ROOT_PAGE, "directory capacity", bytes)?;
    Ok(bytes)
}

fn file_shard_of(file: Name) -> usize {
    let [first, ..] = file.subject.0;
    usize::from(first >> 4)
}

pub(super) fn empty_directory(alloc: SharedAlloc<'_>) -> Root<'_> {
    Root {
        serial: Gen(0),
        bits: 0,
        bytes: 0,
        pages: SVec::new_in(alloc),
        page_shards: SVec::new_in(alloc),
        live_pages: 0,
        files: SMap::new_in(alloc),
        places: SMap::new_in(alloc),
        units: SVec::new_in(alloc),
        findings: SMap::new_in(alloc),
        owed_tasks: SMap::new_in(alloc),
        owed_cells: SMap::new_in(alloc),
        outlines: 0,
        task_chunks: SVec::new_in(alloc),
        compact: false,
        file_shards: [Key::default(); FILE_SHARDS],
        places_key: Key::default(),
        summary_key: Key::default(),
    }
}

pub(super) fn directory<'a>(kept: &Kept<'_>, alloc: SharedAlloc<'a>) -> Result<Root<'a>, PagesError> {
    let answer = &kept.answer;
    let mut root = empty_directory(alloc);
    root.owed_cells.extend(answer.owed_cells.iter().map(|(&id, &at)| (id, at)));
    root.owed_tasks.extend(answer.owed_tasks.iter().map(|(&name, &plan)| (name, plan)));
    for (&name, row) in answer.rows.iter() {
        if row.phase.stage == Stage::Units {
            root.units.push(name);
        }
        root.outlines = root.outlines.checked_add(u32::from(row.phase.stage == Stage::Outlines))
            .ok_or(PagesError::Total { page: ROOT_PAGE, field: "outline count" })?;
        if row.failed || row.findings > 0 {
            root.findings.insert(name, row.findings);
        }
    }
    Ok(root)
}

pub(super) fn encode_radix_shard<'a>(bits: u8, shard: u32, keys: &[Key], alloc: SharedAlloc<'a>) -> Result<Option<(Key, SVec<'a, u8>)>, PagesError> {
    if keys.len() != RADIX_LEAF_PAGES {
        return Err(PagesError::Total { page: ROOT_PAGE, field: "radix shard length" });
    }
    if keys.iter().all(|k| *k == Key::default()) {
        return Ok(None);
    }
    let mut bytes = SVec::with_capacity_in(RADIX_SHARD_BYTES, alloc);
    bytes.extend_from_slice(RADIX_SHARD_MAGIC);
    bytes.push(bits);
    bytes.extend_from_slice(&shard.to_le_bytes());
    for key in keys {
        put_id(&mut bytes, &key.0);
    }
    let key = content_key(&bytes);
    Ok(Some((key, bytes)))
}

fn encode_file_shard<'a>(shard: usize, files: &SMap<'_, Name, Option<ContentId>>, alloc: SharedAlloc<'a>) -> Result<Option<(Key, SVec<'a, u8>)>, PagesError> {
    let count = files.keys().filter(|file| file_shard_of(**file) == shard).count();
    if count == 0 {
        return Ok(None);
    }
    let mut bytes = SVec::with_capacity_in(directory_capacity(9, &[(count, NAME + 1 + ID)])?, alloc);
    bytes.extend_from_slice(FILE_SHARD_MAGIC);
    bytes.push(PagesError::wire_value::<u8>(ROOT_PAGE, "file shard", shard)?);
    put_count(&mut bytes, count)?;
    for (&name, digest) in files.iter() {
        if file_shard_of(name) != shard {
            continue;
        }
        put_name(&mut bytes, name);
        bytes.push(u8::from(digest.is_some()));
        if let Some(digest) = digest {
            put_id(&mut bytes, digest);
        }
    }
    let key = content_key(&bytes);
    Ok(Some((key, bytes)))
}

fn encode_places<'a>(places: &SMap<'_, Name, FilePlace>, alloc: SharedAlloc<'a>) -> Result<Option<(Key, SVec<'a, u8>)>, PagesError> {
    if places.is_empty() {
        return Ok(None);
    }
    let mut bytes = SVec::with_capacity_in(directory_capacity(8, &[(places.len(), FILE_PLACE)])?, alloc);
    bytes.extend_from_slice(PLACES_MAGIC);
    put_count(&mut bytes, places.len())?;
    for (&file, place) in places.iter() {
        put_name(&mut bytes, file);
        put_name(&mut bytes, place.unit);
        bytes.push(place.edition);
        bytes.push(place.flags);
    }
    let key = content_key(&bytes);
    Ok(Some((key, bytes)))
}

fn encode_summary<'a>(units: &[Name], findings: &SMap<'_, Name, u32>, alloc: SharedAlloc<'a>) -> Result<Option<(Key, SVec<'a, u8>)>, PagesError> {
    if units.is_empty() && findings.is_empty() {
        return Ok(None);
    }
    let cap = directory_capacity(12, &[(units.len(), NAME), (findings.len(), NAME + 4)])?;
    let mut bytes = SVec::with_capacity_in(cap, alloc);
    bytes.extend_from_slice(SUMMARY_MAGIC);
    put_count(&mut bytes, units.len())?;
    for &name in units.iter() {
        put_name(&mut bytes, name);
    }
    put_count(&mut bytes, findings.len())?;
    for (&name, &count) in findings.iter() {
        put_name(&mut bytes, name);
        bytes.extend_from_slice(&count.to_le_bytes());
    }
    let key = content_key(&bytes);
    Ok(Some((key, bytes)))
}

/// Zero-clone lazy overlay over `last: &Root` for incremental `BER7` commits (both flat and radix).
/// Tracks only sparse directory mutations so untouched `last.files` shards, untouched `last.places`,
/// and untouched `last.units`/`last.findings` are never cloned.
struct DirOverlay<'l, 'a> {
    last: &'l Root<'l>,
    serial: Gen,
    bits: u8,
    bytes: u64,
    live_pages: u32,
    outlines: u32,
    compact: bool,
    task_chunks: SVec<'a, Key>,
    /// `Some(digest)` = file present with `digest`; `None` = file removed.
    file_deltas: SMap<'a, Name, Option<Option<ContentId>>>,
    /// `Some(place)` = place set; `None` = place removed.
    place_deltas: SMap<'a, Name, Option<FilePlace>>,
    /// `Some(count)` = finding present; `None` = finding removed.
    finding_deltas: SMap<'a, Name, Option<u32>>,
    /// `true` = unit present; `false` = unit removed.
    unit_deltas: SMap<'a, Name, bool>,
    owed_tasks: SMap<'a, Name, Planned>,
    owed_cells: SMap<'a, CellId, Gen>,
    changed_file_shards: u16,
    places_changed: bool,
    summary_changed: bool,
    findings_count: u32,
}

impl<'l, 'a> DirOverlay<'l, 'a> {
    fn new_in(last: &'l Root<'l>, serial: Gen, alloc: SharedAlloc<'a>) -> Self {
        Self {
            last,
            serial,
            bits: last.bits,
            bytes: last.bytes,
            live_pages: last.live_pages,
            outlines: last.outlines,
            compact: last.compact,
            task_chunks: SVec::from_slice_in(last.task_chunks.as_slice(), alloc),
            file_deltas: BTreeMap::new_in(alloc),
            place_deltas: BTreeMap::new_in(alloc),
            finding_deltas: BTreeMap::new_in(alloc),
            unit_deltas: BTreeMap::new_in(alloc),
            owed_tasks: BTreeMap::new_in(alloc),
            owed_cells: BTreeMap::new_in(alloc),
            changed_file_shards: 0,
            places_changed: false,
            summary_changed: false,
            findings_count: u32::try_from(last.findings.len()).unwrap_or(u32::MAX),
        }
    }

    fn has_file(&self, file: &Name) -> bool {
        match self.file_deltas.get(file) {
            Some(slot) => slot.is_some(),
            None => self.last.files.contains_key(file),
        }
    }

    fn set_file(&mut self, file: Name, next: Option<ContentId>) {
        let old = match self.file_deltas.get(&file) {
            Some(slot) => *slot,
            None => self.last.files.get(&file).copied(),
        };
        if old != Some(next) {
            self.changed_file_shards |= 1u16 << file_shard_of(file);
            self.file_deltas.insert(file, Some(next));
        }
    }

    fn remove_file(&mut self, file: Name) -> bool {
        let existed = self.has_file(&file);
        if existed {
            self.changed_file_shards |= 1u16 << file_shard_of(file);
            self.file_deltas.insert(file, None);
            if self.place_of(&file).is_some() {
                self.place_deltas.insert(file, None);
                self.places_changed = true;
            }
        }
        existed
    }

    fn place_of(&self, file: &Name) -> Option<FilePlace> {
        match self.place_deltas.get(file) {
            Some(slot) => *slot,
            None => self.last.places.get(file).copied(),
        }
    }

    fn set_place(&mut self, file: Name, place: FilePlace) {
        if self.has_file(&file) && self.place_of(&file) != Some(place) {
            self.place_deltas.insert(file, Some(place));
            self.places_changed = true;
        }
    }

    fn set_unit(&mut self, name: Name, present: bool) {
        let old = match self.unit_deltas.get(&name) {
            Some(&v) => v,
            None => self.last.units.binary_search(&name).is_ok(),
        };
        if old != present {
            self.unit_deltas.insert(name, present);
            self.summary_changed = true;
        }
    }

    fn set_finding(&mut self, name: Name, next: Option<u32>) {
        let old = match self.finding_deltas.get(&name) {
            Some(&slot) => slot,
            None => self.last.findings.get(&name).copied(),
        };
        if old != next {
            if old.is_none() && next.is_some() {
                self.findings_count = self.findings_count.saturating_add(1);
            } else if old.is_some() && next.is_none() {
                self.findings_count = self.findings_count.saturating_sub(1);
            }
            self.finding_deltas.insert(name, next);
            self.summary_changed = true;
        }
    }

    /// Streams sorted 2-way merge of `last.files` and `self.file_deltas`, filtered by `predicate`.
    fn for_each_file(&self, mut predicate: impl FnMut(Name) -> bool, mut visit: impl FnMut(Name, Option<ContentId>)) {
        let mut base = self.last.files.iter().peekable();
        let mut delta = self.file_deltas.iter().peekable();
        loop {
            match (base.peek(), delta.peek()) {
                (None, None) => break,
                (Some(&(&bn, &bd)), None) => {
                    base.next();
                    if predicate(bn) {
                        visit(bn, bd);
                    }
                }
                (None, Some(&(&dn, &dd))) => {
                    delta.next();
                    if let Some(d) = dd.filter(|_| predicate(dn)) {
                        visit(dn, d);
                    }
                }
                (Some(&(&bn, &bd)), Some(&(&dn, &dd))) => match bn.cmp(&dn) {
                    core::cmp::Ordering::Less => {
                        base.next();
                        if predicate(bn) {
                            visit(bn, bd);
                        }
                    }
                    core::cmp::Ordering::Greater => {
                        delta.next();
                        if let Some(d) = dd.filter(|_| predicate(dn)) {
                            visit(dn, d);
                        }
                    }
                    core::cmp::Ordering::Equal => {
                        base.next();
                        delta.next();
                        if let Some(d) = dd.filter(|_| predicate(dn)) {
                            visit(dn, d);
                        }
                    }
                },
            }
        }
    }

    /// Streams sorted 2-way merge of `last.places` and `self.place_deltas` for live planned files.
    fn for_each_place(&self, mut visit: impl FnMut(Name, FilePlace)) {
        let mut base = self.last.places.iter().peekable();
        let mut delta = self.place_deltas.iter().peekable();
        loop {
            match (base.peek(), delta.peek()) {
                (None, None) => break,
                (Some(&(&bn, &bp)), None) => {
                    base.next();
                    if self.has_file(&bn) {
                        visit(bn, bp);
                    }
                }
                (None, Some(&(&dn, &dp))) => {
                    delta.next();
                    if let Some(p) = dp.filter(|_| self.has_file(&dn)) {
                        visit(dn, p);
                    }
                }
                (Some(&(&bn, &bp)), Some(&(&dn, &dp))) => match bn.cmp(&dn) {
                    core::cmp::Ordering::Less => {
                        base.next();
                        if self.has_file(&bn) {
                            visit(bn, bp);
                        }
                    }
                    core::cmp::Ordering::Greater => {
                        delta.next();
                        if let Some(p) = dp.filter(|_| self.has_file(&dn)) {
                            visit(dn, p);
                        }
                    }
                    core::cmp::Ordering::Equal => {
                        base.next();
                        delta.next();
                        if let Some(p) = dp.filter(|_| self.has_file(&dn)) {
                            visit(dn, p);
                        }
                    }
                },
            }
        }
    }

    /// Streams sorted 2-way merge of `last.units` and `self.unit_deltas`.
    fn for_each_unit(&self, mut visit: impl FnMut(Name)) {
        let mut base = self.last.units.iter().copied().peekable();
        let mut delta = self.unit_deltas.iter().peekable();
        loop {
            match (base.peek().copied(), delta.peek()) {
                (None, None) => break,
                (Some(bn), None) => {
                    base.next();
                    visit(bn);
                }
                (None, Some(&(&dn, &present))) => {
                    delta.next();
                    if present {
                        visit(dn);
                    }
                }
                (Some(bn), Some(&(&dn, &present))) => match bn.cmp(&dn) {
                    core::cmp::Ordering::Less => {
                        base.next();
                        visit(bn);
                    }
                    core::cmp::Ordering::Greater => {
                        delta.next();
                        if present {
                            visit(dn);
                        }
                    }
                    core::cmp::Ordering::Equal => {
                        base.next();
                        delta.next();
                        if present {
                            visit(dn);
                        }
                    }
                },
            }
        }
    }

    /// Streams sorted 2-way merge of `last.findings` and `self.finding_deltas`.
    fn for_each_finding(&self, mut visit: impl FnMut(Name, u32)) {
        let mut base = self.last.findings.iter().peekable();
        let mut delta = self.finding_deltas.iter().peekable();
        loop {
            match (base.peek(), delta.peek()) {
                (None, None) => break,
                (Some(&(&bn, &bc)), None) => {
                    base.next();
                    visit(bn, bc);
                }
                (None, Some(&(&dn, &dc))) => {
                    delta.next();
                    if let Some(c) = dc {
                        visit(dn, c);
                    }
                }
                (Some(&(&bn, &bc)), Some(&(&dn, &dc))) => match bn.cmp(&dn) {
                    core::cmp::Ordering::Less => {
                        base.next();
                        visit(bn, bc);
                    }
                    core::cmp::Ordering::Greater => {
                        delta.next();
                        if let Some(c) = dc {
                            visit(dn, c);
                        }
                    }
                    core::cmp::Ordering::Equal => {
                        base.next();
                        delta.next();
                        if let Some(c) = dc {
                            visit(dn, c);
                        }
                    }
                },
            }
        }
    }

    fn encode_file_shard(&self, shard: usize, alloc: SharedAlloc<'a>) -> Result<Option<(Key, SVec<'a, u8>)>, PagesError> {
        let mut count = 0usize;
        self.for_each_file(|f| file_shard_of(f) == shard, |_, _| count = count.saturating_add(1));
        if count == 0 {
            return Ok(None);
        }
        let mut bytes = SVec::with_capacity_in(directory_capacity(9, &[(count, NAME + 1 + ID)])?, alloc);
        bytes.extend_from_slice(FILE_SHARD_MAGIC);
        bytes.push(PagesError::wire_value::<u8>(ROOT_PAGE, "file shard", shard)?);
        put_count(&mut bytes, count)?;
        self.for_each_file(
            |f| file_shard_of(f) == shard,
            |name, digest| {
                put_name(&mut bytes, name);
                bytes.push(u8::from(digest.is_some()));
                if let Some(digest) = digest {
                    put_id(&mut bytes, &digest);
                }
            },
        );
        let key = content_key(&bytes);
        Ok(Some((key, bytes)))
    }

    fn encode_places(&self, alloc: SharedAlloc<'a>) -> Result<Option<(Key, SVec<'a, u8>)>, PagesError> {
        let mut count = 0usize;
        self.for_each_place(|_, _| count = count.saturating_add(1));
        if count == 0 {
            return Ok(None);
        }
        let mut bytes = SVec::with_capacity_in(directory_capacity(8, &[(count, FILE_PLACE)])?, alloc);
        bytes.extend_from_slice(PLACES_MAGIC);
        put_count(&mut bytes, count)?;
        self.for_each_place(|file, place| {
            put_name(&mut bytes, file);
            put_name(&mut bytes, place.unit);
            bytes.push(place.edition);
            bytes.push(place.flags);
        });
        let key = content_key(&bytes);
        Ok(Some((key, bytes)))
    }

    fn encode_summary(&self, alloc: SharedAlloc<'a>) -> Result<Option<(Key, SVec<'a, u8>)>, PagesError> {
        let mut unit_count = 0usize;
        self.for_each_unit(|_| unit_count = unit_count.saturating_add(1));
        let mut finding_count = 0usize;
        self.for_each_finding(|_, _| finding_count = finding_count.saturating_add(1));
        if unit_count == 0 && finding_count == 0 {
            return Ok(None);
        }
        let cap = directory_capacity(12, &[(unit_count, NAME), (finding_count, NAME + 4)])?;
        let mut bytes = SVec::with_capacity_in(cap, alloc);
        bytes.extend_from_slice(SUMMARY_MAGIC);
        put_count(&mut bytes, unit_count)?;
        self.for_each_unit(|name| put_name(&mut bytes, name));
        put_count(&mut bytes, finding_count)?;
        self.for_each_finding(|name, count| {
            put_name(&mut bytes, name);
            bytes.extend_from_slice(&count.to_le_bytes());
        });
        let key = content_key(&bytes);
        Ok(Some((key, bytes)))
    }

    fn write_header(&self, is_radix: bool, bytes: &mut SVec<'a, u8>) -> Result<(), PagesError> {
        let flags = u8::from(is_radix) * ROOT_FLAG_RADIX | u8::from(self.compact) * ROOT_FLAG_COMPACT;
        bytes.extend_from_slice(ROOT_MAGIC);
        bytes.extend_from_slice(&self.serial.0.to_le_bytes());
        bytes.push(self.bits);
        bytes.extend_from_slice(&self.bytes.to_le_bytes());
        bytes.push(flags);
        bytes.extend_from_slice(&self.live_pages.to_le_bytes());
        bytes.extend_from_slice(&self.outlines.to_le_bytes());
        put_count(bytes, self.task_chunks.len())?;
        for key in self.task_chunks.iter() {
            put_id(bytes, &key.0);
        }
        Ok(())
    }

    fn write_owed(&self, bytes: &mut SVec<'a, u8>) -> Result<(), PagesError> {
        put_count(bytes, self.owed_tasks.len())?;
        for plan in self.owed_tasks.values() {
            put_plan(bytes, plan);
        }
        put_count(bytes, self.owed_cells.len())?;
        for (id, &at) in self.owed_cells.iter() {
            put_cell_id(bytes, id);
            bytes.extend_from_slice(&at.0.to_le_bytes());
        }
        Ok(())
    }

    fn finish_flat(
        self,
        pages: SVec<'a, Key>,
        mut puts: SVec<'a, (Key, SVec<'a, u8>)>,
        task_puts: u32,
        records: RecordIndex<'a>,
        page_deltas: SVec<'a, PageDelta>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Encoded<'a>, PagesError> {
        let mut file_count = 0usize;
        let mut file_bytes = 0usize;
        self.for_each_file(
            |_| true,
            |_, d| {
                file_count = file_count.saturating_add(1);
                file_bytes = file_bytes.saturating_add(NAME + 1 + usize::from(d.is_some()) * ID);
            },
        );
        let mut place_count = 0usize;
        self.for_each_place(|_, _| place_count = place_count.saturating_add(1));
        let mut unit_count = 0usize;
        self.for_each_unit(|_| unit_count = unit_count.saturating_add(1));
        let mut finding_count = 0usize;
        self.for_each_finding(|_, _| finding_count = finding_count.saturating_add(1));

        let cap = directory_capacity(ROOT_HEAD + 8 * 4, &[
            (self.task_chunks.len(), ID), (pages.len(), ID), (file_bytes, 1),
            (place_count, FILE_PLACE), (unit_count, NAME), (finding_count, NAME + 4),
            (self.owed_tasks.len(), OWED_TASK), (self.owed_cells.len(), OWED_CELL),
        ])?;
        let mut bytes = SVec::with_capacity_in(cap, alloc);
        self.write_header(false, &mut bytes)?;
        put_count(&mut bytes, pages.len())?;
        for key in pages.iter() {
            put_id(&mut bytes, &key.0);
        }
        put_count(&mut bytes, file_count)?;
        self.for_each_file(
            |_| true,
            |name, digest| {
                put_name(&mut bytes, name);
                bytes.push(u8::from(digest.is_some()));
                if let Some(digest) = digest {
                    put_id(&mut bytes, &digest);
                }
            },
        );
        put_count(&mut bytes, place_count)?;
        self.for_each_place(|file, place| {
            put_name(&mut bytes, file);
            put_name(&mut bytes, place.unit);
            bytes.push(place.edition);
            bytes.push(place.flags);
        });
        put_count(&mut bytes, unit_count)?;
        self.for_each_unit(|name| put_name(&mut bytes, name));
        put_count(&mut bytes, finding_count)?;
        self.for_each_finding(|name, count| {
            put_name(&mut bytes, name);
            bytes.extend_from_slice(&count.to_le_bytes());
        });
        self.write_owed(&mut bytes)?;
        let root = content_key(&bytes);
        puts.push((root, bytes));
        let mut tree_keys = SVec::with_capacity_in(self.task_chunks.len(), alloc);
        for &k in self.task_chunks.iter() {
            if k != Key::default() {
                tree_keys.push(k);
            }
        }
        Ok(Encoded {
            serial: self.serial,
            bits: self.bits,
            bytes: self.bytes,
            root,
            pages,
            page_shards: SVec::new_in(alloc),
            task_chunks: self.task_chunks,
            live_pages: self.live_pages,
            puts,
            task_puts,
            tree_keys,
            page_deltas: Some(page_deltas),
            plant: PagesPlant::None,
            records,
            files: self.outlines,
            findings: self.findings_count,
            owed: bep7::sat_u32(self.owed_tasks.len().saturating_add(self.owed_cells.len())),
            changed_entries: 0,
            changed_pages: 0,
        })
    }

    fn finish_radix(
        self,
        page_shards: SVec<'a, Key>,
        mut puts: SVec<'a, (Key, SVec<'a, u8>)>,
        task_puts: u32,
        records: RecordIndex<'a>,
        page_deltas: SVec<'a, PageDelta>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Encoded<'a>, PagesError> {
        let mut file_shards = self.last.file_shards;
        for (s, slot) in file_shards.iter_mut().enumerate() {
            if (self.changed_file_shards & (1u16 << s)) == 0 {
                continue;
            }
            let old_key = *slot;
            match self.encode_file_shard(s, alloc)? {
                Some((key, bytes)) => {
                    *slot = key;
                    if key != old_key {
                        puts.push((key, bytes));
                    }
                }
                None => *slot = Key::default(),
            }
        }
        let mut places_key = self.last.places_key;
        if self.places_changed {
            let old_key = places_key;
            match self.encode_places(alloc)? {
                Some((key, bytes)) => {
                    places_key = key;
                    if key != old_key {
                        puts.push((key, bytes));
                    }
                }
                None => places_key = Key::default(),
            }
        }
        let mut summary_key = self.last.summary_key;
        if self.summary_changed {
            let old_key = summary_key;
            match self.encode_summary(alloc)? {
                Some((key, bytes)) => {
                    summary_key = key;
                    if key != old_key {
                        puts.push((key, bytes));
                    }
                }
                None => summary_key = Key::default(),
            }
        }
        let keys = directory_capacity(FILE_SHARDS + 2, &[(self.task_chunks.len(), 1), (page_shards.len(), 1)])?;
        let cap = directory_capacity(ROOT_HEAD + 4 * 4, &[
            (keys, ID), (self.owed_tasks.len(), OWED_TASK), (self.owed_cells.len(), OWED_CELL),
        ])?;
        let mut tree_keys: SVec<'a, Key> = SVec::with_capacity_in(keys, alloc);
        for &key in self.task_chunks.iter() {
            if key != Key::default() {
                tree_keys.push(key);
            }
        }
        for &key in page_shards.iter() {
            if key != Key::default() {
                tree_keys.push(key);
            }
        }
        for &key in file_shards.iter() {
            if key != Key::default() {
                tree_keys.push(key);
            }
        }
        if places_key != Key::default() {
            tree_keys.push(places_key);
        }
        if summary_key != Key::default() {
            tree_keys.push(summary_key);
        }

        let mut bytes = SVec::with_capacity_in(cap, alloc);
        self.write_header(true, &mut bytes)?;
        put_count(&mut bytes, page_shards.len())?;
        for key in page_shards.iter() {
            put_id(&mut bytes, &key.0);
        }
        for key in file_shards.iter() {
            put_id(&mut bytes, &key.0);
        }
        put_id(&mut bytes, &places_key.0);
        put_id(&mut bytes, &summary_key.0);
        self.write_owed(&mut bytes)?;
        let root = content_key(&bytes);
        puts.push((root, bytes));
        Ok(Encoded {
            serial: self.serial,
            bits: self.bits,
            bytes: self.bytes,
            root,
            pages: SVec::new_in(alloc),
            page_shards,
            task_chunks: self.task_chunks,
            live_pages: self.live_pages,
            puts,
            task_puts,
            tree_keys,
            page_deltas: Some(page_deltas),
            plant: PagesPlant::None,
            records,
            files: self.outlines,
            findings: self.findings_count,
            owed: bep7::sat_u32(self.owed_tasks.len().saturating_add(self.owed_cells.len())),
            changed_entries: 0,
            changed_pages: 0,
        })
    }
}

impl<'a> Root<'a> {
    fn write_header(&self, is_radix: bool, bytes: &mut SVec<'a, u8>) -> Result<(), PagesError> {
        let flags = u8::from(is_radix) * ROOT_FLAG_RADIX | u8::from(self.compact) * ROOT_FLAG_COMPACT;
        bytes.extend_from_slice(ROOT_MAGIC);
        bytes.extend_from_slice(&self.serial.0.to_le_bytes());
        bytes.push(self.bits);
        bytes.extend_from_slice(&self.bytes.to_le_bytes());
        bytes.push(flags);
        bytes.extend_from_slice(&self.live_pages.to_le_bytes());
        bytes.extend_from_slice(&self.outlines.to_le_bytes());
        put_count(bytes, self.task_chunks.len())?;
        for key in self.task_chunks.iter() {
            put_id(bytes, &key.0);
        }
        Ok(())
    }

    fn write_owed(&self, bytes: &mut SVec<'a, u8>) -> Result<(), PagesError> {
        put_count(bytes, self.owed_tasks.len())?;
        for plan in self.owed_tasks.values() {
            put_plan(bytes, plan);
        }
        put_count(bytes, self.owed_cells.len())?;
        for (id, &at) in self.owed_cells.iter() {
            put_cell_id(bytes, id);
            bytes.extend_from_slice(&at.0.to_le_bytes());
        }
        Ok(())
    }

    fn finish_flat(
        self,
        mut puts: SVec<'a, (Key, SVec<'a, u8>)>,
        task_puts: u32,
        records: RecordIndex<'a>,
        page_deltas: Option<SVec<'a, PageDelta>>,
        plant: PagesPlant,
        alloc: SharedAlloc<'a>,
    ) -> Result<Encoded<'a>, PagesError> {
        let digests = self.files.values().filter(|d| d.is_some()).count();
        let cap = directory_capacity(ROOT_HEAD + 8 * 4, &[
            (self.task_chunks.len(), ID), (self.pages.len(), ID), (self.files.len(), NAME + 1),
            (digests, ID), (self.places.len(), FILE_PLACE), (self.units.len(), NAME),
            (self.findings.len(), NAME + 4), (self.owed_tasks.len(), OWED_TASK), (self.owed_cells.len(), OWED_CELL),
        ])?;
        let mut bytes = SVec::with_capacity_in(cap, alloc);
        self.write_header(false, &mut bytes)?;
        put_count(&mut bytes, self.pages.len())?;
        for key in self.pages.iter() {
            put_id(&mut bytes, &key.0);
        }
        put_count(&mut bytes, self.files.len())?;
        for (&name, digest) in self.files.iter() {
            put_name(&mut bytes, name);
            bytes.push(u8::from(digest.is_some()));
            if let Some(digest) = digest {
                put_id(&mut bytes, digest);
            }
        }
        put_count(&mut bytes, self.places.len())?;
        for (&file, place) in self.places.iter() {
            put_name(&mut bytes, file);
            put_name(&mut bytes, place.unit);
            bytes.push(place.edition);
            bytes.push(place.flags);
        }
        put_count(&mut bytes, self.units.len())?;
        for &name in self.units.iter() {
            put_name(&mut bytes, name);
        }
        put_count(&mut bytes, self.findings.len())?;
        for (&name, &count) in self.findings.iter() {
            put_name(&mut bytes, name);
            bytes.extend_from_slice(&count.to_le_bytes());
        }
        self.write_owed(&mut bytes)?;
        let root = content_key(&bytes);
        puts.push((root, bytes));
        let mut tree_keys = SVec::with_capacity_in(self.task_chunks.len(), alloc);
        for &k in self.task_chunks.iter() {
            if k != Key::default() {
                tree_keys.push(k);
            }
        }
        Ok(Encoded {
            serial: self.serial,
            bits: self.bits,
            bytes: self.bytes,
            root,
            pages: self.pages,
            page_shards: SVec::new_in(alloc),
            task_chunks: self.task_chunks,
            live_pages: self.live_pages,
            puts,
            task_puts,
            tree_keys,
            page_deltas,
            plant,
            records,
            files: self.outlines,
            findings: u32::try_from(self.findings.len()).unwrap_or(u32::MAX),
            owed: bep7::sat_u32(self.owed_tasks.len().saturating_add(self.owed_cells.len())),
            changed_entries: 0,
            changed_pages: 0,
        })
    }

    fn finish_radix_top(
        self,
        mut puts: SVec<'a, (Key, SVec<'a, u8>)>,
        task_puts: u32,
        records: RecordIndex<'a>,
        page_deltas: Option<SVec<'a, PageDelta>>,
        plant: PagesPlant,
        alloc: SharedAlloc<'a>,
    ) -> Result<Encoded<'a>, PagesError> {
        let keys = directory_capacity(FILE_SHARDS + 2, &[(self.task_chunks.len(), 1), (self.page_shards.len(), 1)])?;
        let cap = directory_capacity(ROOT_HEAD + 4 * 4, &[
            (keys, ID), (self.owed_tasks.len(), OWED_TASK), (self.owed_cells.len(), OWED_CELL),
        ])?;
        let mut tree_keys: SVec<'a, Key> = SVec::with_capacity_in(keys, alloc);
        for &key in self.task_chunks.iter() {
            if key != Key::default() {
                tree_keys.push(key);
            }
        }
        for &key in self.page_shards.iter() {
            if key != Key::default() {
                tree_keys.push(key);
            }
        }
        for &key in self.file_shards.iter() {
            if key != Key::default() {
                tree_keys.push(key);
            }
        }
        if self.places_key != Key::default() {
            tree_keys.push(self.places_key);
        }
        if self.summary_key != Key::default() {
            tree_keys.push(self.summary_key);
        }

        let mut bytes = SVec::with_capacity_in(cap, alloc);
        self.write_header(true, &mut bytes)?;
        put_count(&mut bytes, self.page_shards.len())?;
        for key in self.page_shards.iter() {
            put_id(&mut bytes, &key.0);
        }
        for key in self.file_shards.iter() {
            put_id(&mut bytes, &key.0);
        }
        put_id(&mut bytes, &self.places_key.0);
        put_id(&mut bytes, &self.summary_key.0);
        self.write_owed(&mut bytes)?;
        let root = content_key(&bytes);
        puts.push((root, bytes));
        Ok(Encoded {
            serial: self.serial,
            bits: self.bits,
            bytes: self.bytes,
            root,
            pages: SVec::new_in(alloc),
            page_shards: self.page_shards,
            task_chunks: self.task_chunks,
            live_pages: self.live_pages,
            puts,
            task_puts,
            tree_keys,
            page_deltas,
            plant,
            records,
            files: self.outlines,
            findings: u32::try_from(self.findings.len()).unwrap_or(u32::MAX),
            owed: bep7::sat_u32(self.owed_tasks.len().saturating_add(self.owed_cells.len())),
            changed_entries: 0,
            changed_pages: 0,
        })
    }

    pub(super) fn finish_whole(
        mut self,
        flat_pages: SVec<'a, Key>,
        same_paging: Option<&Root<'_>>,
        mut puts: SVec<'a, (Key, SVec<'a, u8>)>,
        task_puts: u32,
        records: RecordIndex<'a>,
        page_deltas: Option<SVec<'a, PageDelta>>,
        plant: PagesPlant,
        alloc: SharedAlloc<'a>,
    ) -> Result<Encoded<'a>, PagesError> {
        if self.bits <= RADIX_FLAT_MAX_BITS {
            self.pages = flat_pages;
            return self.finish_flat(puts, task_puts, records, None, plant, alloc);
        }
        if self.bits > MOST_BITS || flat_pages.len() != self.page_count() {
            return Err(PagesError::Total { page: ROOT_PAGE, field: "radix pages" });
        }
        let shard_count = flat_pages.len() / RADIX_LEAF_PAGES;
        let mut page_shards = SVec::with_capacity_in(shard_count, alloc);
        for (shard_idx, chunk) in flat_pages.chunks_exact(RADIX_LEAF_PAGES).enumerate() {
            let shard_u32 = u32::try_from(shard_idx).unwrap_or(u32::MAX);
            match encode_radix_shard(self.bits, shard_u32, chunk, alloc)? {
                Some((key, bytes)) => {
                    page_shards.push(key);
                    if same_paging.and_then(|r| r.page_shards.get(shard_idx)) != Some(&key) {
                        puts.push((key, bytes));
                    }
                }
                None => page_shards.push(Key::default()),
            }
        }
        self.page_shards = page_shards;
        for (s, slot) in self.file_shards.iter_mut().enumerate() {
            match encode_file_shard(s, &self.files, alloc)? {
                Some((key, bytes)) => {
                    *slot = key;
                    if same_paging.and_then(|r| r.file_shards.get(s)) != Some(&key) {
                        puts.push((key, bytes));
                    }
                }
                None => *slot = Key::default(),
            }
        }
        match encode_places(&self.places, alloc)? {
            Some((key, bytes)) => {
                self.places_key = key;
                if same_paging.map(|r| r.places_key) != Some(key) {
                    puts.push((key, bytes));
                }
            }
            None => self.places_key = Key::default(),
        }
        match encode_summary(&self.units, &self.findings, alloc)? {
            Some((key, bytes)) => {
                self.summary_key = key;
                if same_paging.map(|r| r.summary_key) != Some(key) {
                    puts.push((key, bytes));
                }
            }
            None => self.summary_key = Key::default(),
        }
        self.finish_radix_top(puts, task_puts, records, page_deltas, plant, alloc)
    }
}

fn ordered<T: Copy + Ord>(prev: &mut Option<T>, value: T, at: usize, section: &'static str) -> Result<(), PagesError> {
    if prev.is_some_and(|last| last >= value) {
        return Err(PagesError::Unsorted {
            page: ROOT_PAGE,
            section,
            at: u32::try_from(at).unwrap_or(u32::MAX),
        });
    }
    *prev = Some(value);
    Ok(())
}

fn read_owed(r: &mut Rd<'_>, root: &mut Root<'_>) -> Result<(), PagesError> {
    let mut prev = None;
    for _ in 0..r.count(OWED_TASK)? {
        let name = r.name()?;
        ordered(&mut prev, name, r.at - NAME, "owed tasks directory")?;
        let _old = root.owed_tasks.try_insert(name, Planned { name, phase: r.phase()?, source: r.id()?, file: r.name()? })
            .map_err(|e| PagesError::allocation(ROOT_PAGE, "owed tasks", e.why))?;
    }
    let mut prev = None;
    for _ in 0..r.count(OWED_CELL)? {
        let id = r.cell_id()?;
        ordered(&mut prev, id, r.at - CELL_ID, "owed cells directory")?;
        let moved = Gen(r.u64()?);
        if moved > root.serial {
            return Err(PagesError::Total { page: ROOT_PAGE, field: "future generation" });
        }
        let _old = root.owed_cells.try_insert(id, moved)
            .map_err(|e| PagesError::allocation(ROOT_PAGE, "owed cells", e.why))?;
    }
    if r.at != r.bytes.len() {
        return Err(PagesError::Trailing {
            page: ROOT_PAGE,
            at: u32::try_from(r.at).unwrap_or(u32::MAX),
        });
    }
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "flat root decode: each argument one parsed header field")]
pub(super) fn read_flat_directory<'a>(
    mut r: Rd<'_>,
    serial: Gen,
    bits: u8,
    total: u64,
    live_pages: u32,
    outlines: u32,
    compact: bool,
    task_chunks: SVec<'a, Key>,
    pages: SVec<'a, Key>,
    alloc: SharedAlloc<'a>,
) -> Result<Root<'a>, PagesError> {
    let mut root = empty_directory(alloc);
    root.serial = serial;
    root.bits = bits;
    root.bytes = total;
    root.live_pages = live_pages;
    root.pages = pages;
    root.outlines = outlines;
    root.compact = compact;
    root.task_chunks = task_chunks;
    let mut prev = None;
    for _ in 0..r.count(NAME + 1)? {
        let at = r.at;
        let name = r.name()?;
        ordered(&mut prev, name, at, "file directory")?;
        let value = match r.u8()? {
            0 => None,
            1 => Some(r.id()?),
            tag => return Err(r.tag(tag)),
        };
        let _old = root.files.try_insert(name, value)
            .map_err(|e| PagesError::allocation(ROOT_PAGE, "file directory", e.why))?;
    }
    prev = None;
    for _ in 0..r.count(FILE_PLACE)? {
        let at = r.at;
        let file = r.name()?;
        ordered(&mut prev, file, at, "file places directory")?;
        let place = FilePlace { unit: r.name()?, edition: r.u8()?, flags: r.u8()? };
        if !root.files.contains_key(&file) {
            return Err(PagesError::Unsorted {
                page: ROOT_PAGE,
                section: "file places directory (a place of no planned file)",
                at: u32::try_from(at).unwrap_or(u32::MAX),
            });
        }
        let _old = root.places.try_insert(file, place)
            .map_err(|e| PagesError::allocation(ROOT_PAGE, "file places", e.why))?;
    }
    prev = None;
    for _ in 0..r.count(NAME)? {
        let n = r.name()?;
        ordered(&mut prev, n, r.at - NAME, "units directory")?;
        root.units.try_push(n)
            .map_err(|e| PagesError::allocation(ROOT_PAGE, "units", e.why))?;
    }
    prev = None;
    for _ in 0..r.count(NAME + 4)? {
        let n = r.name()?;
        ordered(&mut prev, n, r.at - NAME, "findings directory")?;
        let _old = root.findings.try_insert(n, r.u32()?)
            .map_err(|e| PagesError::allocation(ROOT_PAGE, "findings", e.why))?;
    }
    read_owed(&mut r, &mut root)?;
    Ok(root)
}

#[expect(clippy::too_many_arguments, reason = "radix root decode: each argument one parsed header field")]
pub(super) fn read_radix_directory<'a, 'g>(
    mut r: Rd<'_>,
    serial: Gen,
    bits: u8,
    total: u64,
    live_pages: u32,
    outlines: u32,
    compact: bool,
    task_chunks: SVec<'a, Key>,
    page_shards: SVec<'a, Key>,
    mut get: impl FnMut(Key) -> Got<'g>,
    alloc: SharedAlloc<'a>,
) -> Result<Root<'a>, PagesError> {
    let mut root = empty_directory(alloc);
    root.serial = serial;
    root.bits = bits;
    root.bytes = total;
    root.live_pages = live_pages;
    root.page_shards = page_shards;
    root.outlines = outlines;
    root.compact = compact;
    root.task_chunks = task_chunks;
    for slot in root.file_shards.iter_mut() {
        *slot = Key(r.id()?);
    }
    root.places_key = Key(r.id()?);
    root.summary_key = Key(r.id()?);
    read_owed(&mut r, &mut root)?;

    for (shard, &key) in root.file_shards.iter().enumerate() {
        if key == Key::default() {
            continue;
        }
        let sealed = super::requested(get(key), key, ROOT_PAGE)?;
        let mut sr = Rd { bytes: sealed.bytes(), at: 0, page: ROOT_PAGE };
        if sr.take(4)? != FILE_SHARD_MAGIC || usize::from(sr.u8()?) != shard {
            return Err(PagesError::Magic { page: ROOT_PAGE });
        }
        let mut prev = None;
        for _ in 0..sr.count(NAME + 1)? {
            let at = sr.at;
            let name = sr.name()?;
            if file_shard_of(name) != shard {
                return Err(PagesError::Misplaced { page: ROOT_PAGE, section: "file directory shard", name });
            }
            ordered(&mut prev, name, at, "file directory")?;
            let value = match sr.u8()? {
                0 => None,
                1 => Some(sr.id()?),
                tag => return Err(sr.tag(tag)),
            };
            let _old = root.files.try_insert(name, value)
                .map_err(|e| PagesError::allocation(ROOT_PAGE, "file directory", e.why))?;
        }
        if sr.at != sr.bytes.len() {
            return Err(PagesError::Trailing {
                page: ROOT_PAGE,
                at: u32::try_from(sr.at).unwrap_or(u32::MAX),
            });
        }
    }

    if root.places_key != Key::default() {
        let key = root.places_key;
        let sealed = super::requested(get(key), key, ROOT_PAGE)?;
        let mut pr = Rd { bytes: sealed.bytes(), at: 0, page: ROOT_PAGE };
        if pr.take(4)? != PLACES_MAGIC {
            return Err(PagesError::Magic { page: ROOT_PAGE });
        }
        let mut prev = None;
        for _ in 0..pr.count(FILE_PLACE)? {
            let at = pr.at;
            let file = pr.name()?;
            ordered(&mut prev, file, at, "file places directory")?;
            let place = FilePlace { unit: pr.name()?, edition: pr.u8()?, flags: pr.u8()? };
            if !root.files.contains_key(&file) {
                return Err(PagesError::Unsorted {
                    page: ROOT_PAGE,
                    section: "file places directory (a place of no planned file)",
                    at: u32::try_from(at).unwrap_or(u32::MAX),
                });
            }
            let _old = root.places.try_insert(file, place)
                .map_err(|e| PagesError::allocation(ROOT_PAGE, "file places", e.why))?;
        }
        if pr.at != pr.bytes.len() {
            return Err(PagesError::Trailing {
                page: ROOT_PAGE,
                at: u32::try_from(pr.at).unwrap_or(u32::MAX),
            });
        }
    }

    if root.summary_key != Key::default() {
        let key = root.summary_key;
        let sealed = super::requested(get(key), key, ROOT_PAGE)?;
        let mut sr = Rd { bytes: sealed.bytes(), at: 0, page: ROOT_PAGE };
        if sr.take(4)? != SUMMARY_MAGIC {
            return Err(PagesError::Magic { page: ROOT_PAGE });
        }
        let mut prev = None;
        for _ in 0..sr.count(NAME)? {
            let n = sr.name()?;
            ordered(&mut prev, n, sr.at - NAME, "units directory")?;
            root.units.try_push(n)
                .map_err(|e| PagesError::allocation(ROOT_PAGE, "units", e.why))?;
        }
        prev = None;
        for _ in 0..sr.count(NAME + 4)? {
            let n = sr.name()?;
            ordered(&mut prev, n, sr.at - NAME, "findings directory")?;
            let _old = root.findings.try_insert(n, sr.u32()?)
                .map_err(|e| PagesError::allocation(ROOT_PAGE, "findings", e.why))?;
        }
        if sr.at != sr.bytes.len() {
            return Err(PagesError::Trailing {
                page: ROOT_PAGE,
                at: u32::try_from(sr.at).unwrap_or(u32::MAX),
            });
        }
    }

    Ok(root)
}

fn named(name: Name) -> CellId {
    CellId { of: name, cell: Cell([0; CELL]) }
}

/// Lightweight borrowed edits for one dirty page (zero per-entry `SVec<u8>` heap allocations for
/// `ROWS`, `CELLS`, `OWED_CELLS`, `OWED_TASKS`, `CAUSES`, `RECORDS`, or `READERS`).
struct PageEdits<'w, 'm, 'a> {
    witness: Name,
    rows: SMap<'a, Name, Option<&'w Row<'m>>>,
    cells: SMap<'a, CellId, Option<(ContentId, Gen)>>,
    owed_cells: SMap<'a, CellId, Option<Gen>>,
    owed_tasks: SMap<'a, Name, Option<Planned>>,
    files: FileEdits<'a, Name>,
    causes: SMap<'a, Name, Option<(Gen, Cause)>>,
    records: SMap<'a, Name, Option<Key>>,
    readers: SMap<'a, CellId, Option<crate::readers::Edits<'w>>>,
}

impl<'w, 'm, 'a> PageEdits<'w, 'm, 'a> {
    fn new_in(witness: Name, alloc: SharedAlloc<'a>) -> Self {
        Self {
            witness,
            rows: BTreeMap::new_in(alloc),
            cells: BTreeMap::new_in(alloc),
            owed_cells: BTreeMap::new_in(alloc),
            owed_tasks: BTreeMap::new_in(alloc),
            files: FileEdits::new_in(alloc),
            causes: BTreeMap::new_in(alloc),
            records: BTreeMap::new_in(alloc),
            readers: BTreeMap::new_in(alloc),
        }
    }

    fn entry_count(&self) -> usize {
        self.rows.len()
            .saturating_add(self.cells.len())
            .saturating_add(self.owed_cells.len())
            .saturating_add(self.owed_tasks.len())
            .saturating_add(self.files.entries.len())
            .saturating_add(self.causes.len())
            .saturating_add(self.records.len())
            .saturating_add(self.readers.len())
    }
}

struct Changed<'w, 'm, 'a> {
    bits: u8,
    pages: SMap<'a, u32, PageEdits<'w, 'm, 'a>>,
    alloc: SharedAlloc<'a>,
}

impl<'w, 'm, 'a> Changed<'w, 'm, 'a> {
    fn page_mut(&mut self, index: u32) -> &mut PageEdits<'w, 'm, 'a> {
        let alloc = self.alloc;
        let bits = self.bits;
        self.pages.entry(index).or_insert_with(|| {
            PageEdits::new_in(page_witness(usize::try_from(index).unwrap_or(0), bits), alloc)
        })
    }

    fn set_row(&mut self, name: Name, row: Option<&'w Row<'m>>) {
        let idx = content_page_of(name, self.bits);
        self.page_mut(idx).rows.insert(name, row);
    }

    fn set_cell(&mut self, id: CellId, val: Option<(ContentId, Gen)>) {
        let idx = content_page_of(id.of, self.bits);
        self.page_mut(idx).cells.insert(id, val);
    }

    fn set_owed_cell(&mut self, id: CellId, val: Option<Gen>) {
        let idx = content_page_of(id.of, self.bits);
        self.page_mut(idx).owed_cells.insert(id, val);
    }

    fn set_owed_task(&mut self, name: Name, val: Option<Planned>) {
        let idx = content_page_of(name, self.bits);
        self.page_mut(idx).owed_tasks.insert(name, val);
    }

    fn file_slot(&mut self, file: Name) -> &mut Option<CapVec<u8>> {
        let idx = content_page_of(file, self.bits);
        self.page_mut(idx).files.slot(file)
    }

    fn set_cause(&mut self, name: Name, val: Option<(Gen, Cause)>) {
        let idx = content_page_of(name, self.bits);
        self.page_mut(idx).causes.insert(name, val);
    }

    fn set_record(&mut self, name: Name, val: Option<Key>) {
        let idx = content_page_of(name, self.bits);
        self.page_mut(idx).records.insert(name, val);
    }

    fn set_readers(&mut self, id: CellId, edits: Option<crate::readers::Edits<'w>>) {
        let idx = readers_page_of(&id, self.bits);
        self.page_mut(idx).readers.insert(id, edits);
    }
}

/// Fast upper bound on `BEP7` bytes added by `work` and `kept`.
fn estimate_added_bytes(kept: &Kept<'_>, work: &Work<'_>, compact: bool) -> u64 {
    let mut added: u64 = 0;
    for row in work.rows.values().flatten() {
        added = added.saturating_add(bep7::estimate_row_v7(row.defines.len(), row.reads.len(), compact));
    }
    let cells = work.cells.iter().filter(|(_, v)| v.is_some()).count();
    let cell_w = if compact { bep7::CELL_ENTRY_V7_COMPACT } else { bep7::CELL_ENTRY_V7_FULL + bep7::DICT_CELL };
    added = added.saturating_add(u64::try_from(cell_w.saturating_mul(cells)).unwrap_or(u64::MAX));
    let owed = (bep7::OWED_CELL_V7 + bep7::DICT_CELL)
        .saturating_mul(work.owed_cells.len())
        .saturating_add((bep7::OWED_TASK_V7 + if compact { 0 } else { NAME }).saturating_mul(work.owed_tasks.len()));
    added = added.saturating_add(u64::try_from(owed).unwrap_or(u64::MAX));
    for names in work.by_file.values().flatten() {
        let len = NAME.saturating_add(4).saturating_add(bep7::FILE_MEMBER_V7.saturating_mul(names.len()));
        added = added.saturating_add(u64::try_from(len).unwrap_or(u64::MAX));
    }
    for (_, changes) in work.readers.iter() {
        let adds = changes.iter().filter(|&(_, add)| add).count();
        if adds > 0 {
            let len = bep7::READER_HEAD_V7.saturating_add(bep7::IDX.saturating_mul(adds));
            added = added.saturating_add(u64::try_from(len).unwrap_or(u64::MAX));
        }
    }
    let causes = kept.causes.values().map(|&(_, c)| bep7::cause_len_v7(c)).fold(0usize, usize::saturating_add);
    let recs = (bep7::RECORD_V7 + ID).saturating_mul(kept.records.len());
    added.saturating_add(u64::try_from(causes.saturating_add(recs)).unwrap_or(u64::MAX))
}

/// A synthetic [`Name`] whose [`page_of`] at `bits` is `index`.
fn page_witness(index: usize, bits: u8) -> Name {
    let mut subject = [0u8; 32];
    let shift = 16u32.saturating_sub(u32::from(bits.min(MOST_BITS)));
    // Every caller supplies a page slot under a root with at most MOST_BITS bits.
    let [hi, lo] = u16::try_from(index << shift).unwrap_or(0).to_be_bytes();
    let [first, second, ..] = &mut subject;
    *first = hi;
    *second = lo;
    Name::new(Kind::Units, ContentId(subject))
}

fn collect_old_entries<'a, 'p>(
    old_pages: &[&'p VerifiedPage<'p>],
    section: usize,
    alloc: SharedAlloc<'a>,
) -> Result<impl core::ops::Deref<Target = CapVec<(CellId, &'p VerifiedPage<'p>, &'p [u8])>>, PagesError> {
    let mut out = guarded_column(0, alloc.local());
    for &page in old_pages {
        for bytes in page.entries(section) {
            let key = page.entry_key(section, bytes).ok_or(PagesError::Magic { page: page.page })?;
            with alloc = alloc.local() { out.push((key, page, bytes)) };
        }
    }
    out.sort_unstable_by_key(|(k, _, _)| *k);
    Ok(out)
}

/// Packed slice span for one merged `READERS` entry inside a page's flat arena.
#[derive(Clone, Copy)]
struct MergedReaderSpan {
    id: CellId,
    start: usize,
    len: usize,
    bloom_start: Option<usize>,
}

/// Flat scratch arena holding all merged `READERS` names (and sparse blooms) for one page
/// in non-compact mode, avoiding per-cell `Vec` doubling inside the worker's bump `Frame`.
struct MergedNamesArena {
    names: CapVec<Name>,
    blooms: CapVec<ModBloom>,
}

impl MergedNamesArena {
    fn guarded(alloc: Alloc<'_>) -> LinearGuard<Self, impl FnOnce(Self)> {
        let value = Self { names: CapVec::new(), blooms: CapVec::new() };
        LinearGuard::new(value, move |v: Self| {
            v.names.drop_with(alloc);
            v.blooms.drop_with(alloc);
        })
    }

    fn names_of(&self, span: MergedReaderSpan) -> Option<&[Name]> {
        self.names.get(span.start..)?.get(..span.len)
    }

    fn blooms_of(&self, span: MergedReaderSpan) -> Result<Option<&[ModBloom]>, PagesError> {
        span.bloom_start.map(|start| self.blooms.get(start..).and_then(|tail| tail.get(..span.len))
            .ok_or(PagesError::Total { page: ROOT_PAGE, field: "reader bloom span" })).transpose()
    }
}

/// Reusable per-page scratch buffers for merging non-compact `READERS` lists (Rule 11).
/// Backed by the active allocation grant, cleared between cells, and never allocates `out_blooms`
/// unless a cell actually carries a non-`None` `ModBloom`.
struct ReaderScratch {
    out_names: CapVec<Name>,
    out_blooms: CapVec<ModBloom>,
}

impl ReaderScratch {
    fn guarded(alloc: Alloc<'_>) -> LinearGuard<Self, impl FnOnce(Self)> {
        let value = Self { out_names: CapVec::new(), out_blooms: CapVec::new() };
        LinearGuard::new(value, move |v: Self| {
            v.out_names.drop_with(alloc);
            v.out_blooms.drop_with(alloc);
        })
    }
}

/// Flat scratch arena holding all merged `READERS` `TaskId`s (4 B/reader) and sparse blooms
/// for one page in compact `TaskTable` mode.
struct MergedIdsArena {
    ids: CapVec<TaskId>,
    blooms: CapVec<ModBloom>,
}

impl MergedIdsArena {
    fn guarded(alloc: Alloc<'_>) -> LinearGuard<Self, impl FnOnce(Self)> {
        let value = Self { ids: CapVec::new(), blooms: CapVec::new() };
        LinearGuard::new(value, move |v: Self| {
            v.ids.drop_with(alloc);
            v.blooms.drop_with(alloc);
        })
    }

    fn ids_of(&self, span: MergedReaderSpan) -> Option<&[TaskId]> {
        self.ids.get(span.start..)?.get(..span.len)
    }

    fn blooms_of(&self, span: MergedReaderSpan) -> Result<Option<&[ModBloom]>, PagesError> {
        span.bloom_start.map(|start| self.blooms.get(start..).and_then(|tail| tail.get(..span.len))
            .ok_or(PagesError::Total { page: ROOT_PAGE, field: "reader bloom span" })).transpose()
    }
}

/// Reusable per-page scratch buffers for merging compact `TaskTable` `READERS` lists directly in
/// `TaskId` order (zero `Name` materialization, zero `Option<ModBloom>` vectors, zero bump-frame
/// accumulation).
struct CompactReaderScratch {
    edit_ids: CapVec<(TaskId, bool)>,
    bloom_overrides: CapVec<(TaskId, Option<ModBloom>)>,
    fallback_old_ids: CapVec<(TaskId, Option<ModBloom>)>,
    out_ids: CapVec<TaskId>,
    out_blooms: CapVec<ModBloom>,
}

impl CompactReaderScratch {
    fn guarded(alloc: Alloc<'_>) -> LinearGuard<Self, impl FnOnce(Self)> {
        let value = Self {
            edit_ids: CapVec::new(),
            bloom_overrides: CapVec::new(),
            fallback_old_ids: CapVec::new(),
            out_ids: CapVec::new(),
            out_blooms: CapVec::new(),
        };
        LinearGuard::new(value, move |v: Self| {
            v.edit_ids.drop_with(alloc);
            v.bloom_overrides.drop_with(alloc);
            v.fallback_old_ids.drop_with(alloc);
            v.out_ids.drop_with(alloc);
            v.out_blooms.drop_with(alloc);
        })
    }
}

/// Merge one cell's old non-compact `BEP7` `READERS` entry with `edits` + `bloom_edits` using
/// reusable `scratch` and packing the final slice into `arena` (`O(old_deg + |edits|)`).
/// Returns `None` if the resulting reader list is empty.
fn merge_one_reader_names(
    id: CellId,
    base_entry: Option<(&VerifiedPage<'_>, &[u8])>,
    edits: Option<crate::readers::Edits<'_>>,
    bloom_edits: Option<&SMap<'_, (CellId, Name), Option<ModBloom>>>,
    scratch: &mut ReaderScratch,
    arena: &mut MergedNamesArena,
) -> Result<Option<MergedReaderSpan>, PagesError> using alloc: Alloc<'_> {
    scratch.out_names.clear();
    scratch.out_blooms.clear();

    let min_name = Name::new(Kind::Units, ContentId([0u8; 32]));
    let cell_bloom_edits = bloom_edits.filter(|map| {
        map.range((id, min_name)..).next().is_some_and(|(&(cid, _), _)| cid == id)
    });

    let push_reader = |reader: Name, old_b: Option<ModBloom>, out_names: &mut CapVec<Name>, out_blooms: &mut CapVec<ModBloom>| {
        let b = match cell_bloom_edits.and_then(|map| map.get(&(id, reader)).copied()) {
            Some(overridden) => overridden,
            None => old_b,
        };
        if let Some(bloom) = b {
            if out_blooms.is_empty() {
                out_blooms.resize(out_names.len(), ModBloom::ALL);
            }
            out_blooms.push(bloom);
        } else if !out_blooms.is_empty() {
            out_blooms.push(ModBloom::ALL);
        }
        out_names.push(reader);
    };

    let mut ch = edits.map(|e| e.iter().peekable());
    if let Some((base_page, raw)) = base_entry {
        let (ids, mut blooms_iter) = VerifiedPage::split_readers_entry(raw, base_page.is_global_delta());
        let dicts = base_page.dicts();
        for raw_idx in ids.iter() {
            let reader = dicts.name(raw_idx).ok_or(PagesError::Count { page: base_page.page, count: raw_idx })?;
            let old_b = blooms_iter
                .as_mut()
                .and_then(|bi| bi.next())
                .filter(|&b| b != ModBloom::ALL);
            if let Some(ref mut ch_iter) = ch {
                while ch_iter.peek().is_some_and(|item| item.0 < reader) {
                    if let Some((name, true)) = ch_iter.next() {
                        push_reader(name, None, &mut scratch.out_names, &mut scratch.out_blooms);
                    }
                }
                if ch_iter.peek().is_some_and(|item| item.0 == reader) {
                    if let Some((name, true)) = ch_iter.next() {
                        push_reader(name, old_b, &mut scratch.out_names, &mut scratch.out_blooms);
                    }
                } else {
                    push_reader(reader, old_b, &mut scratch.out_names, &mut scratch.out_blooms);
                }
            } else {
                push_reader(reader, old_b, &mut scratch.out_names, &mut scratch.out_blooms);
            }
        }
    }
    if let Some(ch_iter) = ch {
        for (name, add) in ch_iter {
            if add {
                push_reader(name, None, &mut scratch.out_names, &mut scratch.out_blooms);
            }
        }
    }

    let len = scratch.out_names.len();
    if len == 0 {
        return Ok(None);
    }
    let start = arena.names.len();
    arena.names.extend_from_slice(&scratch.out_names);
    let bloom_start = if !scratch.out_blooms.is_empty() {
        let bs = arena.blooms.len();
        arena.blooms.extend_from_slice(&scratch.out_blooms);
        Some(bs)
    } else {
        None
    };
    Ok(Some(MergedReaderSpan { id, start, len, bloom_start }))
}

/// Merge one cell's old compact `BEP7` `READERS` entry with `edits` + `bloom_edits` directly in
/// ascending `TaskId` order using reusable `scratch`, packing the final tight `TaskId` slice into
/// `arena` (zero `Name` expansion, zero `Option<ModBloom>` allocation, zero bump-frame waste).
fn merge_one_reader_ids(
    id: CellId,
    base_entry: Option<(&VerifiedPage<'_>, &[u8])>,
    edits: Option<crate::readers::Edits<'_>>,
    bloom_edits: Option<&SMap<'_, (CellId, Name), Option<ModBloom>>>,
    tasks: &TaskTable<'_>,
    scratch: &mut CompactReaderScratch,
    arena: &mut MergedIdsArena,
) -> Result<Option<MergedReaderSpan>, PagesError> using alloc: Alloc<'_> {
    scratch.edit_ids.clear();
    scratch.bloom_overrides.clear();
    scratch.out_ids.clear();
    scratch.out_blooms.clear();

    if let Some(edits) = edits {
        for (reader, add) in edits.iter() {
            if let Some(tid) = tasks.id_of(reader) {
                scratch.edit_ids.push((tid, add));
            } else if add {
                // A removal may already be tombstoned. Dropping an addition
                // would lose a dependency when the compact page is saved.
                return Err(PagesError::Total { page: ROOT_PAGE, field: "missing compact reader task" });
            }
        }
        scratch.edit_ids.sort_unstable_by_key(|&(tid, _)| tid);
    }

    if let Some(map) = bloom_edits {
        let min_name = Name::new(Kind::Units, ContentId([0u8; 32]));
        for (&(cid, reader), &overridden) in map.range((id, min_name)..) {
            if cid != id {
                break;
            }
            if let Some(tid) = tasks.id_of(reader) {
                scratch.bloom_overrides.push((tid, overridden));
            }
        }
        scratch.bloom_overrides.sort_unstable_by_key(|&(tid, _)| tid);
    }

    let bloom_overrides = scratch.bloom_overrides.as_slice();
    let push_id = |tid: TaskId, old_b: Option<ModBloom>, out_ids: &mut CapVec<TaskId>, out_blooms: &mut CapVec<ModBloom>| {
        let b = if bloom_overrides.is_empty() {
            old_b
        } else {
            match bloom_overrides.binary_search_by_key(&tid, |&(t, _)| t) {
                Ok(idx) => bloom_overrides.get(idx).and_then(|entry| entry.1),
                Err(_) => old_b,
            }
        };
        if let Some(bloom) = b {
            if out_blooms.is_empty() {
                out_blooms.resize(out_ids.len(), ModBloom::ALL);
            }
            out_blooms.push(bloom);
        } else if !out_blooms.is_empty() {
            out_blooms.push(ModBloom::ALL);
        }
        out_ids.push(tid);
    };

    let mut ei = 0usize;
    let edit_slice = scratch.edit_ids.as_slice();
    if let Some((base_page, raw)) = base_entry {
        let (ids, mut blooms_iter) = VerifiedPage::split_readers_entry(raw, base_page.is_global_delta());
        if base_page.is_compact() {
            // Compact base page `ids` are already strictly ascending by `TaskId`.
            for raw_tid in ids.iter() {
                let tid = TaskId(raw_tid);
                let old_b = blooms_iter
                    .as_mut()
                    .and_then(|bi| bi.next())
                    .filter(|&b| b != ModBloom::ALL);
                if tasks.name_of(tid).is_none() {
                    // Only a known tombstone can be omitted from a rewritten reader list.
                    tasks.raw_name_of(tid).ok_or(PagesError::Count { page: base_page.page, count: raw_tid })?;
                    continue;
                }
                while let Some(&(etid, add)) = edit_slice.get(ei).filter(|edit| edit.0 < tid) {
                    ei += 1;
                    if add {
                        push_id(etid, None, &mut scratch.out_ids, &mut scratch.out_blooms);
                    }
                }
                if let Some(&(etid, add)) = edit_slice.get(ei).filter(|edit| edit.0 == tid) {
                    ei += 1;
                    if add {
                        push_id(etid, old_b, &mut scratch.out_ids, &mut scratch.out_blooms);
                    }
                } else {
                    push_id(tid, old_b, &mut scratch.out_ids, &mut scratch.out_blooms);
                }
            }
        } else {
            scratch.fallback_old_ids.clear();
            let dicts = base_page.dicts();
            for raw_idx in ids.iter() {
                let reader = dicts.name(raw_idx).ok_or(PagesError::Count { page: base_page.page, count: raw_idx })?;
                let old_b = blooms_iter
                    .as_mut()
                    .and_then(|bi| bi.next())
                    .filter(|&b| b != ModBloom::ALL);
                let Some(tid) = tasks.id_of(reader) else { continue };
                scratch.fallback_old_ids.push((tid, old_b));
            }
            scratch.fallback_old_ids.sort_unstable_by_key(|&(tid, _)| tid);
            for &(tid, old_b) in scratch.fallback_old_ids.iter() {
                while let Some(&(etid, add)) = edit_slice.get(ei).filter(|edit| edit.0 < tid) {
                    ei += 1;
                    if add {
                        push_id(etid, None, &mut scratch.out_ids, &mut scratch.out_blooms);
                    }
                }
                if let Some(&(etid, add)) = edit_slice.get(ei).filter(|edit| edit.0 == tid) {
                    ei += 1;
                    if add {
                        push_id(etid, old_b, &mut scratch.out_ids, &mut scratch.out_blooms);
                    }
                } else {
                    push_id(tid, old_b, &mut scratch.out_ids, &mut scratch.out_blooms);
                }
            }
        }
    }
    while let Some(&(etid, add)) = edit_slice.get(ei) {
        ei += 1;
        if add {
            push_id(etid, None, &mut scratch.out_ids, &mut scratch.out_blooms);
        }
    }

    let len = scratch.out_ids.len();
    if len == 0 {
        return Ok(None);
    }
    let start = arena.ids.len();
    arena.ids.extend_from_slice(&scratch.out_ids);
    let bloom_start = if !scratch.out_blooms.is_empty() {
        let bs = arena.blooms.len();
        arena.blooms.extend_from_slice(&scratch.out_blooms);
        Some(bs)
    } else {
        None
    };
    Ok(Some(MergedReaderSpan { id, start, len, bloom_start }))
}

// A lazy store lookup may defer row validation. A merge consumes every
// entry and may otherwise publish malformed bytes under a fresh key.
fn check_base_page(
    base: Option<&VerifiedPage<'_>>,
    key: Key,
    page: u32,
    last: &Root<'_>,
    tasks: Option<&TaskTable<'_>>,
) -> Result<(), PagesError> {
    match base {
        None if key != Key::default() => Err(PagesError::Missing { page, key }),
        Some(p) if p.key != key => Err(PagesError::Digest { page, want: key, got: p.key }),
        Some(p) => p.validate_for_merge(page, last.bits, tasks, last.serial),
        None => Ok(()),
    }
}

/// Re-pages `(last, work)` into `new_bits > last.bits` when the answer has outgrown `last.bits`.
fn try_repage<'a, 'g, F>(
    kept: &Kept<'_>,
    last: &Root<'_>,
    source: &dyn StoredPages,
    promoted: &SMap<'_, CellId, Option<(ContentId, Gen)>>,
    get_record: &mut impl FnMut(Key) -> Got<'g>,
    run_pages: &mut Option<F>,
    alloc: SharedAlloc<'a>,
) -> Result<Option<Encoded<'a>>, PagesError>
where
    F: FnOnce(&[PageJob<'_, '_, '_, '_, '_>]) -> SVec<'a, PageBuilt<'a>>,
{
    let work = kept.answer.work().ok_or(PagesError::Base { serial: kept.answer.serial })?;
    let live = bep7::sat_usize(last.live_pages);
    if live > last.page_count() {
        return Err(PagesError::Total { page: ROOT_PAGE, field: "live pages" });
    }
    let mut old_pages = guarded_column(wire_reserve::<&VerifiedPage<'_>>(live), alloc.local());
    if !last.is_radix() {
        for (idx, &last_key) in last.pages.iter().enumerate() {
            if last_key == Key::default() {
                continue;
            }
            let witness = page_witness(idx, last.bits);
            let Some(page) = source.page_for(witness, Ask::Witness)? else {
                return Err(PagesError::Missing { page: u32::try_from(idx).unwrap_or(u32::MAX), key: last_key });
            };
            check_base_page(Some(page), last_key, bep7::sat_u32(idx), last, None)?;
            with alloc = alloc.local() { old_pages.push(page) };
        }
    } else {
        for (shard_idx, &shard_key) in last.page_shards.iter().enumerate() {
            if shard_key == Key::default() {
                continue;
            }
            let shard_u32 = u32::try_from(shard_idx).unwrap_or(u32::MAX);
            let sealed = super::requested(get_record(shard_key), shard_key, ROOT_PAGE)?;
            let shard = decode_radix_shard(sealed, shard_u32, last.bits, alloc)?;
            let base_idx = shard_idx.checked_mul(RADIX_LEAF_PAGES).ok_or(PagesError::Magic { page: ROOT_PAGE })?;
            for (slot, &last_key) in shard.keys.iter().enumerate() {
                if last_key == Key::default() {
                    continue;
                }
                let idx = base_idx.checked_add(slot).ok_or(PagesError::Magic { page: ROOT_PAGE })?;
                let witness = page_witness(idx, last.bits);
                let Some(page) = source.page_for(witness, Ask::Witness)? else {
                    return Err(PagesError::Missing { page: u32::try_from(idx).unwrap_or(u32::MAX), key: last_key });
                };
                check_base_page(Some(page), last_key, bep7::sat_u32(idx), last, None)?;
                with alloc = alloc.local() { old_pages.push(page) };
            }
        }
    }

    let old_bytes = old_pages.iter().try_fold(0u64, |n, page| n.checked_add(bep7::sat_u64(page.len())));
    if old_pages.len() != live || old_bytes != Some(last.bytes) {
        return Err(PagesError::Total { page: ROOT_PAGE, field: "page count or bytes" });
    }
    let mut root = empty_directory(alloc);
    root.serial = work.serial();
    root.outlines = last.outlines;
    root.files.extend(last.files.iter().map(|(&name, &digest)| (name, digest)));
    root.places.extend(last.places.iter().map(|(&name, &place)| (name, place)));
    root.findings.extend(last.findings.iter().map(|(&name, &count)| (name, count)));
    let mut units = crate::SSet::new_in(alloc);
    units.extend(last.units.iter().copied());
    let mut files = crate::SSet::new_in(alloc);
    files.extend(work.by_file.keys().copied());
    let mut record_updates: SMap<'a, CellId, Option<Key>> = SMap::new_in(alloc);
    let mut cause_updates: SMap<'a, CellId, Option<(Gen, Cause)>> = SMap::new_in(alloc);

    for (&name, value) in work.rows.iter() {
        let old = previous(source, name)?;
        let next = value.as_ref();
        let plan = next.map(|r| Planned { name, phase: r.phase, file: r.file, source: r.source });
        if old.map(|facts| facts.planned(name)) != plan || old.map(|r| r.key) != next.map(|r| r.key) {
            if let Some(old) = old {
                files.insert(old.file);
            }
            if let Some(plan) = plan {
                files.insert(plan.file);
            }
        }
        if old.is_some_and(|r| r.phase.stage == Stage::Outlines) {
            root.outlines = root
                .outlines
                .checked_sub(1)
                .ok_or(PagesError::Total { page: content_page_of(name, last.bits), field: "outline count" })?;
        }
        root.outlines = root
            .outlines
            .checked_add(u32::from(next.is_some_and(|r| r.phase.stage == Stage::Outlines)))
            .ok_or(PagesError::Total { page: content_page_of(name, last.bits), field: "outline count" })?;
        if next.is_some_and(|r| r.phase.stage == Stage::Units) {
            units.insert(name);
        } else {
            units.remove(&name);
        }
        match next.filter(|r| r.failed || r.findings > 0) {
            Some(r) => {
                root.findings.insert(name, r.findings);
            }
            None => {
                root.findings.remove(&name);
            }
        }
        let k = named(name);
        record_updates.insert(k, next.and_then(|_| kept.records.get(&name).copied()));
        if next.is_none() {
            cause_updates.insert(k, None);
        } else if let Some(&c) = kept.causes.get(&name) {
            cause_updates.insert(k, Some(c));
        }
    }
    for (&name, &cause) in kept.causes.iter() {
        if !work.rows.contains_key(&name) && previous(source, name)?.is_some() {
            let k = named(name);
            cause_updates.insert(k, Some(cause));
            record_updates.insert(k, kept.records.get(&name).copied());
        }
    }
    root.units.extend(units.iter().copied());
    for (&name, &old) in last.owed_tasks.iter() {
        if !work.owed_tasks.contains_key(&name) {
            files.insert(old.file);
            if let Some(row) = previous(source, name)? {
                files.insert(row.file);
            }
        }
    }
    for (&name, &plan) in work.owed_tasks.iter() {
        if last.owed_tasks.get(&name) != Some(&plan) {
            files.insert(plan.file);
            if let Some(old) = previous(source, name)? {
                files.insert(old.file);
            }
        }
        root.owed_tasks.insert(name, plan);
    }
    for (&id, &moved) in work.owed_cells.iter() {
        root.owed_cells.insert(id, moved);
    }

    let mut file_updates = FileEdits::new_in(alloc);
    for &file in files.iter() {
        let replacement = work.by_file.get(&file);
        if matches!(replacement, Some(None)) {
            if root.files.remove(&file).is_some() {
                let _ = file_updates.slot(named(file));
            }
            continue;
        }
        if replacement.is_none() && !last.files.contains_key(&file) {
            continue;
        }
        let base = source.page_for(file, Ask::File)?;
        let old_members = prior_members(base, last, file, None)?;
        let count = replacement.and_then(|s| s.as_ref()).map(|names| names.len());
        let local = alloc.local();
        let mut record = file_record(file, last.bits, count, old_members, alloc)?;
        let mut all_stand = true;
        let mut member = |name: Name| -> Result<(), PagesError> {
            if !work.rows.contains_key(&name)
                && last.owed_tasks.get(&name) == work.owed_tasks.get(&name)
            {
                if let Some(base_page) = base {
                    if let Some(saved) = base_page.member_v7(old_members, name, None) {
                        all_stand &= with alloc = local {
                            bep7::write_flat_file_member_from_v7(base_page.dicts(), None, saved, &mut record)
                                .map_err(|count| PagesError::Count { page: content_page_of(file, last.bits), count })?
                        };
                        return Ok(());
                    }
                }
            }
            let claim = if work.owed_tasks.contains_key(&name) {
                None
            } else {
                match work.rows.get(&name) {
                    Some(row) => row.as_ref().and_then(|row| claim(row, file, false)),
                    None => previous(source, name)?
                        .filter(|r| r.file == file)
                        .map(|r| Claim { key: r.key, phase: r.phase, source: r.source }),
                }
            };
            all_stand &= claim.is_some();
            with alloc = local { put_member(&mut record, name, claim) };
            Ok(())
        };
        if let Some(Some(names)) = replacement {
            for &name in names.iter() {
                member(name)?;
            }
        } else if let Some(base) = base {
            for name in base.file_tasks(file) {
                member(name)?;
            }
        }
        root.files.insert(file, all_stand.then(|| file_digest(&record)));
        let slot = file_updates.slot(named(file));
        *slot = Some(LinearGuard::dismiss(record));
    }
    root.places.extend(kept.places.iter().map(|(&name, &place)| (name, place)));
    let planned = &root.files;
    root.places.retain(|file, _| planned.contains_key(file));

    let old_rows = collect_old_entries(&old_pages, ROWS, alloc)?;
    let old_cells = collect_old_entries(&old_pages, CELLS, alloc)?;
    let old_files = collect_old_entries(&old_pages, FILES, alloc)?;
    let old_causes = collect_old_entries(&old_pages, CAUSES, alloc)?;
    let old_records = collect_old_entries(&old_pages, RECORDS, alloc)?;
    let old_readers = collect_old_entries(&old_pages, READERS, alloc)?;

    let mut total: u64 = 0;
    for &(k, page, b) in old_rows.iter() {
        if !work.rows.contains_key(&k.of) {
            let mut row = Rd { bytes: b, page: page.page, at: bep7::ROW_FIXED_V7 - 8 };
            let defs = bep7::sat_usize(row.u32()?);
            let reads = bep7::sat_usize(row.u32()?);
            total = total.saturating_add(bep7::estimate_row_v7(defs, reads, false));
        }
    }
    for row in work.rows.values().flatten() {
        total = total.saturating_add(bep7::estimate_row_v7(row.defines.len(), row.reads.len(), false));
    }
    let kept_old_cells = old_cells.iter().filter(|(k, _, _)| !work.cells.contains_key(k)).count();
    let new_cells = work.cells.iter().filter(|(_, v)| v.is_some()).count().saturating_add(promoted.len());
    let fixed = (bep7::CELL_ENTRY_V7_FULL + bep7::DICT_CELL).saturating_mul(kept_old_cells.saturating_add(new_cells))
        .saturating_add((bep7::OWED_CELL_V7 + bep7::DICT_CELL).saturating_mul(root.owed_cells.len()))
        .saturating_add((bep7::OWED_TASK_V7 + NAME).saturating_mul(root.owed_tasks.len()));
    total = total.saturating_add(u64::try_from(fixed).unwrap_or(u64::MAX));
    for &(k, _, b) in old_files.iter() {
        if !file_updates.entries.contains_key(&k) {
            let members = b.len().saturating_sub(8) / bep7::FILE_MEMBER_V7;
            let len = (NAME + 4).saturating_add(bep7::FILE_MEMBER_V7.saturating_mul(members));
            total = total.saturating_add(u64::try_from(len).unwrap_or(u64::MAX));
        }
    }
    for rec in file_updates.entries.values().flatten() {
        let members = rec.len().saturating_sub(NAME + 4) / FILE_MEMBER;
        let len = (NAME + 4).saturating_add(bep7::FILE_MEMBER_V7.saturating_mul(members));
        total = total.saturating_add(u64::try_from(len).unwrap_or(u64::MAX));
    }
    for &(k, _, b) in old_causes.iter() {
        if !cause_updates.contains_key(&k) {
            total = total.saturating_add(u64::try_from(b.len()).unwrap_or(u64::MAX));
        }
    }
    for val in cause_updates.values().flatten() {
        total = total.saturating_add(u64::try_from(bep7::cause_len_v7(val.1)).unwrap_or(u64::MAX));
    }
    let kept_old_records = old_records.iter().filter(|(k, _, _)| !record_updates.contains_key(k)).count();
    let new_records = record_updates.values().filter(|v| v.is_some()).count();
    total = total.saturating_add(bep7::sat_u64((bep7::RECORD_V7 + ID).saturating_mul(kept_old_records.saturating_add(new_records))));
    let mut old_reader_iter = old_readers.iter().peekable();
    for (id, changes) in work.readers.iter() {
        while let Some(&(_, _, ob)) = old_reader_iter.next_if(|entry| entry.0 < id) {
            total = total.saturating_add(u64::try_from(ob.len()).unwrap_or(u64::MAX));
        }
        let mut old_count = 0usize;
        if let Some(&(_, page, ob)) = old_reader_iter.next_if(|entry| entry.0 == id) {
            let mut reader = Rd { bytes: ob, page: page.page, at: 4 };
            old_count = bep7::sat_usize(reader.u32()?);
        }
        let adds = changes.iter().filter(|&(_, add)| add).count();
        let removes = changes.iter().filter(|&(_, add)| !add).count();
        let est = old_count.saturating_add(adds).saturating_sub(removes);
        if est > 0 {
            total = total.saturating_add(bep7::sat_u64(READER_HEAD_V7.saturating_add(bep7::IDX.saturating_mul(est))));
        }
    }
    for &(_, _, ob) in old_reader_iter {
        total = total.saturating_add(u64::try_from(ob.len()).unwrap_or(u64::MAX));
    }

    let new_bits = bits_kept_partitioned(total, Some(last.bits));
    if new_bits == last.bits {
        return Ok(None);
    }

    let count = 1usize << new_bits;
    // Buffers borrow the merged reader arena, so drop them first on every exit.
    let mut merged_arena = MergedNamesArena::guarded(alloc.local());
    let mut bufs = job_buffer(count, alloc);
    for _ in 0..count {
        let page = PageBuf::new_in(alloc);
        with alloc = alloc.local() { bufs.push(page) };
    }
    let blooms_opt = (!work.reader_blooms.is_empty()).then_some(&work.reader_blooms);
    let row_blooms = blooms_opt.map_or(RowBlooms::None, RowBlooms::Delta);

    // 1. ROWS
    {
        let mut updates = work.rows.iter().peekable();
        for &(k, page, old_bytes) in old_rows.iter() {
            while let Some((&name, val)) = updates.next_if(|entry| named(*entry.0) < k) {
                if let (Some(row), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(name, new_bits)).unwrap_or(0))) {
                    buf.push_source(ROWS, EntrySource::RowRef { name, row, blooms: row_blooms });
                }
            }
            if let Some((&name, val)) = updates.next_if(|entry| named(*entry.0) == k) {
                if let (Some(row), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(name, new_bits)).unwrap_or(0))) {
                    buf.push_source(ROWS, EntrySource::RowRef { name, row, blooms: row_blooms });
                }
            } else if let Some(buf) = bufs.get_mut(usize::try_from(content_page_of(k.of, new_bits)).unwrap_or(0)) {
                buf.push_source(ROWS, EntrySource::from_page(page, old_bytes));
            }
        }
        for (&name, val) in updates {
            if let (Some(row), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(name, new_bits)).unwrap_or(0))) {
                buf.push_source(ROWS, EntrySource::RowRef { name, row, blooms: row_blooms });
            }
        }
    }

    // 2. CELLS
    {
        // Promotions and explicit edits are disjoint sorted columns.
        let mut edits = work.cells.iter().peekable();
        let mut stamps = promoted.iter().peekable();
        let mut updates = core::iter::from_fn(|| match (edits.peek(), stamps.peek()) {
            (Some(a), Some(b)) if b.0 < a.0 => stamps.next(),
            (Some(_), _) => edits.next(),
            (None, _) => stamps.next(),
        }).peekable();
        for &(k, page, old_bytes) in old_cells.iter() {
            while let Some((&id, val)) = updates.next_if(|entry| *entry.0 < k) {
                if let (Some((digest, moved)), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(id.of, new_bits)).unwrap_or(0))) {
                    buf.push_source(CELLS, EntrySource::CellVal { id, digest: *digest, moved: *moved });
                }
            }
            if let Some((&id, val)) = updates.next_if(|entry| *entry.0 == k) {
                if let (Some((digest, moved)), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(id.of, new_bits)).unwrap_or(0))) {
                    buf.push_source(CELLS, EntrySource::CellVal { id, digest: *digest, moved: *moved });
                }
            } else if let Some(buf) = bufs.get_mut(usize::try_from(content_page_of(k.of, new_bits)).unwrap_or(0)) {
                buf.push_source(CELLS, EntrySource::from_page(page, old_bytes));
            }
        }
        for (&id, val) in updates {
            if let (Some((digest, moved)), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(id.of, new_bits)).unwrap_or(0))) {
                buf.push_source(CELLS, EntrySource::CellVal { id, digest: *digest, moved: *moved });
            }
        }
    }

    // 3. OWED_CELLS & 4. OWED_TASKS
    for (&id, &moved) in root.owed_cells.iter() {
        if let Some(buf) = bufs.get_mut(usize::try_from(content_page_of(id.of, new_bits)).unwrap_or(0)) {
            buf.push_source(OWED_CELLS, EntrySource::OwedCellVal { id, moved });
        }
    }
    for (&name, &plan) in root.owed_tasks.iter() {
        if let Some(buf) = bufs.get_mut(usize::try_from(content_page_of(name, new_bits)).unwrap_or(0)) {
            buf.push_source(OWED_TASKS, EntrySource::OwedTaskVal { planned: plan });
        }
    }

    // 5. FILES
    {
        let mut updates = file_updates.entries.iter().peekable();
        for &(k, page, old_bytes) in old_files.iter() {
            while let Some((&uk, val)) = updates.next_if(|entry| *entry.0 < k) {
                if let (Some(rec), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(uk.of, new_bits)).unwrap_or(0))) {
                    buf.push_source(FILES, EntrySource::FileFlat(rec.as_slice()));
                }
            }
            if let Some((&uk, val)) = updates.next_if(|entry| *entry.0 == k) {
                if let (Some(rec), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(uk.of, new_bits)).unwrap_or(0))) {
                    buf.push_source(FILES, EntrySource::FileFlat(rec.as_slice()));
                }
            } else if let Some(buf) = bufs.get_mut(usize::try_from(content_page_of(k.of, new_bits)).unwrap_or(0)) {
                buf.push_source(FILES, EntrySource::from_page(page, old_bytes));
            }
        }
        for (&uk, val) in updates {
            if let (Some(rec), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(uk.of, new_bits)).unwrap_or(0))) {
                buf.push_source(FILES, EntrySource::FileFlat(rec.as_slice()));
            }
        }
    }

    // 6. CAUSES
    {
        let mut updates = cause_updates.iter().peekable();
        for &(k, page, old_bytes) in old_causes.iter() {
            while let Some((&uk, val)) = updates.next_if(|entry| *entry.0 < k) {
                if let (Some((serial, cause)), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(uk.of, new_bits)).unwrap_or(0))) {
                    buf.push_source(CAUSES, EntrySource::CauseVal { name: uk.of, serial: *serial, cause: *cause });
                }
            }
            if let Some((&uk, val)) = updates.next_if(|entry| *entry.0 == k) {
                if let (Some((serial, cause)), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(uk.of, new_bits)).unwrap_or(0))) {
                    buf.push_source(CAUSES, EntrySource::CauseVal { name: uk.of, serial: *serial, cause: *cause });
                }
            } else if let Some(buf) = bufs.get_mut(usize::try_from(content_page_of(k.of, new_bits)).unwrap_or(0)) {
                buf.push_source(CAUSES, EntrySource::from_page(page, old_bytes));
            }
        }
        for (&uk, val) in updates {
            if let (Some((serial, cause)), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(uk.of, new_bits)).unwrap_or(0))) {
                buf.push_source(CAUSES, EntrySource::CauseVal { name: uk.of, serial: *serial, cause: *cause });
            }
        }
    }

    // 7. RECORDS
    {
        let mut updates = record_updates.iter().peekable();
        for &(k, page, old_bytes) in old_records.iter() {
            while let Some((&uk, val)) = updates.next_if(|entry| *entry.0 < k) {
                if let (Some(key), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(uk.of, new_bits)).unwrap_or(0))) {
                    buf.push_source(RECORDS, EntrySource::RecordVal { name: uk.of, key: *key });
                }
            }
            if let Some((&uk, val)) = updates.next_if(|entry| *entry.0 == k) {
                if let (Some(key), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(uk.of, new_bits)).unwrap_or(0))) {
                    buf.push_source(RECORDS, EntrySource::RecordVal { name: uk.of, key: *key });
                }
            } else if let Some(buf) = bufs.get_mut(usize::try_from(content_page_of(k.of, new_bits)).unwrap_or(0)) {
                buf.push_source(RECORDS, EntrySource::from_page(page, old_bytes));
            }
        }
        for (&uk, val) in updates {
            if let (Some(key), Some(buf)) = (val, bufs.get_mut(usize::try_from(content_page_of(uk.of, new_bits)).unwrap_or(0))) {
                buf.push_source(RECORDS, EntrySource::RecordVal { name: uk.of, key: *key });
            }
        }
    }

    // 8. READERS (merged into one flat arena with reusable scratch, zero per-cell Vec or Option<ModBloom> bloat).
    let mut reader_scratch = ReaderScratch::guarded(alloc.local());
    let mut merged_readers_store = guarded_column(0, alloc.local());
    with alloc = alloc.local() {
        let mut updates = work.readers.iter().peekable();
        for &(k, page, old_bytes) in old_readers.iter() {
            while let Some((id, changes)) = updates.next_if(|entry| entry.0 < k) {
                if let Some(span) =
                    merge_one_reader_names(id, None, Some(changes), blooms_opt, &mut reader_scratch, &mut merged_arena)?
                {
                    merged_readers_store.push((readers_page_of(&id, new_bits), span));
                }
            }
            let changes = updates.next_if(|(id, _)| *id == k).map(|(_, edits)| edits);
            // A filter can change without any change in reader membership.
            let first = (k, Name::new(Kind::Units, ContentId([0; 32])));
            if changes.is_some() || work.reader_blooms.range(first..).next().is_some_and(|(&(cid, _), _)| cid == k) {
                if let Some(span) = merge_one_reader_names(
                    k,
                    Some((page, old_bytes)),
                    changes,
                    blooms_opt,
                    &mut reader_scratch,
                    &mut merged_arena,
                )? {
                    merged_readers_store.push((readers_page_of(&k, new_bits), span));
                }
            } else if let Some(buf) = bufs.get_mut(usize::try_from(readers_page_of(&k, new_bits)).unwrap_or(0)) {
                buf.push_source(READERS, EntrySource::from_page(page, old_bytes));
            }
        }
        for (id, changes) in updates {
            if let Some(span) =
                merge_one_reader_names(id, None, Some(changes), blooms_opt, &mut reader_scratch, &mut merged_arena)?
            {
                merged_readers_store.push((readers_page_of(&id, new_bits), span));
            }
        }
    }
    drop(reader_scratch);
    // Bind merged reader slices into `bufs`.
    for &(pidx, span) in merged_readers_store.iter() {
        let buf = bufs.get_mut(bep7::sat_usize(pidx)).ok_or(PagesError::Magic { page: pidx })?;
        let names = merged_arena.names_of(span).ok_or(PagesError::Magic { page: pidx })?;
        buf.push_merged_reader(span.id, names, merged_arena.blooms_of(span)?);
    }

    root.bits = new_bits;
    root.bytes = 0;
    let batch = super::next_batch()?;
    let mut jobs = job_buffer(count, alloc);
    for (index, buf) in bufs.iter().enumerate() {
        let idx_u32 = u32::try_from(index).unwrap_or(u32::MAX);
        with alloc = alloc.local() { jobs.push(PageJob { batch, index: idx_u32, bits: new_bits, kind: PageJobKind::Repage { buf } }) };
    }
    let built = complete_pages(&jobs, run_pages.take().ok_or(PagesError::Base { serial: work.serial() })?)?;
    let mut flat_pages = SVec::with_capacity_in(count, alloc);
    flat_pages.resize(count, Key::default());
    let mut puts = SVec::with_capacity_in(built.len(), alloc);
    let mut records = RecordIndex::new_in(built.len(), alloc);
    let mut live_pages = 0u32;
    for one in built {
        let one = one.result?;
        if one.changed {
            root.bytes = root
                .bytes
                .checked_add(one.new_len)
                .ok_or(PagesError::Total { page: one.index, field: "page byte count" })?;
            live_pages = live_pages.saturating_add(1);
            *flat_pages.get_mut(bep7::sat_usize(one.index)).ok_or(PagesError::Magic { page: one.index })? = one.key;
            puts.push((one.key, one.bytes));
            records.push(one.key, one.records);
        }
    }
    root.live_pages = live_pages;
    let task_puts = u32::try_from(puts.len()).unwrap_or(u32::MAX);
    Ok(Some(root.finish_whole(flat_pages, None, puts, task_puts, records, None, PagesPlant::None, alloc)?))
}

/// Permutes `items` in place according to `order`, where `order[dst].1` is the source index
/// currently holding the element that belongs at `dst`. Consumes `order[..].1` as visited marks.
fn apply_compact_permutation<T>(items: &mut [T], order: &mut [(u32, usize)], page: u32) -> Result<(), PagesError> {
    let invalid = || PagesError::Total { page, field: "compact permutation" };
    if items.len() != order.len() {
        return Err(invalid());
    }
    for start in 0..order.len() {
        let mut dst = start;
        if order.get(dst).ok_or_else(invalid)?.1 == usize::MAX {
            continue;
        }
        loop {
            let slot = order.get_mut(dst).ok_or_else(invalid)?;
            let src = core::mem::replace(&mut slot.1, usize::MAX);
            if src == start {
                break;
            }
            if src >= items.len() { return Err(invalid()); }
            items.swap(dst, src);
            dst = src;
        }
    }
    Ok(())
}

/// Merge the old `BEP7` page's entries with borrowed `PageEdits` directly inside `PageJob::run_in`
/// using worker `scratch` (zero main-thread per-entry flat `SVec<u8>` allocations!).
#[expect(clippy::too_many_arguments, reason = "parallel BEP7 page merge: base, edits, mode flags, tasks, output and scratch")]
fn merge_page<'a>(
    base: Option<&VerifiedPage<'_>>,
    change: &PageEdits<'_, '_, '_>,
    bloom_edits: Option<&SMap<'_, (CellId, Name), Option<ModBloom>>>,
    page_flags: u8,
    tasks: Option<&TaskTable<'_>>,
    bits: u8,
    index: u32,
    out_alloc: SharedAlloc<'a>,
) -> Result<(SVec<'a, u8>, PageMetadata<'a>), PagesError> using alloc: Alloc<'_> {
    let edit_caps: [usize; SECTIONS] = [
        change.rows.len(),
        change.cells.len(),
        change.owed_cells.len(),
        change.owed_tasks.len(),
        change.files.entries.len(),
        change.causes.len(),
        change.records.len(),
        change.readers.len(),
    ];
    let mut caps = edit_caps;
    for (sec, cap) in caps.iter_mut().enumerate() {
        let base_n = base.map_or(0, |bp| bp.entries(sec).size_hint().0);
        let overflow = PagesError::Total { page: index, field: "merged section capacity" };
        let total = base_n.checked_add(*cap).ok_or(overflow)?;
        if core::alloc::Layout::array::<EntrySource<'_, '_>>(total).is_err() {
            return Err(overflow);
        }
        *cap = wire_reserve::<EntrySource<'_, '_>>(base_n).checked_add(*cap).ok_or(overflow)?;
    }
    let section_cap = |sec: usize| caps.get(sec).copied().unwrap_or(0);
    // Entries borrow one of these arenas until the final encode.
    let mut names_arena;
    let mut ids_arena;
    let mut sections: [_; SECTIONS] =
        core::array::from_fn(|sec| guarded_column(section_cap(sec), alloc));
    let is_compact = (page_flags & bep7::PAGE_FLAG_TASK_TABLE) != 0;
    let row_blooms = bloom_edits.map_or(RowBlooms::None, RowBlooms::Delta);

    // Helper: 2-way merge `base` entries with a sorted `BTreeMap<K, Option<V>>` edit map!
    // In compact mode, base entries are ordered by TaskId / (TaskId, Cell); sort the merged sources
    // by compact key if compact, else 2-way merge preserves exact ascending Name / CellId order.
    if !is_compact {
        // 0. ROWS
        if let Some(sec) = sections.get_mut(ROWS) {
            let mut edits = change.rows.iter().peekable();
            if let Some(bp) = base {
                for bytes in bp.entries(ROWS) {
                    let key = bp.entry_key(ROWS, bytes).ok_or(PagesError::Magic { page: index })?.of;
                    while edits.peek().is_some_and(|item| *item.0 < key) {
                        if let Some((&name, Some(row))) = edits.next() {
                            sec.push(EntrySource::RowRef { name, row, blooms: row_blooms });
                        }
                    }
                    if edits.peek().is_some_and(|item| *item.0 == key) {
                        if let Some((&name, Some(row))) = edits.next() {
                            sec.push(EntrySource::RowRef { name, row, blooms: row_blooms });
                        }
                    } else {
                        sec.push(EntrySource::from_page(bp, bytes));
                    }
                }
            }
            for (&name, val) in edits {
                if let Some(row) = val {
                    sec.push(EntrySource::RowRef { name, row, blooms: row_blooms });
                }
            }
        }
        // 1. CELLS
        if let Some(sec) = sections.get_mut(CELLS) {
            let mut edits = change.cells.iter().peekable();
            if let Some(bp) = base {
                for bytes in bp.entries(CELLS) {
                    let key = bp.entry_key(CELLS, bytes).ok_or(PagesError::Magic { page: index })?;
                    while edits.peek().is_some_and(|item| *item.0 < key) {
                        if let Some((&id, Some((digest, moved)))) = edits.next() {
                            sec.push(EntrySource::CellVal { id, digest: *digest, moved: *moved });
                        }
                    }
                    if edits.peek().is_some_and(|item| *item.0 == key) {
                        if let Some((&id, Some((digest, moved)))) = edits.next() {
                            sec.push(EntrySource::CellVal { id, digest: *digest, moved: *moved });
                        }
                    } else {
                        sec.push(EntrySource::from_page(bp, bytes));
                    }
                }
            }
            for (&id, val) in edits {
                if let Some((digest, moved)) = val {
                    sec.push(EntrySource::CellVal { id, digest: *digest, moved: *moved });
                }
            }
        }
        // 2. OWED_CELLS
        if let Some(sec) = sections.get_mut(OWED_CELLS) {
            let mut edits = change.owed_cells.iter().peekable();
            if let Some(bp) = base {
                for bytes in bp.entries(OWED_CELLS) {
                    let key = bp.entry_key(OWED_CELLS, bytes).ok_or(PagesError::Magic { page: index })?;
                    while edits.peek().is_some_and(|item| *item.0 < key) {
                        if let Some((&id, Some(moved))) = edits.next() {
                            sec.push(EntrySource::OwedCellVal { id, moved: *moved });
                        }
                    }
                    if edits.peek().is_some_and(|item| *item.0 == key) {
                        if let Some((&id, Some(moved))) = edits.next() {
                            sec.push(EntrySource::OwedCellVal { id, moved: *moved });
                        }
                    } else {
                        sec.push(EntrySource::from_page(bp, bytes));
                    }
                }
            }
            for (&id, val) in edits {
                if let Some(moved) = val {
                    sec.push(EntrySource::OwedCellVal { id, moved: *moved });
                }
            }
        }
        // 3. OWED_TASKS
        if let Some(sec) = sections.get_mut(OWED_TASKS) {
            let mut edits = change.owed_tasks.iter().peekable();
            if let Some(bp) = base {
                for bytes in bp.entries(OWED_TASKS) {
                    let key = bp.entry_key(OWED_TASKS, bytes).ok_or(PagesError::Magic { page: index })?.of;
                    while edits.peek().is_some_and(|item| *item.0 < key) {
                        if let Some((_, Some(planned))) = edits.next() {
                            sec.push(EntrySource::OwedTaskVal { planned: *planned });
                        }
                    }
                    if edits.peek().is_some_and(|item| *item.0 == key) {
                        if let Some((_, Some(planned))) = edits.next() {
                            sec.push(EntrySource::OwedTaskVal { planned: *planned });
                        }
                    } else {
                        sec.push(EntrySource::from_page(bp, bytes));
                    }
                }
            }
            for (_, val) in edits {
                if let Some(planned) = val {
                    sec.push(EntrySource::OwedTaskVal { planned: *planned });
                }
            }
        }
        // 4. FILES
        if let Some(sec) = sections.get_mut(FILES) {
            let mut edits = change.files.entries.iter().peekable();
            if let Some(bp) = base {
                for bytes in bp.entries(FILES) {
                    let key = bp.entry_key(FILES, bytes).ok_or(PagesError::Magic { page: index })?.of;
                    while edits.peek().is_some_and(|item| *item.0 < key) {
                        if let Some((_, Some(flat))) = edits.next() {
                            sec.push(EntrySource::FileFlat(flat.as_slice()));
                        }
                    }
                    if edits.peek().is_some_and(|item| *item.0 == key) {
                        if let Some((_, Some(flat))) = edits.next() {
                            sec.push(EntrySource::FileFlat(flat.as_slice()));
                        }
                    } else {
                        sec.push(EntrySource::from_page(bp, bytes));
                    }
                }
            }
            for (_, val) in edits {
                if let Some(flat) = val {
                    sec.push(EntrySource::FileFlat(flat.as_slice()));
                }
            }
        }
        // 5. CAUSES
        if let Some(sec) = sections.get_mut(CAUSES) {
            let mut edits = change.causes.iter().peekable();
            if let Some(bp) = base {
                for bytes in bp.entries(CAUSES) {
                    let key = bp.entry_key(CAUSES, bytes).ok_or(PagesError::Magic { page: index })?.of;
                    while edits.peek().is_some_and(|item| *item.0 < key) {
                        if let Some((&name, Some((serial, cause)))) = edits.next() {
                            sec.push(EntrySource::CauseVal { name, serial: *serial, cause: *cause });
                        }
                    }
                    if edits.peek().is_some_and(|item| *item.0 == key) {
                        if let Some((&name, Some((serial, cause)))) = edits.next() {
                            sec.push(EntrySource::CauseVal { name, serial: *serial, cause: *cause });
                        }
                    } else {
                        sec.push(EntrySource::from_page(bp, bytes));
                    }
                }
            }
            for (&name, val) in edits {
                if let Some((serial, cause)) = val {
                    sec.push(EntrySource::CauseVal { name, serial: *serial, cause: *cause });
                }
            }
        }
        // 6. RECORDS
        if let Some(sec) = sections.get_mut(RECORDS) {
            let mut edits = change.records.iter().peekable();
            if let Some(bp) = base {
                for bytes in bp.entries(RECORDS) {
                    let key = bp.entry_key(RECORDS, bytes).ok_or(PagesError::Magic { page: index })?.of;
                    while edits.peek().is_some_and(|item| *item.0 < key) {
                        if let Some((&name, Some(rec_key))) = edits.next() {
                            sec.push(EntrySource::RecordVal { name, key: *rec_key });
                        }
                    }
                    if edits.peek().is_some_and(|item| *item.0 == key) {
                        if let Some((&name, Some(rec_key))) = edits.next() {
                            sec.push(EntrySource::RecordVal { name, key: *rec_key });
                        }
                    } else {
                        sec.push(EntrySource::from_page(bp, bytes));
                    }
                }
            }
            for (&name, val) in edits {
                if let Some(rec_key) = val {
                    sec.push(EntrySource::RecordVal { name, key: *rec_key });
                }
            }
        }
        // 7. READERS — merged via one reusable scratch + flat arena (zero per-cell bump accumulation).
        let mut reader_scratch = ReaderScratch::guarded(alloc);
        names_arena = MergedNamesArena::guarded(alloc);
        let mut merged_spans = guarded_column(change.readers.len(), alloc);
        let mut reader_slots = guarded_column(section_cap(READERS), alloc);
        {
            let mut edits = change.readers.iter().peekable();
            if let Some(bp) = base {
                for bytes in bp.entries(READERS) {
                    let key = bp.entry_key(READERS, bytes).ok_or(PagesError::Magic { page: index })?;
                    while edits.peek().is_some_and(|item| *item.0 < key) {
                        if let Some(span) = edits.next().map(|(&id, &cell_edits)| {
                            merge_one_reader_names(
                                id,
                                None,
                                cell_edits,
                                bloom_edits,
                                &mut reader_scratch,
                                &mut names_arena,
                            )
                        }).transpose()?.flatten() {
                            let slot = merged_spans.len();
                            merged_spans.push(span);
                            reader_slots.push(Ok(slot));
                        }
                    }
                    if edits.peek().is_some_and(|item| *item.0 == key) {
                        if let Some(span) = edits.next().map(|(&id, &cell_edits)| {
                            merge_one_reader_names(
                                id,
                                Some((bp, bytes)),
                                cell_edits,
                                bloom_edits,
                                &mut reader_scratch,
                                &mut names_arena,
                            )
                        }).transpose()?.flatten() {
                            let slot = merged_spans.len();
                            merged_spans.push(span);
                            reader_slots.push(Ok(slot));
                        }
                    } else {
                        reader_slots.push(Err((bp, bytes)));
                    }
                }
            }
            for (&id, &cell_edits) in edits {
                if let Some(span) =
                    merge_one_reader_names(id, None, cell_edits, bloom_edits, &mut reader_scratch, &mut names_arena)?
                {
                    let slot = merged_spans.len();
                    merged_spans.push(span);
                    reader_slots.push(Ok(slot));
                }
            }
        }
        drop(reader_scratch);
        if let Some(sec) = sections.get_mut(READERS) {
            for slot in reader_slots.iter() {
                match *slot {
                    Ok(i) => {
                        let &span = merged_spans.get(i).ok_or(PagesError::Magic { page: index })?;
                        sec.push(EntrySource::ReadersNames {
                            id: span.id,
                            names: names_arena.names_of(span).ok_or(PagesError::Magic { page: index })?,
                            blooms: names_arena.blooms_of(span)?,
                        });
                    }
                    Err((bp, bytes)) => {
                        sec.push(EntrySource::from_page(bp, bytes));
                    }
                }
            }
        }
        let mut slices: [&[EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        for (slot, section) in slices.iter_mut().zip(sections.iter()) {
            *slot = section.as_slice();
        }
        return bep7::encode_page_from_sources(bits, index, page_flags, None, slices, out_alloc);
    }

    // Compact BEP9 mode: task sections are ordered strictly ascending by `TaskId(u32)`,
    // and cell sections (`CELLS`, `OWED_CELLS`, `READERS`) strictly ascending by `CellNo(u32)`!
    let Some(t) = tasks else {
        return Err(PagesError::Magic { page: index });
    };
    let task_key = |name: Name| t.id_of(name).map(|id| id.0)
        .ok_or(PagesError::Total { page: index, field: "task table" });
    let cell_key = |id: CellId| t.cell_no_of(&id).map(|cno| cno.0)
        .ok_or(PagesError::Total { page: index, field: "cell table" });
    // A retired owner can be dropped. An unknown owner indicates a broken base.
    let live_task = |raw| {
        let id = TaskId(raw);
        match t.name_of(id) {
            Some(name) => Ok(Some(name)),
            None if t.raw_name_of(id).is_some() => Ok(None),
            None => Err(PagesError::Count { page: index, count: raw }),
        }
    };
    let live_cell = |raw| {
        let id = CellNo(raw);
        match t.cell_id_of(id) {
            Some(cell) => Ok(Some(cell)),
            None if t.raw_cell_id_of(id).is_some() => Ok(None),
            None => Err(PagesError::Count { page: index, count: raw }),
        }
    };

    // Collect & sort each section by `u32` ID (`TaskId` or `CellNo`) in worker scratch using
    // compact `(u32, usize)` orders and in-place cycle permutation.
    if let Some(sec) = sections.get_mut(ROWS) {
        let mut order = guarded_column(section_cap(ROWS), alloc);
        if let Some(bp) = base {
            for bytes in bp.entries(ROWS) {
                let tid = view::word(bytes);
                if live_task(tid)?.is_some_and(|name| !change.rows.contains_key(&name)) {
                    order.push((tid, sec.len()));
                    sec.push(EntrySource::from_page(bp, bytes));
                }
            }
        }
        for (&name, val) in change.rows.iter() {
            if let Some(row) = val {
                order.push((task_key(name)?, sec.len()));
                sec.push(EntrySource::RowRef { name, row, blooms: row_blooms });
            }
        }
        order.sort_unstable_by_key(|&(k, _)| k);
        apply_compact_permutation(sec.as_mut_slice(), order.as_mut_slice(), index)?;
    }
    if let Some(sec) = sections.get_mut(CELLS) {
        let mut order = guarded_column(section_cap(CELLS), alloc);
        if let Some(bp) = base {
            for bytes in bp.entries(CELLS) {
                let cno = view::word(bytes);
                if live_cell(cno)?.is_some_and(|cid| !change.cells.contains_key(&cid)) {
                    order.push((cno, sec.len()));
                    sec.push(EntrySource::from_page(bp, bytes));
                }
            }
        }
        for (&id, val) in change.cells.iter() {
            if let Some((digest, moved)) = val {
                order.push((cell_key(id)?, sec.len()));
                sec.push(EntrySource::CellVal { id, digest: *digest, moved: *moved });
            }
        }
        order.sort_unstable_by_key(|&(k, _)| k);
        apply_compact_permutation(sec.as_mut_slice(), order.as_mut_slice(), index)?;
    }
    if let Some(sec) = sections.get_mut(OWED_CELLS) {
        let mut order = guarded_column(section_cap(OWED_CELLS), alloc);
        if let Some(bp) = base {
            for bytes in bp.entries(OWED_CELLS) {
                let cno = view::word(bytes);
                if live_cell(cno)?.is_some_and(|cid| !change.owed_cells.contains_key(&cid)) {
                    order.push((cno, sec.len()));
                    sec.push(EntrySource::from_page(bp, bytes));
                }
            }
        }
        for (&id, val) in change.owed_cells.iter() {
            if let Some(moved) = val {
                order.push((cell_key(id)?, sec.len()));
                sec.push(EntrySource::OwedCellVal { id, moved: *moved });
            }
        }
        order.sort_unstable_by_key(|&(k, _)| k);
        apply_compact_permutation(sec.as_mut_slice(), order.as_mut_slice(), index)?;
    }
    if let Some(sec) = sections.get_mut(OWED_TASKS) {
        let mut order = guarded_column(section_cap(OWED_TASKS), alloc);
        if let Some(bp) = base {
            for bytes in bp.entries(OWED_TASKS) {
                let tid = view::word(bytes);
                if live_task(tid)?.is_some_and(|name| !change.owed_tasks.contains_key(&name)) {
                    order.push((tid, sec.len()));
                    sec.push(EntrySource::from_page(bp, bytes));
                }
            }
        }
        for (&name, val) in change.owed_tasks.iter() {
            if let Some(planned) = val {
                order.push((task_key(name)?, sec.len()));
                sec.push(EntrySource::OwedTaskVal { planned: *planned });
            }
        }
        order.sort_unstable_by_key(|&(k, _)| k);
        apply_compact_permutation(sec.as_mut_slice(), order.as_mut_slice(), index)?;
    }
    if let Some(sec) = sections.get_mut(FILES) {
        let mut order = guarded_column(section_cap(FILES), alloc);
        if let Some(bp) = base {
            for bytes in bp.entries(FILES) {
                let tid = view::word(bytes);
                if live_task(tid)?.is_some_and(|name| !change.files.entries.contains_key(&name)) {
                    order.push((tid, sec.len()));
                    sec.push(EntrySource::from_page(bp, bytes));
                }
            }
        }
        for (&file, val) in change.files.entries.iter() {
            if let Some(flat) = val {
                order.push((task_key(file)?, sec.len()));
                sec.push(EntrySource::FileFlat(flat.as_slice()));
            }
        }
        order.sort_unstable_by_key(|&(k, _)| k);
        apply_compact_permutation(sec.as_mut_slice(), order.as_mut_slice(), index)?;
    }
    if let Some(sec) = sections.get_mut(CAUSES) {
        let mut order = guarded_column(section_cap(CAUSES), alloc);
        if let Some(bp) = base {
            for bytes in bp.entries(CAUSES) {
                let tid = view::word(bytes);
                if live_task(tid)?.is_some_and(|name| !change.causes.contains_key(&name)) {
                    order.push((tid, sec.len()));
                    sec.push(EntrySource::from_page(bp, bytes));
                }
            }
        }
        for (&name, val) in change.causes.iter() {
            if let Some((serial, cause)) = val {
                order.push((task_key(name)?, sec.len()));
                sec.push(EntrySource::CauseVal { name, serial: *serial, cause: *cause });
            }
        }
        order.sort_unstable_by_key(|&(k, _)| k);
        apply_compact_permutation(sec.as_mut_slice(), order.as_mut_slice(), index)?;
    }
    if let Some(sec) = sections.get_mut(RECORDS) {
        let mut order = guarded_column(section_cap(RECORDS), alloc);
        if let Some(bp) = base {
            for bytes in bp.entries(RECORDS) {
                let tid = view::word(bytes);
                if live_task(tid)?.is_some_and(|name| !change.records.contains_key(&name)) {
                    order.push((tid, sec.len()));
                    sec.push(EntrySource::from_page(bp, bytes));
                }
            }
        }
        for (&name, val) in change.records.iter() {
            if let Some(rec_key) = val {
                order.push((task_key(name)?, sec.len()));
                sec.push(EntrySource::RecordVal { name, key: *rec_key });
            }
        }
        order.sort_unstable_by_key(|&(k, _)| k);
        apply_compact_permutation(sec.as_mut_slice(), order.as_mut_slice(), index)?;
    }

    let mut reader_scratch = CompactReaderScratch::guarded(alloc);
    ids_arena = MergedIdsArena::guarded(alloc);
    let mut merged_spans = guarded_column(change.readers.len(), alloc);
    let mut reader_keyed = guarded_column(section_cap(READERS), alloc);
    if let Some(bp) = base {
        for bytes in bp.entries(READERS) {
            let cno = view::word(bytes);
            if let Some(cid) = live_cell(cno)? {
                if let Some(&cell_edits) = change.readers.get(&cid) {
                    if let Some(span) = merge_one_reader_ids(
                        cid,
                        Some((bp, bytes)),
                        cell_edits,
                        bloom_edits,
                        t,
                        &mut reader_scratch,
                        &mut ids_arena,
                    )? {
                        let slot = merged_spans.len();
                        merged_spans.push(span);
                        reader_keyed.push((cno, Ok(slot)));
                    }
                } else {
                    reader_keyed.push((cno, Err((bp, bytes))));
                }
            }
        }
    }
    for (&id, &cell_edits) in change.readers.iter() {
        let already_on_base = base.is_some_and(|bp| bp.readers_ids(&id, Some(t)).len() > 0);
        if !already_on_base {
            if let Some(span) = merge_one_reader_ids(id, None, cell_edits, bloom_edits, t, &mut reader_scratch, &mut ids_arena)? {
                let slot = merged_spans.len();
                merged_spans.push(span);
                reader_keyed.push((cell_key(id)?, Ok(slot)));
            }
        }
    }
    drop(reader_scratch);
    reader_keyed.sort_unstable_by_key(|(k, _)| *k);
    if let Some(sec) = sections.get_mut(READERS) {
        for (_, slot) in reader_keyed.iter() {
            match *slot {
                Ok(i) => {
                    let &span = merged_spans.get(i).ok_or(PagesError::Magic { page: index })?;
                    sec.push(EntrySource::ReadersIds {
                        id: span.id,
                        ids: ids_arena.ids_of(span).ok_or(PagesError::Magic { page: index })?,
                        blooms: ids_arena.blooms_of(span)?,
                    });
                }
                Err((bp, bytes)) => {
                    sec.push(EntrySource::from_page(bp, bytes));
                }
            }
        }
    }
    let mut slices: [&[EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
    for (slot, section) in slices.iter_mut().zip(sections.iter()) {
        *slot = section.as_slice();
    }
    bep7::encode_page_from_sources(bits, index, page_flags, Some(t), slices, out_alloc)
}

enum PageJobKind<'b, 'c, 'a, 'm, 't> {
    Merge {
        base: Option<&'b VerifiedPage<'b>>,
        change: &'c PageEdits<'c, 'm, 'a>,
        bloom_edits: Option<&'c SMap<'m, (CellId, Name), Option<ModBloom>>>,
        page_flags: u8,
        tasks: Option<&'c TaskTable<'t>>,
        last_key: Key,
    },
    Repage {
        buf: &'c PageBuf<'c, 'm, 'a>,
    },
}

/// One changed or re-paged page ready to be encoded and content-hashed independently of every
/// other page ([`encode_changes_radix`], [`encode_changes_compact`]).
pub struct PageJob<'b, 'c, 'a, 'm, 't> {
    batch: u64,
    index: u32,
    bits: u8,
    kind: PageJobKind<'b, 'c, 'a, 'm, 't>,
}

/// The merged and hashed result of one [`PageJob`].
pub struct PageBuilt<'a> {
    batch: u64,
    index: u32,
    result: Result<MergedPage<'a>, PagesError>,
}

struct MergedPage<'a> {
    index: u32,
    base_len: u64,
    new_len: u64,
    key: Key,
    bytes: SVec<'a, u8>,
    records: PageMetadata<'a>,
    changed: bool,
}

/// Worker completion order must not change publication order, and every old
/// page selected for replacement must receive exactly one result.
fn complete_pages<'a, F>(
    jobs: &[PageJob<'_, '_, '_, '_, '_>],
    run: F,
) -> Result<SVec<'a, PageBuilt<'a>>, PagesError>
where
    F: FnOnce(&[PageJob<'_, '_, '_, '_, '_>]) -> SVec<'a, PageBuilt<'a>>,
{
    let mut built = run(jobs);
    if !built.iter().map(|p| (p.batch, p.index)).eq(jobs.iter().map(|j| (j.batch, j.index))) {
        built.sort_unstable_by_key(|p| p.index);
        if !built.iter().map(|p| (p.batch, p.index)).eq(jobs.iter().map(|j| (j.batch, j.index))) {
            return Err(PagesError::Total { page: ROOT_PAGE, field: "completed page jobs" });
        }
    }
    Ok(built)
}

impl PageJob<'_, '_, '_, '_, '_> {
    /// Merge or finalize this page and compute its content key.
    pub fn run<'a>(&self, alloc: SharedAlloc<'a>) -> PageBuilt<'a> {
        self.run_in(alloc, alloc)
    }

    /// [`PageJob::run`] with a separate reusable `scratch` allocator (e.g. a per-worker bump
    /// `Frame`) for temporary dictionary tables and merge lists. Runs 100% of row/cell/reader
    /// encoding and BLAKE3 hashing in parallel on worker threads.
    pub fn run_in<'a, A: Allocator + Copy>(&self, alloc: SharedAlloc<'a>, scratch: A) -> PageBuilt<'a> {
        PageBuilt { batch: self.batch, index: self.index, result: self.try_run_in(alloc, scratch) }
    }

    fn try_run_in<'a, A: Allocator + Copy>(&self, alloc: SharedAlloc<'a>, scratch: A) -> Result<MergedPage<'a>, PagesError> {
        let local = Erased::new(scratch);
        let out_alloc = alloc;
        Ok(match self.kind {
            PageJobKind::Merge { base, change, bloom_edits, page_flags, tasks, last_key } => {
                let base_len = base.map_or(0, |p| u64::try_from(p.len()).unwrap_or(u64::MAX));
                let (bytes, records) = with alloc = local.handle() {
                    merge_page(base, change, bloom_edits, page_flags, tasks, self.bits, self.index, out_alloc)?
                };
                let new_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                let key = if bytes.is_empty() { Key::default() } else { content_key(&bytes) };
                let changed = key != Key::default() && key != last_key;
                let (bytes, records) = if changed {
                    (bytes, records)
                } else {
                    (SVec::new_in(alloc), PageMetadata::empty(alloc))
                };
                MergedPage { index: self.index, base_len, new_len, key, bytes, records, changed }
            }
            PageJobKind::Repage { buf } => match with alloc = local.handle() {
                buf.finish_in(self.bits, self.index, out_alloc)?
            } {
                Some((bytes, records)) => {
                    let new_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                    let key = content_key(&bytes);
                    MergedPage { index: self.index, base_len: 0, new_len, key, bytes, records, changed: true }
                }
                None => MergedPage {
                    index: self.index,
                    base_len: 0,
                    new_len: 0,
                    key: Key::default(),
                    bytes: SVec::new_in(alloc),
                    records: PageMetadata::empty(alloc),
                    changed: false,
                },
            },
        })
    }
}

fn previous(source: &dyn StoredPages, name: Name) -> Result<Option<RowFacts>, PagesError> {
    previous_with_tasks(source, name, None)
}

fn previous_with_tasks(
    source: &dyn StoredPages,
    name: Name,
    tasks: Option<&TaskTable<'_>>,
) -> Result<Option<RowFacts>, PagesError> {
    let Some(page) = source.page_for(name, Ask::Row)? else {
        return Ok(None);
    };
    Ok(page.try_row(name, tasks)?.map(|row| row.facts))
}

/// Writes for the sparse owed columns (zero heap allocation: passes `Planned`/`Gen` by value!).
fn obligations<'w, 'm, 'a>(
    dir: &mut DirOverlay<'_, 'a>,
    last: &Root<'_>,
    work: &Work<'m>,
    source: &dyn StoredPages,
    tasks: Option<&TaskTable<'_>>,
    delta: &mut Changed<'w, 'm, 'a>,
    files: &mut crate::SSet<'a, Name>,
) -> Result<(), PagesError> {
    for (&name, &old) in last.owed_tasks.iter() {
        if !work.owed_tasks.contains_key(&name) {
            delta.set_owed_task(name, None);
            files.insert(old.file);
            if let Some(row) = previous_with_tasks(source, name, tasks)? {
                files.insert(row.file);
            }
        }
    }
    for (&name, &plan) in work.owed_tasks.iter() {
        if last.owed_tasks.get(&name) != Some(&plan) {
            delta.set_owed_task(name, Some(plan));
            files.insert(plan.file);
            if let Some(old) = previous_with_tasks(source, name, tasks)? {
                files.insert(old.file);
            }
        }
        dir.owed_tasks.insert(name, plan);
    }
    for &id in last.owed_cells.keys() {
        if !work.owed_cells.contains_key(&id) {
            delta.set_owed_cell(id, None);
        }
    }
    for (&id, &moved) in work.owed_cells.iter() {
        if last.owed_cells.get(&id) != Some(&moved) {
            delta.set_owed_cell(id, Some(moved));
        }
        dir.owed_cells.insert(id, moved);
    }
    Ok(())
}

// An empty plan has an explicit FILES entry. Treating a missing entry like
// an empty one would certify the wrong digest on a later obligation edit.
fn prior_members<'p>(
    base: Option<&VerifiedPage<'p>>,
    last: &Root<'_>,
    file: Name,
    tasks: Option<&TaskTable<'_>>,
) -> Result<&'p [u8], PagesError> {
    let members = match base {
        Some(page) => page.try_file_members(file, tasks)?,
        None => None,
    };
    if members.is_some() != last.files.contains_key(&file) {
        return Err(PagesError::Base { serial: last.serial });
    }
    Ok(members.unwrap_or(&[]))
}

/// Copy unchanged member claims from the file's page and record only dirty file shards in `dir`.
fn file_changes<'w, 'm, 'a>(
    dir: &mut DirOverlay<'_, 'a>,
    last: &Root<'_>,
    work: &Work<'m>,
    source: &dyn StoredPages,
    tasks: Option<&TaskTable<'_>>,
    delta: &mut Changed<'w, 'm, 'a>,
    files: &crate::SSet<'a, Name>,
) -> Result<(), PagesError> {
    for &file in files.iter() {
        let replacement = work.by_file.get(&file);
        if matches!(replacement, Some(None)) {
            if dir.remove_file(file) {
                let _ = delta.file_slot(file);
            }
            continue;
        }
        if replacement.is_none() && !last.files.contains_key(&file) {
            continue;
        }
        let base = source.page_for(file, Ask::File)?;
        let old_members = prior_members(base, last, file, tasks)?;
        let count = replacement.and_then(|s| s.as_ref()).map(|names| names.len());
        let local = delta.alloc.local();
        let mut record = file_record(file, last.bits, count, old_members, delta.alloc)?;
        let mut all_stand = true;
        let mut member = |name: Name| -> Result<(), PagesError> {
            if !work.rows.contains_key(&name)
                && last.owed_tasks.get(&name) == work.owed_tasks.get(&name)
            {
                if let Some(base_page) = base {
                    if let Some(saved) = base_page.member_v7(old_members, name, tasks) {
                        all_stand &= with alloc = local {
                            bep7::write_flat_file_member_from_v7(base_page.dicts(), tasks, saved, &mut record)
                                .map_err(|count| PagesError::Count { page: content_page_of(file, last.bits), count })?
                        };
                        return Ok(());
                    }
                }
            }
            let claim = if work.owed_tasks.contains_key(&name) {
                None
            } else {
                match work.rows.get(&name) {
                    Some(row) => row.as_ref().and_then(|row| claim(row, file, false)),
                    None => previous_with_tasks(source, name, tasks)?
                        .filter(|r| r.file == file)
                        .map(|r| Claim { key: r.key, phase: r.phase, source: r.source }),
                }
            };
            all_stand &= claim.is_some();
            with alloc = local { put_member(&mut record, name, claim) };
            Ok(())
        };
        if let Some(Some(names)) = replacement {
            for &name in names.iter() {
                member(name)?;
            }
        } else if let Some(base) = base {
            if let Some(t) = tasks {
                let initial = wire_reserve::<Name>(old_members.len() / bep7::FILE_MEMBER_V7);
                let mut existing = guarded_column(initial, delta.alloc.local());
                for m in old_members.chunks_exact(bep7::FILE_MEMBER_V7) {
                    let raw = view::word(m);
                    let name = t.name_of(TaskId(raw)).ok_or(PagesError::Count {
                        page: content_page_of(file, last.bits), count: raw,
                    })?;
                    with alloc = delta.alloc.local() { existing.push(name) };
                }
                existing.sort_unstable();
                for &name in existing.iter() {
                    member(name)?;
                }
            } else {
                for name in base.file_tasks(file) {
                    member(name)?;
                }
            }
        }
        let next_digest = all_stand.then(|| file_digest(&record));
        dir.set_file(file, next_digest);
        let members = record.get(NAME + 4..).ok_or(PagesError::Magic { page: content_page_of(file, last.bits) })?;
        let unchanged = tasks.is_none()
            && last.files.contains_key(&file)
            && base.is_some_and(|p| p.file_members_match_flat(file, members, None));
        if !unchanged {
            let slot = delta.file_slot(file);
            *slot = Some(LinearGuard::dismiss(record));
        }
    }
    Ok(())
}

/// Fold the request into the existing page directory (both flat and 2-level radix roots).
pub fn encode_changes<'a, 'g, G>(kept: &Kept<'_>, last: &Root<'_>, alloc: SharedAlloc<'a>, get_record: G) -> Result<Encoded<'a>, PagesError>
where
    G: FnMut(Key) -> Got<'g>,
{
    encode_changes_radix(kept, last, alloc, get_record, |jobs| {
        let mut out = SVec::with_capacity_in(jobs.len(), alloc);
        for job in jobs {
            out.push(job.run(alloc));
        }
        out
    })
}

/// [`encode_changes`] with a caller-supplied executor for independent [`PageJob`]s, supporting
/// both flat (`bits <= RADIX_FLAT_MAX_BITS`) and 2-level 256-way radix (`bits >
/// RADIX_FLAT_MAX_BITS`) roots.
///
/// Uses the lazy [`DirOverlay`] (zero cloning of untouched radix shards/places/summary) and runs
/// all row/cell/cause/record/reader encoding & merging in parallel inside [`PageJob::run_in`].
pub fn encode_changes_radix<'a, 'g, G, F>(
    kept: &Kept<'_>,
    last: &Root<'_>,
    alloc: SharedAlloc<'a>,
    mut get_record: G,
    run_pages: F,
) -> Result<Encoded<'a>, PagesError>
where
    G: FnMut(Key) -> Got<'g>,
    F: FnOnce(&[PageJob<'_, '_, '_, '_, '_>]) -> SVec<'a, PageBuilt<'a>>,
{
    encode_changes_inner(kept, last, None, alloc, &mut get_record, run_pages)
}

/// Incremental `BER7` + `BEP7` compact `TaskTable` commit: tombstones retired task names and
/// interns newly created task names into `tasks`, encodes ONLY dirty `BEXT` chunks, and merges
/// ONLY dirty compact `BEP7` pages in parallel via `run_pages`.
/// An error or executor unwind leaves `tasks` unchanged so the caller can retry against `last`.
pub fn encode_changes_compact<'a, 'g, G, F>(
    kept: &Kept<'_>,
    last: &Root<'_>,
    tasks: &mut TaskTable<'_>,
    alloc: SharedAlloc<'a>,
    mut get_record: G,
    run_pages: F,
) -> Result<Encoded<'a>, PagesError>
where
    G: FnMut(Key) -> Got<'g>,
    F: FnOnce(&[PageJob<'_, '_, '_, '_, '_>]) -> SVec<'a, PageBuilt<'a>>,
{
    // Intern all newly referenced names deterministically in strictly ascending Name order,
    // intern all newly referenced cells in strictly ascending `(TaskId, Cell)` order, and
    // tombstone tasks retired with no remaining references in `work`.
    let work = kept.answer.work().ok_or(PagesError::Base { serial: kept.answer.serial })?;
    super::require_task_table(last, tasks, alloc)?;
    let source = kept.answer.stored().ok_or(PagesError::Base { serial: kept.answer.serial })?;
    let original = source.task_table()?.ok_or(PagesError::Base { serial: kept.answer.serial })?;
    super::require_task_table(last, original, alloc)?;
    let mut new_names: crate::SSet<'a, Name> = BTreeSet::new_in(alloc);
    let mut new_cells: crate::SSet<'a, CellId> = BTreeSet::new_in(alloc);
    for (&name, row) in work.rows.iter() {
        if let Some(row) = row {
            new_names.insert(name);
            new_names.insert(row.file);
            for &(cid, _) in row.reads.iter() {
                new_names.insert(cid.of);
                new_cells.insert(cid);
            }
        }
    }
    for (&id, val) in work.cells.iter() {
        if val.is_some() {
            new_names.insert(id.of);
            new_cells.insert(id);
        }
    }
    for (&name, plan) in work.owed_tasks.iter() {
        new_names.insert(name);
        new_names.insert(plan.file);
    }
    for &id in work.owed_cells.keys() {
        new_names.insert(id.of);
        new_cells.insert(id);
    }
    for (&file, members) in work.by_file.iter() {
        if let Some(names) = members {
            new_names.insert(file);
            for &n in names.iter() {
                new_names.insert(n);
            }
        }
    }
    for (id, edits) in work.readers.iter() {
        new_names.insert(id.of);
        new_cells.insert(id);
        for (reader, added) in edits.iter() {
            if added {
                new_names.insert(reader);
            }
        }
    }
    for (&(id, reader), bloom) in work.reader_blooms.iter() {
        if bloom.is_some() {
            new_names.insert(id.of);
            new_names.insert(reader);
            new_cells.insert(id);
        }
    }
    for (&name, &(_, cause)) in kept.causes.iter() {
        new_names.insert(name);
        if let Cause::ReadMoved { read, .. } = cause {
            new_names.insert(read.of);
            new_cells.insert(read);
        }
    }
    for &name in kept.records.keys() {
        new_names.insert(name);
    }
    let mut staged = tasks.edit()?;
    for name in new_names.iter() {
        let _ = staged.intern(*name)?;
    }
    let mut sorted_cells = guarded_column(new_cells.len(), alloc.local());
    for cid in new_cells.iter() {
        let of = staged.table().id_of(cid.of).ok_or(PagesError::Total {
            page: content_page_of(cid.of, last.bits), field: "cell owner in task table",
        })?;
        if staged.table().cell_no_of_parts(of, cid.cell).is_none() {
            with alloc = alloc.local() { sorted_cells.push((of, cid.cell)) };
        }
    }
    sorted_cells.sort_unstable();
    sorted_cells.dedup();
    for &(of, cell) in sorted_cells.iter() {
        let _ = staged.intern_cell_parts(of, cell)?;
    }
    for (&name, row) in work.rows.iter() {
        if row.is_none() && !new_names.contains(&name) {
            // A file plan can outlive the row. Its unmade member still
            // needs a live TaskId when file_changes rewrites the claim.
            let retained = previous_with_tasks(source, name, Some(original))?.is_some_and(|old| {
                last.files.contains_key(&old.file) && !work.by_file.contains_key(&old.file)
            });
            if !retained {
                let _ = staged.tombstone(name)?;
            }
        }
    }
    let (chunk_keys, chunk_puts) = staged.table().stage_dirty(alloc)?;
    let mut encoded = encode_changes_inner(kept, last, Some((staged.table(), chunk_keys)), alloc, &mut get_record, run_pages)?;
    // Drop callback captures before publishing in case a destructor unwinds.
    core::mem::drop(get_record);
    encoded.insert_chunk_puts(chunk_puts)?;
    staged.commit(&encoded.task_chunks)?;
    Ok(encoded)
}

impl<'a> Encoded<'a> {
    // Keep the root last. Reserve before detaching it so a refusal leaves
    // the prior puts intact and the caller can roll back its table edit.
    fn insert_chunk_puts(&mut self, chunk_puts: SVec<'a, (Key, SVec<'a, u8>)>) -> Result<(), PagesError> {
        if chunk_puts.is_empty() { return Ok(()); }
        if self.puts.last().map(|put| put.0) != Some(self.root) {
            return Err(PagesError::Base { serial: self.serial });
        }
        self.puts.try_reserve(chunk_puts.len())
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "task chunk publication", why))?;
        let root_rec = self.puts.pop().ok_or(PagesError::Base { serial: self.serial })?;
        for put in chunk_puts {
            self.puts.push(put);
        }
        self.puts.push(root_rec);
        Ok(())
    }
}

fn encode_changes_inner<'a, 'g, G, F>(
    kept: &Kept<'_>,
    last: &Root<'_>,
    staged: Option<(&TaskTable<'_>, SVec<'a, Key>)>,
    alloc: SharedAlloc<'a>,
    get_record: &mut G,
    run_pages: F,
) -> Result<Encoded<'a>, PagesError>
where
    G: FnMut(Key) -> Got<'g>,
    F: FnOnce(&[PageJob<'_, '_, '_, '_, '_>]) -> SVec<'a, PageBuilt<'a>>,
{
    let answer = &kept.answer;
    let source = answer.stored().ok_or(PagesError::Base { serial: answer.serial })?;
    let work = answer.work().ok_or(PagesError::Base { serial: answer.serial })?;
    if let Some(error) = source.refusal() {
        return Err(error);
    }
    kept.validate_audit()?;
    // A fold may span several requests but must start at the published base.
    if answer.invalid_page.load(core::sync::atomic::Ordering::Acquire)
        || work.base_serial() != last.serial
        || answer.serial != work.serial()
        || work.serial().0 <= last.serial.0
        || staged.is_some() != last.compact
    {
        return Err(PagesError::Base { serial: answer.serial });
    }
    last.validate_geometry()?;
    if work.rows.values().flatten().any(|row| row.serial > answer.serial)
        || work.cells.iter().any(|(_, value)| value.is_some_and(|(_, moved)| moved > answer.serial))
        || work.owed_cells.values().any(|&moved| moved > answer.serial)
        || kept.causes.values().any(|&(at, _)| at > answer.serial)
    {
        return Err(PagesError::Total { page: ROOT_PAGE, field: "future generation" });
    }
    if work.owed_tasks.iter().any(|(&name, plan)| name != plan.name) {
        return Err(PagesError::Total { page: ROOT_PAGE, field: "owed task name" });
    }
    let compact = last.compact;
    // Deleted task IDs have already been tombstoned in the output table. Read
    // old rows and file claims against the original table, including removals.
    let base_tasks = source.task_table()?;
    if base_tasks.is_some() != compact {
        return Err(PagesError::Base { serial: answer.serial });
    }
    let page_flags = if compact { PAGE_FLAG_COMPACT } else { 0 };
    let mut run_pages = Some(run_pages);

    // A previously unread definition may have no CELLS entry. Persist its
    // base stamp with the first reader, before choosing either merge path.
    let mut promoted = SMap::new_in(alloc);
    for (id, edits) in work.readers.iter() {
        if work.cells.contains_key(&id) || !edits.iter().any(|(_, add)| add) {
            continue;
        }
        let index = content_page_of(id.of, last.bits);
        let base = source.page_for(id.of, Ask::Cell(id.cell))?;
        if !last.is_radix() {
            let key = *last.pages.get(bep7::sat_usize(index)).ok_or(PagesError::Magic { page: index })?;
            if let Some(page) = base {
                if page.key != key {
                    return Err(PagesError::Digest { page: index, want: key, got: page.key });
                }
            } else if key != Key::default() {
                return Err(PagesError::Missing { page: index, key });
            }
        }
        let Some(page) = base else {
            // Reads of absent cells are legal and need no movement stamp.
            continue;
        };
        if page.page != index || page.is_compact() != compact {
            return Err(PagesError::Magic { page: index });
        }
        if page.cell_prefix(&id, base_tasks).is_none() {
            let stamp = answer.sparse_cell(page, &id, base_tasks).map_err(|error| {
                if let crate::LastError::Pages(error) = error { error }
                else { PagesError::Base { serial: last.serial } }
            })?;
            if let Some(value) = stamp {
                let _old = promoted.try_insert(id, Some(value))
                    .map_err(|e| PagesError::allocation(ROOT_PAGE, "first reader cell", e.why))?;
            }
        }
    }

    if !compact {
        let added = estimate_added_bytes(kept, work, false);
        let half_bits = last.bits.saturating_sub(1).min(MOST_BITS - 1);
        let page_budget = PAGE_BYTES << half_bits;
        if added > page_budget / 2
            && bits_kept_partitioned(last.bytes.saturating_add(added), Some(last.bits)) > last.bits
        {
            if let Some(encoded) = try_repage(kept, last, source, &promoted, get_record, &mut run_pages, alloc)? {
                return Ok(encoded);
            }
        }
    }

    let mut delta = Changed { bits: last.bits, pages: BTreeMap::new_in(alloc), alloc };
    let mut dir = DirOverlay::new_in(last, work.serial(), alloc);
    dir.compact = compact;
    let tasks = staged.map(|(table, keys)| {
        dir.task_chunks = keys;
        table
    });

    let mut files = BTreeSet::new_in(alloc);
    files.extend(work.by_file.keys().copied());

    for (&name, value) in work.rows.iter() {
        let old = previous_with_tasks(source, name, base_tasks)?;
        let next = value.as_ref();
        let plan = next.map(|r| Planned { name, phase: r.phase, file: r.file, source: r.source });
        if old.map(|facts| facts.planned(name)) != plan || old.map(|r| r.key) != next.map(|r| r.key) {
            if let Some(old) = old {
                files.insert(old.file);
            }
            if let Some(plan) = plan {
                files.insert(plan.file);
            }
        }
        if old.is_some_and(|r| r.phase.stage == Stage::Outlines) {
            dir.outlines = dir
                .outlines
                .checked_sub(1)
                .ok_or(PagesError::Total { page: content_page_of(name, last.bits), field: "outline count" })?;
        }
        dir.outlines = dir
            .outlines
            .checked_add(u32::from(next.is_some_and(|r| r.phase.stage == Stage::Outlines)))
            .ok_or(PagesError::Total { page: content_page_of(name, last.bits), field: "outline count" })?;
        dir.set_unit(name, next.is_some_and(|r| r.phase.stage == Stage::Units));
        dir.set_finding(name, next.filter(|r| r.failed || r.findings > 0).map(|r| r.findings));

        delta.set_row(name, next);
        let record = next.and_then(|_| kept.records.get(&name).copied());
        delta.set_record(name, record);
        if next.is_none() {
            delta.set_cause(name, None);
        } else if let Some(&c) = kept.causes.get(&name) {
            delta.set_cause(name, Some(c));
        }
    }
    for (&name, &cause) in kept.causes.iter() {
        if !work.rows.contains_key(&name) && previous_with_tasks(source, name, base_tasks)?.is_some() {
            delta.set_cause(name, Some(cause));
            delta.set_record(name, kept.records.get(&name).copied());
        }
    }
    for (&id, value) in work.cells.iter().chain(promoted.iter()) {
        delta.set_cell(id, *value);
    }
    obligations(&mut dir, last, work, source, base_tasks, &mut delta, &mut files)?;
    // Partition `work.readers` directly into per-page borrowed handles (ZERO serial reader merging!).
    for (id, cell_edits) in work.readers.iter() {
        delta.set_readers(id, Some(cell_edits));
    }
    // Any Bloom-only update for a cell whose reader membership didn't change still dirties its page.
    for &(id, _) in work.reader_blooms.keys() {
        let idx = readers_page_of(&id, delta.bits);
        delta.page_mut(idx).readers.entry(id).or_insert(None);
    }
    file_changes(&mut dir, last, work, source, base_tasks, &mut delta, &files)?;
    for (&name, &place) in kept.places.iter() {
        dir.set_place(name, place);
    }

    let changed_pages = u32::try_from(delta.pages.len()).unwrap_or(u32::MAX);
    let changed_entries = bep7::sat_u32(delta.pages.values().map(PageEdits::entry_count).fold(0, usize::saturating_add));
    let bloom_edits = (!work.reader_blooms.is_empty()).then_some(&work.reader_blooms);

    let batch = super::next_batch()?;
    let mut encoded = if !last.is_radix() {
        let mut pages = SVec::from_slice_in(last.pages.as_slice(), alloc);
        let mut jobs = job_buffer(delta.pages.len(), alloc);
        for (&index, change) in delta.pages.iter() {
            let base = source.page_for(change.witness, Ask::Witness)?;
            let last_key = last.pages.get(usize::try_from(index).unwrap_or(usize::MAX)).copied().unwrap_or_default();
            check_base_page(base, last_key, index, last, base_tasks)?;
            with alloc = alloc.local() { jobs.push(PageJob {
                batch,
                index,
                bits: last.bits,
                kind: PageJobKind::Merge { base, change, bloom_edits, page_flags, tasks, last_key },
            }) };
        }
        let built = complete_pages(&jobs, run_pages.take().ok_or(PagesError::Base { serial: work.serial() })?)?;
        let mut puts = SVec::with_capacity_in(directory_capacity(1, &[(built.len(), 1)])?, alloc);
        let mut records = RecordIndex::new_in(built.len(), alloc);
        let mut page_deltas = SVec::with_capacity_in(built.len(), alloc);
        for one in built {
            let one = one.result?;
            dir.bytes = dir
                .bytes
                .checked_sub(one.base_len)
                .and_then(|n| n.checked_add(one.new_len))
                .ok_or(PagesError::Total { page: one.index, field: "page byte count" })?;
            {
                let slot = pages.get_mut(bep7::sat_usize(one.index)).ok_or(PagesError::Magic { page: one.index })?;
                let old = *slot;
                if old != one.key {
                    if old == Key::default() && one.key != Key::default() {
                        dir.live_pages = dir.live_pages.saturating_add(1);
                    } else if old != Key::default() && one.key == Key::default() {
                        dir.live_pages = dir.live_pages.saturating_sub(1);
                    }
                    page_deltas.push(PageDelta { index: one.index, old, new: one.key });
                    *slot = one.key;
                }
            }
            if one.changed {
                puts.push((one.key, one.bytes));
                records.push(one.key, one.records);
            }
        }
        let task_puts = u32::try_from(puts.len()).unwrap_or(u32::MAX);
        dir.finish_flat(pages, puts, task_puts, records, page_deltas, alloc)?
    } else {
        let mut page_shards = SVec::from_slice_in(last.page_shards.as_slice(), alloc);
        let mut touched_shards: SMap<'a, usize, RadixShard<'a>> = SMap::new_in(alloc);
        for &index in delta.pages.keys() {
            let (shard_idx, _) = Root::shard_of(usize::try_from(index).unwrap_or(usize::MAX));
            if touched_shards.contains_key(&shard_idx) {
                continue;
            }
            let Some(&shard_key) = last.page_shards.get(shard_idx) else {
                return Err(PagesError::Count { page: ROOT_PAGE, count: index });
            };
            let shard = if shard_key == Key::default() {
                RadixShard { keys: blaze_own::Box::new_in([Key::default(); RADIX_LEAF_PAGES], alloc) }
            } else {
                let shard_u32 = u32::try_from(shard_idx).unwrap_or(u32::MAX);
                let sealed = super::requested(get_record(shard_key), shard_key, ROOT_PAGE)?;
                decode_radix_shard(sealed, shard_u32, last.bits, alloc)?
            };
            touched_shards.insert(shard_idx, shard);
        }
        let mut jobs = job_buffer(delta.pages.len(), alloc);
        for (&index, change) in delta.pages.iter() {
            let base = source.page_for(change.witness, Ask::Witness)?;
            let (shard_idx, slot_idx) = Root::shard_of(usize::try_from(index).unwrap_or(usize::MAX));
            let last_key = touched_shards
                .get(&shard_idx)
                .and_then(|s| s.keys.get(slot_idx))
                .copied()
                .unwrap_or_default();
            check_base_page(base, last_key, index, last, base_tasks)?;
            with alloc = alloc.local() { jobs.push(PageJob {
                batch,
                index,
                bits: last.bits,
                kind: PageJobKind::Merge { base, change, bloom_edits, page_flags, tasks, last_key },
            }) };
        }
        let built = complete_pages(&jobs, run_pages.take().ok_or(PagesError::Base { serial: work.serial() })?)?;
        let mut puts = SVec::with_capacity_in(directory_capacity(4, &[(built.len(), 1), (touched_shards.len(), 1)])?, alloc);
        let mut records = RecordIndex::new_in(built.len(), alloc);
        let mut page_deltas = SVec::with_capacity_in(built.len(), alloc);
        for one in built {
            let one = one.result?;
            dir.bytes = dir
                .bytes
                .checked_sub(one.base_len)
                .and_then(|n| n.checked_add(one.new_len))
                .ok_or(PagesError::Total { page: one.index, field: "page byte count" })?;
            let (shard_idx, slot_idx) = Root::shard_of(usize::try_from(one.index).unwrap_or(usize::MAX));
            {
                let slot = touched_shards.get_mut(&shard_idx).and_then(|shard| shard.keys.get_mut(slot_idx))
                    .ok_or(PagesError::Magic { page: one.index })?;
                let old = *slot;
                if old != one.key {
                    if old == Key::default() && one.key != Key::default() {
                        dir.live_pages = dir.live_pages.saturating_add(1);
                    } else if old != Key::default() && one.key == Key::default() {
                        dir.live_pages = dir.live_pages.saturating_sub(1);
                    }
                    page_deltas.push(PageDelta { index: one.index, old, new: one.key });
                    *slot = one.key;
                }
            }
            if one.changed {
                puts.push((one.key, one.bytes));
                records.push(one.key, one.records);
            }
        }
        let task_puts = u32::try_from(puts.len()).unwrap_or(u32::MAX);
        for (shard_idx, shard) in touched_shards.into_iter() {
            let shard_u32 = u32::try_from(shard_idx).unwrap_or(u32::MAX);
            let slot = page_shards.get_mut(shard_idx).ok_or(PagesError::Magic { page: ROOT_PAGE })?;
            let old_shard_key = *slot;
            match encode_radix_shard(last.bits, shard_u32, shard.keys.as_slice(), alloc)? {
                Some((new_key, bytes)) => {
                    *slot = new_key;
                    if new_key != old_shard_key {
                        puts.push((new_key, bytes));
                    }
                }
                None => {
                    *slot = Key::default();
                }
            }
        }
        dir.finish_radix(page_shards, puts, task_puts, records, page_deltas, alloc)?
    };
    encoded.changed_entries = changed_entries;
    encoded.changed_pages = changed_pages;
    Ok(encoded)
}

#[cfg(test)]
mod tests {
    use super::{
        ContentId, EntrySource, Erased, FILES, Gen, Kept, Key, Kind, Name, OWED_CELLS, PagesError, Phase, Planned,
        ROOT_PAGE, Rd, Root, SECTIONS, SVec, Stage, StoredPages, VerifiedPage, bep7, check_base_page, content_key,
        empty_directory, encode_changes, file_record, named, prior_members, put_cell_id, put_count, put_member,
        read_owed,
    };
    use crate::pages::{
        Answer, HeaderPages, Sealed, encode,
    };
    use crate::test_support::Require;

    #[test]
    fn owed_tail_rejects_future_generation_truncation_and_refused_storage() {
        let alloc = blaze_own::testing::heap().shared();
        let id = named(Name::units());
        let mut bytes = SVec::new_in(alloc);
        put_count(&mut bytes, 0).require("no tasks");
        put_count(&mut bytes, 1).require("one cell");
        put_cell_id(&mut bytes, &id);
        bytes.extend_from_slice(&7u64.to_le_bytes());
        let mut root = empty_directory(alloc);
        root.serial = Gen(6);
        let read = |bytes: &[u8], root: &mut Root<'_>| {
            read_owed(&mut Rd { bytes, at: 0, page: ROOT_PAGE }, root)
        };
        assert_eq!(read(&bytes, &mut root), Err(PagesError::Total { page: ROOT_PAGE, field: "future generation" }));
        root.serial = Gen(7);
        for cut in 0..bytes.len() {
            assert!(matches!(read(&bytes[..cut], &mut root), Err(PagesError::Short { .. })));
        }
        assert!(root.owed_cells.is_empty());

        let fail = blaze_own::testing::FailAt::at(alloc, 0);
        let erased = Erased::new(&fail);
        let mut retry = empty_directory(erased.shared());
        retry.serial = Gen(7);
        assert!(matches!(read(&bytes, &mut retry), Err(PagesError::Refused { field: "owed cells", .. })));
        assert!(retry.owed_cells.is_empty());
        assert_eq!(read(&bytes, &mut retry), Ok(()));
        assert_eq!(retry.owed_cells.get(&id), Some(&Gen(7)));
        bytes.push(0);
        assert!(matches!(read(&bytes, &mut root), Err(PagesError::Trailing { .. })));
    }

    #[test]
    fn compact_chunk_refusal_keeps_root_last_on_retry() {
        let fail = blaze_own::testing::FailAt::never(blaze_own::testing::heap().shared());
        let erased = Erased::new(&fail);
        let alloc = erased.shared();
        let mut encoded = encode(&Kept::new_in(alloc), None, alloc).require("empty answer");
        let count = encoded.puts.capacity();
        let chunks = || {
            let mut puts = SVec::new_in(alloc);
            for _ in 0..count {
                puts.push((content_key(&[]), SVec::new_in(alloc)));
            }
            puts
        };
        let pending = chunks();
        fail.fail_at(fail.seen());
        assert!(matches!(encoded.insert_chunk_puts(pending), Err(PagesError::Refused { field: "task chunk publication", .. })));
        assert_eq!(encoded.puts.len(), 1);
        assert_eq!(encoded.puts.last().map(|put| put.0), Some(encoded.root));
        assert_eq!(encoded.insert_chunk_puts(chunks()), Ok(()));
        assert_eq!(encoded.puts.len(), count + 1);
        assert_eq!(encoded.puts.last().map(|put| put.0), Some(encoded.root));
    }

    #[test]
    fn merge_checks_page_slot_depth_and_date_before_copying_entries() {
        let alloc = blaze_own::testing::heap().shared();
        let cell = EntrySource::OwedCellVal { id: named(Name::units()), moved: Gen(7) };
        let mut sections: [&[EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        sections[OWED_CELLS] = core::slice::from_ref(&cell);
        let shared = alloc;
        let (bytes, _) = with alloc = alloc.local() {
            bep7::encode_page_from_sources(1, 0, 0, None, sections, shared).require("base page")
        };
        let key = content_key(&bytes);
        let page = VerifiedPage::open(Sealed::hashed(key, &bytes).require("seal"), 0, 1).require("lazy page");
        let mut root = empty_directory(alloc);
        root.bits = 1;
        root.serial = Gen(7);
        assert_eq!(check_base_page(Some(&page), key, 0, &root, None), Ok(()));
        assert!(matches!(check_base_page(Some(&page), key, 1, &root, None), Err(PagesError::Magic { .. })));
        root.bits = 2;
        assert!(matches!(check_base_page(Some(&page), key, 0, &root, None), Err(PagesError::Magic { .. })));
        root.bits = 1;
        root.serial = Gen(6);
        assert!(matches!(check_base_page(Some(&page), key, 0, &root, None), Err(PagesError::Total { field: "future generation", .. })));
    }

    #[test]
    fn file_claims_distinguish_missing_empty_duplicate_and_reversed_members() {
        let alloc = blaze_own::testing::heap().shared();
        let file = Name::units();
        let first = Name::new(Kind::BodyCheck, ContentId([1; 32]));
        let second = Name::new(Kind::BodyCheck, ContentId([2; 32]));
        let mut root = empty_directory(alloc);
        root.files.insert(file, None);
        assert!(matches!(prior_members(None, &root, file, None), Err(PagesError::Base { .. })));
        for members in [&[][..], &[first, second], &[first, first], &[second, first]] {
            let mut flat = file_record(file, 1, Some(members.len()), &[], alloc).require("file header");
            let shared = alloc;
            let result = with alloc = alloc.local() {
                for &name in members {
                    put_member(&mut flat, name, None);
                }
                let entry = EntrySource::FileFlat(flat.as_slice());
                let mut sections: [&[EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
                sections[FILES] = core::slice::from_ref(&entry);
                bep7::encode_page_from_sources(1, 0, 0, None, sections, shared)
            };
            if members.is_empty() || members == &[first, second] {
                let (bytes, _) = result.require("ordered members");
                let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed");
                let page = VerifiedPage::open(sealed, 0, 1).require("file page");
                let old = prior_members(Some(&page), &root, file, None).require("present file");
                assert_eq!(old.len(), members.len() * bep7::FILE_MEMBER_V7);
            } else {
                assert!(matches!(result, Err(PagesError::Total { field: "strictly increasing file members", .. })));
            }
        }
    }

    #[test]
    fn delta_rejects_failed_audit_invalid_obligations_and_false_repage_totals() {
        struct Empty;
        impl StoredPages for Empty {
            fn page(&self, _: Name) -> Result<Option<&VerifiedPage<'_>>, PagesError> { Ok(None) }
            fn finding(&self, _: Name) -> Option<u32> { None }
            fn refusal(&self) -> Option<PagesError> { None }
            fn visit_rows(&self, _: &mut dyn FnMut(Name) -> Result<(), crate::LastError>) -> Result<(), crate::LastError> {
                Ok(())
            }
        }

        let alloc = blaze_own::testing::heap().shared();
        let mut last = empty_directory(alloc);
        last.bits = 1;
        last.pages.resize(2, Key::default());
        let mut kept = Kept::new_in(alloc);
        let previous = Answer::from_pages(&Empty, Gen(0), alloc);
        let overlay = crate::Overlay::new_in(previous, Gen(1), crate::Plant::None, alloc).require("overlay");
        let (mut answer, work) = overlay.into_parts();
        answer.serial = work.serial();
        answer.work = Some(work);
        kept.answer = answer;
        kept.answer.read_audit = Some(Err(crate::LastError::Pages(PagesError::Magic { page: 0 })));
        assert!(matches!(encode_changes(&kept, &last, alloc, |_| None), Err(PagesError::Magic { page: 0 })));
        assert!(matches!(
            HeaderPages::encode(&kept, Some(&HeaderPages::default()), |_| Ok(None), alloc),
            Err(PagesError::Magic { page: 0 })
        ));
        kept.answer.read_audit = None;
        let file = Name::units();
        let work = kept.answer.work.as_mut().require("work");
        work.owed_cells.insert(named(file), Gen(2));
        assert!(matches!(encode_changes(&kept, &last, alloc, |_| None), Err(PagesError::Total { field: "future generation", .. })));
        let work = kept.answer.work.as_mut().require("work");
        work.owed_cells.clear();
        let plan = Planned { name: file, phase: Phase::new(Stage::Units, 0), source: file.subject, file };
        work.owed_tasks.insert(Name::new(Kind::BodyCheck, file.subject), plan);
        assert!(matches!(encode_changes(&kept, &last, alloc, |_| None), Err(PagesError::Total { field: "owed task name", .. })));
        let work = kept.answer.work.as_mut().require("work");
        work.owed_tasks.clear();
        // Enough added file bytes to force an exhaustive re-page walk.
        let mut members = SVec::new_in(alloc);
        for i in 0u32..4096 {
            let mut subject = [0; 32];
            for (byte, value) in subject.iter_mut().zip(i.to_be_bytes()) { *byte = value; }
            members.push(Name::new(Kind::BodyCheck, ContentId(subject)));
        }
        work.by_file.insert(file, Some(members));
        for (live, bytes) in [(0, 1), (1, 0)] {
            last.live_pages = live;
            last.bytes = bytes;
            assert!(matches!(encode_changes(&kept, &last, alloc, |_| None), Err(PagesError::Total { field: "page count or bytes", .. })));
        }
    }
}
