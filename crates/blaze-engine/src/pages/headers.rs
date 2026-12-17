//! Fixed-width producer headers used by discovery and planning. Only the four
//! producers whose planner consumes an owned row carry its observation lists.
//! Offsets are relative to the payload after the sorted table.

use super::*;
use crate::RowFacts;

const MAGIC: &[u8; 4] = b"BEH1";
const ENTRY: usize = ROW_FIXED + 1 + ID + 8;
const SHARDS: usize = 1 << 7;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Header {
    pub facts: RowFacts,
    pub reads: u32,
    pub defines: u32,
    pub record: Option<Key>,
}

impl Header {
    /// Returns no header for a missing or malformed row. Use `try_from_page` to distinguish them.
    pub fn from_page(page: &VerifiedPage<'_>, name: Name) -> Option<Self> {
        match Self::try_from_page(page, name) {
            Ok(header) => header,
            Err(_) => None,
        }
    }

    pub(crate) fn try_from_page(page: &VerifiedPage<'_>, name: Name) -> Result<Option<Self>, PagesError> {
        let Some(row) = page.try_row(name, None)? else { return Ok(None) };
        // Both lengths originate in u32 fields of the verified page.
        Ok(Some(Self {
            facts: row.facts,
            reads: bep7::sat_u32(row.reads().len()),
            defines: bep7::sat_u32(row.defines().len()),
            record: page.try_record(name, None)?,
        }))
    }
}

fn full(name: Name) -> bool {
    matches!(name.kind, Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::Script)
}

fn shard_full(index: usize) -> bool {
    index < 8 || (16..24).contains(&index)
}

#[derive(Clone, Copy)]
enum HeaderChange<'k> {
    Set { name: Name, row: &'k Row<'k>, record: Option<Key> },
    Remove(Name),
    RecordOnly { name: Name, record: Option<Key> },
}

impl HeaderChange<'_> {
    fn name(&self) -> Name {
        match *self {
            HeaderChange::Set { name, .. } | HeaderChange::Remove(name) | HeaderChange::RecordOnly { name, .. } => name,
        }
    }
}

/// One changed producer header shard ready to be merged and content-hashed independently of
/// every other shard ([`HeaderPages::encode_with`], [`Headers::after_with`]).
pub struct HeaderShardJob<'k, 'b, 'a> {
    batch: u64,
    index: usize,
    old_key: Key,
    base: Option<&'b IndexedHeaders<'b>>,
    alloc: SharedAlloc<'a>,
    changes: CapVec<HeaderChange<'k>>,
}

impl Drop for HeaderShardJob<'_, '_, '_> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() { self.changes.clear_and_free() };
    }
}

/// The merged and hashed result of one [`HeaderShardJob`].
pub struct HeaderShardBuilt<'a> {
    batch: u64,
    index: usize,
    key: Key,
    bytes: SVec<'a, u8>,
    crc: Option<u32>,
    changed: bool,
}

impl HeaderShardJob<'_, '_, '_> {
    /// Linearly merge `base` with `changes` into one header shard and compute its content key.
    pub fn run<'a>(&self, alloc: SharedAlloc<'a>) -> Result<HeaderShardBuilt<'a>, PagesError> {
        self.run_with_crc(alloc, None::<fn(&[u8; 32], &[u8]) -> u32>)
    }

    /// [`HeaderShardJob::run`] with an optional caller-supplied record checksum function
    /// `crc_fn(&key_bytes, &shard_bytes)` evaluated on the worker thread while `table` bytes are
    /// hot in cache (zero extra crate dependencies in `blaze-engine`).
    pub fn run_with_crc<'a, C: Fn(&[u8; 32], &[u8]) -> u32>(
        &self,
        alloc: SharedAlloc<'a>,
        crc_fn: Option<C>,
    ) -> Result<HeaderShardBuilt<'a>, PagesError> {
        let batch = self.batch;
        let index = self.index;
        let page = bep7::sat_u32(index);
        let has_payload = shard_full(index);
        let base_table: &[u8] = self.base.map_or(&[], |b| b.table);
        let base_payload: &[u8] = self.base.map_or(&[], |b| b.payload);
        let base_count = base_table.len() / ENTRY;
        let capacity = base_count.checked_add(self.changes.len())
            .and_then(|n| n.checked_mul(ENTRY))
            .and_then(|n| n.checked_add(9))
            .filter(|&n| isize::try_from(n).is_ok())
            .ok_or(PagesError::Total { page, field: "header table capacity" })?;
        let initial = capacity.checked_sub(base_table.len())
            .and_then(|local| local.checked_add(changes::wire_reserve::<u8>(base_table.len())))
            .ok_or(PagesError::Total { page, field: "header table capacity" })?;
        let mut table = SVec::with_capacity_in(initial, alloc);
        table.extend_from_slice(MAGIC);
        table.push(u8::try_from(index).map_err(|_| PagesError::Magic { page })?);
        table.extend_from_slice(&0u32.to_le_bytes());
        let payload_capacity = if has_payload { changes::wire_reserve::<u8>(base_payload.len()) } else { 0 };
        let mut payload = guarded_column(payload_capacity, alloc.local());
        let mut bi = 0usize;
        // A head-only open does not rule out overlapping extents. Never let
        // repeated references amplify a small payload into a large allocation.
        let mut next_extent = 0;
        let append_base = |payload: &mut CapVec<u8>, raw: &[u8], next: &mut usize| -> Result<usize, PagesError> {
            let (old, len) = base_extent(raw, base_payload, page)?;
            let (start, _) = extent_fields(raw, page)?;
            if start < *next || has_payload != (len != 0) {
                return Err(PagesError::Magic { page });
            }
            *next = start.checked_add(len).ok_or(PagesError::Magic { page })?;
            with alloc = alloc.local() { payload.extend_from_slice(old) };
            Ok(len)
        };
        let emit_base_run = |table: &mut SVec<'a, u8>, payload: &mut CapVec<u8>, from: usize, to: usize, next: &mut usize| -> Result<(), PagesError> {
            if from >= to {
                return Ok(());
            }
            // `to <= base_count`, so the run is inside the table `open` checked.
            let run = base_table.get(from.saturating_mul(ENTRY)..to.saturating_mul(ENTRY))
                .ok_or(PagesError::Magic { page })?;
            if !has_payload {
                table.extend_from_slice(run);
                return Ok(());
            }
            for raw in run.chunks_exact(ENTRY) {
                let new_start = payload.len();
                let old_len = append_base(payload, raw, next)?;
                table.extend_from_slice(raw.get(..ENTRY - 8).ok_or(PagesError::Magic { page })?);
                for field in [new_start, old_len] {
                    let offset = u32::try_from(field).map_err(|_| PagesError::Count { page, count: u32::MAX })?;
                    table.extend_from_slice(&offset.to_le_bytes());
                }
            }
            Ok(())
        };
        for change in self.changes.iter() {
            let target = view::name_bytes(change.name());
            let run_start = bi;
            let mut matched = None;
            while bi < base_count {
                let raw = table_entry(base_table, bi, page)?;
                let prefix = raw.get(..NAME).ok_or(PagesError::Magic { page })?;
                if prefix >= target.as_slice() {
                    if prefix == target.as_slice() { matched = Some(raw); }
                    break;
                }
                bi += 1;
            }
            emit_base_run(&mut table, &mut payload, run_start, bi, &mut next_extent)?;
            match *change {
                HeaderChange::Set { name, row, record } => {
                    if matched.is_some() { bi += 1; }
                    let start = payload.len();
                    if full(name) != has_payload { return Err(PagesError::Magic { page }); }
                    let count = |n| u32::try_from(n).map_err(|_| PagesError::Count { page, count: u32::MAX });
                    let header = Header {
                        facts: RowFacts::of(row),
                        reads: count(row.reads.len())?,
                        defines: count(row.defines.len())?,
                        record,
                    };
                    if row.reads.len() > crate::READS_CAP {
                        return Err(PagesError::Reads { page, at: bep7::sat_u32(table.len()), count: header.reads });
                    }
                    if has_payload { with alloc = alloc.local() { put_row(&mut payload, name, row, &header) }; }
                    put_header(&mut table, name, header, start, payload.len() - start, page)?;
                }
                HeaderChange::Remove(_) => {
                    if matched.is_some() { bi += 1; }
                }
                HeaderChange::RecordOnly { record, .. } => {
                    let Some(raw) = matched else {
                        // An entered task can leave only debt and no row.
                        continue;
                    };
                    bi += 1;
                    let new_start = payload.len();
                    let old_len = append_base(&mut payload, raw, &mut next_extent)?;
                    table.extend_from_slice(raw.get(..ROW_FIXED).ok_or(PagesError::Magic { page })?);
                    table.push(u8::from(record.is_some()));
                    put_id(&mut table, &record.unwrap_or_default().0);
                    for field in [new_start, old_len] {
                        let offset = u32::try_from(field).map_err(|_| PagesError::Count { page, count: u32::MAX })?;
                        table.extend_from_slice(&offset.to_le_bytes());
                    }
                }
            }
        }
        emit_base_run(&mut table, &mut payload, bi, base_count, &mut next_extent)?;
        let count = u32::try_from((table.len() - 9) / ENTRY).map_err(|_| PagesError::Count { page, count: u32::MAX })?;
        if count == 0 {
            return Ok(HeaderShardBuilt { batch, index, key: Key::default(), bytes: SVec::new_in(alloc), crc: None, changed: false });
        }
        let count_slot: &mut [u8; 4] = table.get_mut(5..9).ok_or(PagesError::Magic { page })?
            .try_into().map_err(|_| PagesError::Magic { page })?;
        *count_slot = count.to_le_bytes();
        if !payload.is_empty() {
            table.extend_from_slice(&payload);
        }
        let key = content_key(&table);
        let changed = key != self.old_key;
        let crc = if changed { crc_fn.map(|f| f(&key.0.0, &table)) } else { None };
        let bytes = if changed { table } else { SVec::new_in(alloc) };
        Ok(HeaderShardBuilt { batch, index, key, bytes, crc, changed })
    }
}

fn table_entry(table: &[u8], index: usize, page: u32) -> Result<&[u8], PagesError> {
    index.checked_mul(ENTRY).and_then(|at| table.get(at..)).and_then(|tail| tail.get(..ENTRY))
        .ok_or(PagesError::Magic { page })
}

fn extent_fields(raw: &[u8], page: u32) -> Result<(usize, usize), PagesError> {
    let mut r = Rd { bytes: raw, at: ENTRY - 8, page };
    Ok((bep7::sat_usize(r.u32()?), bep7::sat_usize(r.u32()?)))
}

/// The payload bytes a base table entry `raw` (exactly [`ENTRY`] bytes) names, and their
/// length. [`IndexedHeaders::open`] proves only the LAST entry's end, so an entry whose range
/// leaves the payload (a writer's bug) is refused here, naming where it starts, rather than
/// copied as empty bytes into the new durable shard.
fn base_extent<'p>(raw: &[u8], payload: &'p [u8], page: u32) -> Result<(&'p [u8], usize), PagesError> {
    let (start, len) = extent_fields(raw, page)?;
    let bytes = start
        .checked_add(len)
        .and_then(|end| payload.get(start..end))
        .ok_or(PagesError::Short { page, at: u32::try_from(start).unwrap_or(u32::MAX) })?;
    Ok((bytes, len))
}

struct EntryAt {
    name: Name,
    header: Header,
    start: usize,
    len: usize,
}

fn entry(bytes: &[u8], page: u32) -> Result<EntryAt, PagesError> {
    let mut r = Rd { bytes, at: 0, page };
    let name = r.name()?;
    let key = Key(r.id()?);
    let phase = r.phase()?;
    let file = r.name()?;
    let source = r.id()?;
    let out = r.id()?;
    let serial = Gen(r.u64()?);
    let findings = r.u32()?;
    let flags = r.u8()?;
    if flags & !(INLINE | FAILED) != 0 { return Err(r.tag(flags)); }
    let defines = r.u32()?;
    let reads = r.u32()?;
    if bep7::sat_usize(reads) > crate::READS_CAP { return Err(PagesError::Reads { page, at: bep7::sat_u32(r.at), count: reads }); }
    let has_record = r.u8()?;
    if has_record > 1 { return Err(r.tag(has_record)); }
    let record = Key(r.id()?);
    if has_record == 0 && record != Key::default() { return Err(PagesError::Magic { page }); }
    let facts = RowFacts { key, phase, file, source, out, serial, findings, inline: flags & INLINE != 0, failed: flags & FAILED != 0 };
    let header = Header { facts, reads, defines, record: (has_record == 1).then_some(record) };
    Ok(EntryAt { name, header, start: bep7::sat_usize(r.u32()?), len: bep7::sat_usize(r.u32()?) })
}

/// A verified table and its immutable, length-delimited full rows.
pub struct IndexedHeaders<'b> {
    key: Key,
    index: usize,
    table: &'b [u8],
    payload: &'b [u8],
}

impl<'b> IndexedHeaders<'b> {
    /// Shard `index`, its bytes proved by `sealed`: its head checked (form, index, that the
    /// fixed-width table fits and its last row ends the payload), nothing hashed or walked (the
    /// pages' module docs, "Checked once"). A lookup is a binary search of the table.
    pub fn open(sealed: Sealed<'b>, index: usize) -> Result<Self, PagesError> {
        let (key, bytes) = (sealed.key(), sealed.bytes());
        let page = u32::try_from(index).unwrap_or(ROOT_PAGE);
        let mut r = Rd { bytes, page, at: 0 };
        if index >= HeaderPages::COUNT || r.take(4)? != MAGIC || usize::from(r.u8()?) != index { return Err(PagesError::Magic { page }); }
        let count = r.count(ENTRY)?;
        let table = r.take(count.checked_mul(ENTRY).ok_or(PagesError::Magic { page })?)?;
        let payload = bytes.get(r.at..).ok_or(PagesError::Magic { page })?;
        let end = match table.chunks_exact(ENTRY).next_back() {
            Some(last) => {
                let (start, len) = extent_fields(last, page)?;
                start.checked_add(len).ok_or(PagesError::Total { page, field: "header payload extent" })?
            }
            None => 0,
        };
        if end != payload.len() { return Err(PagesError::Trailing { page, at: bep7::sat_u32(r.at + end.min(payload.len())) }); }
        Ok(Self { key, index, table, payload })
    }

    /// [`IndexedHeaders::open`], then every row walked: each entry's form, order, shard and
    /// extent, and each full row against its header. For an explicit verify; the edit path
    /// never walks.
    pub fn open_whole(sealed: Sealed<'b>, index: usize) -> Result<Self, PagesError> {
        let shard = Self::open(sealed, index)?;
        let (table, payload) = (shard.table, shard.payload);
        let page = u32::try_from(index).unwrap_or(ROOT_PAGE);
        let mut previous = None;
        let mut end = 0usize;
        for (at, raw) in table.chunks_exact(ENTRY).enumerate() {
            let e = entry(raw, page)?;
            if HeaderPages::slot(e.name) != Some(index) {
                return Err(PagesError::Misplaced { page, section: "producer headers", name: e.name });
            }
            if previous.is_some_and(|name| name >= e.name) {
                return Err(PagesError::Unsorted { page, section: "producer headers", at: bep7::sat_u32(9 + at * ENTRY) });
            }
            previous = Some(e.name);
            if e.start != end || e.len > payload.len() - end { return Err(PagesError::Short { page, at: bep7::sat_u32(end) }); }
            end += e.len;
            if full(e.name) {
                shard.checked_row(&e)?;
            } else if e.len != 0 {
                return Err(PagesError::Magic { page });
            }
        }
        if end != payload.len() { return Err(PagesError::Trailing { page, at: bep7::sat_u32(9 + table.len() + end) }); }
        Ok(shard)
    }

    fn checked_row(&self, e: &EntryAt) -> Result<StoredRow<'b>, PagesError> {
        let page = bep7::sat_u32(self.index);
        let bytes = self.payload.get(e.start..).and_then(|tail| tail.get(..e.len))
            .ok_or(PagesError::Short { page, at: bep7::sat_u32(e.start) })?;
        let mut row = Rd { bytes, page, at: 0 };
        if row.name()? != e.name { return Err(PagesError::Magic { page }); }
        let stored = view::read_row(&mut row)?;
        view::check_row(&stored, page, e.start)?;
        if row.at != e.len || stored.facts != e.header.facts
            || stored.defines().len() != bep7::sat_usize(e.header.defines) || stored.reads().len() != bep7::sat_usize(e.header.reads)
        {
            return Err(PagesError::Magic { page });
        }
        Ok(stored)
    }

    fn lookup(&self, name: Name) -> Result<Option<EntryAt>, PagesError> {
        let needle = view::name_bytes(name);
        let page = bep7::sat_u32(self.index);
        let mut lo = 0;
        let mut hi = self.table.len() / ENTRY;
        let raw = loop {
            if lo >= hi { return Ok(None); }
            let mid = lo + (hi - lo) / 2;
            let raw = table_entry(self.table, mid, page)?;
            match raw.get(..NAME).ok_or(PagesError::Magic { page })?.cmp(needle.as_slice()) {
                core::cmp::Ordering::Equal => break raw,
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
            }
        };
        let e = entry(raw, page)?;
        if HeaderPages::slot(name) != Some(self.index) {
            return Err(PagesError::Misplaced { page, section: "producer headers", name });
        }
        if full(name) != (e.len != 0) { return Err(PagesError::Magic { page }); }
        base_extent(raw, self.payload, page)?;
        Ok(Some(e))
    }

    /// Validate the requested header without walking unrelated entries.
    pub fn try_get(&self, name: Name) -> Result<Option<Header>, PagesError> {
        Ok(self.lookup(name)?.map(|e| e.header))
    }

    /// Returns no header for missing or malformed entries. Use `try_get` for diagnostics.
    pub fn get(&self, name: Name) -> Option<Header> {
        match self.try_get(name) {
            Ok(header) => header,
            Err(_) => None,
        }
    }

    /// Validate a planner payload against its header before allocating the owned row.
    pub fn try_planner_row<'a>(&self, name: Name, alloc: SharedAlloc<'a>) -> Result<Option<Row<'a>>, PagesError> {
        if !full(name) { return Ok(None); }
        let Some(e) = self.lookup(name)? else { return Ok(None) };
        Ok(Some(self.checked_row(&e)?.to_owned(alloc)))
    }

    /// Returns no row for missing or malformed payloads. Use `try_planner_row` for diagnostics.
    pub fn planner_row<'a>(&self, name: Name, alloc: SharedAlloc<'a>) -> Option<Row<'a>> {
        match self.try_planner_row(name, alloc) {
            Ok(row) => row,
            Err(_) => None,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct HeaderPages {
    pub keys: [Key; SHARDS],
}

impl Default for HeaderPages {
    fn default() -> Self { Self { keys: [Key::default(); Self::COUNT] } }
}

impl HeaderPages {
    pub const COUNT: usize = SHARDS;

    // A sealed shard proves its own key. Bind it to this directory too, before
    // accepting either a hit or a negative lookup from the provider.
    fn checked_shard<'s>(
        &self,
        index: usize,
        get: impl FnOnce(usize) -> Result<Option<&'s IndexedHeaders<'s>>, PagesError>,
    ) -> Result<Option<&'s IndexedHeaders<'s>>, PagesError> {
        let page = bep7::sat_u32(index);
        let want = *self.keys.get(index).ok_or(PagesError::Magic { page })?;
        if want == Key::default() {
            return Ok(None);
        }
        let shard = get(index)?.ok_or(PagesError::Missing { page, key: want })?;
        if shard.key != want {
            return Err(PagesError::Digest { page, want, got: shard.key });
        }
        if shard.index != index {
            return Err(PagesError::Magic { page });
        }
        Ok(Some(shard))
    }

    pub fn slot(name: Name) -> Option<usize> {
        // A sweep of the file and unit headers does not page in the signatures.
        let (base, bits) = match name.kind {
            Kind::BodyCheck | Kind::Lint => return None,
            Kind::Units | Kind::UnitGraph | Kind::Fetch => (0, 3),
            Kind::FileItems => (8, 3),
            Kind::Script => (16, 3),
            Kind::Signature => (32, 6),
            Kind::ImplBucket => (96, 5),
            Kind::ModuleScope | Kind::Group | Kind::Expansion | Kind::Code | Kind::Test
            | Kind::CrateScope | Kind::MacroModule | Kind::Surface | Kind::Owners | Kind::Links
            | Kind::Native | Kind::Given => (24, 3),
        };
        Some(base + bep7::sat_usize(page_of(name, bits)))
    }

    /// Share every untouched shard by key. A record decision without a rewritten row
    /// replaces only the record field of the previous header.
    pub fn encode<'b, 'a>(
        kept: &Kept<'_>, last: Option<&HeaderPages>,
        get: impl FnMut(usize) -> Result<Option<&'b IndexedHeaders<'b>>, PagesError>,
        alloc: SharedAlloc<'a>,
    ) -> Result<(Self, SVec<'a, (Key, SVec<'a, u8>)>), PagesError> {
        let (next, puts_with_crc) = Self::encode_with(kept, last, get, alloc, |jobs| {
            let mut out = SVec::with_capacity_in(jobs.len(), alloc);
            for job in jobs {
                out.push(job.run(alloc));
            }
            out
        })?;
        let mut puts = SVec::with_capacity_in(puts_with_crc.len(), alloc);
        for (key, bytes, _) in puts_with_crc {
            puts.push((key, bytes));
        }
        Ok((next, puts))
    }

    /// [`HeaderPages::encode`] with a caller-supplied executor for independent
    /// [`HeaderShardJob`]s so a multi-threaded driver can merge, BLAKE3-hash, and CRC-32C-checksum
    /// changed shards in parallel while keeping this crate sans-IO and deterministic.
    pub fn encode_with<'b, 'a, F>(
        kept: &Kept<'_>, last: Option<&HeaderPages>,
        mut get: impl FnMut(usize) -> Result<Option<&'b IndexedHeaders<'b>>, PagesError>,
        alloc: SharedAlloc<'a>,
        run_shards: F,
    ) -> Result<(Self, SVec<'a, (Key, SVec<'a, u8>, Option<u32>)>), PagesError>
    where
        F: FnOnce(&[HeaderShardJob<'_, '_, '_>]) -> SVec<'a, Result<HeaderShardBuilt<'a>, PagesError>>,
    {
        let work = kept.answer.work();
        let mut next = match (work, last) {
            (Some(_), Some(last)) => last.clone(),
            (Some(_), None) => return Err(PagesError::Base { serial: kept.answer.serial }),
            (None, Some(_) | None) => {
                kept.whole_answer()?;
                Self::default()
            }
        };
        let batch = super::next_batch()?;
        let mut jobs = job_buffer(Self::COUNT, alloc);
        if let (Some(work), Some(last)) = (work, last) {
            let mut names: [_; Self::COUNT] = core::array::from_fn(|_| guarded_column(0, alloc.local()));
            for name in work.rows.keys().chain(kept.causes.keys()) {
                if let Some(index) = Self::slot(*name) {
                    let shard = names.get_mut(index).ok_or(PagesError::Magic { page: bep7::sat_u32(index) })?;
                    with alloc = alloc.local() { shard.push(*name) };
                }
            }
            for (index, mut shard_names) in names.into_iter().enumerate() {
                if shard_names.is_empty() { continue; }
                let old_key = *last.keys.get(index).ok_or(PagesError::Magic { page: bep7::sat_u32(index) })?;
                let base = last.checked_shard(index, &mut get)?;
                shard_names.sort_unstable();
                shard_names.dedup();
                let mut changes = guarded_column(shard_names.len(), alloc.local());
                for &name in shard_names.iter() {
                    let change = match work.rows.get(&name) {
                        Some(Some(row)) => HeaderChange::Set { name, row, record: kept.records.get(&name).copied() },
                        Some(None) => HeaderChange::Remove(name),
                        None => HeaderChange::RecordOnly { name, record: kept.records.get(&name).copied() },
                    };
                    with alloc = alloc.local() { changes.push(change) };
                }
                let job = HeaderShardJob { batch, index, old_key, base, alloc, changes: LinearGuard::dismiss(changes) };
                with alloc = alloc.local() { jobs.push(job) };
            }
        } else {
            // Cold fast path (`work.is_none()`): `kept.answer.rows` and `kept.records` are both
            // strictly ascending `BTreeMap<Name, _>`, so one linear two-pointer walk populates
            // every shard's `HeaderChange::Set` list already sorted and deduplicated with zero
            // `shard_names` vecs, zero sorts, and zero B-tree point lookups (`O(N + |records|)`
            // instead of `O(N log N)`).
            let mut shard_changes: [_; Self::COUNT] = core::array::from_fn(|_| guarded_column(0, alloc.local()));
            let mut rec_iter = kept.records.iter();
            let mut cur_rec = rec_iter.next();
            for (&name, row) in kept.answer.rows.iter() {
                let Some(index) = Self::slot(name) else { continue };
                while cur_rec.is_some_and(|(&rec_name, _)| rec_name < name) {
                    cur_rec = rec_iter.next();
                }
                let record = match cur_rec {
                    Some((&rec_name, &key)) if rec_name == name => {
                        cur_rec = rec_iter.next();
                        Some(key)
                    }
                    Some(_) | None => None,
                };
                let changes = shard_changes.get_mut(index).ok_or(PagesError::Magic { page: bep7::sat_u32(index) })?;
                with alloc = alloc.local() { changes.push(HeaderChange::Set { name, row, record }) };
            }
            for (index, changes) in shard_changes.into_iter().enumerate() {
                if changes.is_empty() { continue; }
                let old_key = last.map_or(Key::default(), |last| last.keys.get(index).copied().unwrap_or_default());
                let job = HeaderShardJob { batch, index, old_key, base: None, alloc, changes: LinearGuard::dismiss(changes) };
                with alloc = alloc.local() { jobs.push(job) };
            }
        }
        let mut built = run_shards(&jobs);
        if let Some(error) = built.iter().filter_map(|result| result.as_ref().err()).min() {
            return Err(*error);
        }
        built.sort_unstable_by_key(|result| result.as_ref().map_or(usize::MAX, |one| one.index));
        if built.len() != jobs.len() {
            return Err(PagesError::Total { page: ROOT_PAGE, field: "completed header jobs" });
        }
        let mut puts = SVec::with_capacity_in(built.len(), alloc);
        for (job, one) in jobs.iter().zip(built) {
            let one = one?;
            if one.batch != job.batch || one.index != job.index {
                return Err(PagesError::Total { page: ROOT_PAGE, field: "completed header jobs" });
            }
            *next.keys.get_mut(one.index).ok_or(PagesError::Magic { page: bep7::sat_u32(one.index) })? = one.key;
            if one.changed {
                puts.push((one.key, one.bytes, one.crc));
            }
        }
        Ok((next, puts))
    }
}

/// The producer header index as a stored answer names it (D187): the shards current with the
/// answer's pages, or none. An edit committed by the `Ready` driver writes pages alone: it
/// neither reads nor rewrites a shard (the edit's floor, D168), so the index it leaves is
/// [`Headers::Absent`], and every later lookup is answered from the row's own page, which holds
/// the same row (the shards are a second index of the pages' rows: D187). Absent names no key,
/// so a shard older than the pages cannot be read: the bug is not representable (rule 76).
/// Only a cold write (no last answer) makes the index whole again.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Headers {
    /// Each shard's key, current with the pages (a zero key: an empty shard).
    Current(HeaderPages),
    /// No shard is current since the answer of request `since`: the first commit that wrote
    /// pages without them.
    Absent { since: Gen },
}

/// Which driver wrote an answer: what [`Headers::after`] keeps of the index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Writer {
    /// The phase path: rewrites the shards its entered rows sit on, when they are current.
    Phases,
    /// The `Ready` driver's edit commit: pages alone, no shard read or written.
    Ready,
}

/// The planted bug of the index's simulation (headers_sim.rs), tests only.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HeadersPlant {
    None,
    /// A ready commit names the last shards as current, unrewritten: a later lookup reads a
    /// shard older than the pages.
    ReadyKeepsShards,
}

impl Headers {
    /// The shards' keys when current.
    pub fn current(&self) -> Option<&HeaderPages> {
        match self {
            Headers::Current(keys) => Some(keys),
            Headers::Absent { .. } => None,
        }
    }

    /// The index a commit of `kept` names after `last` (`None`: no last answer, a cold write),
    /// written by `writer`, and the shard records to put. A cold write encodes every shard
    /// whole; the phase path rewrites the shards its rows sit on over current ones (reading
    /// each base by `get`) and keeps an absent index absent (it has no base to rewrite: its
    /// lookups were answered from pages); a ready commit reads and writes no shard. `serial` is
    /// the request's, named as `since` by the first commit that leaves the index absent.
    pub fn after<'b, 'a>(
        last: Option<&Headers>,
        kept: &Kept<'_>,
        writer: Writer,
        serial: Gen,
        plant: HeadersPlant,
        get: impl FnMut(usize) -> Result<Option<&'b IndexedHeaders<'b>>, PagesError>,
        alloc: SharedAlloc<'a>,
    ) -> Result<(Headers, SVec<'a, (Key, SVec<'a, u8>)>), PagesError> {
        let (headers, puts_with_crc) = Self::after_with(last, kept, writer, serial, plant, get, alloc, |jobs| {
            let mut out = SVec::with_capacity_in(jobs.len(), alloc);
            for job in jobs {
                out.push(job.run(alloc));
            }
            out
        })?;
        let mut puts = SVec::with_capacity_in(puts_with_crc.len(), alloc);
        for (key, bytes, _) in puts_with_crc {
            puts.push((key, bytes));
        }
        Ok((headers, puts))
    }

    /// [`Headers::after`] with a caller-supplied executor for independent [`HeaderShardJob`]s.
    pub fn after_with<'b, 'a, F>(
        last: Option<&Headers>,
        kept: &Kept<'_>,
        writer: Writer,
        serial: Gen,
        plant: HeadersPlant,
        get: impl FnMut(usize) -> Result<Option<&'b IndexedHeaders<'b>>, PagesError>,
        alloc: SharedAlloc<'a>,
        run_shards: F,
    ) -> Result<(Headers, SVec<'a, (Key, SVec<'a, u8>, Option<u32>)>), PagesError>
    where
        F: FnOnce(&[HeaderShardJob<'_, '_, '_>]) -> SVec<'a, Result<HeaderShardBuilt<'a>, PagesError>>,
    {
        let none = || Vec::new_in(alloc);
        match (last, writer) {
            (None, Writer::Phases | Writer::Ready) => {
                let (keys, puts) = HeaderPages::encode_with(kept, None, get, alloc, run_shards)?;
                Ok((Headers::Current(keys), puts))
            }
            (Some(Headers::Current(keys)), Writer::Phases) => {
                let (keys, puts) = HeaderPages::encode_with(kept, Some(keys), get, alloc, run_shards)?;
                Ok((Headers::Current(keys), puts))
            }
            (Some(Headers::Current(keys)), Writer::Ready) => match plant {
                HeadersPlant::ReadyKeepsShards if cfg!(test) => Ok((Headers::Current(keys.clone()), none())),
                HeadersPlant::None | HeadersPlant::ReadyKeepsShards => Ok((Headers::Absent { since: serial }, none())),
            },
            (Some(Headers::Absent { since }), Writer::Phases | Writer::Ready) => Ok((Headers::Absent { since: *since }, none())),
        }
    }

    /// `name`'s header: from its shard when the index is current and its kind has one, else
    /// from its own page. `shard` is asked only for a current index; `page` only otherwise.
    pub fn header<'s, 'p>(
        &self,
        name: Name,
        shard: impl FnOnce(usize) -> Result<Option<&'s IndexedHeaders<'s>>, PagesError>,
        page: impl FnOnce() -> Result<Option<&'p VerifiedPage<'p>>, PagesError>,
    ) -> Result<Option<Header>, PagesError> {
        match (self, HeaderPages::slot(name)) {
            (Headers::Current(keys), Some(index)) => match keys.checked_shard(index, shard)? {
                Some(headers) => headers.try_get(name),
                None => Ok(None),
            },
            (Headers::Current(_), None) | (Headers::Absent { .. }, Some(_) | None) => match page()? {
                Some(page) => Header::try_from_page(page, name),
                None => Ok(None),
            },
        }
    }

    /// The full row the units planner and script ordering read (a kind whose shard carries
    /// rows: units, the unit graph, fetches, scripts; `None` for any other): from its shard
    /// when the index is current, else from its own page, the same row in the same form.
    pub fn planner_row<'s, 'p, 'a>(
        &self,
        name: Name,
        shard: impl FnOnce(usize) -> Result<Option<&'s IndexedHeaders<'s>>, PagesError>,
        page: impl FnOnce() -> Result<Option<&'p VerifiedPage<'p>>, PagesError>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Option<Row<'a>>, PagesError> {
        if !full(name) {
            return Ok(None);
        }
        match (self, HeaderPages::slot(name)) {
            (Headers::Current(keys), Some(index)) => match keys.checked_shard(index, shard)? {
                Some(headers) => headers.try_planner_row(name, alloc),
                None => Ok(None),
            },
            (Headers::Current(_), None) | (Headers::Absent { .. }, Some(_) | None) => match page()? {
                Some(page) => Ok(page.try_row(name, None)?.map(|row| row.to_owned(alloc))),
                None => Ok(None),
            },
        }
    }
}

fn put_header(table: &mut SVec<'_, u8>, name: Name, header: Header, start: usize, len: usize, page: u32) -> Result<(), PagesError> {
    let f = header.facts;
    put_name(table, name);
    put_id(table, &f.key.0);
    put_phase(table, f.phase);
    put_name(table, f.file);
    put_id(table, &f.source);
    put_id(table, &f.out);
    table.extend_from_slice(&f.serial.0.to_le_bytes());
    table.extend_from_slice(&f.findings.to_le_bytes());
    table.push(u8::from(f.inline) * INLINE | u8::from(f.failed) * FAILED);
    table.extend_from_slice(&header.defines.to_le_bytes());
    table.extend_from_slice(&header.reads.to_le_bytes());
    table.push(u8::from(header.record.is_some()));
    put_id(table, &header.record.unwrap_or_default().0);
    for field in [start, len] {
        let offset = u32::try_from(field).map_err(|_| PagesError::Count { page, count: u32::MAX })?;
        table.extend_from_slice(&offset.to_le_bytes());
    }
    Ok(())
}

#[cfg(test)]
mod cold_fast_path_tests {
    use super::*;

    #[test]
    fn head_only_open_checks_the_requested_entry_and_planner_payload() {
        let alloc = blaze_own::testing::heap().shared();
        let name = Name::new(Kind::Units, ContentId([0; 32]));
        let index = HeaderPages::slot(name).expect("units shard");
        let payload = 9 + ENTRY * 2;
        let mut bytes = [0u8; 9 + ENTRY * 2 + ROW_FIXED * 2];
        bytes[..4].copy_from_slice(MAGIC);
        bytes[4] = u8::try_from(index).expect("shard index");
        bytes[5..9].copy_from_slice(&2u32.to_le_bytes());
        let file = NAME + ID + 3;
        for (i, kind) in [Kind::Units, Kind::UnitGraph].into_iter().enumerate() {
            let at = 9 + i * ENTRY;
            let start = i * ROW_FIXED;
            bytes[at] = kind.wire_byte();
            bytes[at + file] = Kind::FileItems.wire_byte();
            bytes[at + ENTRY - 8..at + ENTRY - 4].copy_from_slice(&u32::try_from(start).unwrap().to_le_bytes());
            bytes[at + ENTRY - 4..at + ENTRY].copy_from_slice(&u32::try_from(ROW_FIXED).unwrap().to_le_bytes());
            bytes.copy_within(at..at + ROW_FIXED, payload + start);
        }
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).expect("sealed headers");
        let valid = IndexedHeaders::open_whole(sealed, index).expect("valid headers");
        assert!(valid.try_planner_row(name, alloc).expect("valid planner row").is_some());
        let mut keys = HeaderPages::default();
        keys.keys[index] = Key(ContentId([7; 32]));
        let stale = Headers::Current(keys);
        assert!(matches!(stale.header(name, |_| Ok(Some(&valid)), || Ok(None)), Err(PagesError::Digest { .. })));
        assert!(matches!(stale.planner_row(name, |_| Ok(Some(&valid)), || Ok(None), alloc), Err(PagesError::Digest { .. })));
        assert!(matches!(stale.header(name, |_| Ok(None), || Ok(None)), Err(PagesError::Missing { .. })));

        for (at, byte) in [
            (9 + NAME + ID, 255),
            (9 + file, 0),
            (9 + ENTRY - 5, 255),
            (payload + NAME + ID, 255),
            (payload + file, 0),
            (payload + NAME, 1),
        ] {
            let mut bad = bytes;
            bad[at] = byte;
            let sealed = Sealed::hashed(content_key(&bad), &bad).expect("sealed malformed headers");
            let shard = IndexedHeaders::open(sealed, index).expect("head still valid");
            assert!(shard.try_planner_row(name, alloc).is_err());
            if at < payload {
                assert!(shard.try_get(name).is_err());
            }
        }
    }

    /// Reference slow path (collect names per shard -> sort/dedup -> B-tree `rows.get`/`records.get`)
    /// to verify bit-identical parity with the cold linear two-pointer fast path in
    /// [`HeaderPages::encode_with`].
    fn encode_cold_reference<'a>(
        kept: &Kept<'_>,
        last: Option<&HeaderPages>,
        alloc: SharedAlloc<'a>,
    ) -> Result<(HeaderPages, SVec<'a, (Key, SVec<'a, u8>)>), PagesError> {
        let mut names: [SVec<'a, Name>; HeaderPages::COUNT] = core::array::from_fn(|_| SVec::new_in(alloc));
        for name in kept.answer.rows.keys() {
            if let Some(index) = HeaderPages::slot(*name) {
                names[index].push(*name);
            }
        }
        let mut next = HeaderPages::default();
        let mut puts = SVec::with_capacity_in(HeaderPages::COUNT, alloc);
        for (index, mut shard_names) in names.into_iter().enumerate() {
            if shard_names.is_empty() {
                continue;
            }
            let old_key = last.map_or(Key::default(), |l| l.keys.get(index).copied().unwrap_or_default());
            shard_names.sort_unstable();
            shard_names.dedup();
            let mut changes = guarded_column(shard_names.len(), alloc.local());
            for name in shard_names {
                if let Some(row) = kept.answer.rows.get(&name) {
                    with alloc = alloc.local() { changes.push(HeaderChange::Set { name, row, record: kept.records.get(&name).copied() }) };
                }
            }
            let built = HeaderShardJob { batch: 0, index, old_key, base: None, alloc, changes: LinearGuard::dismiss(changes) }.run(alloc)?;
            next.keys[built.index] = built.key;
            if built.changed {
                puts.push((built.key, built.bytes));
            }
        }
        Ok((next, puts))
    }

    #[test]
    fn cold_two_pointer_header_encode_is_bit_identical_to_reference_and_supports_crc() {
        let alloc = blaze_own::testing::heap().shared();
        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = Gen(9);
        let kinds = [
            Kind::Units,
            Kind::UnitGraph,
            Kind::Fetch,
            Kind::FileItems,
            Kind::Script,
            Kind::Signature,
            Kind::ImplBucket,
            Kind::CrateScope,
            Kind::BodyCheck, // skipped by HeaderPages::slot
            Kind::Lint,      // skipped by HeaderPages::slot
        ];
        for i in 0..200u32 {
            let kind = kinds[usize::try_from(i).unwrap_or(0) % kinds.len()];
            let file = Name::new(Kind::FileItems, ContentId::of("hdr file", &(i % 12).to_le_bytes()));
            let name = Name::new(kind, ContentId::of("hdr task", &i.to_le_bytes()));
            let src = ContentId::of("hdr src", &i.to_le_bytes());
            let out = ContentId::of("hdr out", &i.to_le_bytes());
            let cell = Cell(bep7::digest_prefix16(&ContentId::of("hdr cell", &i.to_le_bytes())));
            let mut defines = SVec::new_in(alloc);
            defines.push((cell, out));
            kept.answer.rows.insert(name, Row {
                key: Key(src),
                phase: Phase::new(Stage::Names, 0),
                file,
                source: src,
                out,
                serial: Gen(9),
                defines,
                reads: SVec::new_in(alloc),
                by_cell: SVec::new_in(alloc),
                findings: i % 4,
                inline: i % 11 == 0,
                failed: i % 13 == 0,
            });
            // Only populate records for ~2/3 of rows, plus orphan records whose rows don't exist.
            if i % 3 != 0 {
                kept.records.insert(name, Key(ContentId::of("hdr rec", &i.to_le_bytes())));
            }
        }
        for orphan in 500..520u32 {
            let ghost = Name::new(Kind::Signature, ContentId::of("hdr ghost", &orphan.to_le_bytes()));
            kept.records.insert(ghost, Key(ContentId::of("hdr ghost rec", &orphan.to_le_bytes())));
        }

        let (ref_pages, ref_puts) = encode_cold_reference(&kept, None, alloc).expect("reference");
        let (fast_pages, fast_puts) = HeaderPages::encode(&kept, None, |_| Ok(None), alloc).expect("fast");
        let mut stale = SVec::new_in(alloc);
        HeaderPages::encode_with(&kept, None, |_| Ok(None), alloc, |jobs| {
            let mut out = SVec::new_in(alloc);
            for job in jobs {
                stale.push(job.run(alloc));
                out.push(job.run(alloc));
            }
            out
        }).expect("first batch");
        assert!(matches!(
            HeaderPages::encode_with(&kept, None, |_| Ok(None), alloc, |_| stale),
            Err(PagesError::Total { field: "completed header jobs", .. })
        ));
        for reverse in [false, true] {
            let result = HeaderPages::encode_with(&kept, None, |_| Ok(None), alloc, |jobs| {
                assert!(jobs.len() > 1);
                let mut out = SVec::new_in(alloc);
                for (page, _) in (0u32..).zip(jobs) {
                    out.push(Err(PagesError::Magic { page }));
                }
                if reverse {
                    out.reverse();
                }
                out
            });
            assert!(matches!(result, Err(PagesError::Magic { page: 0 })));
        }
        assert_eq!(ref_pages, fast_pages, "HeaderPages keys must match reference");
        assert_eq!(ref_puts.len(), fast_puts.len());
        for ((rk, rb), (fk, fb)) in ref_puts.iter().zip(fast_puts.iter()) {
            assert_eq!(rk, fk);
            assert_eq!(rb.as_slice(), fb.as_slice(), "cold header shard bytes must be bit-identical");
        }
        // Verify every produced shard passes full structural validation (`open_whole`).
        for (index, &key) in fast_pages.keys.iter().enumerate() {
            if key == Key::default() {
                continue;
            }
            let (_, bytes) = fast_puts.iter().find(|(k, _)| *k == key).expect("shard bytes");
            let sealed = Sealed::hashed(key, bytes.as_slice()).expect("sealed shard");
            let opened = IndexedHeaders::open_whole(sealed, index).expect("open_whole");
            assert_eq!(opened.key, key);
        }

        // Verify worker-computed CRC parity and `last: Some(...)` unchanged-shard skipping.
        let synthetic_crc = |k: &[u8; 32], bytes: &[u8]| -> u32 {
            let mut h = u32::from_le_bytes([k[0], k[1], k[2], k[3]]) ^ u32::try_from(bytes.len()).unwrap_or(0);
            for &b in bytes {
                h = h.rotate_left(3).wrapping_add(u32::from(b));
            }
            h
        };
        let (with_crc_pages, with_crc_puts) = HeaderPages::encode_with(&kept, None, |_| Ok(None), alloc, |jobs| {
            let mut out = SVec::with_capacity_in(jobs.len(), alloc);
            for job in jobs.iter().rev() {
                out.push(job.run_with_crc(alloc, Some(synthetic_crc)));
            }
            out
        })
        .expect("encode_with crc");
        assert_eq!(with_crc_pages, ref_pages);
        assert_eq!(with_crc_puts.len(), ref_puts.len());
        for (k, bytes, crc) in &with_crc_puts {
            assert_eq!(*crc, Some(synthetic_crc(&k.0.0, bytes.as_slice())));
        }
        let (unchanged_pages, unchanged_puts) = HeaderPages::encode(&kept, Some(&fast_pages), |_| Ok(None), alloc).expect("unchanged");
        assert_eq!(unchanged_pages, fast_pages);
        assert!(unchanged_puts.is_empty(), "cold encode with identical `last` must emit zero shard puts");
    }
}

#[cfg(test)]
mod extent_tests {
    use super::{ENTRY, base_extent};
    use crate::pages::PagesError;

    fn entry(start: u32, len: u32) -> [u8; ENTRY] {
        let mut raw = [0u8; ENTRY];
        raw[ENTRY - 8..ENTRY - 4].copy_from_slice(&start.to_le_bytes());
        raw[ENTRY - 4..].copy_from_slice(&len.to_le_bytes());
        raw
    }

    /// An entry of a base shard whose range leaves the payload (`open` checked only the last
    /// one's end) is refused as `Short` at its start; TWIN: one inside is its bytes. Putting back
    /// the `.get(..).unwrap_or_default()` this replaced makes the first case `Ok` with no bytes
    /// (what was copied into the new shard) and this test fail.
    #[test]
    fn an_entry_past_the_payload_is_short_not_empty() {
        let payload = [7u8; 16];
        assert!(matches!(base_extent(&entry(12, 8), &payload, 3), Err(PagesError::Short { page: 3, at: 12 })));
        assert!(matches!(base_extent(&entry(u32::MAX, 2), &payload, 3), Err(PagesError::Short { page: 3, .. })));
        assert!(matches!(base_extent(&entry(4, 8), &payload, 3), Ok((bytes, 8)) if bytes == &payload[4..12]));
    }
}
