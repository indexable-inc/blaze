//! Active-cone base projection for scoped narrowing (`ScopedNarrow` / `-p <pkg>`):
//!
//! When narrowing a large whole-workspace page-backed [`Answer`] (e.g. `4,267` files / `65,285`
//! pages / `~200k` tasks) down to a smaller active cone of `K` files (`kept_files`, e.g. `97`
//! files for `-p blaze-frost` or `~1,800` files for `-p blaze-cli`), retiring the `N - K`
//! dropped files through `Engine::new_in`'s complement-retirement path reads `O(total_pages)`
//! (including all `READERS` pages), writes millions of `(cell, reader, false)` tombstones, and
//! retires millions of out-of-scope cells.
//!
//! [`project_kept_base`] flips the work to **`O(kept_files)`**: it reads ONLY the content pages
//! of `kept_files` (plus their transitive grown tasks and surviving inline `Made` definers),
//! touches **ZERO `READERS` pages**, preserves exact `Row`s, `CellId` digests/generations,
//! `records`, `causes`, and `with_findings`, and records any cross-boundary cell
//! whose definer was dropped in `owed_cells` so kept readers wake with the exact
//! `Cause::ReadMoved { now: ABSENT }`.

use blaze_drive::key::{ABSENT, Key, Name};
use blaze_hash::{DigestState, Map, MapOpts, Set, SetOpts};
use blaze_id::ContentId;
use blaze_own::{BTreeMap, SharedAlloc, Vec};

use crate::engine::{Answer, Cause, CellId, Gen, Planned, Readers, SMap, SVec};
use crate::last::try_guarded_column;
use crate::last_mem::{Ask, StoredPages, compact_digest, compact_tasks};
use crate::pages::PagesError;
use crate::readers::NameKey;

/// Minimum number of retired files before switching from complement retirement to
/// active-cone projection via [`project_kept_base`].
pub const PROJECT_MIN_RETIRED_FILES: usize = 64;

/// Returns `true` when `retired_files` dominates `kept_files` enough that projecting only the
/// active cone via [`project_kept_base`] touches strictly fewer pages and does strictly less work
/// than retiring every dropped file from the whole-workspace base.
#[inline]
pub const fn should_project_kept_base(kept_files: usize, retired_files: usize) -> bool {
    retired_files >= PROJECT_MIN_RETIRED_FILES && retired_files > kept_files
}

/// Counts recorded by [`project_kept_base`] for spans, profiling, and regression tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ProjectStats {
    pub kept_files: u32,
    pub kept_tasks: u32,
    pub grown_tasks: u32,
    pub inline_tasks: u32,
    pub cross_boundary_owed: u32,
}

/// Self-contained in-memory base projected from a larger page-backed [`Answer`], ready to hand to
/// [`crate::Engine::new_in`] with only in-scope edited files (zero out-of-scope `(file, &[])`
/// retirements).
pub struct ProjectedBase<'a> {
    pub answer: Answer<'a>,
    /// Stored CAS record keys of standing kept rows (from the exact same content pages).
    pub records: SMap<'a, Name, Key>,
    /// Prior causes of standing kept rows (for `Kept::after` / `blaze why`).
    pub causes: SMap<'a, Name, (Gen, Cause)>,
    pub stats: ProjectStats,
}

fn stored_cell(stored: &dyn StoredPages, id: &CellId) -> Result<Option<(ContentId, Gen)>, PagesError> {
    let Some(page) = stored.page_for(id.of, Ask::Cell(id.cell))? else {
        return Ok(None);
    };
    if page.is_compact() {
        let tasks = compact_tasks(stored)?;
        let Some((prefix, moved_at)) = page.cell_prefix(id, Some(tasks)) else {
            return Ok(None);
        };
        let full = compact_digest(page, tasks, id, prefix)?;
        return Ok(Some((full, moved_at)));
    }
    Ok(page.cell(id))
}

fn stored_cell_moved_at(stored: &dyn StoredPages, id: &CellId) -> Result<Option<Gen>, PagesError> {
    let Some(page) = stored.page_for(id.of, Ask::Cell(id.cell))? else {
        return Ok(None);
    };
    if page.is_compact() {
        let tasks = compact_tasks(stored)?;
        return Ok(page.cell_prefix(id, Some(tasks)).map(|(_, moved_at)| moved_at));
    }
    Ok(page.cell(id).map(|(_, moved_at)| moved_at))
}

/// Projects ONLY `kept_files` (plus their transitive grown tasks and surviving inline `Made`
/// definers) from a page-backed `base` (`stored`) into a self-contained [`ProjectedBase`].
///
/// Touches only the content pages of the kept tasks (plus at most one lookup per distinct
/// cross-boundary read cell whose definer was dropped) and **ZERO `READERS` pages**.
/// The base must still be the unopened overlay from `Answer::from_pages(stored, ...)`.
/// Only its root metadata and pending obligations can be supplied separately.
pub fn project_kept_base<'a>(
    stored: &dyn StoredPages,
    base: &Answer<'_>,
    kept_files: &[Name],
    alloc: SharedAlloc<'a>,
) -> Result<ProjectedBase<'a>, PagesError> {
    // Re-reading the immutable pages after a fold would resurrect retired rows
    // and discard replacements. Always use the store attached to the answer.
    let source = base.stored().ok_or(PagesError::Base { serial: base.serial })?;
    if !core::ptr::eq(core::ptr::addr_of!(*source).cast::<()>(), core::ptr::addr_of!(*stored).cast::<()>())
        || base.work().is_some()
        || !base.rows.is_empty()
        || !base.cells.is_empty()
        || !base.by_file.is_empty()
        || !base.readers.is_empty()
        || !base.reader_blooms.is_empty()
    {
        return Err(PagesError::Base { serial: base.serial });
    }
    let stored = source;
    if let Some(error) = stored.refusal() {
        return Err(error);
    }
    if base.invalid_page.load(core::sync::atomic::Ordering::Acquire) {
        return Err(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "invalid projection base" });
    }
    let mut answer = Answer::new_in(alloc);
    answer.serial = base.serial;
    let mut records: SMap<'a, Name, Key> = BTreeMap::new_in(alloc);
    let mut causes: SMap<'a, Name, (Gen, Cause)> = BTreeMap::new_in(alloc);
    let mut stats = ProjectStats::default();

    if kept_files.is_empty() {
        return Ok(ProjectedBase { answer, records, causes, stats });
    }

    let allocation = |why| PagesError::allocation(crate::pages::ROOT_PAGE, "base projection", why);
    let mut kept_sorted = try_guarded_column(kept_files.len(), alloc.local()).map_err(allocation)?;
    with alloc = alloc.local() { kept_sorted.extend_from_slice(kept_files) };
    kept_sorted.sort_unstable();
    kept_sorted.dedup();
    stats.kept_files = PagesError::wire_u32(crate::pages::ROOT_PAGE, "projected files", kept_sorted.len())?;

    let mut visited: Set<NameKey, DigestState, SharedAlloc<'a>> = Set::try_new(SetOpts {
        hasher: DigestState,
        alloc,
        capacity: Some(kept_sorted.len()),
    }).map_err(allocation)?;
    let mut kept_rows: Set<NameKey, DigestState, SharedAlloc<'a>> = Set::try_new(SetOpts {
        hasher: DigestState,
        alloc,
        capacity: Some(kept_sorted.len()),
    }).map_err(allocation)?;
    let mut gen_reads_rows: Set<NameKey, DigestState, SharedAlloc<'a>> = Set::try_new(SetOpts {
        hasher: DigestState,
        alloc,
        capacity: Some(kept_sorted.len()),
    }).map_err(allocation)?;
    let mut checked_external: Set<NameKey, DigestState, SharedAlloc<'a>> = Set::try_new(SetOpts {
        hasher: DigestState,
        alloc,
        capacity: None,
    }).map_err(allocation)?;
    let mut worklist = try_guarded_column(kept_sorted.len(), alloc.local()).map_err(allocation)?;

    // Transfer each deduplicated column directly into Answer::by_file.
    let file_members = |page: &crate::pages::VerifiedPage<'_>, file: Name, tasks: Option<&crate::TaskTable<'_>>|
        -> Result<SVec<'a, Name>, PagesError> {
        let mut members = Vec::new_in(alloc);
        let mut add = |member| members.try_push(member).map_err(|r| allocation(r.why));
        match tasks {
            Some(table) => page.file_tasks_with_tasks(file, table).try_for_each(&mut add)?,
            None => page.file_tasks(file).try_for_each(&mut add)?,
        }
        members.sort_unstable();
        members.dedup();
        Ok(members)
    };

    // 1. Seed from `FILES` entries of every kept file.
    for &file in kept_sorted.iter() {
        let Some(page) = stored.page_for(file, Ask::File)? else {
            continue;
        };
        let tasks = if page.is_compact() {
            Some(compact_tasks(stored)?)
        } else {
            None
        };
        let members = file_members(page, file, tasks)?;
        if !members.is_empty() {
            for &member in members.iter() {
                if visited.try_replace(NameKey(member)).map_err(|r| allocation(r.why))?.is_none() {
                    with alloc = alloc.local() { worklist.try_push(member) }.map_err(|r| allocation(r.why))?;
                }
            }
            let _ = answer.by_file.try_insert(file, members).map_err(|r| allocation(r.why))?;
        }
    }

    // Preserve any `owed_tasks` whose file is in `kept_sorted` (including unmade owed tasks and
    // tasks marked owed before `Engine::new_in`, e.g. missing-head-unit wakeups).
    for (&name, &planned) in base.owed_tasks.iter() {
        if kept_sorted.binary_search(&planned.file).is_ok() || visited.contains(&NameKey(name)) {
            let _ = answer.owed_tasks.try_insert(name, planned).map_err(|r| allocation(r.why))?;
            if visited.try_replace(NameKey(name)).map_err(|r| allocation(r.why))?.is_none() {
                with alloc = alloc.local() { worklist.try_push(name) }.map_err(|r| allocation(r.why))?;
            }
        }
    }

    // 2. Load kept rows, their grown tasks, and transitive surviving inline (`Made`) definers.
    let mut scan_reads_queue = try_guarded_column(0, alloc.local()).map_err(allocation)?;
    let mut total_reads = 0usize;
    loop {
        while let Some(name) = worklist.pop() {
            let Some(page) = stored.page_for(name, Ask::Row)? else {
                continue;
            };
            let tasks = if page.is_compact() {
                Some(compact_tasks(stored)?)
            } else {
                None
            };
            // Filter-only edits update READERS without rewriting ROWS. Projection
            // skips READERS, so wake conservatively instead of using stale row hints.
            let Some(row) = page.try_owned_row(name, tasks, alloc)? else {
                continue;
            };
            let is_gen = page.is_gen_reads();
            if row.serial > base.serial {
                return Err(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "projected row generation" });
            }
            if let Some(key) = page.try_record(name, tasks)? {
                let _ = records.try_insert(name, key).map_err(|r| allocation(r.why))?;
            }
            let cause = match tasks {
                Some(t) => page.cause_with_tasks(name, t)?,
                None => page.cause(name)?,
            };
            if let Some(c) = cause {
                let _ = causes.try_insert(name, c).map_err(|r| allocation(r.why))?;
            }
            if row.findings > 0
                || row.failed
                || stored.finding(name).is_some()
                || base.with_findings.contains(&name)
            {
                let _ = answer.with_findings.try_insert(name).map_err(|r| allocation(r.why))?;
            }
            for &(cell, digest) in row.defines.iter() {
                let cid = CellId { of: name, cell };
                let moved_at = if page.is_compact() {
                    match page.cell_prefix(&cid, tasks) {
                        Some((prefix, at)) if prefix == crate::pages::digest_prefix16(&digest) => at,
                        Some(_) => return Err(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "cell definition digest" }),
                        None => row.serial,
                    }
                } else {
                    match page.cell(&cid) {
                        Some((full, at)) if full == digest => at,
                        Some(_) => return Err(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "cell definition digest" }),
                        None => row.serial,
                    }
                };
                answer.cells.insert(cid, (digest, moved_at));
            }
            // Grown tasks live in the `FILES` section on the same content page as `ROWS`
            // (`pages::page_for_ask` maps both `Ask::Row` and `Ask::File` to `content_page_of`).
            if row.file != name && page.has_file_with_tasks(name, tasks) {
                let grown = file_members(page, name, tasks)?;
                if !grown.is_empty() {
                    for &child in grown.iter() {
                        if visited.try_replace(NameKey(child)).map_err(|r| allocation(r.why))?.is_none() {
                            stats.grown_tasks = stats.grown_tasks.checked_add(1)
                                .ok_or(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "grown_tasks" })?;
                            with alloc = alloc.local() { worklist.try_push(child) }.map_err(|r| allocation(r.why))?;
                        }
                    }
                    let _ = answer.by_file.try_insert(name, grown).map_err(|r| allocation(r.why))?;
                }
            }
            if is_gen {
                let _ = gen_reads_rows.try_replace(NameKey(name)).map_err(|r| allocation(r.why))?;
            }
            let _ = kept_rows.try_replace(NameKey(name)).map_err(|r| allocation(r.why))?;
            total_reads = total_reads.checked_add(row.reads.len())
                .ok_or(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "projected reads" })?;
            stats.kept_tasks = stats.kept_tasks.checked_add(1)
                .ok_or(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "kept_tasks" })?;
            let _ = answer.rows.try_insert(name, row).map_err(|r| allocation(r.why))?;
            with alloc = alloc.local() { scan_reads_queue.try_push(name) }.map_err(|r| allocation(r.why))?;
        }

        // Inline (`Made`) closure: pull in any inline row outside `kept_files` read by a kept row.
        let mut found_inline = false;
        while let Some(reader_name) = scan_reads_queue.pop() {
            let Some(row) = answer.rows.get(&reader_name) else {
                continue;
            };
            let mut prev_of: Option<Name> = None;
            for &(cid, _) in row.reads.iter() {
                if prev_of == Some(cid.of) {
                    continue;
                }
                prev_of = Some(cid.of);
                let def_key = NameKey(cid.of);
                if visited.contains(&def_key) || checked_external.try_replace(def_key).map_err(|r| allocation(r.why))?.is_some() {
                    continue;
                }
                let Some(page) = stored.page_for(cid.of, Ask::Row)? else {
                    continue;
                };
                let tasks = if page.is_compact() {
                    Some(compact_tasks(stored)?)
                } else {
                    None
                };
                let ext_row = page.try_row(cid.of, tasks)?;
                if matches!(ext_row, Some(ext) if ext.facts.inline) && visited.try_replace(def_key).map_err(|r| allocation(r.why))?.is_none() {
                    stats.inline_tasks = stats.inline_tasks.checked_add(1)
                        .ok_or(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "inline_tasks" })?;
                    with alloc = alloc.local() { worklist.try_push(cid.of) }.map_err(|r| allocation(r.why))?;
                    found_inline = true;
                }
            }
        }
        if !found_inline {
            break;
        }
    }

    // Preserve any `owed_tasks` belonging to grown/inline tasks discovered in Step 2, and any
    // pre-existing `owed_cells` defined by kept tasks.
    for (&name, &planned) in base.owed_tasks.iter() {
        if kept_rows.contains(&NameKey(name)) || answer.by_file.contains_key(&planned.file) {
            answer.owed_tasks.entry(name).or_insert(planned);
        }
    }
    for (&cid, &at) in base.owed_cells.iter() {
        if kept_rows.contains(&NameKey(cid.of)) {
            answer.owed_cells.insert(cid, at);
        }
    }

    // 3. Populate `seen` digests for generation-checked (`BEP9`) rows, collect cross-boundary
    //    `owed_cells` for reads whose definer was dropped, and build the CSR `Readers` index
    //    directly from kept rows' reads (ZERO `READERS` pages read!).
    let mut reader_pairs = try_guarded_column(total_reads, alloc.local()).map_err(allocation)?;
    let mut dropped_cell_cache: Map<CellId, Option<(ContentId, Gen)>, DigestState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: DigestState, alloc, capacity: None });
    let mut kept_absent_moved_cache: Map<CellId, Gen, DigestState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: DigestState, alloc, capacity: None });

    for (&reader_name, row) in answer.rows.iter_mut() {
        let is_gen = gen_reads_rows.contains(&NameKey(reader_name));
        let mut force_owe_row = false;
        for (cid, seen) in row.reads.iter_mut() {
            with alloc = alloc.local() { reader_pairs.push((*cid, reader_name)) };
            if is_gen {
                // Like decode_compact_at, preserve pre-existing debt even if
                // the stored generation alone would certify the placeholder.
                force_owe_row |= base.owed_cells.contains_key(cid);
                if let Some(&(dig, moved_at)) = answer.cells.get(cid) {
                    if moved_at <= row.serial {
                        *seen = dig;
                    } else {
                        answer.owed_cells.entry(*cid).or_insert(moved_at);
                        if dig != ABSENT {
                            *seen = ABSENT;
                        }
                        // Always owe a row that was already stale in `last` so even if the
                        // producer drops `cid` to `ABSENT` in this request, `reader_name` still
                        // enters cleanly instead of spuriously matching `ABSENT == ABSENT`.
                        force_owe_row = true;
                    }
                } else if kept_rows.contains(&NameKey(cid.of)) {
                    let moved_at = if let Some(&cached) = kept_absent_moved_cache.get(cid) {
                        cached
                    } else {
                        let stored_at = stored_cell_moved_at(stored, cid)?
                            .max(base.owed_cells.get(cid).copied())
                            .unwrap_or(Gen(0));
                        let _ = kept_absent_moved_cache.insert(*cid, stored_at);
                        stored_at
                    };
                    if moved_at > row.serial {
                        answer.owed_cells.entry(*cid).or_insert(moved_at);
                        force_owe_row = true;
                    } else {
                        *seen = ABSENT;
                    }
                } else {
                    let old = if let Some(&cached) = dropped_cell_cache.get(cid) {
                        cached
                    } else {
                        let fetched = stored_cell(stored, cid)?;
                        let _ = dropped_cell_cache.insert(*cid, fetched);
                        fetched
                    };
                    // A later move invalidated this read before projection. The producer's
                    // current digest cannot stand in for what the older reader observed.
                    let moved_at = old.map(|(_, at)| at).max(base.owed_cells.get(cid).copied());
                    if let Some(at) = moved_at.filter(|at| *at > row.serial) {
                        answer.owed_cells.entry(*cid).or_insert(at);
                        force_owe_row = true;
                    } else if let Some((dig, _)) = old.filter(|(dig, _)| *dig != ABSENT) {
                        *seen = dig;
                        if answer.owed_cells.insert(*cid, base.serial).is_none() {
                            stats.cross_boundary_owed = stats.cross_boundary_owed.checked_add(1)
                                .ok_or(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "cross_boundary_owed" })?;
                        }
                    } else {
                        *seen = ABSENT;
                    }
                }
            } else if !kept_rows.contains(&NameKey(cid.of)) {
                if *seen != ABSENT {
                    if answer.owed_cells.insert(*cid, base.serial).is_none() {
                        stats.cross_boundary_owed = stats.cross_boundary_owed.checked_add(1)
                            .ok_or(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "cross_boundary_owed" })?;
                    }
                } else if let Some(at) = base.owed_cells.get(cid).copied().filter(|at| *at > row.serial) {
                    answer.owed_cells.entry(*cid).or_insert(at);
                    force_owe_row = true;
                }
            }
        }
        if force_owe_row {
            answer.owed_tasks.entry(reader_name).or_insert_with(|| Planned {
                name: reader_name,
                phase: row.phase,
                file: row.file,
                source: row.source,
            });
        }
    }

    answer.readers = Readers::from_cap_pairs(&mut reader_pairs, alloc);
    drop(reader_pairs);
    if let Some(error) = stored.refusal() {
        return Err(error);
    }
    Ok(ProjectedBase { answer, records, causes, stats })
}

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicUsize, Ordering};
    use std::collections::BTreeMap as StdBTreeMap;
    use std::vec::Vec as StdVec;

    use blaze_drive::cells::Cell;
    use blaze_drive::key::{ABSENT, Key, Kind, Name, Tool, content_key};
    use blaze_id::ContentId;
    use blaze_own::{BTreeMap, SharedAlloc, Vec};

    use super::*;
    use crate::engine::{Buffer, Cause, Done, Edit, Engine, Everything, Made, Phase, Planned, Plant, Stage, Task, Tools};
    use crate::last_mem::{Ask, StoredPages};
    use crate::pages::{self, Kept, PagesError, Root, Sealed, VerifiedPage};
    use crate::task_table::TaskTable;

    fn alloc() -> SharedAlloc<'static> {
        blaze_own::testing::heap().shared()
    }

    fn tools() -> Tools {
        Tools([Tool(ContentId::of("project-test tool", b"v1")); blaze_drive::key::KINDS])
    }

    fn file_name(i: u32) -> Name {
        Name::new(Kind::FileItems, ContentId::of("project-test file", &i.to_le_bytes()))
    }

    fn sig_name(file_idx: u32, item_idx: u32) -> Name {
        let mut buf = [0u8; 8];
        buf[..4].copy_from_slice(&file_idx.to_le_bytes());
        buf[4..].copy_from_slice(&item_idx.to_le_bytes());
        Name::new(Kind::Signature, ContentId::of("project-test sig", &buf))
    }

    fn inline_name(idx: u32) -> Name {
        Name::new(Kind::MacroModule, ContentId::of("project-test inline", &idx.to_le_bytes()))
    }

    fn cell_tag(tag: u8) -> Cell {
        Cell([tag; 16])
    }

    fn src(tag: u32) -> ContentId {
        ContentId::of("project-test src", &tag.to_le_bytes())
    }

    fn run_engine<'a>(
        mut engine: Engine<'a, Everything, Answer<'a>>,
        alloc: SharedAlloc<'a>,
        mut work: impl FnMut(Phase, &[Task], &mut Buffer<'a>),
    ) -> crate::Finished<'a, Answer<'a>> {
        let mut buffers = [Buffer::new_in(alloc)];
        while let Some(phase) = engine.next_phase().expect("next_phase") {
            let tasks = engine.tasks();
            work(phase, tasks, &mut buffers[0]);
            engine.merge(&mut buffers).expect("merge");
        }
        engine.finish().expect("finish")
    }

    struct CountingStore<'b> {
        root: Root<'b>,
        tasks: TaskTable<'b>,
        pages: StdBTreeMap<u32, VerifiedPage<'b>>,
        content_reads: AtomicUsize,
        readers_reads: AtomicUsize,
        seen_pages: std::sync::Mutex<std::collections::BTreeSet<u32>>,
    }

    impl<'b> CountingStore<'b> {
        fn open_compact(
            encoded_root: Key,
            backing: &'b StdBTreeMap<Key, StdVec<u8>>,
            alloc: SharedAlloc<'b>,
        ) -> Self {
            let get = |k: Key| backing.get(&k).map(|b| Sealed::hashed(k, b.as_slice()));
            let sealed_root = get(encoded_root).expect("root bytes").expect("root hash");
            let root = pages::decode_root_with(sealed_root, get, alloc).expect("decode_root_with");
            let tasks = TaskTable::decode_all(&root.task_chunks, get, alloc).expect("TaskTable::decode_all");
            let mut opened = StdBTreeMap::new();
            let total_pages = root.page_count();
            for idx in 0..total_pages {
                let key = if !root.is_radix() {
                    root.pages[idx]
                } else {
                    let (shard_idx, slot_idx) = Root::shard_of(idx);
                    let sk = root.page_shards[shard_idx];
                    if sk == Key::default() {
                        Key::default()
                    } else {
                        let ss = get(sk).expect("shard").expect("shard hash");
                        let shard = pages::decode_radix_shard(ss, u32::try_from(shard_idx).expect("shard index"), root.bits, alloc).expect("shard");
                        shard.keys[slot_idx]
                    }
                };
                if key == Key::default() {
                    continue;
                }
                let sp = get(key).expect("page").expect("page hash");
                let idx = u32::try_from(idx).expect("page index");
                let vp = VerifiedPage::open(sp, idx, root.bits).expect("open page");
                opened.insert(idx, vp);
            }
            Self {
                root,
                tasks,
                pages: opened,
                content_reads: AtomicUsize::new(0),
                readers_reads: AtomicUsize::new(0),
                seen_pages: std::sync::Mutex::new(std::collections::BTreeSet::new()),
            }
        }

        fn distinct_pages_read(&self) -> usize {
            self.seen_pages.lock().expect("lock").len()
        }

        fn readers_pages_read(&self) -> usize {
            self.readers_reads.load(Ordering::Relaxed)
        }

        fn reset_counts(&self) {
            self.content_reads.store(0, Ordering::Relaxed);
            self.readers_reads.store(0, Ordering::Relaxed);
            self.seen_pages.lock().expect("lock").clear();
        }
    }

    impl StoredPages for CountingStore<'_> {
        fn page(&self, name: Name) -> Result<Option<&VerifiedPage<'_>>, PagesError> {
            self.page_for(name, Ask::Unsaid)
        }

        fn page_for(&self, name: Name, ask: Ask) -> Result<Option<&VerifiedPage<'_>>, PagesError> {
            let idx = pages::page_for_ask(name, ask, self.root.bits);
            if ask == Ask::Readers {
                self.readers_reads.fetch_add(1, Ordering::Relaxed);
            } else {
                self.content_reads.fetch_add(1, Ordering::Relaxed);
            }
            if let Some(page) = self.pages.get(&idx) {
                self.seen_pages.lock().expect("lock").insert(idx);
                Ok(Some(page))
            } else {
                Ok(None)
            }
        }

        fn task_table(&self) -> Result<Option<&TaskTable<'_>>, PagesError> {
            Ok(Some(&self.tasks))
        }

        fn finding(&self, name: Name) -> Option<u32> {
            self.root.findings.get(&name).copied()
        }

        fn visit_rows(&self, _visit: &mut dyn FnMut(Name) -> Result<(), crate::LastError>) -> Result<(), crate::LastError> {
            panic!("projection and retirement must not scan every stored row")
        }

        fn refusal(&self) -> Option<PagesError> {
            None
        }
    }

    /// Regression + equivalence test:
    /// Builds a 160-file stored compact `BEP9` answer (with standing tasks, inline `Made` records,
    /// cross-boundary reads where a kept task reads a dropped file's cell, and findings), then
    /// narrows to 4 kept files and proves:
    /// 1. `project_kept_base` + `Engine::new_in` produces the EXACT same entered tasks, causes,
    ///    and surviving cell digests as full complement-retirement `Engine::new_in`.
    /// 2. `project_kept_base` reads ONLY `O(kept_files)` pages and **ZERO `READERS` pages**
    ///    (strictly far fewer than complement retirement which reads `O(total_pages)`).
    #[test]
    fn project_kept_base_matches_full_retire_and_reads_only_kept_pages() {
        let a = alloc();
        let t = tools();
        let total_files = 160u32;
        let kept_count = 4u32;
        let dropped_dep_sig = sig_name(50, 0);
        let dropped_dep_cell = CellId { of: dropped_dep_sig, cell: cell_tag(1) };
        let shared_inline = inline_name(7);
        let shared_inline_cell = CellId { of: shared_inline, cell: cell_tag(2) };

        let mut plans: StdVec<(Name, StdVec<Planned>)> = StdVec::new();
        for f in 0..total_files {
            let fname = file_name(f);
            let mut tasks = StdVec::new();
            for item in 0..4u32 {
                tasks.push(Planned {
                    name: sig_name(f, item),
                    phase: Phase::new(Stage::Heads, 0),
                    source: src(f * 10 + item),
                    file: fname,
                });
            }
            plans.push((fname, tasks));
        }
        let edit_refs: StdVec<(Name, &[Planned])> = plans.iter().map(|(f, p)| (*f, p.as_slice())).collect();

        let cold_engine = Engine::new_in(t, Answer::new_in(a), &Edit { files: &edit_refs }, Everything, Plant::None, a)
            .expect("cold engine");
        let cold_finished = run_engine(cold_engine, a, |phase, tasks, buf| {
            for task in tasks {
                let mut defines = Vec::new_in(a);
                let mut reads = Vec::new_in(a);
                defines.push((cell_tag(1), src(1000 + u32::from(task.planned.source.0[0]))));
                // File 0 item 0 reads a cell from dropped file 50 (cross-boundary read!).
                if task.planned.name == sig_name(0, 0) {
                    reads.push((dropped_dep_cell, src(1000 + u32::from(src(500).0[0]))));
                }
                // File 1 item 0 makes and reads a shared inline `Made` record.
                if task.planned.name == sig_name(1, 0) {
                    let mut mdefs = Vec::new_in(a);
                    mdefs.push((cell_tag(2), src(9999)));
                    let m_planned = Planned {
                        name: shared_inline,
                        phase,
                        source: src(8888),
                        file: file_name(1),
                    };
                    let m_done = Done {
                        name: shared_inline,
                        key: t.key(shared_inline, &m_planned.source),
                        out: src(9999),
                        defines: mdefs,
                        reads: Vec::new_in(a),
                        findings: 0,
                        failed: false,
                    };
                    buf.made.push(Made { by: task.planned.name, planned: m_planned, done: m_done });
                    reads.push((shared_inline_cell, src(9999)));
                }
                buf.done.push(Done {
                    name: task.planned.name,
                    key: task.key,
                    out: src(2000 + u32::from(task.planned.source.0[0])),
                    defines,
                    reads,
                    findings: u32::from(task.planned.name == sig_name(2, 0)),
                    failed: false,
                });
            }
        });

        let mut cold_records = BTreeMap::new_in(a);
        for (&name, _) in cold_finished.answer.rows.iter() {
            cold_records.insert(name, content_key(&name.subject.0));
        }
        let cold_kept = Kept::after(BTreeMap::new_in(a), cold_finished.answer, &cold_finished.causes, cold_records);
        let mut encode_tasks = TaskTable::new_in(a);
        // Use `bits = 10` (1,024-page 2-level radix `BER9` root) so the test directly exercises
        // radix leaf shards and proves `pages_read_on_open` scales with `O(kept)` not `O(total_pages)`.
        let encoded = pages::encode_compact_at_bits(&cold_kept, &mut encode_tasks, 10, a).expect("encode_compact_at_bits");
        let mut backing: StdBTreeMap<Key, StdVec<u8>> = StdBTreeMap::new();
        for (k, bytes) in encoded.puts.iter() {
            backing.insert(*k, bytes.as_slice().to_vec());
        }
        let store = CountingStore::open_compact(encoded.root, &backing, a);

        // Narrow to files 0..kept_count, with file 3 edited (new source on item 0).
        let mut kept_files: StdVec<Name> = (0..kept_count).map(file_name).collect();
        kept_files.sort();
        let mut edited_file3 = plans[3].1.clone();
        edited_file3[0].source = src(777_777);

        // Path A: Full complement retirement over `CountingStore`.
        store.reset_counts();
        let mut full_edit: StdVec<(Name, &[Planned])> = StdVec::new();
        full_edit.push((file_name(3), edited_file3.as_slice()));
        for f in kept_count..total_files {
            full_edit.push((file_name(f), &[]));
        }
        let mut base_a = Answer::from_pages(&store, store.root.serial, a);
        base_a.with_findings.extend(store.root.findings.keys().copied());
        let eng_a = Engine::new_in(t, base_a, &Edit { files: &full_edit }, Everything, Plant::None, a)
            .expect("full retire engine");
        let full_pages_on_open = store.distinct_pages_read();
        let full_readers_on_open = store.readers_pages_read();
        let fin_a = run_engine(eng_a, a, |_phase, tasks, buf| {
            for task in tasks {
                let mut defines = Vec::new_in(a);
                defines.push((cell_tag(1), src(3000 + u32::from(task.planned.source.0[0]))));
                buf.done.push(Done {
                    name: task.planned.name,
                    key: task.key,
                    out: src(4000 + u32::from(task.planned.source.0[0])),
                    defines,
                    reads: Vec::new_in(a),
                    findings: 0,
                    failed: false,
                });
            }
        });

        // Path B: Active-cone `project_kept_base` + `Engine::new_in` with ONLY in-scope edited file.
        store.reset_counts();
        let mut base_b = Answer::from_pages(&store, store.root.serial, a);
        base_b.with_findings.extend(store.root.findings.keys().copied());
        let projected = project_kept_base(&store, &base_b, &kept_files, a).expect("project_kept_base");
        let proj_edit: [(Name, &[Planned]); 1] = [(file_name(3), edited_file3.as_slice())];
        let eng_b = Engine::new_in(t, projected.answer, &Edit { files: &proj_edit }, Everything, Plant::None, a)
            .expect("projected engine");
        let proj_pages_on_open = store.distinct_pages_read();
        let proj_readers_on_open = store.readers_pages_read();
        let fin_b = run_engine(eng_b, a, |_phase, tasks, buf| {
            for task in tasks {
                let mut defines = Vec::new_in(a);
                defines.push((cell_tag(1), src(3000 + u32::from(task.planned.source.0[0]))));
                buf.done.push(Done {
                    name: task.planned.name,
                    key: task.key,
                    out: src(4000 + u32::from(task.planned.source.0[0])),
                    defines,
                    reads: Vec::new_in(a),
                    findings: 0,
                    failed: false,
                });
            }
        });

        // 1. Exact behavioral equivalence: same entered tasks, causes, findings, and surviving cells!
        assert_eq!(fin_a.entered.as_slice(), fin_b.entered.as_slice(), "entered tasks must match");
        assert_eq!(fin_a.causes.as_slice(), fin_b.causes.as_slice(), "entered causes must match");
        assert_eq!(
            fin_a.answer.with_findings.iter().copied().collect::<StdVec<_>>(),
            fin_b.answer.with_findings.iter().copied().collect::<StdVec<_>>(),
            "surviving findings must match"
        );
        for f in 0..kept_count {
            for item in 0..4u32 {
                let cid = CellId { of: sig_name(f, item), cell: cell_tag(1) };
                assert_eq!(
                    fin_a.answer.cell(&cid),
                    fin_b.answer.cell(&cid),
                    "surviving cell digest mismatch for ({f}, {item})"
                );
            }
        }
        assert_eq!(
            fin_a.answer.cell(&shared_inline_cell),
            fin_b.answer.cell(&shared_inline_cell),
            "surviving inline cell digest must match"
        );
        assert_eq!(fin_b.answer.cell(&dropped_dep_cell), ABSENT, "dropped cell must be ABSENT");
        // Cross-boundary reader `sig_name(0, 0)` MUST wake with `Cause::ReadMoved { now: ABSENT }`,
        // edited task `sig_name(3, 0)` MUST wake with `Cause::KeyMoved`, and standing tasks MUST NOT enter!
        assert!(
            fin_b.causes.iter().any(|e| e.name == sig_name(0, 0) && matches!(e.cause, Cause::ReadMoved { read, now, .. } if read == dropped_dep_cell && now == ABSENT)),
            "cross-boundary reader must enter with ReadMoved -> ABSENT: {:?}",
            fin_b.causes
        );
        assert!(
            fin_b.causes.iter().any(|e| e.name == sig_name(3, 0) && e.cause == Cause::KeyMoved),
            "edited task must enter with KeyMoved"
        );
        // Surviving inline `Made` record and standing finding on `sig_name(2, 0)` must both be preserved.
        assert!(fin_b.answer.rows.contains_key(&shared_inline), "surviving inline record preserved");
        assert!(fin_b.answer.with_findings.contains(&sig_name(2, 0)), "kept finding preserved");
        assert!(projected.records.contains_key(&sig_name(2, 0)), "standing record key preserved");
        assert!(projected.causes.contains_key(&sig_name(2, 0)), "standing cause preserved");
        assert_eq!(projected.stats.cross_boundary_owed, 1, "exactly 1 cross-boundary cell owed");

        // 2. Silicon-floor page-read invariant: ZERO `READERS` pages read and O(kept) total pages!
        assert_eq!(proj_readers_on_open, 0, "project_kept_base must read ZERO READERS pages");
        assert!(
            full_readers_on_open > 0,
            "control: complement retirement touched READERS pages ({full_readers_on_open})"
        );
        assert!(
            proj_pages_on_open.saturating_mul(4) < full_pages_on_open,
            "projected pages ({proj_pages_on_open}) must be O(kept) << full-retire O(total_pages) ({full_pages_on_open})"
        );

        // The generation-only row cannot prove what it saw for an owed cell.
        base_b.owed_cells.insert(shared_inline_cell, store.root.serial);
        let pending = project_kept_base(&store, &base_b, &kept_files, a).expect("project with debt");
        assert!(pending.answer.owed_tasks.contains_key(&sig_name(1, 0)));

        // A fresh projection must not hide an earlier failed worker lookup.
        base_b.invalid_page.store(true, Ordering::Release);
        assert!(matches!(project_kept_base(&store, &base_b, &kept_files, a), Err(PagesError::Total { .. })));
    }

    /// Removing the owner deletes one edge per inline row. Each orphan in turn drops
    /// a read of the same absent selector, exercising both sides of a retirement wave.
    #[test]
    fn retire_orphans_batches_seals() {
        let a = alloc();
        let t = tools();
        let owner_file = file_name(1);
        let owner_sig = sig_name(1, 0);
        let orphan_count = 50_000u32;
        let orphan_len = usize::try_from(orphan_count).expect("orphan count");
        let selector = CellId { of: owner_sig, cell: cell_tag(4) };
        let defined = cell_tag(3);

        let initial_plan = [Planned {
            name: owner_sig,
            phase: Phase::new(Stage::Heads, 0),
            source: src(1),
            file: owner_file,
        }];
        let eng1 = Engine::new_in(t, Answer::new_in(a), &Edit { files: &[(owner_file, &initial_plan)] }, Everything, Plant::None, a)
            .expect("eng1");
        let fin1 = run_engine(eng1, a, |phase, tasks, buf| {
            for task in tasks {
                let mut reads = Vec::with_capacity_in(orphan_len, a);
                for i in 0..orphan_count {
                    let m_name = inline_name(i);
                    let digest = src(5000 + i);
                    let m_planned = Planned {
                        name: m_name,
                        phase,
                        source: src(6000 + i),
                        file: owner_file,
                    };
                    let m_done = Done {
                        name: m_name,
                        key: t.key(m_name, &m_planned.source),
                        out: digest,
                        defines: Vec::from_slice_in(&[(defined, digest)], a),
                        reads: Vec::from_slice_in(&[(selector, ABSENT)], a),
                        findings: 0,
                        failed: false,
                    };
                    buf.made.push(Made { by: task.planned.name, planned: m_planned, done: m_done });
                    reads.push((CellId { of: m_name, cell: defined }, digest));
                }
                buf.done.push(Done {
                    name: task.planned.name,
                    key: task.key,
                    out: src(9000),
                    defines: Vec::new_in(a),
                    reads,
                    findings: 0,
                    failed: false,
                });
            }
        });

        let edges = 2 * u64::from(orphan_count);
        assert_eq!(u64::try_from(fin1.answer.readers.edges()).expect("edge count"), edges);
        let readers = fin1.answer.readers.get(&selector).expect("shared selector");
        assert_eq!(readers.len(), orphan_len);
        assert!(readers.windows(2).all(|pair| pair[0] < pair[1]));

        // Retiring the owner must leave no row or reader edge behind.
        let eng2 = Engine::new_in(t, fin1.answer, &Edit { files: &[(owner_file, &[])] }, Everything, Plant::None, a)
            .expect("eng2");
        let fin2 = run_engine(eng2, a, |_phase, _tasks, _buf| {});

        assert!(fin2.answer.rows.is_empty());
        assert!(fin2.answer.readers.is_empty());
        assert_eq!(fin2.answer.readers.edges(), 0);
        assert_eq!(fin2.report.retired, 1 + orphan_count, "exact retired count");
        for cost in [fin1.report.index, fin2.report.index] {
            assert_eq!(cost.writes, edges);
            assert_eq!(cost.edges, edges);
            // Includes the name and cell intern tables for 50,000 distinct definers.
            assert!(cost.bytes <= 128 * edges, "reader index grew past its linear budget: {cost:?}");
            assert!(cost.seals <= 8, "expected at most four chunks per batch: {cost:?}");
        }
    }
}
