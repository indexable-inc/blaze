//! Wave-0 speculative parallel source + ZIR outline pre-pass and Kahn forward-wake
//! critical-path scheduler for `Stage::Names` (Rule 100 `pipeline-dont-barrier`: `Max`, never `Sum`).
//!
//! 1. **Wave-0 Parallel All-Crate Pre-Pass (`PreparsedOutlines`, `preparse_world_outlines`):**
//!    Lexing, parsing, and raw ZIR `Outline` extraction have zero crate-dependency edges. At
//!    $t = 0$ of `Stage::Names` on cold/multi-crate builds, all uncached crates' packs are opened
//!    in parallel, their `.rs` files are discovered and sorted LPT heaviest-first, and every
//!    core reads and outlines them concurrently into a lock-free-read [`blaze_core::SharedMap`]
//!    keyed by `(ContentId(text), Edition, Extensions)` (Rule 21 content-addressed, item-relative,
//!    and worker-order invariant). When each crate's `Names` task later wakes, its source texts
//!    and parsed ZIR outlines are already warm in memory.
//! 2. **Kahn Forward-Wake Priority Scheduler (`KahnScheduler`):**
//!    Pure sans-IO core tracking atomic `remaining_deps[node]` and flat CSR `dependents[node]`
//!    with Graham/Hu Critical-Path + LPT source-bytes priority (`critical_height(u) = work(u) +
//!    max_{v in dependents[u]} critical_height(v)`). The exact millisecond a dependency finishes,
//!    its direct dependents decrement `remaining_deps` and wake immediately into the `Heap4`
//!    worklist — zero fixed-wavefront barriers waiting on slow siblings.

use core::convert::Infallible;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::alloc::Global;

use blaze_core::SharedMap;
use blaze_fetch::Mode;
use blaze_own::{Alloc, Arc, SharedAlloc, Vec};
use blaze_scope::resolve::SharedOutline;
use blaze_surface::Edition;
use blaze_zir::Extensions;
use blaze_zir::file_items::Outline;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::{Bytes, Frame, Tag};
use bstd::task::Class;

use crate::engine_tasks::Outlined;
use crate::job_texts::SyncPacks;

pub(crate) use blaze_driver::outline_schedule::{
    KahnScheduler, NamesParallelStats, OutlineCacheKey, PreparseStats,
};

/// Bounded ceiling on pre-parsed files cached in one `Names` stage (Rule 18).
pub(crate) const MAX_PREPARSE_FILES: usize = 16_384;

/// Bounded ceiling on total UTF-8 source bytes pre-parsed in one `Names` stage (Rule 18).
const MAX_PREPARSE_SOURCE_BYTES: u64 = 256 << 20;

/// Bounded ceiling on any single file pre-parsed in Wave-0 (Rule 18).
const MAX_SINGLE_PREPARSE_BYTES: u64 = 16 << 20;

struct PreparsedOutlinesInner {
    entries: SharedMap<OutlineCacheKey, SharedOutline<'static>, SharedAlloc<'static>>,
    preparsed_files: AtomicU64,
    preparsed_bytes: AtomicU64,
    preparse_ns: AtomicU64,
    hits: AtomicU64,
    misses: AtomicU64,
}

/// Stage-scoped, lock-free-read concurrent cache of pre-parsed ZIR [`SharedOutline`]s, shared
/// across all `Names` workers via `Arc` and freed in bulk when `Stage::Names` finishes (Rule 70).
pub(crate) struct PreparsedOutlines(Arc<PreparsedOutlinesInner, SharedAlloc<'static>>);

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<PreparsedOutlines>();
};

impl PreparsedOutlines {
    pub(crate) fn new(heap: SharedAlloc<'static>) -> Self {
        Self(Arc::new_in(
            PreparsedOutlinesInner {
                entries: SharedMap::new_in("engine.names: wave-0 preparsed outlines", heap),
                preparsed_files: AtomicU64::new(0),
                preparsed_bytes: AtomicU64::new(0),
                preparse_ns: AtomicU64::new(0),
                hits: AtomicU64::new(0),
                misses: AtomicU64::new(0),
            },
            heap,
        ))
    }

    #[inline]
    pub(crate) fn share(&self) -> Self {
        Self(Arc::clone(&self.0))
    }

    /// Lock-free lookup of a pre-parsed outline, copying its immutable columns into `alloc`.
    #[cfg(test)]
    pub(crate) fn get_into<'a>(
        &self,
        text: &str,
        edition: Edition,
        defaults: Extensions,
        alloc: Alloc<'a>,
    ) -> Option<Outline<'a>> {
        let key = OutlineCacheKey::of(text, edition, defaults);
        let pin = self.0.entries.pin();
        if let Some(cached) = pin.get(&key) {
            self.0.hits.fetch_add(1, Ordering::Relaxed);
            Some(cached.copy_into(alloc))
        } else {
            self.0.misses.fetch_add(1, Ordering::Relaxed);
            None
        }
    }

    /// Lock-free lookup by precomputed [`OutlineCacheKey`], copying into `alloc`.
    pub(crate) fn get_key_into<'a>(&self, key: &OutlineCacheKey, alloc: Alloc<'a>) -> Option<Outline<'a>> {
        let pin = self.0.entries.pin();
        if let Some(cached) = pin.get(key) {
            self.0.hits.fetch_add(1, Ordering::Relaxed);
            Some(cached.copy_into(alloc))
        } else {
            self.0.misses.fetch_add(1, Ordering::Relaxed);
            None
        }
    }

    /// Inserts a parsed [`SharedOutline`] under `key` if absent and under [`MAX_PREPARSE_FILES`].
    /// Returns `true` only when this call inserted a fresh entry (preventing double-counting on
    /// concurrent races over identical content).
    pub(crate) fn insert_key(&self, key: OutlineCacheKey, outline: SharedOutline<'static>) -> bool {
        let pin = self.0.entries.pin();
        pin.insert_if_under_cap(key, outline, MAX_PREPARSE_FILES).is_ok()
    }

    /// True if `key` is already cached.
    pub(crate) fn contains_key(&self, key: &OutlineCacheKey) -> bool {
        self.0.entries.pin().contains_key(key)
    }

    /// Snapshot of pre-pass and hit/miss counters.
    pub(crate) fn stats(&self) -> PreparseStats {
        PreparseStats {
            preparsed_files: self.0.preparsed_files.load(Ordering::Relaxed),
            preparsed_bytes: self.0.preparsed_bytes.load(Ordering::Relaxed),
            preparse_ns: self.0.preparse_ns.load(Ordering::Relaxed),
            hits: self.0.hits.load(Ordering::Relaxed),
            misses: self.0.misses.load(Ordering::Relaxed),
        }
    }

    fn record_preparse(&self, files: u64, bytes: u64, elapsed_ns: u64) {
        self.0.preparsed_files.fetch_add(files, Ordering::Relaxed);
        self.0.preparsed_bytes.fetch_add(bytes, Ordering::Relaxed);
        self.0.preparse_ns.fetch_add(elapsed_ns, Ordering::Relaxed);
    }
}

/// Splits a world source path (`/<tree>/<inner>`) into `(tree_index, inner_path)`.
#[inline]
fn split_tree_path(path: &str) -> Option<(usize, &str)> {
    let rest = path.strip_prefix('/')?;
    let (tree_str, inner) = rest.split_once('/')?;
    let tree = tree_str.parse::<usize>().ok()?;
    Some((tree, inner))
}

/// Parent directory prefix of `inner` (including trailing `'/'`, or `""` for root-level files).
#[inline]
fn dir_prefix(inner: &str) -> &str {
    match inner.rfind('/') {
        Some(slash) => &inner[..=slash],
        None => "",
    }
}

#[derive(Clone, Copy)]
struct CrateTarget<'a> {
    crate_idx: usize,
    tree: usize,
    root_inner: &'a str,
    root_dir: &'a str,
    edition: Edition,
    defaults: Extensions,
}

struct PreparseWorkItem {
    tree: usize,
    path: blaze_own::String<SharedAlloc<'static>>,
    raw_len: u64,
    edition: Edition,
    defaults: Extensions,
}

#[expect(clippy::too_many_arguments, reason = "pack discovery worker helper")]
fn discover_one_tree(
    worker_cx: &Cx,
    tree: usize,
    packs: SyncPacks<'_>,
    pack_targets_slice: &[CrateTarget<'_>],
    scratch: &Frame,
    heap: SharedAlloc<'static>,
    local_work: &mut Vec<PreparseWorkItem, Global>,
    local_bytes: &mut Vec<(usize, u64), Global>,
) {
    let view = match packs {
        SyncPacks::Open(views) => views.get(tree.checked_sub(1).unwrap_or(usize::MAX)).copied(),
        SyncPacks::SyncLazy(lazy, fs) => lazy.tree(worker_cx, fs, scratch, tree),
    };
    let Some(view) = view else { return };
    let lo = pack_targets_slice.partition_point(|t| t.tree < tree);
    let Some(tail) = pack_targets_slice.get(lo..) else { return };
    let Some(targets) = tail.get(..tail.partition_point(|t| t.tree == tree)) else { return };
    for entry in view.entries() {
        if entry.mode == Mode::Submodule || !edition::is_source_path(entry.path) || entry.raw_len > MAX_SINGLE_PREPARSE_BYTES {
            continue;
        }
        for target in targets {
            if entry.path == target.root_inner
                || (!target.root_dir.is_empty() && entry.path.starts_with(target.root_dir))
                || (target.root_dir.is_empty() && !entry.path.contains('/'))
            {
                local_bytes.push((target.crate_idx, entry.raw_len));
                local_work.push(PreparseWorkItem {
                    tree,
                    path: blaze_own::String::from_str_in(entry.path, heap),
                    raw_len: entry.raw_len,
                    edition: target.edition,
                    defaults: edition::default_extensions_for_path(entry.path, target.defaults),
                });
            }
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "wave-0 outline worker helper")]
fn parse_one_work_item(
    worker_cx: &Cx,
    item: &PreparseWorkItem,
    packs: SyncPacks<'_>,
    corrected: &[(u32, &str, &str)],
    root: &Dir<ReadWrite>,
    scratch: &Frame,
    cache: &PreparsedOutlines,
    heap: SharedAlloc<'static>,
    parsed_files: &AtomicU64,
    parsed_bytes: &AtomicU64,
) {
    let inner = item.path.as_str();
    let corrected_text = corrected
        .iter()
        .find(|(t, p, _)| usize::try_from(*t).ok() == Some(item.tree) && *p == inner)
        .map(|(_, _, text)| *text);
    let text_opt: Option<&str> = if let Some(text) = corrected_text {
        Some(text)
    } else if item.tree == 0 {
        match packs {
            SyncPacks::SyncLazy(lazy, _) => lazy
                .read_checkout(worker_cx, root, inner)
                .ok()
                .and_then(|(_, entry)| entry.as_str()),
            SyncPacks::Open(_) => {
                if crate::sweep::split_above(inner).is_none()
                    && inner.split('/').any(|part| part == ".." || part == ".")
                {
                    None
                } else {
                    let mut bytes = Bytes::new_in(scratch, "names wave-0 checkout preparse");
                    if crate::sweep::read_checkout_file(worker_cx, root, inner, &mut bytes).is_ok() {
                        let held = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(bytes, scratch));
                        core::str::from_utf8(held.as_slice()).ok()
                    } else {
                        None
                    }
                }
            }
        }
    } else {
        match packs {
            SyncPacks::SyncLazy(lazy, fs) => lazy.read_str(worker_cx, fs, scratch, item.tree, inner),
            SyncPacks::Open(views) => views
                .get(item.tree.checked_sub(1).unwrap_or(usize::MAX))
                .and_then(|view| view.read_str_slice(inner, scratch).ok().flatten()),
        }
    };
    let Some(text) = text_opt else { return };
    let text_len = u64::try_from(text.len()).unwrap_or(u64::MAX);
    if text_len > MAX_SINGLE_PREPARSE_BYTES {
        return;
    }
    // Atomically reserve against the actual parsed-byte ceiling (Rule 18).
    let reserved = parsed_bytes
        .fetch_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
            let next = cur.checked_add(text_len)?;
            (next <= MAX_PREPARSE_SOURCE_BYTES).then_some(next)
        })
        .is_ok();
    if !reserved {
        return;
    }
    let key = OutlineCacheKey::of(text, item.edition, item.defaults);
    if cache.contains_key(&key) {
        parsed_bytes.fetch_sub(text_len, Ordering::AcqRel);
        return;
    }
    let outlined = SharedOutline::parse_with_defaults(text, item.edition, item.defaults, heap);
    if cache.insert_key(key, outlined) {
        parsed_files.fetch_add(1, Ordering::Relaxed);
    } else {
        parsed_bytes.fetch_sub(text_len, Ordering::AcqRel);
    }
}

/// Output of the Wave-0 parallel all-crate pre-pass: per-crate discovered source byte weights
/// (feeding Graham/Hu Critical-Path + LPT priority scheduling) plus pre-pass telemetry.
pub(crate) struct PreparseOutcome {
    /// Total discovered `.rs` source bytes per crate index (`0..crates.len()`).
    pub(crate) crate_source_bytes: Vec<u64, Global>,
    pub(crate) stats: PreparseStats,
}

/// Wave-0 speculative parallel source + ZIR outline pre-pass across all `target_crates` at $t = 0$.
///
/// Opens source packs in parallel across all workers, enumerates `.rs` files per crate, sums
/// per-crate LPT source bytes, sorts files LPT heaviest-first, and parses ZIR [`SharedOutline`]s
/// concurrently into `cache` (content-keyed by `(ContentId, Edition, Extensions)`).
#[expect(clippy::too_many_arguments, reason = "Wave-0 pre-pass handles, each explicitly named")]
pub(crate) fn preparse_world_outlines(
    cx: &Cx,
    crates: &[blaze_world::Crate<'_>],
    target_crates: &[usize],
    packs: SyncPacks<'_>,
    corrected: &[(u32, &str, &str)],
    root: &Dir<ReadWrite>,
    outlined: &[Outlined<'_>],
    workers: core::num::NonZeroU32,
    clock: &Clock,
    cache: &PreparsedOutlines,
    heap: SharedAlloc<'static>,
) -> Result<PreparseOutcome, crate::CliError> {
    let mut crate_source_bytes = Vec::from_elem_in(0u64, crates.len(), Global);
    if target_crates.is_empty() || crates.is_empty() {
        return Ok(PreparseOutcome { crate_source_bytes, stats: cache.stats() });
    }
    let span = cx.span("engine: names wave-0 parallel outline pre-pass");
    let started = clock.now();
    let par_workers = usize::try_from(workers.get().min(span.workers())).unwrap_or(1);

    // 1. Collect crate targets and group pack trees for parallel pack open + entry discovery.
    let mut pack_targets: Vec<CrateTarget<'_>, Global> = Vec::with_capacity_in(target_crates.len(), Global);
    let mut checkout_targets: Vec<CrateTarget<'_>, Global> = Vec::new_in(Global);
    let mut unique_trees: Vec<usize, Global> = Vec::new_in(Global);
    for &at in target_crates {
        let Some(krate) = crates.get(at) else { continue };
        let Some((tree, root_inner)) = split_tree_path(krate.input.root) else { continue };
        let target = CrateTarget {
            crate_idx: at,
            tree,
            root_inner,
            root_dir: dir_prefix(root_inner),
            edition: krate.input.edition,
            defaults: edition::default_extensions_for_path(
                krate.input.root,
                krate.input.implicit.std.default_extensions(),
            ),
        };
        if tree == 0 {
            checkout_targets.push(target);
        } else {
            pack_targets.push(target);
            unique_trees.push(tree);
        }
    }
    unique_trees.sort_unstable();
    unique_trees.dedup();
    pack_targets.sort_unstable_by_key(|t| (t.tree, t.crate_idx));

    // 2. Phase 0a: Open packs and discover `.rs` entries in parallel across all workers
    //    (zero serial pack-open loop: `Max`, never `Sum`).
    let mut work: Vec<PreparseWorkItem, Global> = Vec::new_in(Global);
    if !unique_trees.is_empty() {
        let trees_slice = unique_trees.as_slice();
        let pack_targets_slice = pack_targets.as_slice();
        let next_tree = AtomicUsize::new(0);
        let next_tree_ref = &next_tree;

        if par_workers > 1 && trees_slice.len() > 1 {
            let scope = span.scope();
            scope.narrow_workers(workers, Class::Foreground);
            let helpers = par_workers.saturating_sub(1).min(trees_slice.len().saturating_sub(1));
            let mut jobs = Vec::with_capacity_in(helpers, Global);
            for _ in 0..helpers {
                jobs.push(scope.may_overlap("names: wave-0 discover pack outlines", 1 << 20, move |worker_cx: &Cx| {
                    let mut local_work = Vec::new_in(Global);
                    let mut local_bytes = Vec::new_in(Global);
                    let mut scratch = Frame::new(Tag::Nameres).ok();
                    loop {
                        let idx = next_tree_ref.fetch_add(1, Ordering::Relaxed);
                        let Some(&tree) = trees_slice.get(idx) else { break };
                        let frame_ref = scratch.as_ref().unwrap_or_else(|| worker_cx.frame());
                        discover_one_tree(worker_cx, tree, packs, pack_targets_slice, frame_ref, heap, &mut local_work, &mut local_bytes);
                        if let Some(frame) = scratch.as_mut() {
                            frame.reset();
                        }
                    }
                    Ok::<_, Infallible>((local_work, local_bytes))
                }));
            }
            let mut caller_bytes = Vec::new_in(Global);
            let mut caller_scratch = Frame::new(Tag::Nameres).ok();
            loop {
                let idx = next_tree_ref.fetch_add(1, Ordering::Relaxed);
                let Some(&tree) = trees_slice.get(idx) else { break };
                let frame_ref = caller_scratch.as_ref().unwrap_or_else(|| span.frame());
                discover_one_tree(&span, tree, packs, pack_targets_slice, frame_ref, heap, &mut work, &mut caller_bytes);
                if let Some(frame) = caller_scratch.as_mut() {
                    frame.reset();
                }
            }
            for (crate_idx, bytes) in caller_bytes {
                if let Some(slot) = crate_source_bytes.get_mut(crate_idx) {
                    *slot = slot.saturating_add(bytes);
                }
            }
            let mut joined = Ok(());
            for job in jobs {
                let result = job.join(&span).map(|(local_work, local_bytes)| {
                    for item in local_work {
                        work.push(item);
                    }
                    for (crate_idx, bytes) in local_bytes {
                        if let Some(slot) = crate_source_bytes.get_mut(crate_idx) {
                            *slot = slot.saturating_add(bytes);
                        }
                    }
                });
                joined = crate::engine_names::join_stop(joined, result.map_err(crate::CliError::Pool));
            }
            crate::engine_names::join_stop(joined, scope.join(&span).map_err(crate::CliError::Pool))?;
        } else {
            let mut local_bytes = Vec::new_in(Global);
            let mut scratch = Frame::new(Tag::Nameres).ok();
            for &tree in trees_slice {
                let frame_ref = scratch.as_ref().unwrap_or_else(|| span.frame());
                discover_one_tree(&span, tree, packs, pack_targets_slice, frame_ref, heap, &mut work, &mut local_bytes);
                if let Some(frame) = scratch.as_mut() {
                    frame.reset();
                }
            }
            for (crate_idx, bytes) in local_bytes {
                if let Some(slot) = crate_source_bytes.get_mut(crate_idx) {
                    *slot = slot.saturating_add(bytes);
                }
            }
        }
    }

    // Also include checkout crate roots + outlined member `.rs` files in Wave-0.
    for target in checkout_targets.iter() {
        work.push(PreparseWorkItem {
            tree: 0,
            path: blaze_own::String::from_str_in(target.root_inner, heap),
            raw_len: 4096,
            edition: target.edition,
            defaults: target.defaults,
        });
        if let Some(slot) = crate_source_bytes.get_mut(target.crate_idx) {
            *slot = slot.saturating_add(4096);
        }
        if !target.root_dir.is_empty() {
            for one in outlined {
                if crate::data_include::is_data(one.edition) {
                    continue;
                }
                let Ok(path_str) = core::str::from_utf8(one.path.as_slice()) else { continue };
                if edition::is_source_path(path_str) && path_str.starts_with(target.root_dir) {
                    let est = one
                        .made
                        .as_ref()
                        .ok()
                        .and_then(|rec| rec.payload_bytes().ok())
                        .map_or(2048, |b| u64::try_from(b.len()).unwrap_or(u64::MAX));
                    if let Some(slot) = crate_source_bytes.get_mut(target.crate_idx) {
                        *slot = slot.saturating_add(est);
                    }
                    work.push(PreparseWorkItem {
                        tree: 0,
                        path: blaze_own::String::from_str_in(path_str, heap),
                        raw_len: est,
                        edition: target.edition,
                        defaults: edition::default_extensions_for_path(path_str, target.defaults),
                    });
                }
            }
        }
    }

    // Deduplicate identical `(tree, path, edition, defaults)` entries, then sort LPT heaviest-first
    // so giant files start on the very first worker slot (Rule 100).
    work.sort_unstable_by(|a, b| {
        a.tree
            .cmp(&b.tree)
            .then_with(|| a.path.as_str().cmp(b.path.as_str()))
            .then_with(|| a.edition.cmp(&b.edition))
            .then_with(|| a.defaults.cmp(&b.defaults))
    });
    work.dedup_by(|a, b| {
        a.tree == b.tree
            && a.path.as_str() == b.path.as_str()
            && a.edition == b.edition
            && a.defaults == b.defaults
    });
    work.sort_unstable_by(|a, b| {
        b.raw_len
            .cmp(&a.raw_len)
            .then_with(|| a.tree.cmp(&b.tree))
            .then_with(|| a.path.as_str().cmp(b.path.as_str()))
    });

    // Enforce bounded file and source-byte ceilings (Rule 18).
    let mut capped_len = 0usize;
    let mut acc_bytes = 0u64;
    for item in work.iter() {
        if capped_len >= MAX_PREPARSE_FILES || acc_bytes.saturating_add(item.raw_len) > MAX_PREPARSE_SOURCE_BYTES {
            break;
        }
        acc_bytes = acc_bytes.saturating_add(item.raw_len);
        capped_len = capped_len.saturating_add(1);
    }
    work.truncate(capped_len);

    // 3. Phase 0b: Parallel read + ZIR outline across all workers with atomic work-stealing.
    let parsed_files = AtomicU64::new(0);
    let parsed_bytes = AtomicU64::new(0);
    let work_slice = work.as_slice();
    let next_item = AtomicUsize::new(0);
    let next_item_ref = &next_item;
    let parsed_files_ref = &parsed_files;
    let parsed_bytes_ref = &parsed_bytes;

    if !work_slice.is_empty() {
        if par_workers > 1 && work_slice.len() > 1 {
            let scope = span.scope();
            scope.narrow_workers(workers, Class::Foreground);
            let helpers = par_workers.saturating_sub(1).min(work_slice.len().saturating_sub(1));
            let mut jobs = Vec::with_capacity_in(helpers, Global);
            // A stolen checkout read must see the same virtual files as the caller.
            let checkout = crate::source_tree::CheckoutBinding::capture();
            for _ in 0..helpers {
                let worker_checkout = checkout.clone();
                // The lazy checkout cache reads a whole file into worker_cx.frame(), separate
                // from parser scratch. A short frame caches the read failure for later stages.
                jobs.push(scope.may_overlap("names: wave-0 preparse outline", bstd::mem::TASK_FRAME, move |worker_cx: &Cx| {
                    let _checkout = worker_checkout.enter();
                    let mut scratch = Frame::new(Tag::Nameres).ok();
                    loop {
                        let idx = next_item_ref.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = work_slice.get(idx) else { break };
                        let frame_ref = scratch.as_ref().unwrap_or_else(|| worker_cx.frame());
                        parse_one_work_item(worker_cx, item, packs, corrected, root, frame_ref, cache, heap, parsed_files_ref, parsed_bytes_ref);
                        if let Some(frame) = scratch.as_mut() {
                            frame.reset();
                        }
                    }
                    Ok::<_, Infallible>(())
                }));
            }
            let mut caller_scratch = Frame::new(Tag::Nameres).ok();
            loop {
                let idx = next_item_ref.fetch_add(1, Ordering::Relaxed);
                let Some(item) = work_slice.get(idx) else { break };
                let frame_ref = caller_scratch.as_ref().unwrap_or_else(|| span.frame());
                parse_one_work_item(&span, item, packs, corrected, root, frame_ref, cache, heap, parsed_files_ref, parsed_bytes_ref);
                if let Some(frame) = caller_scratch.as_mut() {
                    frame.reset();
                }
            }
            let mut joined = Ok(());
            for job in jobs {
                joined = crate::engine_names::join_stop(joined, job.join(&span).map_err(crate::CliError::Pool));
            }
            crate::engine_names::join_stop(joined, scope.join(&span).map_err(crate::CliError::Pool))?;
        } else {
            let mut scratch = Frame::new(Tag::Nameres).ok();
            for item in work_slice {
                let frame_ref = scratch.as_ref().unwrap_or_else(|| span.frame());
                parse_one_work_item(&span, item, packs, corrected, root, frame_ref, cache, heap, parsed_files_ref, parsed_bytes_ref);
                if let Some(frame) = scratch.as_mut() {
                    frame.reset();
                }
            }
        }
    }

    let elapsed_ns = clock.now().since(started).map_or(0, crate::engine_times::ns);
    cache.record_preparse(
        parsed_files.load(Ordering::Relaxed),
        parsed_bytes.load(Ordering::Relaxed),
        elapsed_ns,
    );
    Ok(PreparseOutcome { crate_source_bytes, stats: cache.stats() })
}

/// Computes exact bottom-up Graham/Hu Critical-Path + LPT weights (`critical_height[u] = work[u] +
/// max_{v in dependents[u]} critical_height[v]`) over a precomputed [`super::NamesDag`] using
/// actual discovered per-crate source bytes from Wave-0.
pub(crate) fn reweight_critical_heights<'mem>(
    dag: &super::NamesDag,
    crate_source_bytes: &[u64],
    alloc: Alloc<'mem>,
) -> Vec<u64, Alloc<'mem>> {
    blaze_driver::outline_schedule::reweight_critical_heights(
        dag.len(), dag.topo(), |node| dag.dependents_of(node), crate_source_bytes, alloc,
    )
}
