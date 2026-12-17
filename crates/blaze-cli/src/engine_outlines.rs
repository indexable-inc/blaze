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

use core::cmp::Ordering as CmpOrdering;
use core::convert::Infallible;
use core::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::alloc::Global;

use blaze_core::SharedMap;
use blaze_fetch::Mode;
use blaze_ids::ContentId;
use blaze_own::{Alloc, Arc, Heap4, SharedAlloc, Vec};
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

/// Content-addressed domain for Wave-0 pre-parsed outline cache keys (Rule 21).
const OUTLINE_KEY_DOMAIN: &str = "blaze-cli engine-names preparsed outline 1";

/// Bounded ceiling on pre-parsed files cached in one `Names` stage (Rule 18).
pub(crate) const MAX_PREPARSE_FILES: usize = 16_384;

/// Bounded ceiling on total UTF-8 source bytes pre-parsed in one `Names` stage (Rule 18).
const MAX_PREPARSE_SOURCE_BYTES: u64 = 256 << 20;

/// Bounded ceiling on any single file pre-parsed in Wave-0 (Rule 18).
const MAX_SINGLE_PREPARSE_BYTES: u64 = 16 << 20;

/// Pure content-addressed key for a pre-parsed ZIR [`Outline`]: completely independent of crate
/// index, file path, discovery order, or worker schedule (Rule 21, Rule 25).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct OutlineCacheKey {
    pub(crate) text_digest: ContentId,
    pub(crate) edition: Edition,
    pub(crate) defaults: Extensions,
}

impl OutlineCacheKey {
    #[inline]
    pub(crate) fn of(text: &str, edition: Edition, defaults: Extensions) -> Self {
        Self {
            text_digest: ContentId::of(OUTLINE_KEY_DOMAIN, text.as_bytes()),
            edition,
            defaults,
        }
    }
}

/// Telemetry snapshot for the Wave-0 outline pre-pass and cache reuse.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct PreparseStats {
    pub(crate) preparsed_files: u64,
    pub(crate) preparsed_bytes: u64,
    pub(crate) preparse_ns: u64,
    pub(crate) hits: u64,
    pub(crate) misses: u64,
}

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

// =================================================================================================
// Graham/Hu Critical-Path + LPT Priority & Pure Sans-IO Kahn Forward-Wake DAG Scheduler
// =================================================================================================

/// Graham/Hu Critical-Path + LPT scheduling priority for one DAG node.
///
/// Ordered for `Heap4` (min-heap) so highest `critical_height` pops FIRST, breaking ties by
/// longest remaining `chain_height`, then highest own LPT `work`, then lowest node `id` (Rule 25).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct KahnPriority {
    /// Bottom-up critical-path weight: `work(u) + max_{v in dependents(u)} critical_height(v)`.
    pub(crate) critical_height: u64,
    /// Bottom-up longest remaining chain length (in nodes): `1 + max_{v in dependents(u)} chain_height(v)`.
    pub(crate) chain_height: u32,
    /// Node's own LPT work estimate (e.g. KiB of source bytes + fanout boost, `>= 1`).
    pub(crate) work: u64,
    /// Dense node index (deterministic tie-breaker).
    pub(crate) id: u32,
}

impl PartialOrd for KahnPriority {
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}

impl Ord for KahnPriority {
    fn cmp(&self, other: &Self) -> CmpOrdering {
        // `Heap4` is a min-heap: pop largest `critical_height` first, then deepest `chain_height`,
        // then largest own `work`, then smallest `id` (100% deterministic, Rule 25).
        other
            .critical_height
            .cmp(&self.critical_height)
            .then_with(|| other.chain_height.cmp(&self.chain_height))
            .then_with(|| other.work.cmp(&self.work))
            .then_with(|| self.id.cmp(&other.id))
    }
}

/// Parallelism and Wave-0 pre-pass metrics recorded for `Stage::Names` (profile/stats).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) struct NamesParallelStats {
    pub(crate) names_parallel_preparse_ns: u64,
    pub(crate) preparsed_files: u64,
    pub(crate) preparsed_bytes: u64,
    pub(crate) outline_cache_hits: u64,
    pub(crate) outline_cache_misses: u64,
    pub(crate) names_max_in_flight: u32,
    pub(crate) completed_tasks: u64,
    pub(crate) total_busy_ns: u64,
    pub(crate) min_start_ns: u64,
    pub(crate) max_end_ns: u64,
    #[cfg(test)]
    pub(crate) names_avg_parallelism: f64,
}

impl NamesParallelStats {
    /// Updates live concurrency & timing spans when a `Names` worker completes.
    pub(crate) fn record_task(&mut self, start_ns: u64, end_ns: u64) {
        let dur = end_ns.saturating_sub(start_ns);
        self.total_busy_ns = self.total_busy_ns.saturating_add(dur);
        if self.completed_tasks == 0 {
            self.min_start_ns = start_ns;
            self.max_end_ns = end_ns;
        } else {
            if start_ns < self.min_start_ns {
                self.min_start_ns = start_ns;
            }
            if end_ns > self.max_end_ns {
                self.max_end_ns = end_ns;
            }
        }
        self.completed_tasks = self.completed_tasks.saturating_add(1);
        #[cfg(test)]
        self.recompute_avg();
    }

    /// Updates the high-water concurrency watermark (`names_max_in_flight`).
    pub(crate) fn note_in_flight(&mut self, live: u32) {
        if live > self.names_max_in_flight {
            self.names_max_in_flight = live;
        }
    }

    /// Refreshes Wave-0 pre-pass and outline-cache counters from a single stage-wide cache.
    pub(crate) fn apply_preparse(&mut self, preparse: PreparseStats) {
        self.names_parallel_preparse_ns = preparse.preparse_ns;
        self.preparsed_files = preparse.preparsed_files;
        self.preparsed_bytes = preparse.preparsed_bytes;
        self.outline_cache_hits = preparse.hits;
        self.outline_cache_misses = preparse.misses;
    }

    /// Accumulates Wave-0 pre-pass and outline-cache counters across independent `run_phase` waves.
    pub(crate) fn add_preparse(&mut self, preparse: PreparseStats) {
        self.names_parallel_preparse_ns = self.names_parallel_preparse_ns.saturating_add(preparse.preparse_ns);
        self.preparsed_files = self.preparsed_files.saturating_add(preparse.preparsed_files);
        self.preparsed_bytes = self.preparsed_bytes.saturating_add(preparse.preparsed_bytes);
        self.outline_cache_hits = self.outline_cache_hits.saturating_add(preparse.hits);
        self.outline_cache_misses = self.outline_cache_misses.saturating_add(preparse.misses);
    }

    /// Recomputes `names_avg_parallelism = total_busy_ns / wall_ns` without numeric `as` casts.
    #[cfg(test)]
    fn recompute_avg(&mut self) {
        let wall_ns = self.max_end_ns.saturating_sub(self.min_start_ns);
        if wall_ns == 0 {
            self.names_avg_parallelism = 0.0;
            return;
        }
        // Compute scaled integer hundredths (`busy * 100 / wall`) to avoid floating-point rounding.
        let scaled = u128::from(self.total_busy_ns)
            .saturating_mul(100)
            .checked_div(u128::from(wall_ns))
            .unwrap_or(0);
        let clamped = u32::try_from(scaled).unwrap_or(u32::MAX);
        self.names_avg_parallelism = f64::from(clamped) / 100.0;
    }

    /// Formats one concise profile line reporting Wave-0 pre-pass + Kahn parallelism metrics.
    #[cfg(test)]
    pub(crate) fn write_profile_line(&self, text: &mut impl core::fmt::Write) {
        use core::fmt::Write as _;
        let _ = writeln!(
            text,
            "names parallel: names_parallel_preparse_ms={}, names_max_in_flight={}, names_avg_parallelism={:.2}x (tasks={}, preparsed_files={}, preparsed_bytes={}, outline_cache_hits={}, outline_cache_misses={})",
            self.names_parallel_preparse_ns / 1_000_000,
            self.names_max_in_flight,
            self.names_avg_parallelism,
            self.completed_tasks,
            self.preparsed_files,
            self.preparsed_bytes,
            self.outline_cache_hits,
            self.outline_cache_misses,
        );
    }
}

/// Pure sans-IO Kahn forward-wake priority DAG scheduler (zero fixed wavefront barriers).
///
/// Tracks atomic `remaining_deps[node]` + reverse CSR `dependents[node]` + Graham/Hu Critical-Path
/// + LPT `Heap4` ready queue. Decrementing a dependent's counter to `0` immediately pushes it onto
/// the ready worklist without waiting for any slow sibling in the same topological level.
pub(crate) struct KahnScheduler {
    remaining_deps: Vec<AtomicU32, Global>,
    dependents_offsets: Vec<usize, Global>,
    dependents_items: Vec<u32, Global>,
    priorities: Vec<KahnPriority, Global>,
    ready: Heap4<KahnPriority, Global>,
    in_flight: u32,
    stats: NamesParallelStats,
}

impl KahnScheduler {
    /// Builds the Kahn forward-wake scheduler in `O(V + E)`, computing exact bottom-up Graham/Hu
    /// `critical_height(u) = work(u) + max_{v in dependents(u)} critical_height(v)` and seeding
    /// `ready` with all `in_degree == 0` root nodes. Returns `Err(stuck_node)` on a cycle (Rule 18).
    pub(crate) fn new<I>(
        count: usize,
        edges_of: impl Fn(usize) -> I,
        work_of: impl Fn(usize) -> u64,
    ) -> Result<Self, usize>
    where
        I: IntoIterator<Item = usize>,
    {
        let mut deps_offsets = Vec::with_capacity_in(count.saturating_add(1), Global);
        let mut deps_items: Vec<u32, Global> = Vec::with_capacity_in(count.saturating_mul(2), Global);
        let mut in_deg = Vec::from_elem_in(0u32, count, Global);
        let mut rev_deg = Vec::from_elem_in(0u32, count, Global);
        let mut row: Vec<u32, Global> = Vec::new_in(Global);
        let mut total_edges = 0usize;

        for u in 0..count {
            deps_offsets.push(deps_items.len());
            row.clear();
            for dep in edges_of(u) {
                if dep < count {
                    if let Ok(dep_u32) = u32::try_from(dep) {
                        row.push(dep_u32);
                    }
                }
            }
            row.sort_unstable();
            row.dedup();
            deps_items.extend_from_slice(&row);
            if let Some(slot) = in_deg.get_mut(u) {
                *slot = u32::try_from(row.len()).unwrap_or(u32::MAX);
            }
            for &dep_u32 in row.iter() {
                if let Ok(dep) = usize::try_from(dep_u32) {
                    if let Some(slot) = rev_deg.get_mut(dep) {
                        *slot = slot.saturating_add(1);
                    }
                }
            }
            total_edges = total_edges.saturating_add(row.len());
        }
        deps_offsets.push(deps_items.len());

        // Build flat CSR reverse adjacency `dependents[dep]` in two linear passes (Rule 95).
        let mut dependents_offsets = Vec::with_capacity_in(count.saturating_add(1), Global);
        let mut acc = 0usize;
        dependents_offsets.push(0);
        for &deg in rev_deg.iter() {
            acc = acc.saturating_add(usize::try_from(deg).unwrap_or(0));
            dependents_offsets.push(acc);
        }
        let mut cursor = Vec::with_capacity_in(count, Global);
        if let Some(starts) = dependents_offsets.get(0..count) {
            cursor.extend_from_slice(starts);
        }
        let mut dependents_items = Vec::from_elem_in(0u32, total_edges, Global);
        for u in 0..count {
            let Ok(u_u32) = u32::try_from(u) else { continue };
            let from = deps_offsets.get(u).copied().unwrap_or(0);
            let to = deps_offsets.get(u.saturating_add(1)).copied().unwrap_or(from);
            for &dep_u32 in deps_items.get(from..to).unwrap_or(&[]) {
                if let Ok(dep) = usize::try_from(dep_u32) {
                    if let Some(pos) = cursor.get_mut(dep) {
                        if let Some(dst) = dependents_items.get_mut(*pos) {
                            *dst = u_u32;
                            *pos = pos.saturating_add(1);
                        }
                    }
                }
            }
        }

        // Kahn topological sort to verify acyclicity and compute reverse-topo bottom-up critical height.
        let mut rem = Vec::with_capacity_in(count, Global);
        rem.extend_from_slice(&in_deg);
        let mut topo: Vec<u32, Global> = Vec::with_capacity_in(count, Global);
        for u in 0..count {
            if rem.get(u).copied().unwrap_or(0) == 0 {
                if let Ok(u_u32) = u32::try_from(u) {
                    topo.push(u_u32);
                }
            }
        }
        let mut head = 0usize;
        while let Some(&u_u32) = topo.get(head) {
            head = head.saturating_add(1);
            let Ok(u) = usize::try_from(u_u32) else { continue };
            let from = dependents_offsets.get(u).copied().unwrap_or(0);
            let to = dependents_offsets.get(u.saturating_add(1)).copied().unwrap_or(from);
            for &v_u32 in dependents_items.get(from..to).unwrap_or(&[]) {
                let Ok(v) = usize::try_from(v_u32) else { continue };
                if let Some(left) = rem.get_mut(v) {
                    *left = left.saturating_sub(1);
                    if *left == 0 {
                        topo.push(v_u32);
                    }
                }
            }
        }
        if topo.len() < count {
            let stuck = rem.iter().position(|&left| left > 0).unwrap_or(0);
            return Err(stuck);
        }

        // Exact Graham/Hu critical-path + LPT priority in reverse topological order.
        let mut priorities = Vec::from_elem_in(
            KahnPriority { critical_height: 0, chain_height: 0, work: 0, id: 0 },
            count,
            Global,
        );
        for &u_u32 in topo.iter().rev() {
            let Ok(u) = usize::try_from(u_u32) else { continue };
            let from = dependents_offsets.get(u).copied().unwrap_or(0);
            let to = dependents_offsets.get(u.saturating_add(1)).copied().unwrap_or(from);
            let children = dependents_items.get(from..to).unwrap_or(&[]);
            let own_work = work_of(u).max(1);
            let mut max_child_height = 0u64;
            let mut max_child_chain = 0u32;
            for &v_u32 in children {
                if let Ok(v) = usize::try_from(v_u32) {
                    if let Some(pv) = priorities.get(v) {
                        max_child_height = max_child_height.max(pv.critical_height);
                        max_child_chain = max_child_chain.max(pv.chain_height);
                    }
                }
            }
            if let Some(pu) = priorities.get_mut(u) {
                *pu = KahnPriority {
                    critical_height: own_work.saturating_add(max_child_height),
                    chain_height: 1u32.saturating_add(max_child_chain),
                    work: own_work,
                    id: u_u32,
                };
            }
        }

        // Initialize atomic `remaining_deps` and seed `Heap4` with all `in_degree == 0` roots.
        let mut remaining_deps = Vec::with_capacity_in(count, Global);
        let mut ready: Heap4<KahnPriority, Global> = Heap4::new_in(Global);
        for u in 0..count {
            let deg = in_deg.get(u).copied().unwrap_or(0);
            remaining_deps.push(AtomicU32::new(deg));
            if deg == 0 {
                if let Some(&prio) = priorities.get(u) {
                    ready.push(prio);
                }
            }
        }

        Ok(Self {
            remaining_deps,
            dependents_offsets,
            dependents_items,
            priorities,
            ready,
            in_flight: 0,
            stats: NamesParallelStats::default(),
        })
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn dependents_of(&self, u: usize) -> &[u32] {
        let Some(pair) = self.dependents_offsets.get(u..u.saturating_add(2)) else {
            return &[];
        };
        self.dependents_items.get(pair[0]..pair[1]).unwrap_or(&[])
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn remaining_deps(&self, u: usize) -> u32 {
        self.remaining_deps
            .get(u)
            .map_or(0, |counter| counter.load(Ordering::Acquire))
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn priority_of(&self, u: usize) -> Option<KahnPriority> {
        self.priorities.get(u).copied()
    }

    /// Pops the highest critical-path ready node and increments `in_flight` / `max_in_flight`.
    pub(crate) fn pop_ready(&mut self) -> Option<usize> {
        let prio = self.ready.pop()?;
        self.in_flight = self.in_flight.saturating_add(1);
        self.stats.note_in_flight(self.in_flight);
        usize::try_from(prio.id).ok()
    }

    /// Marks `node` completed over `[start_ns, end_ns]`, atomically decrements every direct
    /// dependent's `remaining_deps` counter, and immediately pushes every child whose counter
    /// reaches `0` onto the priority worklist. Returns the number of dependents woken.
    pub(crate) fn complete(&mut self, node: usize, start_ns: u64, end_ns: u64) -> usize {
        self.in_flight = self.in_flight.saturating_sub(1);
        self.stats.record_task(start_ns, end_ns);
        let mut woken = 0usize;
        let from = self.dependents_offsets.get(node).copied().unwrap_or(0);
        let to = self.dependents_offsets.get(node.saturating_add(1)).copied().unwrap_or(from);
        let children = self.dependents_items.get(from..to).unwrap_or(&[]);
        for &child_u32 in children {
            let Ok(child) = usize::try_from(child_u32) else { continue };
            if let Some(counter) = self.remaining_deps.get(child) {
                let prev = counter.fetch_sub(1, Ordering::AcqRel);
                debug_assert!(prev > 0, "KahnScheduler: dependent remaining_deps underflow for node {child}");
                if prev == 1 {
                    if let Some(&prio) = self.priorities.get(child) {
                        self.ready.push(prio);
                        woken = woken.saturating_add(1);
                    }
                }
            }
        }
        woken
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn in_flight(&self) -> u32 {
        self.in_flight
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn max_in_flight(&self) -> u32 {
        self.stats.names_max_in_flight
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn completed(&self) -> usize {
        usize::try_from(self.stats.completed_tasks).unwrap_or(usize::MAX)
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn ready_len(&self) -> usize {
        self.ready.len()
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn is_done(&self) -> bool {
        self.completed() == self.remaining_deps.len()
    }

    pub(crate) fn stats(&self, preparse: PreparseStats) -> NamesParallelStats {
        let mut out = self.stats;
        out.apply_preparse(preparse);
        out
    }
}

/// Computes exact bottom-up Graham/Hu Critical-Path + LPT weights (`critical_height[u] = work[u] +
/// max_{v in dependents[u]} critical_height[v]`) over a precomputed [`super::NamesDag`] using
/// actual discovered per-crate source bytes from Wave-0.
pub(crate) fn reweight_critical_heights(
    dag: &super::NamesDag,
    crate_source_bytes: &[u64],
) -> Vec<u64, Global> {
    let count = dag.len();
    let mut heights = Vec::from_elem_in(0u64, count, Global);
    for &u_u32 in dag.topo().iter().rev() {
        let Ok(u) = usize::try_from(u_u32) else { continue };
        let dependents = dag.dependents_of(u);
        let fanout = u64::try_from(dependents.len()).unwrap_or(u64::MAX);
        let source_kib = crate_source_bytes.get(u).copied().unwrap_or(0) / 1024;
        // Every crate contributes at least 1 unit so `critical_height` strictly increases along
        // every dependency edge (`core > alloc > std > ...`), while larger LPT crates and
        // high-fanout hubs outrank smaller leaves at the same chain depth.
        let own_work = 1u64.saturating_add(source_kib).saturating_add(fanout.saturating_mul(4));
        let mut max_child = 0u64;
        for &v_u32 in dependents {
            if let Ok(v) = usize::try_from(v_u32) {
                max_child = max_child.max(heights.get(v).copied().unwrap_or(0));
            }
        }
        if let Some(slot) = heights.get_mut(u) {
            *slot = own_work.saturating_add(max_child);
        }
    }
    heights
}
