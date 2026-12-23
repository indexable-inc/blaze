//! Thin, hardware-floor parallel OS traversal driver for `bfind`.
//!
//! Uses `blaze_sys` directly (rule 87 `syscalls-in-blaze-sys`, zero inline `extern "C"`, zero `libc`):
//! - **macOS**: `openat(dir_fd, leaf, ...)` + `blaze_sys::posix::proc::getattrlistbulk` into a
//!   reusable 64 KiB per-worker buffer (1 bulk syscall per ~700 entries, ZERO per-file `lstat`!).
//! - **Linux**: `openat` + `getdents64` + lazy `fstatat` only when needed.
//! - **Zero per-entry heap allocs**: Entry names pack into a reusable per-worker `name_pool: Vec<u8>`
//!   and relative paths format into a single reusable `path_scratch: String`.
//! - **Zero VM-lock contention**: Content reads use `openat(dir_fd, leaf)` + `pread` into a
//!   reusable per-worker buffer (no `mmap`/`munmap` global VM lock storms on macOS XNU!).
//! - **Lazy winner snippets**: Walk-time SIMD scans allocate ZERO snippets; only the final
//!   winning files after ranking have snippets extracted (< 2 ms total!).
//! - **Bounded progress** (rule 18): hard caps on `max_dirs`, `max_files`, `max_depth`,
//!   `max_file_size`, and wall-clock `timeout_ms`.

use std::collections::VecDeque;
use std::ffi::CString;
use std::fs;
use std::io::{Read as _, Write as _};
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt as _;
#[cfg(unix)]
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use bfind::cli_spec::MAX_FILE_BYTES;
use bfind_extract::media::{extract_image_prefix, extract_video_prefix};
use bfind_extract::{
    CodeLang, DEFAULT_MAX_SYMBOLS, MediaError, PdfLimits, extract_code_symbols,
    extract_pdf, format_timestamp_ms, parse_subtitles,
};
use bfind_expr::GuardedVec;
use blaze_own::cap::BrandedVec;
use blaze_own::{BrandedAlloc, Heap, LinearGuard, SharedAlloc, String as OwnString};
use blaze_sys::posix::io::{
    CWD, LockOp, OpenFlags, OwnedFd, close, flock, openat, pread, pwrite,
};
use blaze_sys::posix::proc::{S_IFMT, S_IFREG, stat_fd};
use blaze_sys::posix::signal::kill;
use blaze_sys::{Errno, Fd, Path as SysPath};

use bfind::expr_bridge::{
    CompiledQuery, DocEvalContext, eval_query_on_doc, extract_source_line, find_matching_symbols,
    is_image_ext, is_pdf_ext, is_subtitle_ext, is_video_ext,
};
use bfind::format::Output;
use bfind::gpu_search::{
    extract_visual_descriptor, rank_similar_via_gpu, screen_trigram_bloom_via_gpu,
};
use bfind::ignore::{
    FileClass, IgnoreStack, MAX_GITIGNORE_BYTES, classify_file, is_default_noise_dir, is_project_marker,
};
use bfind::index::{
    CHECKSUM_CHUNK_SIZE, ChangedFileInput, DirInput, ExtractOutcome, FileInput, IndexBuilder, IndexConfig,
    IndexError, IndexView, KeptFileInput, REFRESH_LOCK_MAX_AGE_SECS, TrigramExtractor,
    collect_query_posting_chunks, format_refresh_lock_payload, inspect_merkle_prefix,
    is_refresh_lock_stale, parse_refresh_lock_payload, query_candidates_with_verified,
    update_index_incremental,
};
use bfind::query::{MAX_TERMS, Query, TypeFilter};
use bfind::rank::{
    Candidate, CorpusStats, EntryKind, PathMatchSummary, SearchOutcome, score_path_against_query,
};
use bfind::signals::{DocId, SignalLedger, doc_id_for_rel_path};
use bfind::simd_scan::{ContentScan, Snippet, is_likely_binary, scan_content};
use bfind::tokenize::{file_extension, split_path};

/// Reusable per-worker `getattrlistbulk` scratch buffer size (64 KiB ~ 700 entries per call).
const BULK_BUF_SIZE: usize = 64 << 10;

/// Initial per-worker reusable `pread` buffer (256 KiB, grows on demand up to `max_file_size`).
/// Using `pread` instead of `mmap`/`munmap` avoids XNU's global VM-map lock across 14+ cores!
const INITIAL_READ_BUF: usize = 256 << 10;

/// Bound scratch storage before filtering entries or charging per-walk visits.
const MAX_DIRECTORY_RECORDS: usize = 262_144;
const MAX_DIRECTORY_NAME_BYTES: usize = 16 << 20;
const MAX_REL_PATH_BYTES: usize = 4096;
const MAX_DIRECTORY_TASK_BYTES: usize = 128 << 20;

/// Bounded header/tail read cap for video container metadata (NEVER reads multi-GB video streams!).
const MAX_VIDEO_META_BYTES: u64 = 256 << 10;

/// Bounded header/metadata read cap for PNG/JPEG images.
const MAX_IMAGE_META_BYTES: u64 = 256 << 10;

/// Bounded read cap for sidecar `.srt` / `.vtt` subtitle transcripts.
const MAX_SUBTITLE_BYTES: usize = 512 << 10;

/// Walk configuration passed from CLI.
#[derive(Clone, Copy, Debug)]
pub struct WalkConfig {
    pub max_depth: u32,
    pub max_files: u64,
    pub max_dirs: u64,
    pub max_file_size: u64,
    pub timeout_ms: u64,
    pub threads: usize,
    pub names_only: bool,
    pub content_only: bool,
    pub include_hidden: bool,
    pub no_ignore: bool,
    pub gpu_filter: bool,
}

/// Convert in-memory counts to saturating statistics.
fn count_u64(count: usize) -> u64 {
    u64::try_from(count).unwrap_or(u64::MAX)
}

/// Summary statistics for a cold index build or incremental refresh.
#[derive(Clone, Copy, Debug, Default)]
pub struct IndexBuildStats {
    pub dirs_indexed: u64,
    pub files_indexed: u64,
    pub content_files_indexed: u64,
    pub always_scan_files: u64,
    pub trigrams_count: u64,
    pub index_bytes: usize,
    pub files_read: u64,
    pub bytes_read: u64,
    pub unchanged_reused: u64,
    pub changed_reindexed: u64,
    pub deleted_removed: u64,
    pub hit_limit: Option<&'static str>,
}

/// One queued directory to explore.
struct DirTask {
    rel_path: String,
    project_bucket: String,
    depth: u16,
    dir_mtime_secs: u64,
    ignores: Arc<IgnoreStack<'static>>,
}

impl DirTask {
    /// Files and directories share the same inclusive depth bound.
    fn child_depth(&self, max_depth: u32) -> Option<u16> {
        self.depth.checked_add(1).filter(|&depth| u32::from(depth) <= max_depth)
    }
}

/// Charge queued paths before copying them. A visit counter alone only limits
/// work after dequeue, so a broad tree can accumulate an unbounded frontier.
#[derive(Default)]
struct DirectoryBudget {
    claimed: AtomicU64,
    bytes: AtomicUsize,
}

impl DirectoryBudget {
    fn reserve(
        &self,
        limit: u64,
        path: &str,
        project: &str,
        reason: &Mutex<Option<&'static str>>,
    ) -> bool {
        let charge = size_of::<DirTask>().saturating_add(path.len()).saturating_add(project.len());
        let failure = if !claim_visit(&self.claimed, limit) {
            "max_dirs"
        } else if self.bytes.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |used| {
            used.checked_add(charge).filter(|&n| n <= MAX_DIRECTORY_TASK_BYTES)
        }).is_err() {
            "directory task byte limit"
        } else {
            return true;
        };
        // Drain already reserved tasks, but never publish a partial index.
        let mut guard = reason.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if guard.is_none() {
            *guard = Some(failure);
        }
        false
    }
}

/// Shared two-tier shallow-first work queue.
struct WorkQueue {
    /// Shallow directories (depth <= 2) are popped BEFORE deep subdirectories so
    /// project/repo roots (e.g. `andrewgazelka/insta-story/`) are always discovered first!
    shallow: VecDeque<DirTask>,
    deep: VecDeque<DirTask>,
    active_workers: usize,
}

struct SharedState<'q> {
    root_fd: Fd,
    compiled: &'q CompiledQuery<'static>,
    query: &'q Query<'static>,
    now_secs: u64,
    cfg: WalkConfig,
    deadline: Instant,
    queue: Mutex<WorkQueue>,
    cv: Condvar,
    directories: DirectoryBudget,
    files_visited: AtomicU64,
    stop: AtomicBool,
    hit_limit_reason: Mutex<Option<&'static str>>,
}

impl SharedState<'_> {
    fn record_limit(&self, reason: &'static str) {
        self.stop.store(true, Ordering::Relaxed);
        let mut guard = self.hit_limit_reason.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if guard.is_none() {
            *guard = Some(reason);
        }
    }
}

impl EntryMeta {
    fn name<'a>(&self, pool: &'a [u8]) -> Option<&'a str> {
        let start = usize::try_from(self.name_start).ok()?;
        let end = start.checked_add(usize::from(self.name_len))?;
        core::str::from_utf8(pool.get(start..end)?).ok()
    }
}

/// Compact POD entry metadata pointing into the worker's reusable `name_pool` (ZERO String allocs!).
#[derive(Clone, Copy)]
struct EntryMeta {
    name_start: u32,
    name_len: u16,
    is_dir: bool,
    is_file: bool,
    size: u64,
    mtime_secs: u64,
}

/// Raw entry decoded from `getattrlistbulk` (macOS) or `getdents64` (Linux).
struct RawEntry<'b> {
    name: &'b str,
    is_dir: bool,
    is_file: bool,
    size: u64,
    mtime_secs: u64,
}

/// Per-worker reusable scratch buffers — zero allocations on the hot per-file path!
struct WorkerScratch {
    bulk_buf: Vec<u8>,
    read_buf: Vec<u8>,
    name_pool: Vec<u8>,
    entries: Vec<EntryMeta>,
    path_scratch: String,
    child_batch: Vec<DirTask>,
    extractor: TrigramExtractor,
}

struct DirMarkers {
    has_project_marker: bool,
    has_gitignore: bool,
    has_dot_ignore: bool,
}

impl WorkerScratch {
    fn new() -> Self {
        Self {
            // Reserve up to three leading bytes to align the macOS attribute buffer.
            bulk_buf: vec![0u8; BULK_BUF_SIZE + 3],
            read_buf: vec![0u8; INITIAL_READ_BUF],
            name_pool: Vec::with_capacity(16 << 10),
            entries: Vec::with_capacity(256),
            path_scratch: String::with_capacity(512),
            child_batch: Vec::with_capacity(32),
            extractor: TrigramExtractor::new(),
        }
    }

    fn read_entries(&mut self, dir_fd: Fd, no_ignore: bool) -> Result<DirMarkers, Errno> {
        self.name_pool.clear();
        self.entries.clear();
        let mut has_project_marker = false;
        let mut has_gitignore = false;
        let mut has_dot_ignore = false;
        list_dir_entries(dir_fd, &mut self.bulk_buf, |ent| {
            if (!ent.is_dir && !ent.is_file) || ent.name.is_empty()
                || ent.name == "." || ent.name == ".." || ent.name.contains(['/', '\0'])
            {
                return Ok(());
            }
            if is_project_marker(ent.name) {
                has_project_marker = true;
            }
            if !no_ignore {
                if ent.name == ".gitignore" && ent.is_file {
                    has_gitignore = true;
                } else if ent.name == ".ignore" && ent.is_file {
                    has_dot_ignore = true;
                }
            }
            if self.name_pool.len().saturating_add(ent.name.len()) > MAX_DIRECTORY_NAME_BYTES {
                return Err(Errno::Overflow);
            }
            let name_len = u16::try_from(ent.name.len()).map_err(|_| Errno::NameTooLong)?;
            let name_start = u32::try_from(self.name_pool.len()).map_err(|_| Errno::Overflow)?;
            self.name_pool.try_reserve(ent.name.len()).map_err(|_| Errno::NoMem)?;
            self.entries.try_reserve(1).map_err(|_| Errno::NoMem)?;
            self.name_pool.extend_from_slice(ent.name.as_bytes());
            self.entries.push(EntryMeta {
                name_start,
                name_len,
                is_dir: ent.is_dir,
                is_file: ent.is_file,
                size: ent.size,
                mtime_secs: ent.mtime_secs,
            });
            Ok(())
        })?;
        Ok(DirMarkers { has_project_marker, has_gitignore, has_dot_ignore })
    }
}

/// Executes the parallel filesystem + SIMD content + multimodal walk over `root`.
/// Returns collected candidates (to be scored by `bfind::rank::rank_and_diversify`) and corpus stats.
pub fn parallel_walk(
    root: &Path,
    compiled: &CompiledQuery<'static>,
    cfg: WalkConfig,
    alloc: SharedAlloc<'static>,
) -> Result<(GuardedVec<'static, Candidate<'static>>, CorpusStats), String> {
    let root_cstr = path_to_cstring(root)?;
    let root_owned = open_dir_fd(CWD, &root_cstr)
        .map_err(|e| format!("{}: cannot open directory: {e}", root.display()))?;
    let root_fd = root_owned.fd();

    let num_threads = resolve_threads(cfg.threads);

    let timeout_ms = if cfg.timeout_ms == 0 { 30_000 } else { cfg.timeout_ms };
    let deadline = Instant::now().checked_add(Duration::from_millis(timeout_ms))
        .ok_or("walk timeout exceeds clock range")?;

    let mut initial_shallow = VecDeque::with_capacity(64);
    initial_shallow.push_back(DirTask {
        rel_path: String::new(),
        project_bucket: String::new(),
        depth: 0,
        dir_mtime_secs: 0,
        ignores: Arc::new(IgnoreStack::new(alloc)),
    });

    let shared = SharedState {
        root_fd,
        compiled,
        query: &compiled.legacy,
        now_secs: now_unix_secs(),
        cfg,
        deadline,
        queue: Mutex::new(WorkQueue {
            shallow: initial_shallow,
            deep: VecDeque::with_capacity(256),
            active_workers: 0,
        }),
        cv: Condvar::new(),
        directories: DirectoryBudget::default(),
        files_visited: AtomicU64::new(0),
        stop: AtomicBool::new(false),
        hit_limit_reason: Mutex::new(None),
    };

    BrandedAlloc::scope(alloc, |cx| {
        let worker_results = Mutex::new(Vec::with_capacity(num_threads));

        std::thread::scope(|scope| {
            for _ in 0..num_threads {
                let shared_ref = &shared;
                let results_ref = &worker_results;
                std::thread::Builder::new().spawn_scoped(scope, move || {
                    let mut local_cands = LinearGuard::new(BrandedVec::new(), move |v| v.free(cx));
                    let mut local_stats = CorpusStats::default();
                    let mut scratch = WorkerScratch::new();

                    loop {
                        let task = pop_work(&shared_ref.queue, &shared_ref.cv, &shared_ref.stop);

                        let Some(task) = task else {
                            break;
                        };

                        scratch.child_batch.clear();
                        process_directory(
                            shared_ref,
                            task,
                            &mut scratch,
                            &mut local_cands,
                            cx,
                            &mut local_stats,
                            alloc,
                        );

                        push_children(
                            &shared_ref.queue,
                            &shared_ref.cv,
                            &shared_ref.stop,
                            &mut scratch.child_batch,
                        );
                    }

                    results_ref.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push((local_cands, local_stats));
                }).map_err(|e| format!("cannot start walk worker: {e}"))?;
            }
            Ok::<(), String>(())
        })?;

        close(root_owned).map_err(|e| format!("{}: cannot close search root: {e}", root.display()))?;

        let mut merged_cands = GuardedVec::new_in(alloc);
        let mut merged_stats = CorpusStats::default();
        let batches = worker_results.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
        let total_cap: usize = batches.iter().map(|(v, _)| v.len()).sum();
        merged_cands.try_reserve(total_cap).map_err(|e| format!("cannot allocate walk candidates: {e}"))?;
        for (mut cands, stats) in batches {
            merged_stats.merge(&stats);
            merge_records(&mut merged_cands, &mut cands)
                .map_err(|e| format!("cannot merge walk candidates: {e}"))?;
        }
        merged_stats.hit_limit = *shared.hit_limit_reason.lock().unwrap_or_else(std::sync::PoisonError::into_inner);

        Ok((merged_cands, merged_stats))
    })
}

/// Lazily extracts exact 1-based line numbers & snippets ONLY for the winning files after ranking!
/// Costs < 2 ms total instead of allocating/newline-counting 60,000+ snippets during the walk!
pub fn populate_winner_snippets(
    root: &Path,
    query: &Query<'static>,
    outcome: &mut SearchOutcome<'static>,
    max_spill_snippets: usize,
    max_file_size: u64,
    alloc: SharedAlloc<'static>,
) {
    if query.terms.is_empty() {
        return;
    }
    let Ok(root_cstr) = path_to_cstring(root) else {
        return;
    };
    let Ok(root_owned) = open_dir_fd(CWD, &root_cstr) else {
        return;
    };
    let root_fd = root_owned.fd();
    let mut read_buf = vec![0u8; INITIAL_READ_BUF];
    let mut pbuf = [0u8; 4096];

    // Displayed hits always get snippets. Only the spill output has a separate cap.
    let displayed = outcome.top_results.as_mut_slice().iter_mut();
    let spill = outcome.all_ranked.as_mut_slice().iter_mut().take(max_spill_snippets);
    for hit in displayed.chain(spill) {
        if hit.kind != EntryKind::File || !hit.tags.matched_content || !hit.snippets.is_empty() {
            continue;
        }
        if let Some(snips) = read_and_extract_snippets(
            root_fd,
            hit.rel_path.as_str(),
            hit.file_size,
            max_file_size,
            query,
            &mut read_buf,
            &mut pbuf,
            alloc,
        ) {
            hit.snippets = snips;
        }
    }

}

fn read_and_extract_snippets(
    root_fd: Fd,
    rel_path: &str,
    file_size: u64,
    max_file_size: u64,
    query: &Query<'static>,
    read_buf: &mut Vec<u8>,
    pbuf: &mut [u8; 4096],
    alloc: SharedAlloc<'static>,
) -> Option<GuardedVec<'static, bfind::simd_scan::Snippet<'static>>> {
    let want = usize::try_from(file_size.min(max_file_size)).ok()?;
    let filled = read_file_at_fd_into(root_fd, rel_path, ReadSize::Prefix(want), read_buf, pbuf)?;
    let data = read_buf.get(..filled)?;
    let ext = file_extension(split_path(rel_path).1);
    if is_pdf_ext(ext) {
        let pdf = extract_pdf(data, PdfLimits::standard(), alloc);
        return scan_with_snippets(rel_path, pdf.text.as_bytes(), query, alloc).map(|c| c.snippets);
    }
    scan_with_snippets(rel_path, data, query, alloc).map(|c| c.snippets)
}

fn scan_with_snippets<'a>(
    rel_path: &str,
    bytes: &[u8],
    query: &Query<'_>,
    alloc: SharedAlloc<'a>,
) -> Option<ContentScan<'a>> {
    let scan = rich_output(rel_path, scan_content(bytes, query, 2, alloc))??;
    if let Some(error) = scan.snippet_error {
        crate::report(format_args!("warning: {rel_path}: incomplete match snippets: {error}"));
    }
    Some(scan)
}

/// Reserve one visit without wrapping or charging attempts beyond the limit.
fn claim_visit(visited: &AtomicU64, limit: u64) -> bool {
    visited.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |count| {
        if count < limit { Some(count + 1) } else { None }
    }).is_ok()
}

// Ranking and incremental indexing take guarded output vectors. Drain
// scoped worker buffers in insertion order without cloning the records.
fn merge_records<T>(
    target: &mut GuardedVec<'static, T>,
    source: &mut BrandedVec<'_, T>,
) -> Result<(), blaze_own::AllocFailure> {
    target.try_reserve(source.len())?;
    source.as_mut_slice().reverse();
    while let Some(record) = source.pop() {
        target.try_push(record).map_err(|e| e.why)?;
    }
    Ok(())
}

fn process_directory<'id>(
    shared: &SharedState<'_>,
    task: DirTask,
    scratch: &mut WorkerScratch,
    local_cands: &mut BrandedVec<'id, Candidate<'static>>,
    cx: &BrandedAlloc<'id, SharedAlloc<'static>>,
    local_stats: &mut CorpusStats,
    alloc: SharedAlloc<'static>,
) {
    if task.depth == 0 && !shared.directories.reserve(shared.cfg.max_dirs, "", "", &shared.hit_limit_reason) {
        return;
    }
    if Instant::now() >= shared.deadline {
        shared.record_limit("timeout_ms");
        return;
    }

    // Hold the read-only directory through every use of its raw descriptor.
    let owned_dir = if task.rel_path.is_empty() {
        None
    } else {
        match open_dir_fd_bytes(shared.root_fd, &task.rel_path) {
            Ok(fd) => Some(fd),
            Err(error) => {
                if !skip_child_error(error, task.depth) {
                    shared.record_limit(error.name());
                }
                return;
            }
        }
    };
    let dir_fd = owned_dir.as_ref().map_or(shared.root_fd, OwnedFd::fd);

    local_stats.total_dirs_scanned += 1;

    let DirMarkers { has_project_marker, has_gitignore, has_dot_ignore } =
        match scratch.read_entries(dir_fd, shared.cfg.no_ignore) {
            Ok(markers) => markers,
            Err(error) => {
                if !skip_child_error(error, task.depth) {
                    shared.record_limit(error.name());
                }
                return;
            }
        };

    let current_project_bucket: &str = if has_project_marker && !task.rel_path.is_empty() {
        &task.rel_path
    } else {
        &task.project_bucket
    };

    // Score this directory itself (shallow folders like `andrewgazelka/insta-story/`!).
    if task.depth > 0 && shared.query.type_filter != TypeFilter::FilesOnly && !shared.cfg.content_only {
        let (d_parent, d_base) = split_path(&task.rel_path);
        if shared.compiled.passes_fast_meta(
            true,
            &task.rel_path,
            d_base,
            None,
            u32::from(task.depth),
            0,
            task.dir_mtime_secs,
            shared.now_secs,
            FileClass::OtherText,
        ) {
            let pm = score_path_against_query(&task.rel_path, shared.query, false);
            let dir_ok = if shared.compiled.strict_boolean {
                let dctx = DocEvalContext {
                    is_dir: true,
                    rel_path: &task.rel_path,
                    basename: d_base,
                    parent: d_parent,
                    ext: None,
                    depth: u32::from(task.depth),
                    file_size: 0,
                    mtime_secs: task.dir_mtime_secs,
                    now_secs: shared.now_secs,
                    file_class: FileClass::OtherText,
                    content_bytes: None,
                    code_symbols: None,
                    pdf: None,
                    video: None,
                    image: None,
                    subtitle_text: None,
                    case_sensitive: shared.query.case_sensitive,
                };
                eval_query_on_doc(shared.compiled, &dctx)
            } else {
                pm.any_hit()
            };
            if dir_ok {
                record_path_df(local_stats, pm, shared.query.terms.len());
                let Ok((rp, pb)) = candidate_paths(&task.rel_path, current_project_bucket, alloc) else {
                    shared.record_limit("cannot allocate candidate paths");
                    return;
                };
                let extra_score = if !pm.any_hit() { 8.0 } else { 0.0 };
                if local_cands.try_push(cx, Candidate {
                    kind: EntryKind::Dir,
                    rel_path: rp,
                    project_bucket: pb,
                    depth: task.depth,
                    is_project_root: has_project_marker,
                    mtime_secs: task.dir_mtime_secs,
                    file_size: 0,
                    file_class: FileClass::OtherText,
                    path_match: pm,
                    content: None,
                    extra_score,
                    extra_boost: 1.0,
                    meta_snippets: GuardedVec::new_in(alloc),
                }).is_err() {
                    shared.record_limit("cannot allocate directory candidate");
                    return;
                }
            }
        }
    }

    let Some(next_depth) = task.child_depth(shared.cfg.max_depth) else {
        return;
    };

    let ignores = match load_ignores(dir_fd, &task.rel_path, task.ignores, has_gitignore, has_dot_ignore, alloc) {
        Ok(stack) => stack,
        Err(reason) => {
            shared.record_limit(reason);
            return;
        }
    };

    let want_files = shared.query.type_filter != TypeFilter::DirsOnly;

    // Seed reusable `path_scratch` with `"<rel_path>/"` once for the whole directory!
    scratch.path_scratch.clear();
    if !task.rel_path.is_empty() {
        scratch.path_scratch.push_str(&task.rel_path);
        scratch.path_scratch.push('/');
    }
    let prefix_len = scratch.path_scratch.len();
    let mut pbuf = [0u8; 4096];

    for ent in scratch.entries.iter().copied() {
        if Instant::now() >= shared.deadline {
            shared.record_limit("timeout_ms");
            break;
        }
        if shared.stop.load(Ordering::Relaxed) {
            break;
        }
        let Some(name) = ent.name(&scratch.name_pool) else {
            shared.record_limit("invalid entry name");
            break;
        };

        if !shared.cfg.include_hidden && name.starts_with('.') {
            continue;
        }
        if ent.is_dir && !shared.cfg.no_ignore && is_default_noise_dir(name) {
            continue;
        }

        // Format child relative path in-place with ZERO allocation!
        scratch.path_scratch.truncate(prefix_len);
        scratch.path_scratch.push_str(name);
        let child_rel = scratch.path_scratch.as_str();
        if child_rel.len() > MAX_REL_PATH_BYTES {
            shared.record_limit("relative path exceeds 4096 bytes");
            break;
        }

        if !shared.cfg.no_ignore && ignores.is_ignored(child_rel, name, ent.is_dir, alloc) {
            continue;
        }

        if ent.is_dir {
            if !shared.directories.reserve(
                shared.cfg.max_dirs, child_rel, current_project_bucket, &shared.hit_limit_reason,
            ) {
                continue;
            }
            scratch.child_batch.push(DirTask {
                rel_path: child_rel.to_owned(),
                project_bucket: current_project_bucket.to_owned(),
                depth: next_depth,
                dir_mtime_secs: ent.mtime_secs,
                ignores: Arc::clone(&ignores),
            });
            continue;
        }

        if !ent.is_file || !want_files {
            continue;
        }

        if !claim_visit(&shared.files_visited, shared.cfg.max_files) {
            shared.record_limit("max_files");
            break;
        }
        local_stats.total_files_scanned += 1;

        let ext = file_extension(name);
        let file_class = classify_file(name);
        if !shared.compiled.passes_fast_meta(
            false,
            child_rel,
            name,
            ext,
            u32::from(next_depth),
            ent.size,
            ent.mtime_secs,
            shared.now_secs,
            file_class,
        ) {
            continue;
        }

        let path_match = score_path_against_query(child_rel, shared.query, false);
        if path_match.excluded && !shared.compiled.strict_boolean {
            continue;
        }

        if let Some(rich) = evaluate_file_rich(
            dir_fd,
            name,
            child_rel,
            name,
            ext,
            u32::from(next_depth),
            ent.size,
            ent.mtime_secs,
            shared.now_secs,
            file_class,
            shared.compiled,
            path_match,
            shared.cfg,
            &mut scratch.read_buf,
            &mut pbuf,
            Some(local_stats),
            alloc,
        ) {
            record_file_df(local_stats, path_match, rich.content.as_ref(), shared.query.terms.len());
            let Ok((rp, pb)) = candidate_paths(child_rel, current_project_bucket, alloc) else {
                shared.record_limit("cannot allocate candidate paths");
                break;
            };
            if local_cands.try_push(cx, Candidate {
                kind: EntryKind::File,
                rel_path: rp,
                project_bucket: pb,
                depth: next_depth,
                is_project_root: false,
                mtime_secs: ent.mtime_secs,
                file_size: ent.size,
                file_class,
                path_match,
                content: rich.content,
                extra_score: rich.extra_score,
                extra_boost: rich.extra_boost,
                meta_snippets: rich.meta_snippets,
            }).is_err() {
                shared.record_limit("cannot allocate file candidate");
                break;
            }
        }
    }
}

#[inline]
fn pread_exact_into(fd: Fd, target: &mut [u8]) -> Option<usize> {
    let mut filled = 0usize;
    while filled < target.len() {
        match pread(fd, target.get_mut(filled..)?, u64::try_from(filled).ok()?) {
            Ok(0) => break,
            Ok(n) => filled = filled.checked_add(n).filter(|&end| end <= target.len())?,
            Err(Errno::Intr) => continue,
            Err(_) => return None,
        }
    }
    Some(filled)
}

fn load_ignores(
    dir_fd: Fd,
    prefix: &str,
    inherited: Arc<IgnoreStack<'static>>,
    has_gitignore: bool,
    has_dot_ignore: bool,
    alloc: SharedAlloc<'static>,
) -> Result<Arc<IgnoreStack<'static>>, &'static str> {
    if !has_gitignore && !has_dot_ignore {
        return Ok(inherited);
    }
    let mut stack = match Arc::try_unwrap(inherited) {
        Ok(stack) => stack,
        Err(shared) => shared.try_clone_in(alloc).map_err(|error| {
            crate::report(format_args!("{prefix}: cannot clone ignore rules: {error}"));
            "cannot clone ignore rules"
        })?,
    };
    let files: [(bool, &[u8]); 2] = [(has_gitignore, b".gitignore\0"), (has_dot_ignore, b".ignore\0")];
    for (present, name) in files {
        if present {
            let name = SysPath::from_bytes_with_nul(name).ok_or("invalid ignore filename")?;
            let bytes = read_small_file_at(dir_fd, name, MAX_GITIGNORE_BYTES + 1)
                .ok_or("cannot read ignore file")?;
            if bytes.len() > MAX_GITIGNORE_BYTES {
                return Err("ignore file exceeds 128 KiB");
            }
            if !stack.push_gitignore_bytes(prefix, &bytes, alloc) {
                return Err("invalid ignore file, rule limit or allocation failure");
            }
        }
    }
    Ok(Arc::new(stack))
}

fn read_small_file_at(dir_fd: Fd, sys_path: SysPath<'_>, cap: usize) -> Option<Vec<u8>> {
    let flags = OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC | OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK;
    let fd = openat(dir_fd, sys_path, flags, 0).ok()?;
    let mut out = Vec::new();
    let filled = read_regular_bytes(fd.fd(), ReadSize::Prefix(cap), &mut out);
    out.truncate(filled?);
    Some(out)
}

fn candidate_paths<'a>(
    path: &str,
    project: &str,
    alloc: SharedAlloc<'a>,
) -> Result<(OwnString<SharedAlloc<'a>>, OwnString<SharedAlloc<'a>>), String> {
    let path = OwnString::try_from_str_in(path, alloc).map_err(|e| format!("cannot allocate candidate path: {e}"))?;
    let project = OwnString::try_from_str_in(project, alloc).map_err(|e| format!("cannot allocate project path: {e}"))?;
    Ok((path, project))
}

fn record_path_df(stats: &mut CorpusStats, pm: PathMatchSummary, term_count: usize) {
    record_file_df(stats, pm, None, term_count);
}

fn record_file_df(
    stats: &mut CorpusStats,
    pm: PathMatchSummary,
    content: Option<&bfind::simd_scan::ContentScan<'_>>,
    term_count: usize,
) {
    let frequencies = stats.df_exact.iter_mut().zip(stats.df_any.iter_mut());
    for (i, (exact, any)) in frequencies.take(term_count.min(MAX_TERMS)).enumerate() {
        let bit = 1u64 << i;
        let path_exact = (pm.exact_term_mask & bit) != 0;
        let path_any = path_exact || (pm.non_exact_term_mask & bit) != 0;
        let (cont_exact, cont_any) = match content.and_then(|c| c.term_hits.get(i)) {
            Some(h) => (h.exact_word > 0, h.total() > 0),
            None => (false, false),
        };
        if path_exact || cont_exact {
            *exact = exact.saturating_add(1);
            *any = any.saturating_add(1);
        } else if path_any || cont_any {
            *any = any.saturating_add(1);
        }
    }
}

// ============================================================================
// Platform-specific bulk directory listing over `blaze-sys` (ZERO `libc`!)
// ============================================================================

// A disappearing child must not stop siblings. An unreadable root still
// prevents an empty refresh from replacing a good index.
fn skip_child_error(error: Errno, depth: u16) -> bool {
    depth != 0 && matches!(
        error,
        Errno::Acces | Errno::NoEnt | Errno::Loop | Errno::Perm | Errno::NotDir | Errno::Stale
    )
}

#[cfg(target_os = "macos")]
fn list_dir_entries(
    dir_fd: Fd, buf: &mut [u8], mut put: impl FnMut(RawEntry<'_>) -> Result<(), Errno>,
) -> Result<(), Errno> {
    use core::ffi::c_void;
    use blaze_sys::posix::proc;

    const ATTR_CMN_ERROR: u32 = 0x2000_0000;
    const COMMON: u32 = proc::ATTR_CMN_RETURNED_ATTRS
        | proc::ATTR_CMN_NAME
        | ATTR_CMN_ERROR
        | proc::ATTR_CMN_OBJTYPE
        | proc::ATTR_CMN_MODTIME;

    let mut attrs = proc::attrlist {
        bitmapcount: proc::ATTR_BIT_MAP_COUNT,
        reserved: 0,
        commonattr: COMMON,
        volattr: 0,
        dirattr: 0,
        fileattr: proc::ATTR_FILE_DATALENGTH,
        forkattr: 0,
    };

    let mut remaining = MAX_DIRECTORY_RECORDS;
    let skip = buf.as_ptr().align_offset(4);
    let Some(buf) = buf.get_mut(skip..).and_then(|b| b.get_mut(..BULK_BUF_SIZE)) else {
        return Err(Errno::Inval);
    };
    loop {
        // SAFETY: The directory owner outlives the call. Both pointers come directly
        // from disjoint, live, exclusive storage: an initialized repr(C) attrlist and
        // a nonempty, 4-byte-aligned slice of initialized bytes. Darwin writes at most
        // buf.len() bytes synchronously and retains neither pointer. We copy packed
        // fields from checked byte ranges, never forming unaligned typed references.
        let count = unsafe {
            proc::getattrlistbulk(
                dir_fd.raw(),
                (&raw mut attrs).cast::<c_void>(),
                buf.as_mut_ptr().cast::<c_void>(),
                buf.len(),
                0,
            )
        };
        if count == 0 {
            return Ok(());
        }
        if count < 0 {
            let error = blaze_sys::posix::signal::errno();
            if error == Errno::Intr {
                continue;
            }
            return Err(error);
        }
        let Ok(count) = usize::try_from(count) else {
            return Err(Errno::Inval);
        };
        // A record contains at least a u32 length and five returned attribute masks.
        const MIN_ENTRY: usize = 24;
        if count > buf.len() / MIN_ENTRY {
            return Err(Errno::Inval);
        }

        remaining = remaining.checked_sub(count).ok_or(Errno::Overflow)?;
        let mut at = 0usize;
        for _ in 0..count {
            let Some(header_end) = at.checked_add(4) else {
                return Err(Errno::Inval);
            };
            let Some(len_bytes) = buf.get(at..header_end) else {
                return Err(Errno::Inval);
            };
            let Ok(raw_len) = <[u8; 4]>::try_from(len_bytes) else {
                return Err(Errno::Inval);
            };
            let Ok(entry_len) = usize::try_from(u32::from_ne_bytes(raw_len)) else {
                return Err(Errno::Inval);
            };
            let Some(end) = at.checked_add(entry_len) else {
                return Err(Errno::Inval);
            };
            if entry_len < MIN_ENTRY || entry_len % 4 != 0 || end > buf.len() {
                return Err(Errno::Inval);
            }
            let Some(entry) = buf.get(at..end) else {
                return Err(Errno::Inval);
            };
            at = end;

            match decode_bulk_entry(entry) {
                BulkDecode::Entry(parsed) => put(parsed)?,
                BulkDecode::Skip => {}
                BulkDecode::Malformed => return Err(Errno::Inval),
            }
        }
    }
}

#[cfg(target_os = "macos")]
enum BulkDecode<'a> {
    Entry(RawEntry<'a>),
    Skip,
    Malformed,
}

#[cfg(target_os = "macos")]
fn decode_bulk_entry(entry: &[u8]) -> BulkDecode<'_> {
    use blaze_sys::posix::proc;
    const ATTR_CMN_ERROR: u32 = 0x2000_0000;

    let mut pos = 4usize;
    let read_u32 = |p: &mut usize| -> Option<u32> {
        let end = (*p).checked_add(4)?;
        let b = entry.get(*p..end)?;
        *p = end;
        Some(u32::from_ne_bytes(b.try_into().ok()?))
    };
    let read_u64 = |p: &mut usize| -> Option<u64> {
        let end = (*p).checked_add(8)?;
        let b = entry.get(*p..end)?;
        *p = end;
        Some(u64::from_ne_bytes(b.try_into().ok()?))
    };

    let Some(common) = read_u32(&mut pos) else {
        return BulkDecode::Malformed;
    };
    if read_u32(&mut pos).is_none() || read_u32(&mut pos).is_none() {
        return BulkDecode::Malformed;
    }
    let Some(of_file) = read_u32(&mut pos) else {
        return BulkDecode::Malformed;
    };
    if read_u32(&mut pos).is_none() {
        return BulkDecode::Malformed;
    }

    let has = |bit: u32| (common & bit) != 0;

    let err_code = if has(ATTR_CMN_ERROR) {
        let Some(code) = read_u32(&mut pos) else {
            return BulkDecode::Malformed;
        };
        code
    } else {
        0
    };
    if err_code != 0 {
        return BulkDecode::Skip;
    }
    if !has(proc::ATTR_CMN_NAME) {
        return BulkDecode::Malformed;
    }

    let name_ref_start = pos;
    let Some(raw_name_off) = read_u32(&mut pos) else {
        return BulkDecode::Malformed;
    };
    let Ok(name_off) = usize::try_from(i32::from_ne_bytes(raw_name_off.to_ne_bytes())) else {
        return BulkDecode::Malformed;
    };
    let Some(raw_name_len) = read_u32(&mut pos) else {
        return BulkDecode::Malformed;
    };
    let Ok(name_len) = usize::try_from(raw_name_len) else {
        return BulkDecode::Malformed;
    };
    let Some(name_start) = name_ref_start.checked_add(name_off) else {
        return BulkDecode::Malformed;
    };
    let Some(name_end) = name_start.checked_add(name_len) else {
        return BulkDecode::Malformed;
    };

    let vtype = if has(proc::ATTR_CMN_OBJTYPE) {
        let Some(v) = read_u32(&mut pos) else {
            return BulkDecode::Malformed;
        };
        v
    } else {
        0
    };
    let mtime_secs = if has(proc::ATTR_CMN_MODTIME) {
        let Some(secs) = read_u64(&mut pos) else {
            return BulkDecode::Malformed;
        };
        if read_u64(&mut pos).is_none() {
            return BulkDecode::Malformed;
        }
        u64::try_from(i64::from_ne_bytes(secs.to_ne_bytes())).unwrap_or(0)
    } else {
        0
    };
    let file_size = if (of_file & proc::ATTR_FILE_DATALENGTH) != 0 {
        let Some(sz) = read_u64(&mut pos) else {
            return BulkDecode::Malformed;
        };
        sz
    } else {
        0
    };

    if name_start < pos {
        return BulkDecode::Malformed;
    }
    let Some(name_raw) = entry.get(name_start..name_end) else {
        return BulkDecode::Malformed;
    };
    let Some(nul_pos) = blaze_memchr::memchr(0, name_raw) else {
        return BulkDecode::Malformed;
    };
    // Darwin `ATTR_CMN_NAME` packs a non-empty NUL-terminated name (`attr_length == len + 1`).
    if nul_pos == 0 || nul_pos + 1 != name_raw.len() {
        return BulkDecode::Malformed;
    }
    let Some(name_bytes) = name_raw.get(..nul_pos) else {
        return BulkDecode::Malformed;
    };
    let Ok(name) = core::str::from_utf8(name_bytes) else {
        return BulkDecode::Skip;
    };
    BulkDecode::Entry(RawEntry {
        name,
        is_dir: vtype == 2,
        is_file: vtype == 1,
        size: file_size,
        mtime_secs,
    })
}

#[cfg(target_os = "linux")]
fn list_dir_entries(
    dir_fd: Fd, buf: &mut [u8], mut put: impl FnMut(RawEntry<'_>) -> Result<(), Errno>,
) -> Result<(), Errno> {
    use blaze_sys::linux::{EntryKind as DirentKind, getdents64};
    use blaze_sys::posix::proc::{AT_SYMLINK_NOFOLLOW, S_IFDIR, stat_at};

    let mut remaining = MAX_DIRECTORY_RECORDS;
    loop {
        // Entries bounds-checks each record and its NUL-terminated name against
        // the bytes returned by this call, including the final short batch.
        let mut entries = match getdents64(dir_fd, buf) {
            Ok(batch) => batch.peekable(),
            Err(Errno::Intr) => continue,
            Err(error) => return Err(error),
        };
        if entries.peek().is_none() {
            return Ok(());
        }
        for entry in entries {
            remaining = remaining.checked_sub(1).ok_or(Errno::Overflow)?;
            if let Ok(name) = core::str::from_utf8(entry.name) {
                let mut is_dir = entry.kind == DirentKind::Dir;
                let mut is_file = entry.kind == DirentKind::Regular;
                let mut size = 0u64;
                let mut mtime_secs = 0u64;
                if entry.kind == DirentKind::Unknown || is_file {
                    let mut pbuf = [0u8; 4096];
                    let Ok(cpath) = SysPath::in_buffer(entry.name, &mut pbuf) else {
                        continue;
                    };
                    let st = loop {
                        match stat_at(dir_fd, cpath, AT_SYMLINK_NOFOLLOW) {
                            Ok(st) => break Some(st),
                            Err(Errno::Intr) => continue,
                            Err(error) if skip_child_error(error, 1) => break None,
                            Err(error) => return Err(error),
                        }
                    };
                    let Some(st) = st else {
                        continue;
                    };
                    let kind = st.st_mode & S_IFMT;
                    is_dir = kind == S_IFDIR;
                    is_file = kind == S_IFREG;
                    size = st.st_size.max(0).unsigned_abs();
                    mtime_secs = st.st_mtime.max(0).unsigned_abs();
                }
                put(RawEntry { name, is_dir, is_file, size, mtime_secs })?;
            }
        }
    }
}

fn open_dir_fd(parent: Fd, path: &CString) -> Result<OwnedFd, blaze_sys::Errno> {
    let sys_path = SysPath::new(path.as_c_str());
    let flags = OpenFlags::READ | OpenFlags::DIRECTORY | OpenFlags::CLOSE_ON_EXEC | OpenFlags::NO_FOLLOW;
    openat(parent, sys_path, flags, 0)
}

fn open_dir_fd_bytes(parent: Fd, rel: &str) -> Result<OwnedFd, blaze_sys::Errno> {
    let mut stack_buf = [0u8; 4096];
    open_beneath_no_symlinks(parent, rel, &mut stack_buf, OpenFlags::DIRECTORY)
}

fn worker_panic(payload: &(dyn std::any::Any + Send)) -> &str {
    if let Some(message) = payload.downcast_ref::<String>() {
        message
    } else {
        payload.downcast_ref::<&str>().copied().unwrap_or("non-string panic payload")
    }
}

fn path_to_cstring(p: &Path) -> Result<CString, String> {
    CString::new(p.as_os_str().as_encoded_bytes())
        .map_err(|e| format!("path contains NUL byte: {}: {e}", p.display()))
}

// ============================================================================
// Persistent Trigram + Directory Index: Build, Incremental Refresh & Fast Search
// ============================================================================

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// The snapshot cannot change after verification, even if a writer truncates or
/// modifies the original inode in place. Keep format errors typed so the CLI
/// can distinguish an outdated index (automatic rebuild) from corruption.
pub struct IndexStorage(Result<Vec<u8>, IndexError>);

impl IndexStorage {
    #[inline]
    pub fn as_slice(&self) -> Result<&[u8], IndexError> {
        self.0.as_deref().map_err(|e| *e)
    }
}

/// Open and stat the same descriptor, without following a final symlink or
/// blocking on a FIFO in place of the index or its refresh lock.
fn open_regular_file(path: &Path) -> std::io::Result<(fs::File, fs::Metadata)> {
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    options.custom_flags(i32::from_ne_bytes(
        (OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK).bits().to_ne_bytes(),
    ));
    let file = options.open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "not a regular file",
        ));
    }
    Ok((file, meta))
}

/// Read a bounded snapshot. A private file mapping would still allow SIGBUS
/// upon concurrent truncation and writes to already verified data.
pub fn map_index_storage(path: &Path) -> Result<IndexStorage, String> {
    use bfind::index::{HEADER_LEN, validate_index_header};

    let (mut file, meta) = open_regular_file(path)
        .map_err(|e| format!("{}: failed to open index: {e}", path.display()))?;
    let len = usize::try_from(meta.len())
        .map_err(|e| format!("{}: index exceeds address space: {e}", path.display()))?;
    if len < HEADER_LEN {
        return Ok(IndexStorage(Err(IndexError::Truncated)));
    }
    let mut header = [0u8; HEADER_LEN];
    file.read_exact(&mut header)
        .map_err(|e| format!("{}: failed to read index header: {e}", path.display()))?;
    if let Err(e) = validate_index_header(&header, len) {
        return Ok(IndexStorage(Err(e)));
    }

    let mut bytes = Vec::new();
    bytes.try_reserve_exact(len)
        .map_err(|e| format!("{}: cannot allocate index snapshot: {e}", path.display()))?;
    bytes.extend_from_slice(&header);
    let remaining = u64::try_from(len - HEADER_LEN)
        .map_err(|e| format!("{}: invalid index length: {e}", path.display()))?;
    (&mut file).take(remaining).read_to_end(&mut bytes)
        .map_err(|e| format!("{}: failed to read index: {e}", path.display()))?;
    let trailing = file.read(&mut [0u8; 1])
        .map_err(|e| format!("{}: cannot check index length: {e}", path.display()))?;
    if bytes.len() != len || trailing != 0 {
        return Err(format!("{}: index changed during read", path.display()));
    }
    Ok(IndexStorage(Ok(bytes)))
}

/// Opens a `BFX1` v4 index with parallel per-1-MiB-chunk Merkle verification.
///
/// - Verifies the Merkle root over the small chunk-digest table (~10 KiB = < 0.1 ms) + chunk 0 ONCE.
/// - When `verify_full == false` (default): parallel BLAKE3 verification runs
///   ONLY on the metadata prefix (`1..meta_chunks`, ~15% of a 340 MiB index!), skipping ~300 MiB of
///   untouched posting-list chunks! Every queried posting list is then cryptographically verified on
///   demand via `IndexView::lookup_trigram_verified` before a single byte is decoded (zero unverified reads!).
/// - When `verify_full == true` (`--verify-full` or incremental refresh): verifies EVERY 1-MiB chunk in parallel!
pub fn open_index_parallel<'buf>(
    storage: &'buf IndexStorage,
    expected_root_hash: Option<[u8; 32]>,
    requested_threads: usize,
    verify_full: bool,
) -> Result<IndexView<'buf>, IndexError> {
    let bytes = storage.as_slice()?;
    let info = inspect_merkle_prefix(bytes)?;

    let target_chunks = if verify_full { info.chunk_count } else { info.meta_chunks };

    let payload = bytes.get(..info.payload_end).ok_or(IndexError::Truncated)?;
    let chunk_table = info.chunk_table;
    let verify = |c: usize| -> Result<(), IndexError> {
        let chunk = payload.chunks(CHECKSUM_CHUNK_SIZE).nth(c).ok_or(IndexError::Truncated)?;
        let digest = chunk_table.chunks_exact(32).nth(c).ok_or(IndexError::Truncated)?;
        if blaze_blake3::hash(chunk).as_slice() != digest {
            return Err(IndexError::ChecksumMismatch);
        }
        Ok(())
    };

    // Chunk 0 is already verified by `inspect_merkle_prefix`; verify `1..target_chunks` in parallel!
    if target_chunks > 1 {
        let remaining_chunks = target_chunks - 1;
        let num_threads = resolve_threads(requested_threads).min(remaining_chunks).max(1);
        let mismatch = AtomicBool::new(false);

        if num_threads == 1 || remaining_chunks < 2 {
            for c in 1..target_chunks {
                verify(c)?;
            }
        } else {
            let chunks_per_worker = bfind::ceil_div(remaining_chunks, num_threads);
            std::thread::scope(|scope| {
                let mismatch_ref = &mismatch;
                for t in 0..num_threads {
                    let c_start = 1 + t * chunks_per_worker;
                    let c_end = (c_start + chunks_per_worker).min(target_chunks);
                    if c_start >= c_end {
                        break;
                    }
                    std::thread::Builder::new().spawn_scoped(scope, move || {
                        for c in c_start..c_end {
                            if mismatch_ref.load(Ordering::Relaxed) {
                                return;
                            }
                            if verify(c).is_err() {
                                mismatch_ref.store(true, Ordering::Relaxed);
                                return;
                            }
                        }
                    }).map_err(|e| {
                        crate::report(format_args!("cannot start verification worker: {e}"));
                        IndexError::AllocFailed
                    })?;
                }
                Ok::<(), IndexError>(())
            })?;
            if mismatch.load(Ordering::Relaxed) {
                return Err(IndexError::ChecksumMismatch);
            }
        }
    }

    IndexView::open_with_preverified_chunks(
        bytes,
        info,
        expected_root_hash,
        target_chunks,
        verify_full,
    )
}

/// Atomically writes `bytes` to `path` via temp file in the same directory + POSIX rename.
pub fn write_index_atomic(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("{}: failed to create output directory: {e}", parent.display()))?;
        }
    }
    let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let mut tmp_os = path.as_os_str().to_os_string();
    tmp_os.push(format!(".tmp.{pid}.{seq}"));
    let tmp_path = PathBuf::from(tmp_os);

    // Indexes, signal ledgers and spill files may contain private paths and source text.
    // Only clean up after exclusive creation succeeds, even in a shared temp directory.
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    options.mode(0o600);
    let mut file = options.open(&tmp_path)
        .map_err(|e| format!("{}: failed to create temp file: {e}", tmp_path.display()))?;
    let written = file.write_all(bytes).and_then(|()| file.sync_all());
    drop(file);
    let published = written.and_then(|()| {
        match fs::symlink_metadata(path) {
            Ok(meta) if !meta.is_file() => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    "refusing to replace a non-regular destination",
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        fs::rename(&tmp_path, path)
    });
    if let Err(e) = published {
        let mut message = format!("{}: failed to publish {}: {e}", path.display(), tmp_path.display());
        if let Err(cleanup) = fs::remove_file(&tmp_path) {
            message.push_str(&format!("; failed to remove temp file: {cleanup}"));
        }
        return Err(message);
    }
    Ok(())
}

/// Environment variable set on detached background refresh child processes so they clean up
/// `<index_path>.refresh.lock` upon completion.
pub const ENV_DETACHED_REFRESH: &str = "BFIND_DETACHED_REFRESH";
/// Environment variable carrying the spawning parent PID so an ultra-fast background child can
/// still recognize and clean up its lockfile if it finishes before the parent's `pwrite` handoff.
pub const ENV_LOCK_HANDOFF_PID: &str = "BFIND_LOCK_HANDOFF_PID";

/// Outcome of attempting to spawn a detached background index refresh.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BgRefreshOutcome {
    /// Successfully acquired `<index_path>.refresh.lock` and spawned a detached refresher.
    Spawned,
    /// Another live background refresher already holds `<index_path>.refresh.lock`.
    AlreadyRunning,
    /// Spawning could not proceed (e.g. unwritable cache dir or missing `current_exe`).
    Failed,
}

/// Returns `<index_path>.refresh.lock`.
pub fn refresh_lock_path(index_path: &Path) -> PathBuf {
    let mut os = index_path.as_os_str().to_os_string();
    os.push(".refresh.lock");
    PathBuf::from(os)
}

/// Returns `true` if `pid` currently exists in the OS process table (`kill(pid, 0)`).
pub fn is_pid_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    let Ok(raw_pid) = i32::try_from(pid) else {
        return false;
    };
    // Only ESRCH proves that an existing owner has gone away.
    !matches!(kill(raw_pid, 0), Err(Errno::Srch))
}

fn read_refresh_lock(
    path: &Path,
) -> std::io::Result<(Option<bfind::index::RefreshLockPayload>, fs::Metadata)> {
    use bfind::index::REFRESH_LOCK_PAYLOAD_LEN;

    let (mut file, meta) = open_regular_file(path)?;
    let mut bytes = [0u8; REFRESH_LOCK_PAYLOAD_LEN];
    if usize::try_from(meta.len()) != Ok(REFRESH_LOCK_PAYLOAD_LEN) {
        return Ok((None, meta));
    }
    file.read_exact(&mut bytes)?;
    Ok((parse_refresh_lock_payload(&bytes), meta))
}

fn write_refresh_lock(fd: Fd, pid: u32, now_secs: u64) -> Result<(), String> {
    let payload = format_refresh_lock_payload(pid, now_secs);
    loop {
        match pwrite(fd, &payload, 0) {
            Ok(n) if n == payload.len() => return Ok(()),
            Ok(n) => return Err(format!("short refresh lock write ({n} of {} bytes)", payload.len())),
            Err(Errno::Intr) => continue,
            Err(e) => return Err(format!("failed to write refresh lock: {e}")),
        }
    }
}

// Serialize read/decide/unlink against other reapers and the finishing child.
// A lock on the removable file itself would not protect a replacement inode.
fn refresh_directory_guard(path: &Path) -> Result<OwnedFd, String> {
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let name = path_to_cstring(parent)?;
    let dir = openat(CWD, SysPath::new(name.as_c_str()),
        OpenFlags::READ | OpenFlags::DIRECTORY | OpenFlags::CLOSE_ON_EXEC, 0)
        .map_err(|e| format!("{}: cannot open refresh directory: {e}", parent.display()))?;
    let start = Instant::now();
    loop {
        match flock(dir.fd(), LockOp::EXCLUSIVE | LockOp::NONBLOCK) {
            Ok(()) => return Ok(dir),
            Err(e) if (e == Errno::Again || e == Errno::Intr)
                && start.elapsed() < Duration::from_millis(50) => {
                std::thread::sleep(Duration::from_millis(1));
            }
            Err(e) => return Err(format!("{}: cannot lock refresh directory: {e}", parent.display())),
        }
    }
}

/// Atomically acquires `lock_path` via `O_CREAT | O_EXCL` (`blaze_sys::posix::io::openat`),
/// writing `owner_pid` and `now_secs`. If a stale lockfile exists (dead PID or expired TTL),
/// reaps it and retries once. Returns `Ok(Some(fd))` if acquired, `Ok(None)` if held by a live PID.
pub fn try_acquire_refresh_lock(
    lock_path: &Path,
    owner_pid: u32,
    now_secs: u64,
) -> Result<Option<OwnedFd>, String> {
    if let Some(parent) = lock_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("{}: failed to create lock directory: {e}", parent.display()))?;
        }
    }
    let cpath = path_to_cstring(lock_path)?;
    let sys_path = SysPath::new(cpath.as_c_str());
    let flags = OpenFlags::WRITE | OpenFlags::CREATE | OpenFlags::EXCLUSIVE | OpenFlags::CLOSE_ON_EXEC;

    let _guard = refresh_directory_guard(lock_path)?;
    for attempt in 0..2 {
        match openat(CWD, sys_path, flags, 0o600) {
            Ok(fd) => {
                if let Err(e) = write_refresh_lock(fd.fd(), owner_pid, now_secs) {
                    let mut message = format!("{}: {e}", lock_path.display());
                    if let Err(cleanup) = fs::remove_file(lock_path) {
                        message.push_str(&format!("; failed to remove refresh lock: {cleanup}"));
                    }
                    return Err(message);
                }
                return Ok(Some(fd));
            }
            Err(Errno::Exist) => {
                let (parsed, meta) = match read_refresh_lock(lock_path) {
                    Ok(lock) => lock,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                    Err(e) => return Err(format!("{}: cannot read refresh lock: {e}", lock_path.display())),
                };
                let modified = meta.modified()
                    .map_err(|e| format!("{}: cannot read lock timestamp: {e}", lock_path.display()))?;
                let file_age_secs = modified.duration_since(UNIX_EPOCH)
                    .map(|d| now_secs.saturating_sub(d.as_secs()))
                    .unwrap_or(now_secs);
                let alive = parsed.is_some_and(|p| is_pid_alive(p.pid));
                if attempt == 0
                    && is_refresh_lock_stale(parsed, alive, now_secs, file_age_secs, REFRESH_LOCK_MAX_AGE_SECS)
                {
                    match fs::remove_file(lock_path) {
                        Ok(()) => {}
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                        Err(e) => return Err(format!("{}: cannot remove stale lock: {e}", lock_path.display())),
                    }
                    continue;
                }
                return Ok(None);
            }
            Err(e) => {
                return Err(format!("{}: failed to create refresh lockfile: {e}", lock_path.display()));
            }
        }
    }
    Ok(None)
}

/// Removes `lock_path` ONLY if its stored PID matches `my_pid`, the immediate parent launcher PID
/// (when running under `blaze jit-exec`, which spawns the target as its direct child), or the
/// spawning foreground `handoff_pid`.
pub fn release_refresh_lock_if_owned(lock_path: &Path, my_pid: u32, handoff_pid: Option<u32>) {
    #[cfg(unix)]
    let parent_pid = std::os::unix::process::parent_id();
    #[cfg(not(unix))]
    let parent_pid = 0;
    let _guard = match refresh_directory_guard(lock_path) {
        Ok(dir) => dir,
        Err(e) => {
            crate::report(format_args!("{e}"));
            return;
        }
    };
    match read_refresh_lock(lock_path) {
        Ok((Some(p), _)) if p.pid == my_pid
            || (parent_pid > 1 && p.pid == parent_pid)
            || handoff_pid == Some(p.pid) => {
            if let Err(e) = fs::remove_file(lock_path) {
                crate::report(format_args!("{}: cannot remove refresh lock: {e}", lock_path.display()));
            }
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => crate::report(format_args!("{}: cannot read refresh lock: {e}", lock_path.display())),
    }
}

/// Spawns a fully detached background self-invocation (`<current_exe> --index-only --refresh ...`)
/// guarded by `<index_path>.refresh.lock` so at most one background refresh runs per root and the
/// foreground query's stdout/stderr/exit are NEVER blocked!
pub fn spawn_detached_refresh(
    index_path: &Path,
    canonical_root: &Path,
    custom_index_path: Option<&str>,
    hdr_cfg: IndexConfig,
    cfg: WalkConfig,
) -> BgRefreshOutcome {
    let lock_path = refresh_lock_path(index_path);
    let my_pid = std::process::id();
    let now_secs = now_unix_secs();

    let lock_fd = match try_acquire_refresh_lock(&lock_path, my_pid, now_secs) {
        Ok(Some(fd)) => fd,
        Ok(None) => return BgRefreshOutcome::AlreadyRunning,
        Err(e) => {
            crate::report(format_args!("{e}"));
            return BgRefreshOutcome::Failed;
        }
    };

    let close_lock = |fd| {
        if let Err(e) = close(fd) {
            crate::report(format_args!("{}: cannot close refresh lock: {e}", lock_path.display()));
        }
    };
    let exe = match std::env::current_exe() {
        Ok(exe) => exe,
        Err(e) => {
            crate::report(format_args!("cannot locate refresh executable: {e}"));
            close_lock(lock_fd);
            release_refresh_lock_if_owned(&lock_path, my_pid, None);
            return BgRefreshOutcome::Failed;
        }
    };

    let mut cmd = Command::new(&exe);
    cmd.arg("--index-only").arg("--refresh");
    if let Some(custom) = custom_index_path {
        cmd.arg("--index-path").arg(custom);
    }
    if hdr_cfg.include_hidden {
        cmd.arg("--hidden");
    }
    if hdr_cfg.no_ignore {
        cmd.arg("--no-ignore");
    }
    cmd.arg("--max-depth").arg(hdr_cfg.max_depth.to_string());
    cmd.arg("--max-file-size").arg(hdr_cfg.max_file_size.to_string());
    // Keep detached background refreshes lightweight (at most 4 threads) so they never starve
    // foreground queries or interactive work on the machine.
    cmd.arg("--max-files").arg(cfg.max_files.to_string());
    cmd.arg("--max-dirs").arg(cfg.max_dirs.to_string());
    cmd.arg("--timeout-ms").arg(cfg.timeout_ms.to_string());
    let bg_threads = if cfg.threads > 0 { cfg.threads.min(4) } else { 4 };
    cmd.arg("--threads").arg(bg_threads.to_string());
    cmd.arg("--").arg(canonical_root);
    cmd.env(ENV_DETACHED_REFRESH, "1");
    cmd.env(ENV_LOCK_HANDOFF_PID, my_pid.to_string());
    cmd.stdin(Stdio::null());
    cmd.stdout(Stdio::null());
    cmd.stderr(Stdio::null());
    // Detach into its own process group so foreground signals / pipes never stall or kill it.
    #[cfg(unix)]
    cmd.process_group(0);

    match cmd.spawn() {
        Ok(child) => {
            if let Err(e) = write_refresh_lock(lock_fd.fd(), child.id(), now_secs) {
                // The child is running and also knows the original owner's PID.
                crate::report(format_args!("{}: {e}", lock_path.display()));
            }
            close_lock(lock_fd);
            // Drop `Child` handle without waiting so foreground exits immediately!
            drop(child);
            BgRefreshOutcome::Spawned
        }
        Err(e) => {
            crate::report(format_args!("cannot spawn refresh process: {e}"));
            close_lock(lock_fd);
            release_refresh_lock_if_owned(&lock_path, my_pid, None);
            BgRefreshOutcome::Failed
        }
    }
}

struct WorkerDir {
    rel_path: String,
    project_bucket: String,
    depth: u16,
    is_project_root: bool,
    dir_mtime_secs: u64,
}

struct WorkerFile {
    rel_path: String,
    project_bucket: String,
    depth: u16,
    size: u64,
    mtime_secs: u64,
    file_class: FileClass,
    doc_len_approx: u32,
    always_scan: bool,
    content_indexed: bool,
    tri_start: usize,
    tri_len: usize,
}

struct BuildBatch<'id> {
    dirs: Vec<WorkerDir>,
    files: Vec<WorkerFile>,
    trigrams: GuardedVec<'static, u16>,
    cands: BrandedVec<'id, Candidate<'static>>,
    stats: CorpusStats,
    files_read: u64,
    bytes_read: u64,
}

struct BuildShared<'q> {
    root_fd: Fd,
    compiled: Option<&'q CompiledQuery<'static>>,
    now_secs: u64,
    query_max_depth: u32,
    cfg: WalkConfig,
    deadline: Instant,
    queue: Mutex<WorkQueue>,
    cv: Condvar,
    directories: DirectoryBudget,
    files_visited: AtomicU64,
    stop: AtomicBool,
    hit_limit_reason: Mutex<Option<&'static str>>,
}

impl BuildShared<'_> {
    fn record_limit(&self, reason: &'static str) {
        self.stop.store(true, Ordering::Relaxed);
        let mut guard = self.hit_limit_reason.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if guard.is_none() {
            *guard = Some(reason);
        }
    }
}

/// Performs ONE single parallel `getattrlistbulk` + `pread` walk that builds and atomically
/// persists the `BFX1` trigram + directory index while optionally answering `compiled` in-flight!
pub fn parallel_walk_and_build_index(
    root: &Path,
    root_hash: [u8; 32],
    compiled: Option<&CompiledQuery<'static>>,
    query_max_depth: u32,
    cfg: WalkConfig,
    index_path: &Path,
    alloc: SharedAlloc<'static>,
) -> Result<(GuardedVec<'static, Candidate<'static>>, CorpusStats, IndexBuildStats), String> {
    let root_cstr = path_to_cstring(root)?;
    let root_owned = open_dir_fd(CWD, &root_cstr)
        .map_err(|e| format!("{}: cannot open directory: {e}", root.display()))?;
    let root_fd = root_owned.fd();

    let num_threads = resolve_threads(cfg.threads);
    let timeout_ms = if cfg.timeout_ms == 0 { 30_000 } else { cfg.timeout_ms };
    let deadline = Instant::now().checked_add(Duration::from_millis(timeout_ms))
        .ok_or("walk timeout exceeds clock range")?;

    let mut initial_shallow = VecDeque::with_capacity(64);
    initial_shallow.push_back(DirTask {
        rel_path: String::new(),
        project_bucket: String::new(),
        depth: 0,
        dir_mtime_secs: 0,
        ignores: Arc::new(IgnoreStack::new(alloc)),
    });

    let walk_started_secs = now_unix_secs();
    let shared = BuildShared {
        root_fd,
        compiled,
        now_secs: walk_started_secs,
        query_max_depth,
        cfg,
        deadline,
        queue: Mutex::new(WorkQueue {
            shallow: initial_shallow,
            deep: VecDeque::with_capacity(256),
            active_workers: 0,
        }),
        cv: Condvar::new(),
        directories: DirectoryBudget::default(),
        files_visited: AtomicU64::new(0),
        stop: AtomicBool::new(false),
        hit_limit_reason: Mutex::new(None),
    };

    BrandedAlloc::scope(alloc, |cx| {
        let batches_mu = Mutex::new(Vec::with_capacity(num_threads));

        std::thread::scope(|scope| {
            for _ in 0..num_threads {
                let shared_ref = &shared;
                let batches_ref = &batches_mu;
                std::thread::Builder::new().spawn_scoped(scope, move || {
                    let batch = BuildBatch {
                        dirs: Vec::with_capacity(1024),
                        files: Vec::with_capacity(4096),
                        trigrams: GuardedVec::new_in(alloc),
                        cands: BrandedVec::new(),
                        stats: CorpusStats::default(),
                        files_read: 0,
                        bytes_read: 0,
                    };
                    let mut batch = LinearGuard::new(batch, move |batch| {
                        batch.cands.free(cx);
                    });
                    let mut scratch = WorkerScratch::new();

                    loop {
                        let task = pop_work(&shared_ref.queue, &shared_ref.cv, &shared_ref.stop);
                        let Some(task) = task else {
                            break;
                        };
                        scratch.child_batch.clear();
                        process_directory_for_build(shared_ref, task, &mut scratch, &mut batch, cx, alloc);
                        push_children(
                            &shared_ref.queue,
                            &shared_ref.cv,
                            &shared_ref.stop,
                            &mut scratch.child_batch,
                        );
                    }

                    batches_ref.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push(batch);
                }).map_err(|e| format!("cannot start walk worker: {e}"))?;
            }
            Ok::<(), String>(())
        })?;

        close(root_owned).map_err(|e| format!("{}: cannot close search root: {e}", root.display()))?;

        let batches = batches_mu.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
        let total_dirs: usize = batches.iter().map(|b| b.dirs.len()).sum();
        let total_files: usize = batches.iter().map(|b| b.files.len()).sum();
        let total_tris: usize = batches.iter().map(|b| b.trigrams.len()).sum();
        let total_cands: usize = batches.iter().map(|b| b.cands.len()).sum();

        let idx_cfg = IndexConfig {
            include_hidden: cfg.include_hidden,
            no_ignore: cfg.no_ignore,
            max_depth: cfg.max_depth,
            max_file_size: cfg.max_file_size,
        };
        let mut builder = IndexBuilder::new(root_hash, idx_cfg, walk_started_secs, alloc);
        builder.reserve_hint(total_dirs, total_files, total_tris);

        let mut merged_cands = GuardedVec::new_in(alloc);
        merged_cands.try_reserve(total_cands).map_err(|e| format!("cannot allocate index candidates: {e}"))?;
        let mut merged_stats = CorpusStats::default();
        let mut total_files_read = 0u64;
        let mut total_bytes_read = 0u64;

        for mut batch in batches {
            merged_stats.merge(&batch.stats);
            total_files_read = total_files_read.saturating_add(batch.files_read);
            total_bytes_read = total_bytes_read.saturating_add(batch.bytes_read);
            merge_records(&mut merged_cands, &mut batch.cands)
                .map_err(|e| format!("cannot merge index candidates: {e}"))?;
            for d in &batch.dirs {
                builder.add_dir(
                    &d.rel_path,
                    &d.project_bucket,
                    d.depth,
                    d.is_project_root,
                    d.dir_mtime_secs,
                );
            }
            let tri_slice = batch.trigrams.as_slice();
            for f in &batch.files {
                builder.add_file_with_trigrams(
                    FileInput {
                        rel_path: &f.rel_path,
                        project_bucket: &f.project_bucket,
                        depth: f.depth,
                        size: f.size,
                        mtime_secs: f.mtime_secs,
                        file_class: f.file_class,
                    },
                    f.doc_len_approx,
                    f.always_scan,
                    f.content_indexed,
                    tri_slice.get(f.tri_start..f.tri_start.checked_add(f.tri_len)
                        .ok_or("worker trigram range overflow")?)
                        .ok_or("worker trigram range outside batch")?,
                );
            }
        }

        let hit_limit = *shared.hit_limit_reason.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        merged_stats.hit_limit = hit_limit;

        let (index_bytes, header) = builder
            .finish_to_bytes()
            .map_err(|e| format!("failed to serialize index: {e}"))?;
        if hit_limit.is_none() {
            write_index_atomic(index_path, index_bytes.as_slice())?;
        }

        let build_stats = IndexBuildStats {
            dirs_indexed: u64::from(header.dir_count),
            files_indexed: u64::from(header.file_count),
            content_files_indexed: header.total_files_indexed,
            always_scan_files: u64::from(header.always_scan_count),
            trigrams_count: u64::from(header.trigram_count),
            index_bytes: index_bytes.len(),
            files_read: total_files_read,
            bytes_read: total_bytes_read,
            unchanged_reused: 0,
            changed_reindexed: u64::from(header.file_count),
            deleted_removed: 0,
            hit_limit,
        };

        Ok((merged_cands, merged_stats, build_stats))
    })
}

fn process_directory_for_build<'id>(
    shared: &BuildShared<'_>,
    task: DirTask,
    scratch: &mut WorkerScratch,
    batch: &mut BuildBatch<'id>,
    cx: &BrandedAlloc<'id, SharedAlloc<'static>>,
    alloc: SharedAlloc<'static>,
) {
    if task.depth == 0 && !shared.directories.reserve(shared.cfg.max_dirs, "", "", &shared.hit_limit_reason) {
        return;
    }
    if Instant::now() >= shared.deadline {
        shared.record_limit("timeout_ms");
        return;
    }

    // Hold the read-only directory through every use of its raw descriptor.
    let owned_dir = if task.rel_path.is_empty() {
        None
    } else {
        match open_dir_fd_bytes(shared.root_fd, &task.rel_path) {
            Ok(fd) => Some(fd),
            Err(error) => {
                if !skip_child_error(error, task.depth) {
                    shared.record_limit(error.name());
                }
                return;
            }
        }
    };
    let dir_fd = owned_dir.as_ref().map_or(shared.root_fd, OwnedFd::fd);

    batch.stats.total_dirs_scanned += 1;

    let DirMarkers { has_project_marker, has_gitignore, has_dot_ignore } =
        match scratch.read_entries(dir_fd, shared.cfg.no_ignore) {
            Ok(markers) => markers,
            Err(error) => {
                if !skip_child_error(error, task.depth) {
                    shared.record_limit(error.name());
                }
                return;
            }
        };

    let current_project_bucket: &str = if has_project_marker && !task.rel_path.is_empty() {
        &task.rel_path
    } else {
        &task.project_bucket
    };

    if task.depth > 0 {
        batch.dirs.push(WorkerDir {
            rel_path: task.rel_path.clone(),
            project_bucket: current_project_bucket.to_owned(),
            depth: task.depth,
            is_project_root: has_project_marker,
            dir_mtime_secs: task.dir_mtime_secs,
        });

        if let Some(cq) = shared.compiled {
            let q = &cq.legacy;
            let (d_parent, d_base) = split_path(&task.rel_path);
            if u32::from(task.depth) <= shared.query_max_depth
                && q.type_filter != TypeFilter::FilesOnly
                && !shared.cfg.content_only
                && cq.passes_fast_meta(
                    true,
                    &task.rel_path,
                    d_base,
                    None,
                    u32::from(task.depth),
                    0,
                    task.dir_mtime_secs,
                    shared.now_secs,
                    FileClass::OtherText,
                )
            {
                let pm = score_path_against_query(&task.rel_path, q, false);
                let dir_ok = if cq.strict_boolean {
                    let dctx = DocEvalContext {
                        is_dir: true,
                        rel_path: &task.rel_path,
                        basename: d_base,
                        parent: d_parent,
                        ext: None,
                        depth: u32::from(task.depth),
                        file_size: 0,
                        mtime_secs: task.dir_mtime_secs,
                        now_secs: shared.now_secs,
                        file_class: FileClass::OtherText,
                        content_bytes: None,
                        code_symbols: None,
                        pdf: None,
                        video: None,
                        image: None,
                        subtitle_text: None,
                        case_sensitive: q.case_sensitive,
                    };
                    eval_query_on_doc(cq, &dctx)
                } else {
                    pm.any_hit()
                };
                if dir_ok {
                    record_path_df(&mut batch.stats, pm, q.terms.len());
                    let Ok((rp, pb)) = candidate_paths(&task.rel_path, current_project_bucket, alloc) else {
                        shared.record_limit("cannot allocate candidate paths");
                        return;
                    };
                    let extra_score = if !pm.any_hit() { 8.0 } else { 0.0 };
                    if batch.cands.try_push(cx, Candidate {
                        kind: EntryKind::Dir,
                        rel_path: rp,
                        project_bucket: pb,
                        depth: task.depth,
                        is_project_root: has_project_marker,
                        mtime_secs: task.dir_mtime_secs,
                        file_size: 0,
                        file_class: FileClass::OtherText,
                        path_match: pm,
                        content: None,
                        extra_score,
                        extra_boost: 1.0,
                        meta_snippets: GuardedVec::new_in(alloc),
                    }).is_err() {
                        shared.record_limit("cannot allocate directory candidate");
                        return;
                    }
                }
            }
        }
    }

    let Some(next_depth) = task.child_depth(shared.cfg.max_depth) else {
        return;
    };

    let ignores = match load_ignores(dir_fd, &task.rel_path, task.ignores, has_gitignore, has_dot_ignore, alloc) {
        Ok(stack) => stack,
        Err(reason) => {
            shared.record_limit(reason);
            return;
        }
    };

    scratch.path_scratch.clear();
    if !task.rel_path.is_empty() {
        scratch.path_scratch.push_str(&task.rel_path);
        scratch.path_scratch.push('/');
    }
    let prefix_len = scratch.path_scratch.len();
    let mut pbuf = [0u8; 4096];

    for ent in scratch.entries.iter().copied() {
        if Instant::now() >= shared.deadline {
            shared.record_limit("timeout_ms");
            break;
        }
        if shared.stop.load(Ordering::Relaxed) {
            break;
        }
        let Some(name) = ent.name(&scratch.name_pool) else {
            shared.record_limit("invalid entry name");
            break;
        };

        if !shared.cfg.include_hidden && name.starts_with('.') {
            continue;
        }
        if ent.is_dir && !shared.cfg.no_ignore && is_default_noise_dir(name) {
            continue;
        }

        scratch.path_scratch.truncate(prefix_len);
        scratch.path_scratch.push_str(name);
        let child_rel = scratch.path_scratch.as_str();
        if child_rel.len() > MAX_REL_PATH_BYTES {
            shared.record_limit("relative path exceeds 4096 bytes");
            break;
        }

        if !shared.cfg.no_ignore && ignores.is_ignored(child_rel, name, ent.is_dir, alloc) {
            continue;
        }

        if ent.is_dir {
            if !shared.directories.reserve(
                shared.cfg.max_dirs, child_rel, current_project_bucket, &shared.hit_limit_reason,
            ) {
                continue;
            }
            scratch.child_batch.push(DirTask {
                rel_path: child_rel.to_owned(),
                project_bucket: current_project_bucket.to_owned(),
                depth: next_depth,
                dir_mtime_secs: ent.mtime_secs,
                ignores: Arc::clone(&ignores),
            });
            continue;
        }

        if !ent.is_file {
            continue;
        }

        if !claim_visit(&shared.files_visited, shared.cfg.max_files) {
            shared.record_limit("max_files");
            break;
        }
        batch.stats.total_files_scanned += 1;

        let ext = file_extension(name);
        let file_class = classify_file(name);
        let is_pdf = is_pdf_ext(ext);
        let skip_huge_lock = file_class == FileClass::LockOrGenerated && ent.size > (256 << 10);
        let should_index_content = (!file_class.skip_content_scan() || is_pdf)
            && !skip_huge_lock
            && ent.size > 0
            && ent.size <= shared.cfg.max_file_size;

        let mut doc_len_approx = 0u32;
        let mut always_scan = false;
        let mut content_indexed = false;
        let tri_start = batch.trigrams.len();

        let (query_eligible, path_match) = match shared.compiled {
            Some(cq)
                if cq.legacy.type_filter != TypeFilter::DirsOnly
                    && u32::from(next_depth) <= shared.query_max_depth
                    && cq.passes_fast_meta(
                        false,
                        child_rel,
                        name,
                        ext,
                        u32::from(next_depth),
                        ent.size,
                        ent.mtime_secs,
                        shared.now_secs,
                        file_class,
                    ) =>
            {
                let pm = score_path_against_query(child_rel, &cq.legacy, false);
                (!pm.excluded || cq.strict_boolean, pm)
            }
            Some(_) | None => (false, PathMatchSummary::empty()),
        };

        let mut read_data = None;

        if should_index_content {
            let read = usize::try_from(ent.size).ok().and_then(|want| {
                read_file_at_fd_into(dir_fd, name, ReadSize::Exact(want), &mut scratch.read_buf, &mut pbuf)
            });
            if let Some(data) = read.and_then(|n| scratch.read_buf.get(..n)) {
                let filled = data.len();
                batch.files_read = batch.files_read.saturating_add(1);
                batch.bytes_read = batch.bytes_read.saturating_add(count_u64(filled));
                batch.stats.total_files_read = batch.files_read;
                batch.stats.total_bytes_read = batch.bytes_read;
                read_data = Some(data);
                if is_pdf {
                    let pdf_doc = extract_pdf(data, PdfLimits::standard(), alloc);
                    if !pdf_doc.text.is_empty() {
                        let dl = u32::try_from((pdf_doc.text.len() / 5).max(1)).unwrap_or(u32::MAX);
                        batch.stats.total_doc_len_sum = batch.stats.total_doc_len_sum.saturating_add(u64::from(dl));
                        doc_len_approx = dl;
                        content_indexed = true;
                        match scratch.extractor.extract_into(pdf_doc.text.as_bytes(), &mut batch.trigrams) {
                            ExtractOutcome::Indexed(_) => {}
                            ExtractOutcome::Overflow => always_scan = true,
                        }
                    }
                } else {
                    let dl = u32::try_from((filled / 5).max(1)).unwrap_or(u32::MAX);
                    batch.stats.total_doc_len_sum = batch.stats.total_doc_len_sum.saturating_add(u64::from(dl));
                    if !is_likely_binary(data) {
                        doc_len_approx = dl;
                        content_indexed = true;
                        match scratch.extractor.extract_into(data, &mut batch.trigrams) {
                            ExtractOutcome::Indexed(_) => {}
                            ExtractOutcome::Overflow => always_scan = true,
                        }
                    }
                }
            }
        }

        // Never cache a failed or short read as an unchanged file with no
        // postings. The in-flight query may still match its name.
        if should_index_content && read_data.is_none() {
            let mut limit = shared.hit_limit_reason.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
            limit.get_or_insert("incomplete file read");
        } else {
            batch.files.push(WorkerFile {
                rel_path: child_rel.to_owned(),
                project_bucket: current_project_bucket.to_owned(),
                depth: next_depth,
                size: ent.size,
                mtime_secs: ent.mtime_secs,
                file_class,
                doc_len_approx,
                always_scan,
                content_indexed,
                tri_start,
                tri_len: batch.trigrams.len() - tri_start,
            });
        }

        if query_eligible {
            if let Some(cq) = shared.compiled {
                let rich_opt = if let Some(data) = read_data {
                    evaluate_file_rich_with_bytes(
                        dir_fd,
                        name,
                        child_rel,
                        name,
                        ext,
                        u32::from(next_depth),
                        ent.size,
                        ent.mtime_secs,
                        shared.now_secs,
                        file_class,
                        cq,
                        path_match,
                        shared.cfg,
                        Some(data),
                        &mut pbuf,
                        alloc,
                    )
                } else {
                    evaluate_file_rich(
                        dir_fd,
                        name,
                        child_rel,
                        name,
                        ext,
                        u32::from(next_depth),
                        ent.size,
                        ent.mtime_secs,
                        shared.now_secs,
                        file_class,
                        cq,
                        path_match,
                        shared.cfg,
                        &mut scratch.read_buf,
                        &mut pbuf,
                        None,
                        alloc,
                    )
                };
                if let Some(rich) = rich_opt {
                    record_file_df(&mut batch.stats, path_match, rich.content.as_ref(), cq.legacy.terms.len());
                    let Ok((rp, pb)) = candidate_paths(child_rel, current_project_bucket, alloc) else {
                        shared.record_limit("cannot allocate candidate paths");
                        break;
                    };
                    if batch.cands.try_push(cx, Candidate {
                        kind: EntryKind::File,
                        rel_path: rp,
                        project_bucket: pb,
                        depth: next_depth,
                        is_project_root: false,
                        mtime_secs: ent.mtime_secs,
                        file_size: ent.size,
                        file_class,
                        path_match,
                        content: rich.content,
                        extra_score: rich.extra_score,
                        extra_boost: rich.extra_boost,
                        meta_snippets: rich.meta_snippets,
                    }).is_err() {
                        shared.record_limit("cannot allocate file candidate");
                        break;
                    }
                }
            }
        }
    }
}

struct RefreshBatch<'id> {
    dirs: BrandedVec<'id, DirInput<'static>>,
    kept: BrandedVec<'id, KeptFileInput<'static>>,
    changed: BrandedVec<'id, ChangedFileInput<'static>>,
    files_read: u64,
    bytes_read: u64,
}

struct RefreshShared<'v> {
    root_fd: Fd,
    old_view: IndexView<'v>,
    cfg: WalkConfig,
    deadline: Instant,
    queue: Mutex<WorkQueue>,
    cv: Condvar,
    directories: DirectoryBudget,
    files_visited: AtomicU64,
    stop: AtomicBool,
    hit_limit_reason: Mutex<Option<&'static str>>,
}

impl RefreshShared<'_> {
    fn record_limit(&self, reason: &'static str) {
        self.stop.store(true, Ordering::Relaxed);
        let mut guard = self.hit_limit_reason.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if guard.is_none() {
            *guard = Some(reason);
        }
    }
}

/// Runs a parallel metadata-only `getattrlistbulk` freshness sweep against `old_view`, re-reading
/// ONLY added/modified files, removing deleted files, and atomically persisting the updated `BFX1`.
pub fn incremental_refresh_index(
    root: &Path,
    old_view: &IndexView<'_>,
    cfg: WalkConfig,
    index_path: &Path,
    alloc: SharedAlloc<'static>,
) -> Result<(GuardedVec<'static, u8>, IndexBuildStats), String> {
    let root_cstr = path_to_cstring(root)?;
    let root_owned = open_dir_fd(CWD, &root_cstr)
        .map_err(|e| format!("{}: cannot open directory: {e}", root.display()))?;
    let root_fd = root_owned.fd();

    let walk_started_secs = now_unix_secs();
    let num_threads = resolve_threads(cfg.threads);
    let timeout_ms = if cfg.timeout_ms == 0 { 30_000 } else { cfg.timeout_ms };
    let deadline = Instant::now().checked_add(Duration::from_millis(timeout_ms))
        .ok_or("refresh timeout exceeds the monotonic clock range")?;

    let mut initial_shallow = VecDeque::with_capacity(64);
    initial_shallow.push_back(DirTask {
        rel_path: String::new(),
        project_bucket: String::new(),
        depth: 0,
        dir_mtime_secs: 0,
        ignores: Arc::new(IgnoreStack::new(alloc)),
    });

    let shared = RefreshShared {
        root_fd,
        old_view: *old_view,
        cfg,
        deadline,
        queue: Mutex::new(WorkQueue {
            shallow: initial_shallow,
            deep: VecDeque::with_capacity(256),
            active_workers: 0,
        }),
        cv: Condvar::new(),
        directories: DirectoryBudget::default(),
        files_visited: AtomicU64::new(0),
        stop: AtomicBool::new(false),
        hit_limit_reason: Mutex::new(None),
    };

    let (all_dirs, all_kept, all_changed, files_read, bytes_read) = BrandedAlloc::scope(alloc, |cx| {
        let batches_mu = Mutex::new(Vec::with_capacity(num_threads));

        std::thread::scope(|scope| {
            for _ in 0..num_threads {
                let shared_ref = &shared;
                let batches_ref = &batches_mu;
                std::thread::Builder::new().spawn_scoped(scope, move || {
                    let batch = RefreshBatch {
                        dirs: BrandedVec::new(),
                        kept: BrandedVec::new(),
                        changed: BrandedVec::new(),
                        files_read: 0,
                        bytes_read: 0,
                    };
                    let mut batch = LinearGuard::new(batch, move |batch| {
                        batch.dirs.free(cx);
                        batch.kept.free(cx);
                        batch.changed.free(cx);
                    });
                    let mut scratch = WorkerScratch::new();

                    loop {
                        let task = pop_work(&shared_ref.queue, &shared_ref.cv, &shared_ref.stop);
                        let Some(task) = task else {
                            break;
                        };
                        scratch.child_batch.clear();
                        process_directory_for_refresh(shared_ref, task, &mut scratch, &mut batch, cx, alloc);
                        push_children(
                            &shared_ref.queue,
                            &shared_ref.cv,
                            &shared_ref.stop,
                            &mut scratch.child_batch,
                        );
                    }

                    batches_ref.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push(batch);
                }).map_err(|e| format!("cannot start refresh worker: {e}"))?;
            }
            Ok::<(), String>(())
        })?;

        close(root_owned).map_err(|e| format!("{}: cannot close search root: {e}", root.display()))?;

        let batches = batches_mu.into_inner().map_err(|e| format!("refresh batch lock poisoned: {e}"))?;
        let total_dirs: usize = batches.iter().map(|b| b.dirs.len()).sum();
        let total_kept: usize = batches.iter().map(|b| b.kept.len()).sum();
        let total_changed: usize = batches.iter().map(|b| b.changed.len()).sum();

        let mut all_dirs = GuardedVec::new_in(alloc);
        all_dirs.try_reserve(total_dirs).map_err(|e| format!("cannot allocate refresh records: {e}"))?;
        let mut all_kept = GuardedVec::new_in(alloc);
        all_kept.try_reserve(total_kept).map_err(|e| format!("cannot allocate refresh records: {e}"))?;
        let mut all_changed = GuardedVec::new_in(alloc);
        all_changed.try_reserve(total_changed).map_err(|e| format!("cannot allocate refresh records: {e}"))?;

        let mut files_read = 0u64;
        let mut bytes_read = 0u64;

        for mut batch in batches {
            files_read = files_read.saturating_add(batch.files_read);
            bytes_read = bytes_read.saturating_add(batch.bytes_read);
            merge_records(&mut all_dirs, &mut batch.dirs)
                .map_err(|e| format!("cannot merge refresh directory records: {e}"))?;
            merge_records(&mut all_kept, &mut batch.kept)
                .map_err(|e| format!("cannot merge reused records: {e}"))?;
            merge_records(&mut all_changed, &mut batch.changed)
                .map_err(|e| format!("cannot merge changed records: {e}"))?;
        }

        Ok::<_, String>((all_dirs, all_kept, all_changed, files_read, bytes_read))
    })?;

    let unchanged_reused = count_u64(all_kept.len());
    let changed_reindexed = count_u64(all_changed.len());
    let old_count = count_u64(old_view.file_count());
    let deleted_removed = old_count.saturating_sub(unchanged_reused);
    let hit_limit = *shared.hit_limit_reason.lock().map_err(|e| format!("refresh limit lock poisoned: {e}"))?;

    if let Some(reason) = hit_limit {
        return Err(format!(
            "incremental refresh walk incomplete (hit {reason}); preserving existing index at {}",
            index_path.display()
        ));
    }

    let (new_bytes, header) = update_index_incremental(
        old_view,
        walk_started_secs,
        all_dirs,
        all_kept,
        all_changed,
        alloc,
    )
    .map_err(|e| format!("failed to incrementally update index: {e}"))?;

    write_index_atomic(index_path, new_bytes.as_slice())?;

    let stats = IndexBuildStats {
        dirs_indexed: u64::from(header.dir_count),
        files_indexed: u64::from(header.file_count),
        content_files_indexed: header.total_files_indexed,
        always_scan_files: u64::from(header.always_scan_count),
        trigrams_count: u64::from(header.trigram_count),
        index_bytes: new_bytes.len(),
        files_read,
        bytes_read,
        unchanged_reused,
        changed_reindexed,
        deleted_removed,
        hit_limit,
    };

    Ok((new_bytes, stats))
}

fn process_directory_for_refresh<'id>(
    shared: &RefreshShared<'_>,
    task: DirTask,
    scratch: &mut WorkerScratch,
    batch: &mut RefreshBatch<'id>,
    cx: &BrandedAlloc<'id, SharedAlloc<'static>>,
    alloc: SharedAlloc<'static>,
) {
    if task.depth == 0 && !shared.directories.reserve(shared.cfg.max_dirs, "", "", &shared.hit_limit_reason) {
        return;
    }
    if Instant::now() >= shared.deadline {
        shared.record_limit("timeout_ms");
        return;
    }

    // Hold the read-only directory through every use of its raw descriptor.
    let owned_dir = if task.rel_path.is_empty() {
        None
    } else {
        match open_dir_fd_bytes(shared.root_fd, &task.rel_path) {
            Ok(fd) => Some(fd),
            Err(error) => {
                if !skip_child_error(error, task.depth) {
                    shared.record_limit(error.name());
                }
                return;
            }
        }
    };
    let dir_fd = owned_dir.as_ref().map_or(shared.root_fd, OwnedFd::fd);

    let DirMarkers { has_project_marker, has_gitignore, has_dot_ignore } =
        match scratch.read_entries(dir_fd, shared.cfg.no_ignore) {
            Ok(markers) => markers,
            Err(error) => {
                if !skip_child_error(error, task.depth) {
                    shared.record_limit(error.name());
                }
                return;
            }
        };

    let current_project_bucket: &str = if has_project_marker && !task.rel_path.is_empty() {
        &task.rel_path
    } else {
        &task.project_bucket
    };

    if task.depth > 0 {
        let mut rp = OwnString::new_in(alloc);
        if rp.try_push_str(&task.rel_path).is_err() {
            shared.record_limit("cannot allocate refresh path");
            return;
        }
        let mut pb = OwnString::new_in(alloc);
        if pb.try_push_str(current_project_bucket).is_err() {
            shared.record_limit("cannot allocate refresh path");
            return;
        }
        if batch.dirs.try_push(cx, DirInput {
            rel_path: rp,
            project_bucket: pb,
            depth: task.depth,
            is_project_root: has_project_marker,
            dir_mtime_secs: task.dir_mtime_secs,
        }).is_err() {
            shared.record_limit("cannot allocate refresh record");
            return;
        }
    }

    let Some(next_depth) = task.child_depth(shared.cfg.max_depth) else {
        return;
    };

    let ignores = match load_ignores(dir_fd, &task.rel_path, task.ignores, has_gitignore, has_dot_ignore, alloc) {
        Ok(stack) => stack,
        Err(reason) => {
            shared.record_limit(reason);
            return;
        }
    };

    scratch.path_scratch.clear();
    if !task.rel_path.is_empty() {
        scratch.path_scratch.push_str(&task.rel_path);
        scratch.path_scratch.push('/');
    }
    let prefix_len = scratch.path_scratch.len();
    let mut pbuf = [0u8; 4096];

    for &ent in &scratch.entries {
        if Instant::now() >= shared.deadline {
            shared.record_limit("timeout_ms");
            break;
        }
        if shared.stop.load(Ordering::Relaxed) {
            break;
        }
        let Some(name) = ent.name(&scratch.name_pool) else {
            shared.record_limit("invalid entry name");
            break;
        };

        if !shared.cfg.include_hidden && name.starts_with('.') {
            continue;
        }
        if ent.is_dir && !shared.cfg.no_ignore && is_default_noise_dir(name) {
            continue;
        }

        scratch.path_scratch.truncate(prefix_len);
        scratch.path_scratch.push_str(name);
        let child_rel = scratch.path_scratch.as_str();
        if child_rel.len() > MAX_REL_PATH_BYTES {
            shared.record_limit("relative path exceeds 4096 bytes");
            break;
        }

        if !shared.cfg.no_ignore && ignores.is_ignored(child_rel, name, ent.is_dir, alloc) {
            continue;
        }

        if ent.is_dir {
            if !shared.directories.reserve(
                shared.cfg.max_dirs, child_rel, current_project_bucket, &shared.hit_limit_reason,
            ) {
                continue;
            }
            scratch.child_batch.push(DirTask {
                rel_path: child_rel.to_owned(),
                project_bucket: current_project_bucket.to_owned(),
                depth: next_depth,
                dir_mtime_secs: ent.mtime_secs,
                ignores: Arc::clone(&ignores),
            });
            continue;
        }

        if !ent.is_file {
            continue;
        }

        if !claim_visit(&shared.files_visited, shared.cfg.max_files) {
            shared.record_limit("max_files");
            break;
        }

        let file_class = classify_file(name);

        // Fast O(log N) lock-free lookup in `old_view`: unchanged files need ZERO disk reads!
        // Apply the racy-second guard (`ent.mtime_secs >= old_built_at`): any file modified during
        // or after the second the previous index walk started is re-read so equal-length edits
        // within the same integer second never retain stale postings.
        if let Some(old_rec) = shared.old_view.find_file_by_path(child_rel) {
            let old_built_at = shared.old_view.header().built_at_secs;
            let racy_same_sec = old_built_at > 0 && ent.mtime_secs >= old_built_at;
            if !racy_same_sec
                && old_rec.size == ent.size
                && old_rec.mtime_secs == ent.mtime_secs
                && old_rec.file_class == file_class
            {
                let mut rp = OwnString::new_in(alloc);
                if rp.try_push_str(child_rel).is_err() {
                    shared.record_limit("cannot allocate refresh path");
                    return;
                }
                let mut pb = OwnString::new_in(alloc);
                if pb.try_push_str(current_project_bucket).is_err() {
                    shared.record_limit("cannot allocate refresh path");
                    return;
                }
                if batch.kept.try_push(cx, KeptFileInput {
                    old_file_id: old_rec.file_id,
                    rel_path: rp,
                    project_bucket: pb,
                    depth: next_depth,
                    size: ent.size,
                    mtime_secs: ent.mtime_secs,
                    file_class,
                    doc_len_approx: old_rec.doc_len_approx,
                    always_scan: old_rec.always_scan,
                    content_indexed: old_rec.content_indexed,
                }).is_err() {
                    shared.record_limit("cannot allocate refresh record");
                    return;
                }
                continue;
            }
        }

        // Added or modified file: `pread` ONLY this file and extract its trigrams!
        let mut doc_len_approx = 0u32;
        let mut always_scan = false;
        let mut content_indexed = false;
        let mut trigrams = GuardedVec::new_in(alloc);

        let skip_huge_lock = file_class == FileClass::LockOrGenerated && ent.size > (256 << 10);
        let is_pdf = is_pdf_ext(file_extension(name));
        if (!file_class.skip_content_scan() || is_pdf)
            && !skip_huge_lock
            && ent.size > 0
            && ent.size <= shared.cfg.max_file_size
        {
            let Ok(want) = usize::try_from(ent.size) else {
                shared.record_limit("file size exceeds address space");
                break;
            };
            if let Some(filled) = read_file_at_fd_into(dir_fd, name, ReadSize::Exact(want), &mut scratch.read_buf, &mut pbuf)
            {
                batch.files_read = batch.files_read.saturating_add(1);
                batch.bytes_read = batch.bytes_read.saturating_add(count_u64(filled));
                let Some(data) = scratch.read_buf.get(..filled) else {
                    shared.record_limit("invalid read length");
                    break;
                };
                if is_pdf {
                    let pdf_doc = extract_pdf(data, PdfLimits::standard(), alloc);
                    if !pdf_doc.text.is_empty() {
                        doc_len_approx = u32::try_from((pdf_doc.text.len() / 5).max(1)).unwrap_or(u32::MAX);
                        content_indexed = true;
                        match scratch.extractor.extract_into(pdf_doc.text.as_bytes(), &mut trigrams) {
                            ExtractOutcome::Indexed(_) => {}
                            ExtractOutcome::Overflow => always_scan = true,
                        }
                    }
                } else if !is_likely_binary(data) {
                    doc_len_approx = u32::try_from((filled / 5).max(1)).unwrap_or(u32::MAX);
                    content_indexed = true;
                    match scratch.extractor.extract_into(data, &mut trigrams) {
                        ExtractOutcome::Indexed(_) => {}
                        ExtractOutcome::Overflow => always_scan = true,
                    }
                }
            } else {
                shared.record_limit("incomplete file read");
                break;
            }
        }

        let mut rp = OwnString::new_in(alloc);
        if rp.try_push_str(child_rel).is_err() {
            shared.record_limit("cannot allocate refresh path");
            return;
        }
        let mut pb = OwnString::new_in(alloc);
        if pb.try_push_str(current_project_bucket).is_err() {
            shared.record_limit("cannot allocate refresh path");
            return;
        }
        if batch.changed.try_push(cx, ChangedFileInput {
            rel_path: rp,
            project_bucket: pb,
            depth: next_depth,
            size: ent.size,
            mtime_secs: ent.mtime_secs,
            file_class,
            doc_len_approx,
            always_scan,
            content_indexed,
            trigrams,
        }).is_err() {
            shared.record_limit("cannot allocate refresh record");
            return;
        }
    }
}

/// Detailed phase timing breakdown (in microseconds) for indexed warm searches.
#[derive(Clone, Copy, Debug, Default)]
pub struct SearchPhaseTimings {
    pub path_scan_us: u64,
    pub trigram_query_us: u64,
    pub candidate_read_us: u64,
    pub merge_us: u64,
    pub candidates_selected: usize,
    pub candidates_filtered: usize,
    pub meta_chunks_verified: usize,
    pub posting_chunks_verified: usize,
    pub total_chunks: usize,
}

/// Fast warm search over a verified `IndexView`:
/// 1. Scores ALL indexed directories & file paths in-memory in parallel (< 8 ms for 500k files!).
/// 2. Queries the inverted trigram index with on-demand per-1-MiB-chunk Merkle verification (< 10 ms!).
/// 3. Parallel `openat` + `pread` + SIMD / multimodal (`bfind-extract`) / boolean (`bfind-expr`) /
///    GPU Bloom (`bfind-gpu`) evaluation on ONLY the selected candidate files!
pub fn search_with_index(
    root: &Path,
    view: &IndexView<'_>,
    compiled: &CompiledQuery<'static>,
    cfg: WalkConfig,
    max_content_candidates: usize,
    alloc: SharedAlloc<'static>,
) -> Result<(GuardedVec<'static, Candidate<'static>>, CorpusStats, SearchPhaseTimings), String> {
    let query = &compiled.legacy;
    let now_secs = now_unix_secs();
    let mut timings = SearchPhaseTimings {
        meta_chunks_verified: view.meta_verified_chunks(),
        total_chunks: view.chunk_count(),
        ..SearchPhaseTimings::default()
    };
    let t_path = Instant::now();
    let num_threads = resolve_threads(cfg.threads);
    let mut stats = CorpusStats::default();
    stats.total_dirs_scanned = count_u64(view.dir_count());
    stats.total_files_scanned = count_u64(view.file_count());

    let needs_extra_file_pool = compiled.allows_termless_match
        || compiled.has_termless_branch
        || compiled.needs_pdf
        || compiled.needs_video_meta
        || compiled.needs_image_meta
        || compiled.needs_subtitles
        || (compiled.strict_boolean && query.terms.is_empty());

    // 1. Score ALL directories & file paths directly from the flat verified index arena!
    struct PathChunkResult {
        path_hits: Vec<(u32, PathMatchSummary)>,
        excluded_ids: Vec<u32>,
        extra_scan_ids: Vec<u32>,
        dir_stats: CorpusStats,
    }

    let (mut merged_cands, path_hits, excluded_ids, extra_scan_ids) = BrandedAlloc::scope(alloc, |cx| {
        let score_chunk = |d_start: usize, d_end: usize, f_start: usize, f_end: usize| -> Result<_, String> {
            let mut dir_cands = LinearGuard::new(BrandedVec::new(), move |v| v.free(cx));
            let mut path_hits = Vec::new();
            let mut excluded_ids = Vec::new();
            let mut extra_scan_ids = Vec::new();
            let mut dir_stats = CorpusStats::default();

            let term_count = query.terms.len().min(MAX_TERMS);
            let want_dirs = query.type_filter != TypeFilter::FilesOnly && !cfg.content_only;
            let want_files = query.type_filter != TypeFilter::DirsOnly;

            if want_dirs {
                for di in d_start..d_end {
                    let Some(d) = view.dir(di) else {
                        continue;
                    };
                    if u32::from(d.depth) > cfg.max_depth {
                        continue;
                    }
                    let (d_parent, d_base) = split_path(d.rel_path);
                    if !compiled.passes_fast_meta(
                        true,
                        d.rel_path,
                        d_base,
                        None,
                        u32::from(d.depth),
                        0,
                        d.dir_mtime_secs,
                        now_secs,
                        FileClass::OtherText,
                    ) {
                        continue;
                    }
                    let pm = score_path_against_query(d.rel_path, query, false);
                    let dir_ok = if compiled.strict_boolean {
                        let dctx = DocEvalContext {
                            is_dir: true,
                            rel_path: d.rel_path,
                            basename: d_base,
                            parent: d_parent,
                            ext: None,
                            depth: u32::from(d.depth),
                            file_size: 0,
                            mtime_secs: d.dir_mtime_secs,
                            now_secs,
                            file_class: FileClass::OtherText,
                            content_bytes: None,
                            code_symbols: None,
                            pdf: None,
                            video: None,
                            image: None,
                            subtitle_text: None,
                            case_sensitive: query.case_sensitive,
                        };
                        eval_query_on_doc(compiled, &dctx)
                    } else {
                        pm.any_hit()
                    };
                    if dir_ok {
                        record_path_df(&mut dir_stats, pm, term_count);
                        let (rp, pb) = candidate_paths(d.rel_path, d.project_bucket, alloc)?;
                        let extra_score = if !pm.any_hit() { 8.0 } else { 0.0 };
                        dir_cands.try_push(cx, Candidate {
                            kind: EntryKind::Dir,
                            rel_path: rp,
                            project_bucket: pb,
                            depth: d.depth,
                            is_project_root: d.is_project_root,
                            mtime_secs: d.dir_mtime_secs,
                            file_size: 0,
                            file_class: FileClass::OtherText,
                            path_match: pm,
                            content: None,
                            extra_score,
                            extra_boost: 1.0,
                            meta_snippets: GuardedVec::new_in(alloc),
                        }).map_err(|e| format!("cannot allocate directory candidate: {}", e.why))?;
                    }
                }
            }

            if want_files {
                let need_full_rec = compiled.size_filter.is_some()
                    || compiled.mtime_filter.is_some()
                    || compiled.required_kinds_mask != 0
                    || needs_extra_file_pool;
                for fi in f_start..f_end {
                    let fid = u32::try_from(fi).map_err(|e| format!("file ID exceeds the index format: {e}"))?;
                    let (rel_path, depth, size, mtime_secs, file_class) = if need_full_rec {
                        let Some(rec) = view.file(fid) else {
                            continue;
                        };
                        (rec.rel_path, rec.depth, rec.size, rec.mtime_secs, rec.file_class)
                    } else {
                        let Some((rp, d)) = view.file_rel_path_and_depth(fid) else {
                            continue;
                        };
                        (rp, d, 0, 0, FileClass::OtherText)
                    };
                    if u32::from(depth) > cfg.max_depth {
                        continue;
                    }
                    let (_, basename) = split_path(rel_path);
                    let ext = file_extension(basename);
                    if !compiled.passes_fast_meta(
                        false,
                        rel_path,
                        basename,
                        ext,
                        u32::from(depth),
                        size,
                        mtime_secs,
                        now_secs,
                        file_class,
                    ) {
                        continue;
                    }

                    if needs_extra_file_pool {
                        let want_extra = query.terms.is_empty()
                            || compiled.has_termless_branch
                            || (compiled.needs_pdf && is_pdf_ext(ext))
                            || (compiled.needs_video_meta && is_video_ext(ext))
                            || (compiled.needs_image_meta && is_image_ext(ext))
                            || (compiled.needs_subtitles && (is_video_ext(ext) || is_subtitle_ext(ext)));
                        let extra_cap = if max_content_candidates == usize::MAX {
                            usize::MAX
                        } else {
                            max_content_candidates.min(2_500)
                        };
                        if want_extra && extra_scan_ids.len() < extra_cap {
                            extra_scan_ids.push(fid);
                        }
                    }

                    if !query.terms.is_empty() {
                        let pm = score_path_against_query(rel_path, query, false);
                        if pm.excluded && !compiled.strict_boolean {
                            excluded_ids.push(fid);
                        } else if pm.any_hit() {
                            path_hits.push((fid, pm));
                        }
                    }
                }
            }

            Ok((dir_cands, PathChunkResult {
                path_hits,
                excluded_ids,
                extra_scan_ids,
                dir_stats,
            }))
        };

        let d_total = view.dir_count();
        let f_total = view.file_count();
        let path_chunks: Vec<_> = if f_total >= 16_000 && num_threads > 1 {
            let chunks = num_threads;
            let mut results: Vec<Option<_>> = (0..chunks).map(|_| None).collect();
            std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(chunks);
                for t in 0..chunks {
                    // Divide before multiplying so even usize::MAX entries can be partitioned.
                    let boundary = |total: usize, part: usize| {
                        (total / chunks) * part + (total % chunks).min(part)
                    };
                    let ds = boundary(d_total, t);
                    let de = boundary(d_total, t + 1);
                    let fs = boundary(f_total, t);
                    let fe = boundary(f_total, t + 1);
                    let worker = std::thread::Builder::new()
                        .spawn_scoped(scope, move || score_chunk(ds, de, fs, fe))
                        .map_err(|e| format!("cannot start scoring worker: {e}"))?;
                    handles.push(worker);
                }
                for (slot, h) in results.iter_mut().zip(handles.into_iter()) {
                    *slot = Some(h.join().map_err(|panic| format!("path scoring worker failed: {}", worker_panic(panic.as_ref())))??);
                }
                Ok::<(), String>(())
            })?;
            results.into_iter().flatten().collect()
        } else {
            vec![score_chunk(0, d_total, 0, f_total)?]
        };

        let mut merged_cands = GuardedVec::new_in(alloc);
        let mut path_hits: Vec<(u32, PathMatchSummary)> = Vec::new();
        let mut excluded_ids: Vec<u32> = Vec::new();
        let mut extra_scan_ids: Vec<u32> = Vec::new();

        for (mut dir_cands, ch) in path_chunks {
            merge_records(&mut merged_cands, &mut dir_cands)
                .map_err(|e| format!("cannot merge directory candidates: {e}"))?;
            path_hits.extend(ch.path_hits);
            excluded_ids.extend(ch.excluded_ids);
            extra_scan_ids.extend(ch.extra_scan_ids);
            stats.merge(&ch.dir_stats);
        }

        Ok::<_, String>((merged_cands, path_hits, excluded_ids, extra_scan_ids))
    })?;

    // 2. Query trigram inverted index (with on-demand per-1-MiB-chunk Merkle verification!).
    timings.path_scan_us = elapsed_us(t_path);
    let t_tri = Instant::now();
    let mut rich_hits: Vec<(u32, RichEvalResult<'static>)> = Vec::new();
    let mut truncated_by_budget = false;
    let mut term_df_upper = [0u64; MAX_TERMS];
    let need_rich_scan = compiled.strict_boolean
        || compiled.needs_code_symbols
        || compiled.needs_pdf
        || compiled.needs_video_meta
        || compiled.needs_image_meta
        || compiled.needs_subtitles;

    if (!cfg.names_only || need_rich_scan) && query.type_filter != TypeFilter::DirsOnly {
        let mut to_scan: Vec<u32> = Vec::new();

        if !query.terms.is_empty() && !cfg.names_only {
            // Pre-verify ONLY the specific 1-MiB posting chunks touched by `query`'s trigrams IN PARALLEL!
            let mut verified_bitset = vec![0u64; bfind::ceil_div(view.chunk_count(), 64).max(1)];
            let mut pre_verified_posting_chunks = 0usize;
            if !view.is_fully_verified() {
                let touched = collect_query_posting_chunks(view, query, alloc);
                if !touched.is_empty() {
                    let mismatch = AtomicBool::new(false);
                    if touched.len() >= 2 && num_threads > 1 {
                        let workers = num_threads.min(touched.len());
                        let per = bfind::ceil_div(touched.len(), workers);
                        let tslice = touched.as_slice();
                        std::thread::scope(|scope| {
                            let mismatch_ref = &mismatch;
                            for chunk_slice in tslice.chunks(per) {
                                std::thread::Builder::new().spawn_scoped(scope, move || {
                                    for &c in chunk_slice {
                                        if mismatch_ref.load(Ordering::Relaxed) {
                                            return;
                                        }
                                        if view.verify_chunk(c).is_err() {
                                            mismatch_ref.store(true, Ordering::Relaxed);
                                            return;
                                        }
                                    }
                                }).map_err(|e| format!("cannot start verification worker: {e}"))?;
                            }
                            Ok::<(), String>(())
                        })?;
                        if mismatch.load(Ordering::Relaxed) {
                            return Err(
                                "index verification failed during trigram lookup: index BLAKE3 integrity checksum mismatch (re-run with --reindex)"
                                    .to_owned(),
                            );
                        }
                    } else {
                        for &c in touched.iter() {
                            view.verify_chunk(c).map_err(|err| {
                                format!("index verification failed during trigram lookup: {err} (re-run with --reindex)")
                            })?;
                        }
                    }
                    for &c in touched.iter() {
                        let word = verified_bitset.get_mut(c >> 6).ok_or("posting chunk out of bounds")?;
                        *word |= 1u64 << (c & 63);
                    }
                    pre_verified_posting_chunks = touched.len();
                }
            }

            let priority_ids: Vec<u32> = path_hits.iter().map(|&(id, _)| id).collect();
            let plan = query_candidates_with_verified(
                view,
                query,
                max_content_candidates,
                &priority_ids,
                verified_bitset.as_mut_slice(),
                alloc,
            )
            .map_err(|err| format!("index verification failed during trigram lookup: {err} (re-run with --reindex)"))?;
            timings.candidates_selected = plan.file_ids.len();
            timings.posting_chunks_verified = pre_verified_posting_chunks.saturating_add(plan.chunks_verified_on_demand);
            truncated_by_budget = plan.truncated_by_budget;
            term_df_upper = plan.term_df_upper;

            to_scan.try_reserve(plan.file_ids.len()).map_err(|e| format!("cannot allocate scan plan: {e}"))?;
            let mut ex_pos = 0usize;
            for &fid in plan.file_ids.iter() {
                while excluded_ids.get(ex_pos).is_some_and(|id| *id < fid) {
                    ex_pos += 1;
                }
                if excluded_ids.get(ex_pos) == Some(&fid) {
                    continue;
                }
                let Some(rec) = view.file(fid) else {
                    continue;
                };
                if u32::from(rec.depth) > cfg.max_depth
                    || rec.size == 0
                    || rec.size > cfg.max_file_size
                {
                    continue;
                }
                let (_, basename) = split_path(rec.rel_path);
                let ext = file_extension(basename);
                if rec.file_class.skip_content_scan() && !is_pdf_ext(ext) {
                    continue;
                }
                if !compiled.passes_fast_meta(
                    false,
                    rec.rel_path,
                    basename,
                    ext,
                    u32::from(rec.depth),
                    rec.size,
                    rec.mtime_secs,
                    now_secs,
                    rec.file_class,
                ) {
                    continue;
                }
                to_scan.push(fid);
            }
        }

        // In strict/multimodal mode, also include path hits + extra multimodal/termless files!
        if need_rich_scan {
            let rich_cap = if max_content_candidates == usize::MAX {
                usize::MAX
            } else {
                max_content_candidates.min(2_500)
            };
            for &(fid, _) in path_hits.iter().take(rich_cap) {
                to_scan.push(fid);
            }
            for &fid in extra_scan_ids.iter().take(rich_cap) {
                to_scan.push(fid);
            }
            to_scan.sort_unstable();
            to_scan.dedup();
        }

        // Optional `--gpu-filter`: pre-screen candidates via `bfind-gpu` 256-bit trigram Bloom kernel!
        if cfg.gpu_filter && !to_scan.is_empty() && !compiled.positive.literals.is_empty() {
            let mut clause_term_bytes: Vec<&[u8]> = Vec::new();
            for lit in compiled.positive.literals.iter().take(8) {
                if lit.field.is_none() && lit.fuzzy_max_dist == 0 && lit.lower.len() >= 3 && lit.required {
                    clause_term_bytes.push(lit.lower.as_bytes());
                }
            }
            if !clause_term_bytes.is_empty() {
                let mut doc_paths = Vec::new();
                doc_paths.try_reserve(to_scan.len()).map_err(|e| format!("cannot allocate candidate paths: {e}"))?;
                for &fid in &to_scan {
                    let (path, _) = view.file_rel_path_and_depth(fid)
                        .ok_or_else(|| format!("--gpu-filter: invalid index path for file ID {fid}"))?;
                    doc_paths.push(path.as_bytes());
                }
                let clauses_slice: [&[&[u8]]; 1] = [clause_term_bytes.as_slice()];
                let masks = screen_trigram_bloom_via_gpu(&doc_paths, &clauses_slice, alloc)
                    .map_err(|e| format!("--gpu-filter: trigram Bloom dispatch failed: {e}"))?;
                if masks.len() != to_scan.len() {
                    return Err(format!(
                        "--gpu-filter: received {} masks for {} candidates",
                        masks.len(),
                        to_scan.len(),
                    ));
                }
                // Bit zero is the single path clause. Schedule likely matches first,
                // retaining every negative because its contents can still match.
                let mut prioritized = Vec::with_capacity(to_scan.len().min(4096));
                for expected in [1, 0] {
                    for (&fid, &mask) in to_scan.iter().zip(masks.as_slice().iter()) {
                        if mask & 1 == expected {
                            prioritized.push(fid);
                        }
                    }
                }
                to_scan = prioritized;
            }
        }

        timings.candidates_filtered = to_scan.len();
        timings.trigram_query_us = elapsed_us(t_tri);
        let t_read = Instant::now();

        if !to_scan.is_empty() {
            let root_cstr = path_to_cstring(root)?;
            let root_owned = open_dir_fd(CWD, &root_cstr)
                .map_err(|e| format!("{}: cannot open directory: {e}", root.display()))?;
            let root_fd = root_owned.fd();

            // Build sorted path_hit lookup slice for fast O(log P) path_match retrieval per fid.
            let path_hits_ref = &path_hits;

            let parallel = to_scan.len() >= 8 && num_threads > 1;
            if parallel {
                // Dynamic work-stealing across all cores (batch of 2) so slow/large APFS files
                // never stall a single static worker slice!
                const BATCH: usize = 2;
                let worker_count = num_threads.min(bfind::ceil_div(to_scan.len(), BATCH)).max(1);
                let next_idx = AtomicUsize::new(0);
                let scan_slice_ref = to_scan.as_slice();
                let mut outputs: Vec<Option<(Vec<(u32, RichEvalResult<'static>)>, u64, u64)>> =
                    (0..worker_count).map(|_| None).collect();
                std::thread::scope(|scope| {
                    let next_ref = &next_idx;
                    let mut handles = Vec::with_capacity(worker_count);
                    for _ in 0..worker_count {
                        let worker = std::thread::Builder::new().spawn_scoped(scope, move || {
                            let mut hits = Vec::new();
                            let mut read_buf = vec![0u8; INITIAL_READ_BUF];
                            let mut pbuf = [0u8; 4096];
                            let mut local_stats = CorpusStats::default();
                            loop {
                                let start = next_ref.fetch_add(BATCH, Ordering::Relaxed);
                                if start >= scan_slice_ref.len() {
                                    break;
                                }
                                for &fid in scan_slice_ref.iter().skip(start).take(BATCH) {
                                    scan_one_candidate(
                                        root_fd,
                                        view,
                                        fid,
                                        path_hits_ref,
                                        compiled,
                                        cfg,
                                        now_secs,
                                        &mut read_buf,
                                        &mut pbuf,
                                        &mut local_stats,
                                        &mut hits,
                                        alloc,
                                    );
                                }
                            }
                            (hits, local_stats.total_files_read, local_stats.total_bytes_read)
                        }).map_err(|e| format!("cannot start candidate worker: {e}"))?;
                        handles.push(worker);
                    }
                    for (slot, h) in outputs.iter_mut().zip(handles.into_iter()) {
                        *slot = Some(h.join().map_err(|panic| format!("candidate scan worker failed: {}", worker_panic(panic.as_ref())))?);
                    }
                    Ok::<(), String>(())
                })?;
                for (hits, fr, br) in outputs.into_iter().flatten() {
                    stats.total_files_read = stats.total_files_read.saturating_add(fr);
                    stats.total_bytes_read = stats.total_bytes_read.saturating_add(br);
                    rich_hits.extend(hits);
                }
            } else {
                let mut read_buf = vec![0u8; INITIAL_READ_BUF];
                let mut pbuf = [0u8; 4096];
                let mut local_stats = CorpusStats::default();
                for &fid in &to_scan {
                    scan_one_candidate(
                        root_fd,
                        view,
                        fid,
                        path_hits_ref,
                        compiled,
                        cfg,
                        now_secs,
                        &mut read_buf,
                        &mut pbuf,
                        &mut local_stats,
                        &mut rich_hits,
                        alloc,
                    );
                }
                stats.total_files_read = stats.total_files_read.saturating_add(local_stats.total_files_read);
                stats.total_bytes_read = stats.total_bytes_read.saturating_add(local_stats.total_bytes_read);
            }

            // Parallel workers and GPU scheduling can both disturb the merge order.
            if parallel || cfg.gpu_filter {
                rich_hits.sort_unstable_by_key(|&(fid, _)| fid);
            }
            close(root_owned).map_err(|e| format!("{}: cannot close search root: {e}", root.display()))?;
        }
        timings.candidate_read_us = elapsed_us(t_read);
    }

    let t_merge = Instant::now();
    // Preserve true corpus-wide average document length for Okapi BM25 normalization!
    let header = view.header();
    let avg_corpus_dl = if header.total_files_indexed > 0 {
        (header.total_doc_len_sum / header.total_files_indexed).max(20)
    } else {
        120
    };
    stats.total_doc_len_sum = avg_corpus_dl.saturating_mul(stats.total_files_read);

    // 3. 2-way sorted merge of `path_hits` and `rich_hits` by `file_id` (zero hash maps!).
    let mut pi = 0usize;
    let mut rich_iter = rich_hits.into_iter().peekable();
    let term_count = query.terms.len();

    while pi < path_hits.len() || rich_iter.peek().is_some() {
        let path_hit = path_hits.get(pi).copied();
        let c_id = rich_iter.peek().map(|&(id, _)| id);

        let (fid, pm, content_opt, extra_score, extra_boost, meta_snippets) = match (path_hit, c_id) {
            (Some((pid, pm)), Some(cid)) if pid == cid => {
                pi += 1;
                let (_, r) = rich_iter.next().ok_or("missing matching content hit")?;
                (pid, pm, r.content, r.extra_score, r.extra_boost, r.meta_snippets)
            }
            (Some((pid, pm)), Some(cid)) if pid < cid => {
                pi += 1;
                if cfg.content_only || need_rich_scan {
                    continue;
                }
                (pid, pm, None, 0.0, 1.0, GuardedVec::new_in(alloc))
            }
            (Some(_), Some(_)) | (None, Some(_)) => {
                let (cid, r) = rich_iter.next().ok_or("missing content hit")?;
                (cid, PathMatchSummary::empty(), r.content, r.extra_score, r.extra_boost, r.meta_snippets)
            }
            (Some((pid, pm)), None) => {
                pi += 1;
                if cfg.content_only || need_rich_scan {
                    continue;
                }
                (pid, pm, None, 0.0, 1.0, GuardedVec::new_in(alloc))
            }
            (None, None) => break,
        };

        let Some(rec) = view.file(fid) else {
            continue;
        };
        record_file_df(&mut stats, pm, content_opt.as_ref(), term_count);
        let (rp, pb) = candidate_paths(rec.rel_path, rec.project_bucket, alloc)?;
        merged_cands.try_push(Candidate {
            kind: EntryKind::File,
            rel_path: rp,
            project_bucket: pb,
            depth: rec.depth,
            is_project_root: false,
            mtime_secs: rec.mtime_secs,
            file_size: rec.size,
            file_class: rec.file_class,
            path_match: pm,
            content: content_opt,
            extra_score,
            extra_boost,
            meta_snippets,
        }).map_err(|e| format!("cannot allocate file candidate: {}", e.why))?;
    }

    // When large-corpus budget trimmed common single-clause terms, keep BM25F IDF corpus-accurate!
    if truncated_by_budget {
        for (df, upper) in stats.df_any.iter_mut().zip(term_df_upper).take(term_count) {
            *df = (*df).max(upper);
        }
    }

    timings.merge_us = elapsed_us(t_merge);
    Ok((merged_cands, stats, timings))
}

fn scan_one_candidate(
    root_fd: Fd,
    view: &IndexView<'_>,
    fid: u32,
    path_hits: &[(u32, PathMatchSummary)],
    compiled: &CompiledQuery<'static>,
    cfg: WalkConfig,
    now_secs: u64,
    read_buf: &mut Vec<u8>,
    pbuf: &mut [u8; 4096],
    local_stats: &mut CorpusStats,
    hits: &mut Vec<(u32, RichEvalResult<'static>)>,
    alloc: SharedAlloc<'static>,
) {
    let Some(rec) = view.file(fid) else {
        return;
    };
    let (_, basename) = split_path(rec.rel_path);
    let ext = file_extension(basename);
    let pm = match path_hits.binary_search_by_key(&fid, |&(id, _)| id) {
        Ok(pos) => {
            let Some(&(_, pm)) = path_hits.get(pos) else { return };
            pm
        }
        Err(_) => PathMatchSummary::empty(),
    };
    if let Some(rich) = evaluate_file_rich(
        root_fd,
        rec.rel_path,
        rec.rel_path,
        basename,
        ext,
        u32::from(rec.depth),
        rec.size,
        rec.mtime_secs,
        now_secs,
        rec.file_class,
        compiled,
        pm,
        cfg,
        read_buf,
        pbuf,
        Some(local_stats),
        alloc,
    ) {
        hits.push((fid, rich));
    }
}

#[inline]
pub fn elapsed_us(since: Instant) -> u64 {
    let d = since.elapsed();
    d.as_secs().saturating_mul(1_000_000).saturating_add(u64::from(d.subsec_micros()))
}

#[inline]
fn resolve_threads(requested: usize) -> usize {
    if requested > 0 {
        // Bound the worker pool and per-worker scratch buffers even for hostile CLI counts.
        requested.min(64)
    } else {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .clamp(1, 16)
    }
}

fn pop_work(queue: &Mutex<WorkQueue>, cv: &Condvar, stop: &AtomicBool) -> Option<DirTask> {
    let mut q = queue.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    loop {
        if stop.load(Ordering::Relaxed) {
            cv.notify_all();
            return None;
        }
        if let Some(t) = q.shallow.pop_front().or_else(|| q.deep.pop_front()) {
            q.active_workers += 1;
            return Some(t);
        }
        if q.active_workers == 0 {
            cv.notify_all();
            return None;
        }
        q = cv.wait(q).unwrap_or_else(std::sync::PoisonError::into_inner);
    }
}

fn push_children(
    queue: &Mutex<WorkQueue>,
    cv: &Condvar,
    stop: &AtomicBool,
    child_batch: &mut Vec<DirTask>,
) {
    let mut q = queue.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    q.active_workers -= 1;
    if !stop.load(Ordering::Relaxed) {
        let added = !child_batch.is_empty();
        for child in child_batch.drain(..) {
            if child.depth <= 2 {
                q.shallow.push_back(child);
            } else {
                q.deep.push_back(child);
            }
        }
        if added {
            cv.notify_all();
        }
    }
    if stop.load(Ordering::Relaxed) || (q.active_workers == 0 && q.shallow.is_empty() && q.deep.is_empty()) {
        cv.notify_all();
    }
}

/// Opens a regular file beneath `dir_fd` WITHOUT traversing any intermediate or final symlinks
/// (and rejecting `.` / `..` / empty / absolute path components).
///
/// For single-component leaf names (`!rel_or_leaf.contains('/')`), uses a single `openat`
/// with `NO_FOLLOW` and checks the opened descriptor. For multi-component cached
/// paths (`sub/dir/file.txt`), resolves every intermediate directory through `openat(..., DIRECTORY | NO_FOLLOW)`
/// so replacing an indexed directory with a symlink cannot escape the search root.
fn open_file_beneath_no_symlinks(
    dir_fd: Fd,
    rel_or_leaf: &str,
    pbuf: &mut [u8; 4096],
) -> Option<OwnedFd> {
    // A cached file may have become a FIFO since indexing.
    let fd = open_beneath_no_symlinks(dir_fd, rel_or_leaf, pbuf, OpenFlags::NONBLOCK).ok()?;
    if stat_fd(fd.fd()).ok()?.st_mode & S_IFMT != S_IFREG {
        return None;
    }
    Some(fd)
}

/// Queued directory paths and cached file paths can both become stale during a walk.
fn open_beneath_no_symlinks(
    dir_fd: Fd,
    rel_or_leaf: &str,
    pbuf: &mut [u8; 4096],
    leaf_mode: OpenFlags,
) -> Result<OwnedFd, Errno> {
    if rel_or_leaf.len() > MAX_REL_PATH_BYTES {
        return Err(Errno::NameTooLong);
    }
    if rel_or_leaf.contains('\0') {
        return Err(Errno::Inval);
    }
    let flags = OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC | OpenFlags::NO_FOLLOW;
    let mut cur_owned: Option<OwnedFd> = None;
    let mut iter = rel_or_leaf.split('/').peekable();
    while let Some(comp) = iter.next() {
        let parent_fd = cur_owned.as_ref().map(|f| f.fd()).unwrap_or(dir_fd);
        let mode = if iter.peek().is_none() { leaf_mode } else { OpenFlags::DIRECTORY };
        let next = if comp.is_empty() || comp == "." || comp == ".." {
            Err(Errno::Inval)
        } else {
            SysPath::in_buffer(comp.as_bytes(), pbuf)
                .and_then(|path| openat(parent_fd, path, flags | mode, 0))
        };
        // Replacing the read-only OwnedFd closes the previous directory via Drop.
        cur_owned = Some(next?);
    }
    cur_owned.ok_or(Errno::Inval)
}

enum ReadSize {
    Exact(usize),
    Prefix(usize),
}

#[inline]
fn read_file_at_fd_into(
    dir_fd: Fd,
    rel_or_leaf: &str,
    size: ReadSize,
    read_buf: &mut Vec<u8>,
    pbuf: &mut [u8; 4096],
) -> Option<usize> {
    let file_fd = open_beneath_no_symlinks(dir_fd, rel_or_leaf, pbuf, OpenFlags::NONBLOCK).ok()?;
    let filled = read_regular_bytes(file_fd.fd(), size, read_buf);
    filled
}

/// A cached size may be forged or stale. Bound allocation by the opened file,
/// and discard partial or inconsistent snapshots when a writer races the read.
fn read_regular_bytes(fd: Fd, size: ReadSize, read_buf: &mut Vec<u8>) -> Option<usize> {
    let before = stat_fd(fd).ok()?;
    if before.st_mode & S_IFMT != S_IFREG {
        return None;
    }
    let actual = usize::try_from(before.st_size).ok()?;
    let want = match size {
        ReadSize::Exact(expected) if expected != actual => return None,
        ReadSize::Exact(_) => actual,
        ReadSize::Prefix(limit) => limit.min(actual),
    };
    if count_u64(want) > MAX_FILE_BYTES {
        return None;
    }
    if read_buf.len() < want {
        read_buf.try_reserve_exact(want.checked_sub(read_buf.len())?).ok()?;
        read_buf.resize(want, 0);
    }
    let target = read_buf.get_mut(..want)?;
    if pread_exact_into(fd, target)? != want {
        return None;
    }
    let after = stat_fd(fd).ok()?;
    if before.st_size != after.st_size || before.st_mtime != after.st_mtime
        || before.st_mtime_nsec != after.st_mtime_nsec || before.st_ctime != after.st_ctime
        || before.st_ctime_nsec != after.st_ctime_nsec
    {
        return None;
    }
    Some(want)
}

/// Returns current wall-clock Unix seconds for recency tie-breaking.
pub fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

/// Returns process-level `Heap` shared allocator handle (`Send + Sync`) for explicit allocation.
pub fn process_alloc() -> SharedAlloc<'static> {
    Heap::process().shared()
}

// ============================================================================
// Multimodal (`bfind-extract`), Code Symbols, Strict Boolean & GPU Similarity
// ============================================================================

struct RichEvalResult<'a> {
    content: Option<ContentScan<'a>>,
    extra_score: f32,
    extra_boost: f32,
    meta_snippets: GuardedVec<'a, Snippet<'a>>,
}

fn evaluate_file_rich(
    dir_fd: Fd,
    open_rel: &str,
    rel_path: &str,
    basename: &str,
    ext: Option<&str>,
    depth: u32,
    file_size: u64,
    mtime_secs: u64,
    now_secs: u64,
    file_class: FileClass,
    compiled: &CompiledQuery<'static>,
    path_match: PathMatchSummary,
    cfg: WalkConfig,
    read_buf: &mut Vec<u8>,
    pbuf: &mut [u8; 4096],
    mut stats_opt: Option<&mut CorpusStats>,
    alloc: SharedAlloc<'static>,
) -> Option<RichEvalResult<'static>> {
    let is_pdf = is_pdf_ext(ext);
    let is_video = is_video_ext(ext);
    let is_image = is_image_ext(ext);
    let is_sub = is_subtitle_ext(ext);

    let want_pdf = is_pdf && !cfg.names_only && file_size > 0 && file_size <= cfg.max_file_size;
    let want_video = is_video && !cfg.names_only && (compiled.needs_video_meta || compiled.needs_subtitles);
    let want_image = is_image && !cfg.names_only && compiled.needs_image_meta && file_size > 0;
    let want_code_sym = compiled.needs_code_symbols
        && !cfg.names_only
        && ext.and_then(CodeLang::from_extension).is_some()
        && file_size > 0
        && file_size <= cfg.max_file_size;
    let want_plain_text = !cfg.names_only
        && !is_pdf
        && !is_video
        && !is_image
        && !file_class.skip_content_scan()
        && file_size > 0
        && file_size <= cfg.max_file_size
        && (!compiled.legacy.terms.is_empty() || compiled.strict_boolean || is_sub);

    // Bounded read ONLY for the file category needed!
    let mut loaded_len: Option<usize> = None;
    if want_pdf || want_code_sym || want_plain_text {
        let want = usize::try_from(file_size.min(cfg.max_file_size)).ok()?;
        if let Some(filled) = read_file_at_fd_into(dir_fd, open_rel, ReadSize::Exact(want), read_buf, pbuf) {
            if let Some(ref mut st) = stats_opt {
                st.total_files_read = st.total_files_read.saturating_add(1);
                st.total_bytes_read = st.total_bytes_read.saturating_add(count_u64(filled));
                st.total_doc_len_sum = st.total_doc_len_sum.saturating_add(count_u64((filled / 5).max(1)));
            }
            loaded_len = Some(filled);
        }
    } else if want_image {
        let want = usize::try_from(file_size.min(MAX_IMAGE_META_BYTES)).ok()?;
        if let Some(filled) = read_file_at_fd_into(dir_fd, open_rel, ReadSize::Prefix(want), read_buf, pbuf) {
            if let Some(ref mut st) = stats_opt {
                st.total_files_read = st.total_files_read.saturating_add(1);
                st.total_bytes_read = st.total_bytes_read.saturating_add(count_u64(filled));
            }
            loaded_len = Some(filled);
        }
    }

    let preloaded = loaded_len.and_then(|n| read_buf.get(..n));
    if want_video {
        return evaluate_video_file(
            dir_fd,
            open_rel,
            rel_path,
            basename,
            ext,
            depth,
            file_size,
            mtime_secs,
            now_secs,
            file_class,
            compiled,
            path_match,
            cfg,
            read_buf,
            pbuf,
            stats_opt,
            alloc,
        );
    }

    evaluate_file_rich_with_bytes(
        dir_fd,
        open_rel,
        rel_path,
        basename,
        ext,
        depth,
        file_size,
        mtime_secs,
        now_secs,
        file_class,
        compiled,
        path_match,
        cfg,
        preloaded,
        pbuf,
        alloc,
    )
}

// Rich evaluation returns Option. Reject incomplete text instead of searching or
// publishing a truncated transcript or snippet, and report the original error.
fn rich_output<T>(path: &str, result: Result<T, impl core::fmt::Display>) -> Option<T> {
    match result {
        Ok(value) => Some(value),
        Err(e) => {
            crate::report(format_args!("{path}: cannot assemble rich search text: {e}"));
            None
        }
    }
}

// Unsupported media can still match a path-only branch. Allocation failures
// must reach rich_output so incomplete metadata cannot masquerade as absent.
fn optional_metadata<T>(result: Result<T, MediaError>) -> Result<Option<T>, blaze_own::AllocFailure> {
    match result {
        Ok(metadata) => Ok(Some(metadata)),
        Err(MediaError::AllocationFailed(error)) => Err(error),
        Err(MediaError::TooShort | MediaError::InvalidSignature | MediaError::MalformedHeader
            | MediaError::BoxLimitExceeded | MediaError::DecompressFailed | MediaError::InvalidDimensions) => Ok(None),
    }
}

fn append_cue<'id>(
    path: &str,
    transcript: &mut BrandedVec<'id, u8>,
    cx: &BrandedAlloc<'id, SharedAlloc<'static>>,
    text: &str,
) -> Option<()> {
    if !transcript.is_empty() {
        rich_output(path, transcript.try_push(cx, b'\n').map_err(|e| e.why))?;
    }
    rich_output(path, transcript.try_extend_from_slice(cx, text.as_bytes()))
}

fn evaluate_file_rich_with_bytes(
    _dir_fd: Fd,
    _open_rel: &str,
    rel_path: &str,
    basename: &str,
    ext: Option<&str>,
    depth: u32,
    file_size: u64,
    mtime_secs: u64,
    now_secs: u64,
    file_class: FileClass,
    compiled: &CompiledQuery<'static>,
    path_match: PathMatchSummary,
    cfg: WalkConfig,
    preloaded_bytes: Option<&[u8]>,
    _pbuf: &mut [u8; 4096],
    alloc: SharedAlloc<'static>,
) -> Option<RichEvalResult<'static>> {
    let query = &compiled.legacy;
    let is_pdf = is_pdf_ext(ext);
    let is_image = is_image_ext(ext);
    let is_sub = is_subtitle_ext(ext);
    let (parent, _) = split_path(rel_path);

    let mut meta_snippets: GuardedVec<'static, Snippet<'static>> = GuardedVec::new_in(alloc);
    let mut extra_score = 0.0f32;
    let mut extra_boost = 1.0f32;

    // 1. PDF extraction (`bfind-extract::extract_pdf` with FlateDecode via `blaze-deflate`)!
    let pdf_doc = if is_pdf {
        preloaded_bytes.map(|b| extract_pdf(b, PdfLimits::standard(), alloc))
    } else {
        None
    };

    // 2. Image metadata from a bounded prefix of a file with a known size.
    let image_meta = if let Some(bytes) = preloaded_bytes.filter(|_| is_image && compiled.needs_image_meta) {
        rich_output(rel_path, optional_metadata(extract_image_prefix(bytes, file_size, alloc)))?
    } else {
        None
    };

    // 3. Plain-text / PDF-text bytes for SIMD scanning + boolean eval!
    let text_bytes: Option<&[u8]> = if let Some(ref pdf) = pdf_doc {
        Some(pdf.text.as_bytes())
    } else if is_image {
        None
    } else {
        preloaded_bytes.filter(|b| !b.is_empty() && !is_likely_binary(b))
    };

    // 4. Code symbol extraction (`bfind-extract::extract_code_symbols`) when requested!
    let code_syms = if compiled.needs_code_symbols {
        if let (Some(bytes), Some(lang)) = (text_bytes, ext.and_then(CodeLang::from_extension)) {
            Some(extract_code_symbols(bytes, lang, DEFAULT_MAX_SYMBOLS, alloc))
        } else {
            None
        }
    } else {
        None
    };

    // 5. Standard SIMD content scan (max_snippets = 0 on fast text path; lazy winner snippets fill later!).
    let content_scan = match text_bytes {
        Some(bytes) if !bytes.is_empty() && !query.terms.is_empty() && !cfg.names_only => {
            if is_pdf {
                scan_with_snippets(rel_path, bytes, query, alloc)
            } else {
                rich_output(rel_path, scan_content(bytes, query, 0, alloc))?
            }
        }
        Some(_) | None => None,
    };

    // 6. Fast path for simple Google-style queries (ZERO AST eval overhead!).
    if !compiled.strict_boolean && !compiled.needs_code_symbols && !is_pdf && !is_image {
        let matched = if cfg.content_only {
            content_scan.is_some()
        } else {
            path_match.any_hit() || content_scan.is_some()
        };
        if !matched {
            return None;
        }
        return Some(RichEvalResult {
            content: content_scan,
            extra_score: 0.0,
            extra_boost: 1.0,
            meta_snippets,
        });
    }

    // 7. Only boolean evaluation needs a joined subtitle transcript.
    BrandedAlloc::scope(alloc, |cx| {
        let mut sub_concat = LinearGuard::new(BrandedVec::new(), move |v| v.free(cx));
        if is_sub {
            if let Some(bytes) = preloaded_bytes {
                let cues = parse_subtitles(bytes, 2048, alloc);
                for cue in cues.iter() {
                    append_cue(rel_path, &mut sub_concat, cx, cue.text.as_str())?;
                }
            }
        }
        let ctx = DocEvalContext {
            is_dir: false,
            rel_path,
            basename,
            parent,
            ext,
            depth,
            file_size,
            mtime_secs,
            now_secs,
            file_class,
            content_bytes: text_bytes,
            code_symbols: code_syms.as_ref().map(|v| v.as_slice()),
            pdf: pdf_doc.as_ref(),
            video: None,
            image: image_meta.as_deref(),
            subtitle_text: if sub_concat.is_empty() {
                None
            } else {
                Some(rich_output(rel_path, core::str::from_utf8(sub_concat.as_slice()))?)
            },
            case_sensitive: query.case_sensitive,
        };

        eval_query_on_doc(compiled, &ctx).then_some(())
    })?;

    if cfg.content_only && content_scan.is_none() && code_syms.is_none() && pdf_doc.is_none() {
        return None;
    }

    // Emit exact 1-based code symbol definition lines when `fn:`/`struct:`/`sym:` matched!
    if let (Some(syms), Some(bytes)) = (code_syms.as_ref(), text_bytes) {
        let matched_syms = rich_output(rel_path, find_matching_symbols(compiled, syms.as_slice(), 2, alloc))?;
        if !matched_syms.is_empty() {
            extra_score += 45.0;
            extra_boost *= 1.6;
            for sym in matched_syms.iter() {
                let line_text = rich_output(rel_path, extract_source_line(bytes, sym.line_no, alloc))?;
                if !line_text.is_empty() {
                    rich_output(rel_path, meta_snippets.try_push(Snippet {
                        line_no: sym.line_no,
                        text: line_text,
                        distinct_clauses: 2,
                        has_phrase: true,
                    }).map_err(|e| e.why))?;
                }
            }
        }
    }

    // Emit crisp PDF metadata snippet!
    if let Some(ref pdf) = pdf_doc {
        if meta_snippets.is_empty()
            && content_scan.as_ref().map_or(true, |c| c.snippets.is_empty() && c.snippet_error.is_none())
        {
            let mut s = Output(OwnString::new_in(alloc));
            rich_output(rel_path, write!(s, "[pdf: {} pages", pdf.page_count))?;
            if let Some(ref t) = pdf.title {
                rich_output(rel_path, write!(s, " · \"{}\"", t.as_str()))?;
            }
            if let Some(ref a) = pdf.author {
                rich_output(rel_path, write!(s, " · {}", a.as_str()))?;
            }
            rich_output(rel_path, s.0.try_push(']'))?;
            rich_output(rel_path, meta_snippets.try_push(Snippet {
                line_no: 1,
                text: s.0,
                distinct_clauses: 1,
                has_phrase: false,
            }).map_err(|e| e.why))?;
        }
        if content_scan.is_none() && !path_match.any_hit() {
            extra_score += 18.0;
        }
    }

    // Emit crisp Image metadata snippet!
    if let Some(ref img) = image_meta {
        let mut s = Output(OwnString::new_in(alloc));
        rich_output(rel_path, write!(s, "[image: {}x{}]", img.width, img.height))?;
        rich_output(rel_path, meta_snippets.try_push(Snippet {
            line_no: 1,
            text: s.0,
            distinct_clauses: 1,
            has_phrase: false,
        }).map_err(|e| e.why))?;
        if content_scan.is_none() && !path_match.any_hit() {
            extra_score += 18.0;
        }
    }

    // Ensure metadata/range/regex-only matches receive a positive base score!
    if content_scan.is_none() && !path_match.any_hit() && extra_score <= 0.0 {
        extra_score = 12.0;
    }

    Some(RichEvalResult {
        content: content_scan,
        extra_score,
        extra_boost,
        meta_snippets,
    })
}

/// Evaluates a video file using ONLY bounded header/tail metadata reads (NEVER reads multi-GB
/// video streams!) + optional bounded sidecar `.srt`/`.vtt` transcripts (`bfind-extract`).
fn evaluate_video_file(
    dir_fd: Fd,
    open_rel: &str,
    rel_path: &str,
    basename: &str,
    ext: Option<&str>,
    depth: u32,
    file_size: u64,
    mtime_secs: u64,
    now_secs: u64,
    file_class: FileClass,
    compiled: &CompiledQuery<'static>,
    path_match: PathMatchSummary,
    cfg: WalkConfig,
    read_buf: &mut Vec<u8>,
    pbuf: &mut [u8; 4096],
    mut stats_opt: Option<&mut CorpusStats>,
    alloc: SharedAlloc<'static>,
) -> Option<RichEvalResult<'static>> {
    let head_want = usize::try_from(file_size.min(MAX_VIDEO_META_BYTES)).ok()?;
    let mut video_meta = None;
    if head_want > 0 {
        if let Some(file_fd) = open_file_beneath_no_symlinks(dir_fd, open_rel, pbuf) {
            if let Some(filled) = read_regular_bytes(file_fd.fd(), ReadSize::Prefix(head_want), read_buf) {
                if let Some(ref mut st) = stats_opt {
                    st.total_files_read = st.total_files_read.saturating_add(1);
                    st.total_bytes_read = st.total_bytes_read.saturating_add(count_u64(filled));
                }
                let head = extract_video_prefix(read_buf.get(..filled)?, file_size, alloc);
                video_meta = rich_output(rel_path, optional_metadata(head))?;
                // For non-faststart MP4/MOV files whose `moov` box follows a large `mdat`, walk
                // actual top-level ISOBMFF box headers via bounded 16-byte `pread`s to locate the
                // exact aligned `moov` box offset instead of slicing arbitrary mid-stream bytes!
                let missing_dims = video_meta
                    .as_ref()
                    .map_or(true, |m| m.duration_secs.is_none() && m.width.is_none());
                if missing_dims && file_size > MAX_VIDEO_META_BYTES {
                    if let Some((moov_off, moov_len)) = locate_aligned_mp4_moov(file_fd.fd(), file_size) {
                        let read_len = usize::try_from(moov_len.min(MAX_VIDEO_META_BYTES)).ok()?;
                        if read_len >= 8 {
                            if read_buf.len() < read_len {
                                read_buf.resize(read_len, 0);
                            }
                            if let Ok(n) = pread(file_fd.fd(), read_buf.get_mut(..read_len)?, moov_off) {
                                if n >= 8 {
                                    if let Some(ref mut st) = stats_opt {
                                        st.total_bytes_read = st.total_bytes_read.saturating_add(count_u64(n));
                                    }
                                    let moov = extract_video_prefix(read_buf.get(..n)?, moov_len, alloc);
                                    if let Some(moov_meta) = rich_output(rel_path, optional_metadata(moov))? {
                                        if moov_meta.duration_secs.is_some() || moov_meta.width.is_some() {
                                            video_meta = Some(moov_meta);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Check for sidecar `.srt` / `.vtt` / `.en.srt` / `.en.vtt` transcript next to the video!
    let (matched_cue_snippet, content_scan) = BrandedAlloc::scope(alloc, |cx| {
        let mut sub_concat = LinearGuard::new(BrandedVec::new(), move |v| v.free(cx));
        let mut matched_cue_snippet: Option<Snippet<'static>> = None;
        if let Some((stem_path, _)) = open_rel.rsplit_once('.') {
            let mut sidecar_path = String::new();
            rich_output(rel_path, sidecar_path.try_reserve(stem_path.len().checked_add(8)?))?;
            for suffix in [".srt", ".vtt", ".en.srt", ".en.vtt"] {
                sidecar_path.clear();
                sidecar_path.push_str(stem_path);
                sidecar_path.push_str(suffix);
                if let Some(filled) = read_file_at_fd_into(dir_fd, &sidecar_path, ReadSize::Prefix(MAX_SUBTITLE_BYTES), read_buf, pbuf) {
                    let cues = parse_subtitles(read_buf.get(..filled)?, 2048, alloc);
                    for cue in cues.iter() {
                        append_cue(rel_path, &mut sub_concat, cx, cue.text.as_str())?;
                        if matched_cue_snippet.is_none()
                            && !compiled.legacy.terms.is_empty()
                            && compiled.legacy.terms.iter().any(|t| {
                                bfind::tokenize::contains_ignore_ascii_case(
                                    cue.text.as_bytes(),
                                    t.bytes_lower(),
                                )
                            })
                        {
                            let ts = rich_output(rel_path, format_timestamp_ms(cue.start_ms))?;
                            let mut snip = Output(OwnString::new_in(alloc));
                            rich_output(rel_path, write!(snip, "[{}] {}", ts.as_str(), cue.text.as_str()))?;
                            matched_cue_snippet = Some(Snippet {
                                line_no: 1,
                                text: snip.0,
                                distinct_clauses: 1,
                                has_phrase: false,
                            });
                        }
                    }
                    if !sub_concat.is_empty() {
                        break;
                    }
                }
            }
        }

        let (parent, _) = split_path(rel_path);
        let ctx = DocEvalContext {
            is_dir: false,
            rel_path,
            basename,
            parent,
            ext,
            depth,
            file_size,
            mtime_secs,
            now_secs,
            file_class,
            content_bytes: None,
            code_symbols: None,
            pdf: None,
            video: video_meta.as_ref(),
            image: None,
            subtitle_text: if sub_concat.is_empty() {
                None
            } else {
                Some(rich_output(rel_path, core::str::from_utf8(sub_concat.as_slice()))?)
            },
            case_sensitive: compiled.legacy.case_sensitive,
        };

        if !eval_query_on_doc(compiled, &ctx) {
            return None;
        }

        let content_scan = if !sub_concat.is_empty() && !compiled.legacy.terms.is_empty() && !cfg.names_only {
            rich_output(rel_path, scan_content(sub_concat.as_slice(), &compiled.legacy, 0, alloc))?
        } else {
            None
        };

        Some((matched_cue_snippet, content_scan))
    })?;

    let mut meta_snippets = GuardedVec::new_in(alloc);
    if let Some(cue_snip) = matched_cue_snippet {
        rich_output(rel_path, meta_snippets.try_push(cue_snip).map_err(|e| e.why))?;
    }
    if let Some(ref vm) = video_meta {
        let mut s = Output(OwnString::new_in(alloc));
        rich_output(rel_path, s.0.try_push_str("[video:"))?;
        if let (Some(w), Some(h)) = (vm.width, vm.height) {
            rich_output(rel_path, write!(s, " {w}x{h}"))?;
        }
        if let Some(dur) = vm.duration_secs {
            let ts = rich_output(rel_path, format_timestamp_ms(bfind::whole_units(dur * 1000.0)))?;
            rich_output(rel_path, write!(s, " · {}", ts.as_str()))?;
        }
        if let Some(vc) = vm.video_codec {
            rich_output(rel_path, write!(s, " · {vc}"))?;
        }
        if let Some(ac) = vm.audio_codec {
            rich_output(rel_path, write!(s, "/{ac}"))?;
        }
        rich_output(rel_path, s.0.try_push(']'))?;
        rich_output(rel_path, meta_snippets.try_push(Snippet {
            line_no: 1,
            text: s.0,
            distinct_clauses: 1,
            has_phrase: false,
        }).map_err(|e| e.why))?;
    }

    Some(RichEvalResult {
        content: content_scan,
        extra_score: if path_match.any_hit() { 15.0 } else { 25.0 },
        extra_boost: 1.0,
        meta_snippets,
    })
}

/// Walks top-level ISOBMFF (MP4/MOV) boxes from offset 0 via bounded 16-byte `pread`s to locate
/// the exact aligned byte offset and size of a trailing `moov` box.
fn locate_aligned_mp4_moov(fd: Fd, file_size: u64) -> Option<(u64, u64)> {
    let mut off = 0u64;
    let mut hdr = [0u8; 16];
    let mut saw_isobmff = false;
    for _ in 0..64 {
        let remaining = file_size.checked_sub(off)?;
        if remaining < 8 {
            return None;
        }
        let want = usize::try_from(remaining.min(16)).ok()?;
        let n = pread(fd, hdr.get_mut(..want)?, off).ok()?;
        let bytes = hdr.get(..n)?;
        let size32 = u64::from(u32::from_be_bytes(bytes.get(..4)?.try_into().ok()?));
        let btype: [u8; 4] = bytes.get(4..8)?.try_into().ok()?;
        if !btype.iter().all(|&b| b.is_ascii_graphic() || b == b' ') {
            return None;
        }
        if matches!(&btype, b"ftyp" | b"moov" | b"mdat" | b"free" | b"skip" | b"wide" | b"pnot") {
            saw_isobmff = true;
        } else if !saw_isobmff {
            return None;
        }
        let box_size = if size32 == 1 {
            let large = u64::from_be_bytes(bytes.get(8..16)?.try_into().ok()?);
            if large < 16 {
                return None;
            }
            large
        } else if size32 == 0 {
            remaining
        } else {
            if size32 < 8 {
                return None;
            }
            size32
        };
        if box_size > remaining {
            return None;
        }
        if &btype == b"moov" {
            return Some((off, box_size));
        }
        off = off.checked_add(box_size)?;
        if off >= file_size {
            return None;
        }
    }
    None
}

/// Auxiliary walks share the primary walk's descriptor-relative directory resolution.
/// Reopen each queued path from the pinned root so a replacement symlink cannot redirect it.
fn walk_auxiliary(
    root_fd: Fd,
    cfg: WalkConfig,
    alloc: SharedAlloc<'static>,
    mut visit: impl FnMut(Fd, &str, &str, u16, EntryMeta) -> bool,
) -> u64 {
    let started = Instant::now();
    let timeout = Duration::from_millis(if cfg.timeout_ms == 0 { 30_000 } else { cfg.timeout_ms });
    let mut queue = VecDeque::new();
    queue.push_back((String::new(), 0u16, Arc::new(IgnoreStack::new(alloc))));
    let mut scratch = WorkerScratch::new();
    let mut dirs = 0u64;
    let mut files = 0u64;
    let mut remaining_bytes = MAX_DIRECTORY_TASK_BYTES;
    while let Some((prefix, depth, inherited)) = queue.pop_front() {
        if dirs >= cfg.max_dirs || started.elapsed() >= timeout {
            break;
        }
        let Some(child_depth) = depth.checked_add(1) else { break };
        if u32::from(child_depth) > cfg.max_depth {
            break;
        }
        let owned = if prefix.is_empty() {
            None
        } else {
            let Ok(fd) = open_dir_fd_bytes(root_fd, &prefix) else { continue };
            Some(fd)
        };
        let dir_fd = owned.as_ref().map_or(root_fd, |fd| fd.fd());
        let Ok(markers) = scratch.read_entries(dir_fd, cfg.no_ignore) else {
            continue;
        };
        let Ok(ignores) = load_ignores(
            dir_fd, &prefix, inherited, markers.has_gitignore, markers.has_dot_ignore, alloc,
        ) else { continue };
        dirs += 1;
        for ent in scratch.entries.iter().copied() {
            if started.elapsed() >= timeout {
                return dirs;
            }
            let Some(name) = ent.name(&scratch.name_pool) else { continue };
            if (!cfg.include_hidden && name.starts_with('.'))
                || (ent.is_dir && !cfg.no_ignore && is_default_noise_dir(name))
            {
                continue;
            }
            let rel = if prefix.is_empty() { name.to_owned() } else { format!("{prefix}/{name}") };
            if rel.len() > MAX_REL_PATH_BYTES {
                continue;
            }
            if ignores.is_ignored(&rel, name, ent.is_dir, alloc) {
                continue;
            }
            if ent.is_file {
                if files >= cfg.max_files {
                    return dirs;
                }
                files += 1;
            }
            if !visit(dir_fd, &rel, name, child_depth, ent) {
                return dirs;
            }
            if ent.is_dir && u32::from(child_depth) < cfg.max_depth
                && u64::try_from(queue.len()).is_ok_and(|queued| queued < cfg.max_dirs - dirs)
            {
                let charge = size_of::<DirTask>().saturating_add(rel.len());
                let Some(left) = remaining_bytes.checked_sub(charge) else { return dirs };
                remaining_bytes = left;
                queue.push_back((rel, child_depth, Arc::clone(&ignores)));
            }
        }
    }
    dirs
}

const MAX_SIMILAR_IMAGE_BYTES: u64 = 8 << 20;

/// Runs `similar:<path>` perceptual image search end-to-end using `bfind-extract::visual_descriptor_rgba`
/// and `bfind-gpu`'s `#[gpu::kernel]` [`bfind_gpu::dispatch_cosine_batch`]!
pub fn search_similar_images(
    root: &Path,
    target_spec: &str,
    compiled: &CompiledQuery<'static>,
    view: Option<&IndexView<'_>>,
    cfg: WalkConfig,
    alloc: SharedAlloc<'static>,
) -> Result<(GuardedVec<'static, Candidate<'static>>, CorpusStats), String> {
    let root_cstr = path_to_cstring(root)?;
    let root_owned = open_dir_fd(CWD, &root_cstr)
        .map_err(|e| format!("{}: cannot open directory: {e}", root.display()))?;
    let root_fd = root_owned.fd();
    let mut pbuf = [0u8; 4096];
    let target_bytes = {
        // Explicit absolute references may live outside the corpus. Relative ones
        // always resolve beneath the search root, independently of the process cwd.
        let target = if Path::new(target_spec).is_absolute() {
            let path = path_to_cstring(Path::new(target_spec))?;
            let flags = OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC | OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK;
            openat(CWD, SysPath::new(path.as_c_str()), flags, 0)
        } else {
            let rel = target_spec.strip_prefix("./").unwrap_or(target_spec);
            open_beneath_no_symlinks(root_fd, rel, &mut pbuf, OpenFlags::NONBLOCK)
        }.map_err(|e| format!("similar:{target_spec}: cannot open reference image: {e}"))?;
        let mut bytes = Vec::new();
        let cap = usize::try_from(MAX_SIMILAR_IMAGE_BYTES).map_err(|e| format!("image limit exceeds address space: {e}"))?;
        let filled = read_regular_bytes(target.fd(), ReadSize::Prefix(cap + 1), &mut bytes)
            .ok_or_else(|| format!("similar:{target_spec}: failed to read regular reference image"))?;
        if filled > cap {
            return Err(format!("similar:{target_spec}: expected a regular image file up to 8 MiB"));
        }
        bytes
    };
    let query_desc = extract_visual_descriptor(&target_bytes, alloc).ok_or_else(|| {
        format!(
            "similar:{target_spec}: unsupported image format or decoding failed (only 8-bit non-interlaced PNG up to 2 MPix is supported)"
        )
    })?;

    let mut stats = CorpusStats::default();
    let now_secs = now_unix_secs();

    struct ImgEntry {
        rel_path: String,
        project_bucket: String,
        depth: u16,
        size: u64,
        mtime_secs: u64,
        desc: [f32; 64],
    }

    let mut img_entries: Vec<ImgEntry> = Vec::new();
    const MAX_SIMILAR_IMAGES: usize = 2_000;
    let mut read_buf = vec![0u8; INITIAL_READ_BUF];

    if let Some(v) = view {
        stats.total_dirs_scanned = count_u64(v.dir_count());
        stats.total_files_scanned = count_u64(v.file_count());

        for rec in v.files() {
            if img_entries.len() >= MAX_SIMILAR_IMAGES {
                break;
            }
            let (_, base) = split_path(rec.rel_path);
            let ext = file_extension(base);
            if u32::from(rec.depth) > cfg.max_depth || !is_image_ext(ext) || rec.size == 0 || rec.size > MAX_SIMILAR_IMAGE_BYTES {
                continue;
            }
            if !compiled.passes_fast_meta(
                false,
                rec.rel_path,
                base,
                ext,
                u32::from(rec.depth),
                rec.size,
                rec.mtime_secs,
                now_secs,
                rec.file_class,
            ) {
                continue;
            }
            let want = usize::try_from(rec.size).map_err(|e| format!("image too large: {e}"))?;
            if let Some(filled) = read_file_at_fd_into(root_fd, rec.rel_path, ReadSize::Exact(want), &mut read_buf, &mut pbuf) {
                stats.total_files_read = stats.total_files_read.saturating_add(1);
                stats.total_bytes_read = stats.total_bytes_read.saturating_add(count_u64(filled));
                if let Some(desc) = extract_visual_descriptor(read_buf.get(..filled).ok_or("invalid image read size")?, alloc) {
                    img_entries.push(ImgEntry {
                        rel_path: rec.rel_path.to_owned(),
                        project_bucket: rec.project_bucket.to_owned(),
                        depth: rec.depth,
                        size: rec.size,
                        mtime_secs: rec.mtime_secs,
                        desc,
                    });
                }
            }
        }
    } else {
        stats.total_dirs_scanned = walk_auxiliary(root_fd, cfg, alloc, |dir_fd, rel, name, depth, ent| {
            if !ent.is_file {
                return true;
            }
            stats.total_files_scanned = stats.total_files_scanned.saturating_add(1);
            let ext = file_extension(name);
            if !is_image_ext(ext) || ent.size == 0 || ent.size > MAX_SIMILAR_IMAGE_BYTES {
                return true;
            }
            if !compiled.passes_fast_meta(
                false, rel, name, ext, u32::from(depth), ent.size, ent.mtime_secs, now_secs, FileClass::Binary,
            ) {
                return true;
            }
            let Ok(want) = usize::try_from(ent.size) else { return true };
            if let Some(filled) = read_file_at_fd_into(dir_fd, name, ReadSize::Exact(want), &mut read_buf, &mut pbuf) {
                stats.total_files_read = stats.total_files_read.saturating_add(1);
                stats.total_bytes_read = stats.total_bytes_read.saturating_add(count_u64(filled));
                let Some(bytes) = read_buf.get(..filled) else { return true };
                if let Some(desc) = extract_visual_descriptor(bytes, alloc) {
                    img_entries.push(ImgEntry {
                        rel_path: rel.to_owned(),
                        project_bucket: bfind::tokenize::default_project_bucket(rel).to_owned(),
                        depth,
                        size: ent.size,
                        mtime_secs: ent.mtime_secs,
                        desc,
                    });
                }
            }
            img_entries.len() < MAX_SIMILAR_IMAGES
        });
    }

    let descs: Vec<[f32; 64]> = img_entries.iter().map(|e| e.desc).collect();
    let scores = rank_similar_via_gpu(&query_desc, &descs, alloc)
        .map_err(|e| format!("bfind-gpu cosine dispatch failed: {e}"))?;

    let mut cands = GuardedVec::new_in(alloc);
    for (ent, &sim) in img_entries.into_iter().zip(scores.iter()) {
        if sim <= 0.05 {
            continue;
        }
        let (rp, pb) = candidate_paths(&ent.rel_path, &ent.project_bucket, alloc)?;
        let mut snip_text = Output(OwnString::new_in(alloc));
        write!(snip_text, "[similar: {:.3} · bfind-gpu:cosine_similarity_64]", sim)
            .map_err(|e| format!("cannot format similarity snippet: {e}"))?;
        let mut meta_snippets = GuardedVec::new_in(alloc);
        meta_snippets.try_push(Snippet {
            line_no: 1,
            text: snip_text.0,
            distinct_clauses: 1,
            has_phrase: false,
        }).map_err(|e| format!("cannot allocate image snippet: {}", e.why))?;
        cands.try_push(Candidate {
            kind: EntryKind::File,
            rel_path: rp,
            project_bucket: pb,
            depth: ent.depth,
            is_project_root: false,
            mtime_secs: ent.mtime_secs,
            file_size: ent.size,
            file_class: FileClass::Binary,
            path_match: PathMatchSummary::empty(),
            content: None,
            extra_score: sim * 100.0,
            extra_boost: 1.0,
            meta_snippets,
        }).map_err(|e| format!("cannot allocate image candidate: {}", e.why))?;
    }

    Ok((cands, stats))
}

/// Current wall-clock Unix time in milliseconds (used for exponential frecency & Navboost decay).
pub fn now_unix_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| u64::try_from(d.as_millis()).unwrap_or(u64::MAX))
        .unwrap_or(0)
}

/// Loads and cryptographically verifies a `BSG1` persistent signal ledger via `blaze-search`.
///
/// Returns `Ok(None)` if `path` does not exist yet. Any I/O error or `BSG1` BLAKE3 / format
/// corruption returns `Err(...)` loudly (never silently swallowed!).
pub fn load_signal_ledger(
    path: &Path,
    alloc: SharedAlloc<'static>,
) -> Result<Option<SignalLedger<SharedAlloc<'static>>>, String> {
    let (mut file, meta) = match open_regular_file(path) {
        Ok(file) => file,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("{}: failed to open BSG1 signal ledger: {e}", path.display())),
    };
    let len = usize::try_from(meta.len())
        .map_err(|e| format!("{}: BSG1 file exceeds address space: {e}", path.display()))?;
    // Preflight only the v1/v2 storage layout before allocating for a potentially
    // sparse file. The decoder below still verifies the header, checksum and records.
    let mut header = [0u8; 12];
    file.read_exact(&mut header)
        .map_err(|e| format!("{}: failed to read BSG1 header: {e}", path.display()))?;
    let invalid_length = || format!("{}: invalid BSG1 ledger length", path.display());
    let count_bytes = header.get(8..).ok_or_else(invalid_length)?;
    let raw_count = u32::from_le_bytes(count_bytes.try_into().map_err(|e| format!("{}: {e}", invalid_length()))?);
    let count = usize::try_from(raw_count).map_err(|e| format!("{}: {e}", invalid_length()))?;
    let expected = count.checked_mul(28)
        .and_then(|size| size.checked_add(header.len() + 32))
        .ok_or_else(invalid_length)?;
    if expected != len {
        return Err(invalid_length());
    }
    std::alloc::Layout::array::<bfind::signals::SignalEvent>(count)
        .map_err(|e| format!("{}: BSG1 events exceed address space: {e}", path.display()))?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(len.min(1 << 20))
        .map_err(|e| format!("{}: cannot allocate BSG1 buffer: {e}", path.display()))?;
    bytes.extend_from_slice(&header);
    let remaining = u64::try_from(len.checked_sub(header.len()).ok_or_else(invalid_length)?)
        .map_err(|e| format!("{}: {e}", invalid_length()))?;
    (&mut file).take(remaining).read_to_end(&mut bytes)
        .map_err(|e| format!("{}: failed to read BSG1 signal ledger: {e}", path.display()))?;
    let trailing = file.read(&mut [0u8; 1])
        .map_err(|e| format!("{}: cannot check BSG1 file length: {e}", path.display()))?;
    if trailing != 0 || bytes.len() != len {
        return Err(format!("{}: BSG1 file changed during read", path.display()));
    }
    let ledger = SignalLedger::decode_bsg1(&bytes, alloc)
        .map_err(|e| format!("{}: corrupt BSG1 signal ledger: {e}", path.display()))?;
    Ok(Some(ledger))
}

/// Encodes `ledger` in BLAKE3-checksummed `BSG1` format and persists it atomically to `path`.
pub fn save_signal_ledger(
    path: &Path,
    ledger: &SignalLedger<SharedAlloc<'static>>,
) -> Result<(), String> {
    let bytes = ledger.encode_bsg1();
    write_index_atomic(path, bytes.as_slice())
}

/// Serializes a read-modify-write transaction on the `BSG1` signal ledger at `path` under an
/// exclusive interprocess advisory lock (`flock` on `<path>.lock`) with a bounded 10-second
/// acquisition deadline so concurrent `vote`/`touch`/`signal` processes never clobber updates.
pub fn update_signal_ledger<F>(
    path: &Path,
    alloc: SharedAlloc<'static>,
    mutate: F,
) -> Result<usize, String>
where
    F: FnOnce(&mut SignalLedger<SharedAlloc<'static>>),
{
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                format!("{}: failed to create signal ledger directory: {e}", parent.display())
            })?;
        }
    }
    let lock_path = {
        let mut s = path.as_os_str().to_os_string();
        s.push(".lock");
        PathBuf::from(s)
    };
    let c_lock = path_to_cstring(&lock_path)?;
    let sys_lock = SysPath::new(c_lock.as_c_str());
    let lock_fd = openat(
        CWD,
        sys_lock,
        OpenFlags::CREATE | OpenFlags::WRITE | OpenFlags::CLOSE_ON_EXEC
            | OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK,
        0o600,
    )
    .map_err(|e| format!("{}: failed to open signal ledger lock: {e}", lock_path.display()))?;

    let lock_started = Instant::now();
    loop {
        match flock(lock_fd.fd(), LockOp::EXCLUSIVE | LockOp::NONBLOCK) {
            Ok(()) => break,
            Err(e) if e == Errno::Again || e == Errno::Intr => {
                if lock_started.elapsed() >= Duration::from_secs(10) {
                    return Err(format!(
                        "{}: timed out waiting for signal ledger lock",
                        lock_path.display()
                    ));
                }
                std::thread::sleep(Duration::from_millis(2));
            }
            Err(e) => {
                return Err(format!("{}: flock failed: {e}", lock_path.display()));
            }
        }
    }

    let result = (|| -> Result<usize, String> {
        let mut ledger = match load_signal_ledger(path, alloc)? {
            Some(l) => l,
            None => SignalLedger::new_in(alloc),
        };
        mutate(&mut ledger);
        let len = ledger.len();
        save_signal_ledger(path, &ledger)?;
        Ok(len)
    })();

    // A committed vote must not look retryable. Always close, even if unlocking failed.
    let mut result = result;
    for (action, cleanup) in [("unlock", flock(lock_fd.fd(), LockOp::UNLOCK)), ("close", close(lock_fd))] {
        if let Err(e) = cleanup {
            let detail = format!("{}: cannot {action} signal ledger lock: {e}", lock_path.display());
            match &mut result {
                Ok(_) => crate::report(format_args!("warning: signal ledger update committed; {detail}")),
                Err(primary) => primary.push_str(&format!("; {detail}")),
            }
        }
    }
    result
}

/// Ensures any document explicitly boosted by a positive Navboost vote for the current query is
/// present in `candidates` (enabling zero-embedding OOV codename recall!), while strictly
/// enforcing hard search constraints (`--max-depth`, `type:`, `ext:`, `path:`, `size:`, `mtime:`,
/// `kind:`, `--content-only`).
///
/// Avoid a filesystem walk when every voted document is already a candidate.
pub fn inject_navboost_candidates(
    canonical_root: &Path,
    root_prefix: &str,
    navboost_doc_ids: &[DocId],
    compiled: &CompiledQuery<'static>,
    view: Option<&IndexView<'_>>,
    cfg: WalkConfig,
    candidates: &mut GuardedVec<'static, Candidate<'static>>,
    alloc: SharedAlloc<'static>,
) -> Result<(), String> {
    if navboost_doc_ids.is_empty() {
        return Ok(());
    }

    // Find which voted DocIds are not yet present in `candidates`.
    let mut missing: Vec<DocId> = Vec::new();
    for &doc_id in navboost_doc_ids {
        let already = candidates
            .iter()
            .any(|c| doc_id_for_rel_path(root_prefix, c.rel_path.as_str()) == doc_id);
        if !already {
            missing.try_reserve(1).map_err(|e| format!("cannot allocate voted document IDs: {e}"))?;
            missing.push(doc_id);
        }
    }
    if missing.is_empty() {
        return Ok(());
    }

    let now_secs = now_unix_secs();
    let want_dirs = compiled.legacy.type_filter != TypeFilter::FilesOnly && !cfg.content_only;
    let want_files = compiled.legacy.type_filter != TypeFilter::DirsOnly;

    if let Some(v) = view {
        if want_files {
            for rec in v.files() {
                if missing.is_empty() {
                    break;
                }
                let did = doc_id_for_rel_path(root_prefix, rec.rel_path);
                if let Some(pos) = missing.iter().position(|&m| m == did) {
                    missing.swap_remove(pos);
                    if u32::from(rec.depth) > cfg.max_depth {
                        continue;
                    }
                    let (_, base) = split_path(rec.rel_path);
                    let ext = file_extension(base);
                    if !compiled.passes_fast_meta(
                        false,
                        rec.rel_path,
                        base,
                        ext,
                        u32::from(rec.depth),
                        rec.size,
                        rec.mtime_secs,
                        now_secs,
                        rec.file_class,
                    ) {
                        continue;
                    }
                    push_navboost_candidate(
                        candidates,
                        EntryKind::File,
                        rec.rel_path,
                        rec.project_bucket,
                        rec.depth,
                        false,
                        rec.mtime_secs,
                        rec.size,
                        rec.file_class,
                        alloc,
                    )?;
                }
            }
        }
        if want_dirs {
            for d in v.dirs() {
                if missing.is_empty() {
                    break;
                }
                let did = doc_id_for_rel_path(root_prefix, d.rel_path);
                if let Some(pos) = missing.iter().position(|&m| m == did) {
                    missing.swap_remove(pos);
                    if u32::from(d.depth) > cfg.max_depth {
                        continue;
                    }
                    let (_, base) = split_path(d.rel_path);
                    if !compiled.passes_fast_meta(
                        true,
                        d.rel_path,
                        base,
                        None,
                        u32::from(d.depth),
                        0,
                        d.dir_mtime_secs,
                        now_secs,
                        FileClass::OtherText,
                    ) {
                        continue;
                    }
                    push_navboost_candidate(
                        candidates,
                        EntryKind::Dir,
                        d.rel_path,
                        d.project_bucket,
                        d.depth,
                        d.is_project_root,
                        d.dir_mtime_secs,
                        0,
                        FileClass::OtherText,
                        alloc,
                    )?;
                }
            }
        }
        return Ok(());
    }

    // Unindexed search keeps the same visit limit and directory ordering.
    let root_path = path_to_cstring(canonical_root)?;
    let root = open_dir_fd(CWD, &root_path)
        .map_err(|e| format!("{}: cannot open directory for voted documents: {e}", canonical_root.display()))?;
    let mut remaining = cfg.max_files.min(200_000);
    let mut result = Ok(());
    walk_auxiliary(root.fd(), cfg, alloc, |dir_fd, rel, name, depth, ent| {
        if remaining == 0 {
            return false;
        }
        remaining -= 1;
        if (ent.is_dir && !want_dirs) || (ent.is_file && !want_files) {
            return remaining != 0;
        }
        let did = doc_id_for_rel_path(root_prefix, rel);
        let Some(pos) = missing.iter().position(|&m| m == did) else { return remaining != 0 };
        missing.swap_remove(pos);
        // Linux directory entries can omit metadata. Recheck the voted leaf against
        // its open parent and skip it if it disappeared or changed type.
        use blaze_sys::posix::proc::{AT_SYMLINK_NOFOLLOW, S_IFDIR, stat_at};
        let mut pbuf = [0u8; 4096];
        let Ok(path) = SysPath::in_buffer(name.as_bytes(), &mut pbuf) else { return !missing.is_empty() };
        let Ok(st) = stat_at(dir_fd, path, AT_SYMLINK_NOFOLLOW) else { return !missing.is_empty() };
        let expected = if ent.is_dir { S_IFDIR } else { S_IFREG };
        if st.st_mode & S_IFMT != expected {
            return !missing.is_empty();
        }
        let (kind, ext, size, class) = if ent.is_dir {
            (EntryKind::Dir, None, 0, FileClass::OtherText)
        } else {
            (EntryKind::File, file_extension(name), st.st_size.max(0).unsigned_abs(), classify_file(name))
        };
        let mtime_secs = st.st_mtime.max(0).unsigned_abs();
        if compiled.passes_fast_meta(
            ent.is_dir, rel, name, ext, u32::from(depth), size, mtime_secs, now_secs, class,
        ) {
            result = push_navboost_candidate(
                candidates, kind, rel, bfind::tokenize::default_project_bucket(rel),
                depth, false, mtime_secs, size, class, alloc,
            );
        }
        result.is_ok() && !missing.is_empty() && remaining != 0
    });
    result
}

fn push_navboost_candidate(
    candidates: &mut GuardedVec<'static, Candidate<'static>>,
    kind: EntryKind,
    rel_path: &str,
    project_bucket: &str,
    depth: u16,
    is_project_root: bool,
    mtime_secs: u64,
    file_size: u64,
    file_class: FileClass,
    alloc: SharedAlloc<'static>,
) -> Result<(), String> {
    let (rp, pb) = candidate_paths(rel_path, project_bucket, alloc)?;
    candidates.try_push(Candidate {
        kind,
        rel_path: rp,
        project_bucket: pb,
        depth,
        is_project_root,
        mtime_secs,
        file_size,
        file_class,
        path_match: PathMatchSummary::empty(),
        content: None,
        extra_score: 0.0,
        extra_boost: 1.0,
        meta_snippets: GuardedVec::new_in(alloc),
    }).map_err(|e| format!("cannot allocate voted candidate: {}", e.why))
}

/// Extracts bounded recent git co-change groups for `EntityGraph::add_cochange_group` when
/// `canonical_root` is itself a git repository (1 `stat()` check => ~2 us no-op outside git repos!).
pub fn extract_git_cochange_groups(canonical_root: &Path, root_prefix: &str) -> Vec<Vec<DocId>> {
    if !canonical_root.join(".git").exists() {
        return Vec::new();
    }
    let Ok(output) = Command::new("git")
        .arg("-C")
        .arg(canonical_root)
        .args(["log", "-n", "40", "--name-only", "--pretty=format:---"])
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .output()
    else {
        return Vec::new();
    };
    if !output.status.success() {
        return Vec::new();
    }
    let Ok(stdout) = core::str::from_utf8(&output.stdout) else {
        return Vec::new();
    };

    let mut groups: Vec<Vec<DocId>> = Vec::new();
    let mut current: Vec<DocId> = Vec::new();
    for line in stdout.lines() {
        let trimmed = line.trim();
        if trimmed == "---" {
            if current.len() >= 2 {
                groups.push(core::mem::take(&mut current));
            } else {
                current.clear();
            }
            continue;
        }
        if trimmed.is_empty() || current.len() >= blaze_search::graph::MAX_COCHANGE_GROUP {
            continue;
        }
        let did = doc_id_for_rel_path(root_prefix, trimmed);
        if !current.contains(&did) {
            current.push(did);
        }
    }
    if current.len() >= 2 {
        groups.push(current);
    }
    groups
}

#[cfg(test)]
mod driver_tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

    use bfind::expr_bridge::CompiledQuery;
    use bfind::index::{CHECKSUM_CHUNK_SIZE, IndexBuilder, IndexConfig, IndexError};
    use bfind::signals::{ActorKind, DocId};
    use bfind_expr::GuardedVec;
    use bfind_extract::MediaError;
    use blaze_own::cap::BrandedVec;
    use blaze_own::{BrandedAlloc, LinearGuard};
    use blaze_sys::Path as SysPath;
    use blaze_sys::posix::io::{CWD, OpenFlags, close, openat};

    use super::{
        WalkConfig, claim_visit, incremental_refresh_index, load_signal_ledger,
        locate_aligned_mp4_moov, map_index_storage, merge_records, now_unix_ms, open_index_parallel,
        optional_metadata, parallel_walk, parallel_walk_and_build_index, path_to_cstring,
        process_alloc, update_signal_ledger, write_index_atomic,
    };
    #[cfg(target_os = "macos")]
    use super::{BulkDecode, decode_bulk_entry};
    #[cfg(unix)]
    use super::{
        ReadSize, open_dir_fd, open_dir_fd_bytes, open_file_beneath_no_symlinks,
        read_file_at_fd_into,
    };

    #[track_caller]
    fn must_ok<T, E: std::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("{context}: {error:?}"),
        }
    }

    #[test]
    fn metadata_allocation_failure_is_distinct_from_unsupported_media() {
        let cause = blaze_own::AllocFailure::CapacityOverflow {
            what: "metadata",
            len: usize::MAX,
            additional: 1,
        };
        assert_eq!(optional_metadata::<()>(Err(MediaError::AllocationFailed(cause))), Err(cause));
        assert_eq!(optional_metadata::<()>(Err(MediaError::InvalidSignature)), Ok(None));
        assert_eq!(optional_metadata(Ok(42)), Ok(Some(42)));
    }

    #[test]
    fn worker_batches_preserve_record_order() {
        let alloc = process_alloc();
        BrandedAlloc::scope(alloc, |cx| {
            let mut records = GuardedVec::new_in(alloc);
            let mut batch = LinearGuard::new(BrandedVec::new(), move |v| v.free(cx));
            for group in [[3, 1, 2].as_slice(), &[], &[5, 4]] {
                must_ok(batch.try_extend_from_slice(cx, group), "stage worker records");
                must_ok(merge_records(&mut records, &mut batch), "merge worker records");
                assert!(batch.is_empty());
            }
            assert_eq!(records.as_slice(), &[3, 1, 2, 5, 4]);
        });
    }

    #[test]
    fn visit_limit_cannot_wrap() {
        let count = AtomicU64::new(u64::MAX - 1);
        assert!(claim_visit(&count, u64::MAX));
        assert!(!claim_visit(&count, u64::MAX));
        assert_eq!(count.load(Ordering::Relaxed), u64::MAX);
        assert!(!claim_visit(&AtomicU64::new(0), 0));
    }

    fn unique_tmp(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "bfind-driver-test-{}-{}-{}",
            name,
            std::process::id(),
            now_unix_ms()
        ));
        must_ok(fs::create_dir(&dir), "create exclusive temp dir");
        dir
    }

    #[test]
    fn signal_ledger_concurrent_updates_preserve_every_event() {
        let dir = unique_tmp("ledger-race");
        let ledger_path = dir.join("signals.bsg1");
        let alloc = process_alloc();

        std::thread::scope(|scope| {
            for t in 0..6u64 {
                let lp = ledger_path.clone();
                scope.spawn(move || {
                    for i in 0..4u64 {
                        let id = must_ok(u32::try_from(100 + t * 10 + i), "doc ID fits u32");
                        let doc_id = DocId(id);
                        let q = format!("codename_{t}_{i}");
                        let update = update_signal_ledger(&lp, alloc, |ledger| {
                            ledger.record_vote(1_700_000_000_000 + t * 10 + i, ActorKind::Human, &q, doc_id, true);
                        });
                        must_ok(update, "locked signal ledger update");
                    }
                });
            }
        });

        let Some(final_ledger) = must_ok(load_signal_ledger(&ledger_path, alloc), "load ledger") else {
            panic!("expected signal ledger to exist");
        };
        assert_eq!(final_ledger.len(), 24, "every concurrent vote must survive without lost updates");
        must_ok(fs::remove_dir_all(&dir), "remove test directory");
    }

    #[cfg(unix)]
    #[test]
    fn open_beneath_rejects_intermediate_symlinks() {
        use std::os::unix::fs::symlink;
        let root = unique_tmp("symlink-root");
        let outside = unique_tmp("symlink-outside");
        must_ok(fs::write(outside.join("secret.txt"), b"outside secret"), "write test file");
        must_ok(fs::create_dir_all(root.join("real")), "create test directories");
        must_ok(fs::write(root.join("real/ok.txt"), b"inside ok"), "write test file");
        must_ok(symlink(&outside, root.join("escaped")), "create test symlink");
        must_ok(symlink(".", root.join("loop")), "create test symlink");

        let root_cstr = must_ok(path_to_cstring(&root), "encode test path");
        let root_owned = must_ok(open_dir_fd(CWD, &root_cstr), "open test root");
        let mut pbuf = [0u8; 4096];

        // Regular nested file opens cleanly.
        let ok_fd = open_file_beneath_no_symlinks(root_owned.fd(), "real/ok.txt", &mut pbuf);
        assert!(ok_fd.is_some());
        if let Some(fd) = ok_fd {
            must_ok(close(fd), "close test descriptor");
        }
        let mut bytes = Vec::new();
        assert_eq!(
            read_file_at_fd_into(root_owned.fd(), "real/ok.txt", ReadSize::Prefix(usize::MAX), &mut bytes, &mut pbuf),
            Some(9),
        );
        assert_eq!(bytes.as_slice(), b"inside ok");
        for stale in [8, 10] {
            assert_eq!(
                read_file_at_fd_into(root_owned.fd(), "real/ok.txt", ReadSize::Exact(stale), &mut bytes, &mut pbuf),
                None,
            );
        }
        assert!(open_file_beneath_no_symlinks(root_owned.fd(), "real", &mut pbuf).is_none());
        assert!(open_dir_fd_bytes(root_owned.fd(), "loop").is_err());
        assert!(open_file_beneath_no_symlinks(root_owned.fd(), "loop/real/ok.txt", &mut pbuf).is_none());

        // Intermediate directory symlink MUST be refused!
        let bad_fd = open_file_beneath_no_symlinks(root_owned.fd(), "escaped/secret.txt", &mut pbuf);
        assert!(bad_fd.is_none(), "intermediate symlink must not be traversed");

        // Parent traversal MUST be refused!
        let dotdot = open_file_beneath_no_symlinks(root_owned.fd(), "../secret.txt", &mut pbuf);
        assert!(dotdot.is_none());

        must_ok(close(root_owned), "close test descriptor");
        must_ok(fs::remove_dir_all(&root), "remove test directory");
        must_ok(fs::remove_dir_all(&outside), "remove test directory");
    }

    #[test]
    fn failed_publication_preserves_destination_and_removes_temp() {
        let dir = unique_tmp("publication");
        let dest = dir.join("existing");
        must_ok(fs::create_dir(&dest), "create destination");
        must_ok(fs::write(dest.join("marker"), b"original"), "write test file");
        let Err(error) = write_index_atomic(&dest, b"new bytes") else {
            panic!("publication over a directory succeeded");
        };
        assert!(error.contains("non-regular destination"));
        assert_eq!(must_ok(fs::read(dest.join("marker")), "read test file").as_slice(), b"original");
        assert_eq!(must_ok(fs::read_dir(&dir), "list test directory").count(), 1);
        must_ok(fs::remove_dir_all(&dir), "remove test directory");
    }

    #[test]
    fn map_index_storage_rejects_directory() {
        let dir = unique_tmp("non-regular-index");
        let result = map_index_storage(&dir);
        must_ok(fs::remove_dir(&dir), "remove test directory");
        assert!(matches!(result, Err(message) if message.contains("not a regular file")));
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn bulk_name_must_fit_after_fixed_attributes() {
        use blaze_sys::posix::proc::{
            ATTR_CMN_MODTIME, ATTR_CMN_NAME, ATTR_CMN_OBJTYPE, ATTR_CMN_RETURNED_ATTRS,
            ATTR_FILE_DATALENGTH,
        };

        let mut entry = [0u8; 36];
        entry[..4].copy_from_slice(&36u32.to_ne_bytes());
        entry[4..8].copy_from_slice(&(ATTR_CMN_RETURNED_ATTRS | ATTR_CMN_NAME).to_ne_bytes());
        entry[24..28].copy_from_slice(&8i32.to_ne_bytes());
        entry[28..32].copy_from_slice(&2u32.to_ne_bytes());
        entry[32] = b'x';
        assert!(matches!(decode_bulk_entry(&entry), BulkDecode::Entry(raw) if raw.name == "x"));

        for offset in [-1, 0, 7, 9, 11, i32::MAX] {
            entry[24..28].copy_from_slice(&offset.to_ne_bytes());
            assert!(matches!(decode_bulk_entry(&entry), BulkDecode::Malformed));
        }
        // Excessive length, missing NUL, empty name, and embedded NUL are all malformed.
        entry[24..28].copy_from_slice(&8i32.to_ne_bytes());
        entry[28..32].copy_from_slice(&u32::MAX.to_ne_bytes());
        assert!(matches!(decode_bulk_entry(&entry), BulkDecode::Malformed));

        entry[28..32].copy_from_slice(&1u32.to_ne_bytes());
        entry[32] = b'x';
        assert!(matches!(decode_bulk_entry(&entry), BulkDecode::Malformed));

        entry[32] = 0;
        assert!(matches!(decode_bulk_entry(&entry), BulkDecode::Malformed));

        entry[28..32].copy_from_slice(&3u32.to_ne_bytes());
        entry[32..35].copy_from_slice(b"x\0y");
        assert!(matches!(decode_bulk_entry(&entry), BulkDecode::Malformed));

        // Optional attributes + negative pre-1970 mtime clamped to 0.
        let mut full = [0u8; 64];
        full[..4].copy_from_slice(&64u32.to_ne_bytes());
        full[4..8].copy_from_slice(
            &(ATTR_CMN_RETURNED_ATTRS | ATTR_CMN_NAME | ATTR_CMN_OBJTYPE | ATTR_CMN_MODTIME)
                .to_ne_bytes(),
        );
        full[16..20].copy_from_slice(&ATTR_FILE_DATALENGTH.to_ne_bytes());
        full[24..28].copy_from_slice(&36i32.to_ne_bytes());
        full[28..32].copy_from_slice(&4u32.to_ne_bytes());
        full[32..36].copy_from_slice(&1u32.to_ne_bytes());
        full[36..44].copy_from_slice(&(-5i64).cast_unsigned().to_ne_bytes());
        full[44..52].copy_from_slice(&0u64.to_ne_bytes());
        full[52..60].copy_from_slice(&42u64.to_ne_bytes());
        full[60..64].copy_from_slice(b"a.r\0");
        assert!(matches!(
            decode_bulk_entry(&full),
            BulkDecode::Entry(raw)
                if raw.name == "a.r" && raw.is_file && !raw.is_dir && raw.size == 42 && raw.mtime_secs == 0
        ));
    }

    #[test]
    fn index_snapshot_survives_truncation_and_concurrent_replacement() {
        let dir = unique_tmp("snapshot-shrink");
        let idx_path = dir.join("test.bidx");
        let build = |dirs: usize| {
            let mut builder = IndexBuilder::new(
                [7; 32], IndexConfig::from_parts(0, 64, 1 << 20), 100, process_alloc(),
            );
            let prefix = "x".repeat(220);
            for i in 0..dirs {
                builder.add_dir(&format!("{prefix}{i}"), "", 1, false, 100);
            }
            must_ok(builder.finish_to_bytes(), "serialize test index").0.as_slice().to_vec()
        };
        let big = build(10_000);
        let small = build(1);
        assert!(big.len() > CHECKSUM_CHUNK_SIZE * 2);
        must_ok(fs::write(&idx_path, &big), "write test file");
        let snapshot = must_ok(map_index_storage(&idx_path), "map test index");
        must_ok(fs::write(&idx_path, b""), "write test file");
        assert_eq!(must_ok(snapshot.as_slice(), "read snapshot"), big.as_slice());
        let empty = must_ok(map_index_storage(&idx_path), "map test index");
        assert!(matches!(empty.as_slice(), Err(IndexError::Truncated)));
        must_ok(fs::write(&idx_path, &big), "write test file");

        // Each read must match one complete publication, even across changes in size.
        let stop = AtomicBool::new(false);
        std::thread::scope(|scope| {
            let idx_ref = &idx_path;
            let stop_ref = &stop;
            let big_ref = &big;
            let small_ref = &small;
            let writer = scope.spawn(move || {
                let mut flip = false;
                for _ in 0..40 {
                    if stop_ref.load(Ordering::Relaxed) {
                        break;
                    }
                    let payload = if flip { big_ref.as_slice() } else { small_ref.as_slice() };
                    must_ok(write_index_atomic(idx_ref, payload), "publish test index");
                    flip = !flip;
                }
            });

            for _ in 0..60 {
                let st = must_ok(map_index_storage(idx_ref), "map_index_storage must succeed");
                let slice = must_ok(st.as_slice(), "read snapshot");
                assert!(slice == big_ref.as_slice() || slice == small_ref.as_slice());
            }
            stop_ref.store(true, Ordering::Relaxed);
            must_ok(writer.join(), "join writer");
        });

        must_ok(fs::remove_dir_all(&dir), "remove test directory");
    }

    #[test]
    fn depth_limit_includes_boundary_directory_but_excludes_its_files() {
        let dir = unique_tmp("depth");
        let root = dir.join("corpus");
        must_ok(fs::create_dir_all(root.join("nested")), "create test directories");
        must_ok(fs::write(root.join("needle.txt"), b"needle"), "write test file");
        must_ok(fs::write(root.join("nested/needle.txt"), b"needle"), "write test file");
        let path = dir.join("corpus.bidx");
        let alloc = process_alloc();
        let query = must_ok(CompiledQuery::from_cli_str("needle", false, &[], alloc), "compile query");
        let cfg = WalkConfig {
            include_hidden: false,
            no_ignore: false,
            names_only: false,
            content_only: false,
            max_depth: 1,
            max_file_size: 1024,
            max_files: 10,
            max_dirs: 10,
            timeout_ms: 10_000,
            threads: 1,
            gpu_filter: false,
        };
        let (_, direct) = must_ok(parallel_walk(&root, &query, cfg, alloc), "walk test tree");
        assert_eq!(direct.total_files_scanned, 1);
        let hash = blaze_blake3::hash(root.to_string_lossy().as_bytes());
        let (_, _, build) = must_ok(
            parallel_walk_and_build_index(&root, hash, None, 1, cfg, &path, alloc),
            "build index",
        );
        assert_eq!((build.dirs_indexed, build.files_indexed), (1, 1));
        let storage = must_ok(map_index_storage(&path), "map test index");
        let view = must_ok(open_index_parallel(&storage, Some(hash), 1, true), "open index");
        assert!(view.find_file_by_path("needle.txt").is_some());
        let (_, refresh) = must_ok(
            incremental_refresh_index(&root, &view, cfg, &path, alloc),
            "refresh index",
        );
        assert_eq!((refresh.dirs_indexed, refresh.files_indexed), (1, 1));
        must_ok(fs::remove_dir_all(&dir), "remove test directory");
    }

    #[test]
    fn incomplete_refresh_preserves_existing_index() {
        let dir = unique_tmp("incomplete-refresh");
        let corpus = dir.join("corpus");
        must_ok(fs::create_dir_all(&corpus), "create test directories");
        must_ok(fs::write(corpus.join("a.txt"), b"alpha_unique_token"), "write test file");
        must_ok(fs::write(corpus.join("b.txt"), b"beta_unique_token"), "write test file");
        must_ok(fs::write(corpus.join("c.txt"), b"gamma_unique_token"), "write test file");

        let idx_path = dir.join("corpus.bidx");
        let alloc = process_alloc();
        let root_hash = blaze_blake3::hash(corpus.to_string_lossy().as_bytes());
        let full_cfg = WalkConfig {
            include_hidden: false,
            no_ignore: false,
            names_only: false,
            content_only: false,
            max_depth: 64,
            max_file_size: 1 << 20,
            max_files: 1000,
            max_dirs: 1000,
            timeout_ms: 10_000,
            threads: 1,
            gpu_filter: false,
        };
        must_ok(
            parallel_walk_and_build_index(&corpus, root_hash, None, 64, full_cfg, &idx_path, alloc),
            "initial complete build",
        );
        let before_bytes = must_ok(fs::read(&idx_path), "read test file");

        // Now run incremental refresh with `max_files = 1` (incomplete walk!).
        let storage = must_ok(map_index_storage(&idx_path), "map test index");
        let view = must_ok(open_index_parallel(&storage, Some(root_hash), 1, true), "open index");
        let trunc_cfg = WalkConfig { max_files: 1, ..full_cfg };
        let res = incremental_refresh_index(&corpus, &view, trunc_cfg, &idx_path, alloc);
        assert!(res.is_err(), "incomplete refresh must refuse to replace existing index");

        // Existing complete index on disk must remain byte-for-byte untouched!
        let after_bytes = must_ok(fs::read(&idx_path), "read test file");
        assert_eq!(before_bytes, after_bytes);
        must_ok(fs::remove_dir_all(&dir), "remove test directory");
    }

    #[test]
    fn locate_aligned_mp4_moov_skips_large_mdat() {
        let dir = unique_tmp("mp4-moov");
        let mp4_path = dir.join("tail_moov.mp4");
        let mut data = Vec::new();
        // 1. `ftyp` box (16 bytes)
        data.extend_from_slice(&16u32.to_be_bytes());
        data.extend_from_slice(b"ftypisom\x00\x00\x02\x00");
        // 2. Huge `mdat` box (300 KiB > MAX_VIDEO_META_BYTES)
        let mdat_len: u32 = 300 * 1024;
        data.extend_from_slice(&mdat_len.to_be_bytes());
        data.extend_from_slice(b"mdat");
        let mdat_size = must_ok(usize::try_from(mdat_len), "mdat length fits usize");
        data.resize(data.len() + (mdat_size - 8), 0xAB);
        // 3. Aligned trailing `moov` box (24 bytes)
        let expected_moov_off = must_ok(u64::try_from(data.len()), "moov offset fits u64");
        data.extend_from_slice(&24u32.to_be_bytes());
        data.extend_from_slice(b"moov");
        data.extend_from_slice(&[0u8; 16]);
        must_ok(fs::write(&mp4_path, &data), "write test file");

        let cpath = must_ok(path_to_cstring(&mp4_path), "encode test path");
        let fd = must_ok(
            openat(CWD, SysPath::new(cpath.as_c_str()), OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0),
            "open test MP4",
        );
        let file_size = must_ok(u64::try_from(data.len()), "MP4 size fits u64");
        let found = locate_aligned_mp4_moov(fd.fd(), file_size);
        must_ok(close(fd), "close test descriptor");
        assert_eq!(found, Some((expected_moov_off, 24)));
        must_ok(fs::remove_dir_all(&dir), "remove test directory");
    }
}
