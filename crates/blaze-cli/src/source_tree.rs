//! Unified source-tree engine backed by [`blaze_code_db::WorkspaceOverlay`]
//! and [`blaze_git`].
//!
//! Every checkout mode flows through ONE [`SourceTree`] representation wired into `blaze-cli`'s
//! filesystem choke points (`sweep.rs`, `units.rs`, `engine_check.rs`, `engine_pool.rs`,
//! `remote_checkout.rs`):
//!
//! 1. **Local Git repository:** immutable [`BaseTree`] keyed by Git `HEAD^{tree}` [`Oid`] in
//!    `blaze-code-db`, layered with live edits populated only for dirty/untracked/
//!    deleted paths (via `.git/index` parsed with `blaze_git::index::parse_index` and OS watcher /
//!    FSEvents changes with kernel exclusion paths for `target/`, `.git/`, `.blaze/`, `.gitignore`).
//! 2. **Non-Git local directory:** the same overlay with an [`EMPTY_TREE_SHA1`] base.
//! 3. **Remote GitHub repository (`blaze run github:owner/repo[@rev]`):** streams Git Protocol v2
//!    PACK v2 directly via `blaze-git` into `blaze-code-db`'s [`BaseTree`] with **zero unpacked
//!    working-tree files on disk** (`has_disk_backing == false`).

use core::cell::RefCell;
use core::ops::Bound::{Included, Unbounded};
use core::sync::atomic::{AtomicU64, Ordering};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, RwLock};

use blaze_code_db::{
    BaseTree as CodeDbBaseTree, CodeDb, CodeDbConfig, CodeDbError, FileDelta, IngestOpts, LtHash,
    OverlayStats, RustFile, SnapshotDigest, WorkspaceFile, WorkspaceOverlay,
    import_git_pack_into_tx, import_workspace,
};
use blaze_core::DirName;
use blaze_git::Oid;
use blaze_git::index::parse_index;
use blaze_git::merkle::EMPTY_TREE_SHA1;
use blaze_git::refs::{HeadFile, lookup_packed_ref, parse_gitdir_file, parse_head};
use blaze_ids::ContentId;
use blaze_own::planted::NoPlant;
use blaze_own::{BrandedAlloc, Heap, LinearGuard, with_brand};
use blaze_surface::Edition;
use bstd::block::{Blocks, SimBlockIo};
use bstd::cx::Cx;
use bstd::fs::{Dir, Meta, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

use crate::sweep;

/// Minimum preallocated 4 KiB pages for a local `blaze-code-db` block container (4 MiB).
#[cfg(any(target_os = "macos", target_os = "linux"))]
const CODEDB_MIN_BLOCKS: Blocks = Blocks(1024);

/// In-memory `SimBlockIo` page count (2 MiB = 512 × 4 KiB pages, matching `sim::block::MOST_BLOCKS`
/// of 4096 × 512 B sectors) for simulated/test runs.
const SIM_CODEDB_BLOCKS: u64 = 512;

/// Synthetic device id identifying virtual entries served from `BaseTree` / `DirtyOverlay`.
const VIRTUAL_DEV: u64 = 0x424c_5a43_4442_0001; // "BLZCDB\x00\x01"

/// Origin of a [`SourceTree`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TreeSource {
    /// Local Git repository rooted at `head_tree_oid` (`HEAD^{tree}`).
    LocalGit { head_tree_oid: Oid, index_entry_count: usize, codedb_cached: bool },
    /// Local non-Git directory (`EMPTY_TREE_SHA1` base + lazy `DirtyOverlay`).
    LocalDir,
    /// Immutable remote GitHub commit streamed via Git Protocol v2 PACK v2 into `blaze-code-db`
    /// (zero unpacked working-tree files on disk).
    RemotePack { commit_oid: Oid, snapshot: SnapshotDigest },
}

/// Result of consulting [`SourceTree`] before falling back to local disk I/O.
#[derive(Debug)]
pub(crate) enum Lookup<T> {
    /// Answered authoritatively by `BaseTree` or `DirtyOverlay` with zero disk syscalls.
    Hit(T),
    /// Not authoritatively cached; caller should query the underlying `Dir<ReadWrite>`.
    Miss,
}

/// Atomic fast-path telemetry counters for causal proof (Rule 23) and profiling.
#[derive(Default, Debug)]
pub(crate) struct SourceTreeStats {
    pub(crate) base_hits: AtomicU64,
    pub(crate) overlay_hits: AtomicU64,
    pub(crate) disk_fallbacks: AtomicU64,
    pub(crate) stat_calls_avoided: AtomicU64,
    pub(crate) overlay_delta_hits: AtomicU64,
    pub(crate) delta_files_drained: AtomicU64,
    pub(crate) delta_items_drained: AtomicU64,
    pub(crate) lthash_updates: AtomicU64,
}

/// Plain snapshot of [`SourceTreeStats`].
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct SourceTreeStatsSnapshot {
    pub(crate) base_hits: u64,
    pub(crate) overlay_hits: u64,
    pub(crate) disk_fallbacks: u64,
    pub(crate) stat_calls_avoided: u64,
    pub(crate) overlay_delta_hits: u64,
    pub(crate) delta_files_drained: u64,
    pub(crate) delta_items_drained: u64,
    pub(crate) lthash_updates: u64,
}

impl SourceTreeStats {
    pub(crate) fn snapshot(&self) -> SourceTreeStatsSnapshot {
        SourceTreeStatsSnapshot {
            base_hits: self.base_hits.load(Ordering::Relaxed),
            overlay_hits: self.overlay_hits.load(Ordering::Relaxed),
            disk_fallbacks: self.disk_fallbacks.load(Ordering::Relaxed),
            stat_calls_avoided: self.stat_calls_avoided.load(Ordering::Relaxed),
            overlay_delta_hits: self.overlay_delta_hits.load(Ordering::Relaxed),
            delta_files_drained: self.delta_files_drained.load(Ordering::Relaxed),
            delta_items_drained: self.delta_items_drained.load(Ordering::Relaxed),
            lthash_updates: self.lthash_updates.load(Ordering::Relaxed),
        }
    }
}

/// Checkout metadata used by `sweep`, whose content ID domain differs from the overlay's.
#[derive(Clone, Copy, Debug)]
struct FileMeta {
    content_id: ContentId,
    stamp: Option<sweep::Stamp>,
}

type OwnedOverlay = LinearGuard<WorkspaceOverlay, fn(WorkspaceOverlay)>;

fn own_overlay(#[blaze::consumes] overlay: WorkspaceOverlay) -> OwnedOverlay {
    fn release(#[blaze::consumes] overlay: WorkspaceOverlay) {
        overlay.free(Heap::process().alloc());
    }
    LinearGuard::new(overlay, release as fn(WorkspaceOverlay))
}

/// Snapshot projection with an index for CLI file metadata and directory lookups.
pub(crate) struct BaseTree {
    pub(crate) tree_oid: Oid,
    pub(crate) snapshot: SnapshotDigest,
    index: BaseIndex,
    overlay: OwnedOverlay,
}

#[derive(Debug)]
struct BaseIndex {
    files: BTreeMap<String, FileMeta>,
    /// Normalized directory path (`""` for root, `"crates/foo/src"`) -> sorted `(name, is_dir)`.
    dirs: BTreeMap<String, Vec<(String, bool)>>,
}

impl BaseTree {
    /// Canonical empty base tree (`EMPTY_TREE_SHA1`, used for non-Git dirs and uncached Git trees).
    pub(crate) fn empty() -> Self {
        Self::empty_for_oid(EMPTY_TREE_SHA1)
    }

    /// Empty base tree tagged with a specific Git `tree_oid`.
    pub(crate) fn empty_for_oid(tree_oid: Oid) -> Self {
        Self {
            tree_oid,
            snapshot: SnapshotDigest::EMPTY,
            index: BaseIndex { files: BTreeMap::new(), dirs: BTreeMap::new() },
            overlay: own_overlay(WorkspaceOverlay::empty()),
        }
    }

    /// Number of immutable files stored in this `BaseTree`.
    #[inline]
    pub(crate) fn file_count(&self) -> usize {
        self.overlay.base_file_count()
    }

    fn from_codedb_tree(tree_oid: Oid, #[blaze::consumes] tree: WorkspaceOverlay) -> Self {
        let overlay = own_overlay(tree);
        let mut files = BTreeMap::new();
        let mut dir_sets: BTreeMap<String, BTreeSet<(String, bool)>> = BTreeMap::new();
        dir_sets.entry(String::new()).or_default();

        for i in 0..overlay.base_file_count() {
            let Some((raw_path, bytes)) = overlay.base_entry(i) else {
                continue;
            };
            let norm = normalize_rel(raw_path);
            if norm.is_empty() {
                continue;
            }
            let content_id = ContentId::of(sweep::FILE_DOMAIN, bytes);
            files.insert(norm.to_owned(), FileMeta { content_id, stamp: None });
            record_path_in_dirs(&mut dir_sets, norm);
        }

        let dirs =
            dir_sets.into_iter().map(|(dir, set)| (dir, set.into_iter().collect())).collect();

        Self {
            tree_oid,
            snapshot: overlay.snapshot_digest(),
            index: BaseIndex { files, dirs },
            overlay,
        }
    }
}

impl core::fmt::Debug for BaseTree {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("BaseTree")
            .field("tree_oid", &self.tree_oid)
            .field("snapshot", &self.snapshot)
            .field("files", &self.file_count())
            .finish()
    }
}

impl BaseIndex {
    fn has_dir(&self, norm_dir: &str) -> bool {
        self.dirs.contains_key(norm_dir)
    }

    fn dir_entries(&self, norm_dir: &str) -> Option<&[(String, bool)]> {
        self.dirs.get(norm_dir).map(Vec::as_slice)
    }
}

/// Live byte and delta owner plus CLI metadata for paths observed on disk or supplied by a caller.
struct OverlayHolder {
    overlay: OwnedOverlay,
    /// `None` caches a confirmed absent path for disk-backed checkouts.
    entries: BTreeMap<String, Option<FileMeta>>,
    /// Paths known to be dirty on disk (e.g., from OS watcher or `.git/index` mismatch) whose
    /// bytes have not yet been loaded into `entries`.
    dirty_paths: BTreeSet<String>,
    /// When `true`, every path absent from `entries` and `dirty_paths` is proven clean relative
    /// to `BaseTree` and may be answered directly from `BaseTree` with zero `stat()` calls.
    complete_dirty_set: bool,
}

impl OverlayHolder {
    fn is_authoritative(&self, has_disk_backing: bool) -> bool {
        self.dirty_paths.is_empty() && (self.complete_dirty_set || !has_disk_backing)
    }
}

impl core::fmt::Debug for OverlayHolder {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("OverlayHolder")
            .field("cached_paths", &self.entries.len())
            .field("unresolved_paths", &self.dirty_paths.len())
            .field("complete_dirty_set", &self.complete_dirty_set)
            .finish()
    }
}

/// Unified source-tree engine combining an immutable snapshot with live DBSP edits.
#[derive(Debug)]
pub(crate) struct SourceTree {
    pub(crate) source: TreeSource,
    tree_oid: Oid,
    base: BaseIndex,
    checkout: Option<DirName>,
    overlay: RwLock<OverlayHolder>,
    /// `true` for local checkouts (disk fallback allowed on uncached misses); `false` for remote
    /// GitHub PACK v2 checkouts (100% virtual over `blaze-code-db`, zero unpacked working-tree
    /// files on disk).
    has_disk_backing: bool,
    stats: SourceTreeStats,
}

impl SourceTree {
    /// Constructs a [`SourceTree`] directly from a [`BaseTree`] and overlay mode.
    pub(crate) fn from_base(
        source: TreeSource,
        base: BaseTree,
        has_disk_backing: bool,
        complete_dirty_set: bool,
    ) -> Self {
        let BaseTree { tree_oid, index, overlay, .. } = base;
        Self {
            source,
            tree_oid,
            base: index,
            checkout: None,
            overlay: RwLock::new(OverlayHolder {
                overlay,
                entries: BTreeMap::new(),
                dirty_paths: BTreeSet::new(),
                complete_dirty_set,
            }),
            has_disk_backing,
            stats: SourceTreeStats::default(),
        }
    }

    /// A complete empty workspace populated by a generated or watched source stream.
    pub(crate) fn new_virtual() -> Self {
        Self::from_base(TreeSource::LocalDir, BaseTree::empty(), false, true)
    }

    /// Opens a unified [`SourceTree`] for any local checkout directory:
    /// - If `.git` is present (directory or linked-worktree `gitdir:` file), resolves `HEAD^{tree}`
    ///   OID and parses `.git/index` with `blaze-git`, attaching any cached `BaseTree` from
    ///   `<home>/.blaze/codedb/tree-<oid>.blzdb`.
    /// - Otherwise starts the overlay over an `EMPTY_TREE_SHA1` base and loads paths on demand.
    pub(crate) fn open_local(
        cx: &Cx,
        root: &Dir<ReadWrite>,
        home_dir: Option<&str>,
        frame: &Frame,
    ) -> Self {
        let (source, base) = if let Some((head_tree_oid, index_entry_count)) =
            detect_local_git_tree(cx, root, frame)
        {
            let cached = home_dir
                .filter(|_| head_tree_oid != EMPTY_TREE_SHA1)
                .and_then(|home| try_open_cached_local_tree(home, head_tree_oid));
            let source = TreeSource::LocalGit {
                head_tree_oid,
                index_entry_count,
                codedb_cached: cached.is_some(),
            };
            (source, cached.unwrap_or_else(|| BaseTree::empty_for_oid(head_tree_oid)))
        } else {
            (TreeSource::LocalDir, BaseTree::empty())
        };
        let mut tree = Self::from_base(source, base, true, false);
        tree.checkout = Some(root.name().clone());
        tree
    }

    /// Attempts to open an already-cached remote commit [`BaseTree`] from `blaze-code-db` under
    /// `<home>/.blaze/codedb/remote-<40-hex>.blzdb` with zero network I/O and zero unpacked files.
    pub(crate) fn try_open_cached_remote_pack(home_dir: &str, commit_oid: Oid) -> Option<Self> {
        let hex_bytes = commit_oid.hex();
        let sha_hex = core::str::from_utf8(&hex_bytes).ok()?;
        let db_path = remote_codedb_file_path(home_dir, sha_hex);
        if !std::path::Path::new(&db_path).is_file() {
            return None;
        }
        let ref_name = format!("refs/commits/{sha_hex}");
        let base = open_base_tree_from_file(&db_path, &ref_name, commit_oid).ok()??;
        let snapshot = base.snapshot;
        Some(Self::from_base(TreeSource::RemotePack { commit_oid, snapshot }, base, false, true))
    }

    /// Streams a raw Git PACK v2 byte stream directly into `blaze-code-db` (persistent
    /// `MappedFileIo` under `<home>/.blaze/codedb/remote-<sha>.blzdb` when `home_dir` is `Some`,
    /// or in-memory `SimBlockIo` when `None`) and projects an immutable [`SourceTree`] with **zero
    /// unpacked working-tree files on disk**.
    pub(crate) fn open_or_import_remote_pack(
        home_dir: Option<&str>,
        commit_oid: Oid,
        pack_bytes: &[u8],
        default_crate_name: &str,
    ) -> Result<Self, String> {
        let hex_bytes = commit_oid.hex();
        let sha_hex = core::str::from_utf8(&hex_bytes).unwrap_or("");
        let ref_name = format!("refs/commits/{sha_hex}");

        let base = match home_dir {
            #[cfg(any(target_os = "macos", target_os = "linux"))]
            Some(home) => {
                let db_path = remote_codedb_file_path(home, sha_hex);
                import_pack_into_mapped_file(
                    &db_path,
                    &ref_name,
                    commit_oid,
                    pack_bytes,
                    default_crate_name,
                )?
            }
            _ => import_pack_into_sim_db(&ref_name, commit_oid, pack_bytes, default_crate_name)?,
        };
        let snapshot = base.snapshot;
        Ok(Self::from_base(TreeSource::RemotePack { commit_oid, snapshot }, base, false, true))
    }

    /// Ingests a workspace snapshot keyed by `head_tree_oid` into `blaze-code-db` (persisted
    /// under `<home>/.blaze/codedb/tree-<oid>.blzdb` when `home_dir` is `Some`, else in-memory
    /// `SimBlockIo`) and returns the projected [`BaseTree`].
    pub(crate) fn ingest_workspace_base_tree(
        home_dir: Option<&str>,
        head_tree_oid: Oid,
        files: &[WorkspaceFile<'_>],
    ) -> Result<BaseTree, String> {
        let hex_bytes = head_tree_oid.hex();
        let oid_hex = core::str::from_utf8(&hex_bytes).unwrap_or("");
        let ref_name = format!("refs/trees/{oid_hex}");
        match home_dir {
            #[cfg(any(target_os = "macos", target_os = "linux"))]
            Some(home) => {
                let db_path = local_tree_codedb_file_path(home, oid_hex);
                ingest_workspace_into_mapped_file(&db_path, &ref_name, head_tree_oid, files)
            }
            _ => ingest_workspace_into_sim_db(&ref_name, head_tree_oid, files),
        }
    }

    /// Inserts or replaces a dirty file using the workspace path's inferred Rust context.
    pub(crate) fn set_dirty_file(&self, path: &str, bytes: Vec<u8>, stamp: Option<sweep::Stamp>) {
        if let Err(err) = self.apply_workspace_edit(path, &bytes, stamp) {
            std::eprintln!("blaze: could not index edit `{path}`: {err}");
        }
    }

    pub(crate) fn apply_workspace_edit(
        &self,
        path: &str,
        bytes: &[u8],
        stamp: Option<sweep::Stamp>,
    ) -> Result<LtHash, CodeDbError> {
        self.apply_edit(path, bytes, inferred_rust_file(normalize_rel(path)), stamp)
    }

    pub(crate) fn apply_edit(
        &self,
        path: &str,
        bytes: &[u8],
        rust: Option<RustFile<'_>>,
        stamp: Option<sweep::Stamp>,
    ) -> Result<LtHash, CodeDbError> {
        let norm = normalize_rel(path);
        let mut guard = self.overlay.write().expect("source overlay lock");
        self.apply_edit_locked(&mut guard, norm, bytes, rust, stamp)?;
        Ok(guard.overlay.root().clone())
    }

    fn apply_edit_locked(
        &self,
        guard: &mut OverlayHolder,
        path: &str,
        bytes: &[u8],
        rust: Option<RustFile<'_>>,
        stamp: Option<sweep::Stamp>,
    ) -> Result<(), CodeDbError> {
        let before = guard.overlay.stats();
        guard.overlay.put(path, bytes, rust, Heap::process().alloc())?;
        let after = guard.overlay.stats();
        if let Some(entry) = guard.entries.get_mut(path) {
            let content_id = match entry {
                Some(meta) if before.noop_edits != after.noop_edits => meta.content_id,
                _ => ContentId::of(sweep::FILE_DOMAIN, bytes),
            };
            *entry = Some(FileMeta { content_id, stamp });
        } else {
            let content_id = ContentId::of(sweep::FILE_DOMAIN, bytes);
            guard.entries.insert(path.to_owned(), Some(FileMeta { content_id, stamp }));
        }
        guard.dirty_paths.remove(path);
        self.stats
            .lthash_updates
            .fetch_add(after.hash_updates - before.hash_updates, Ordering::Relaxed);
        Ok(())
    }

    /// Marks `path` as deleted in the live workspace.
    pub(crate) fn mark_deleted(&self, path: &str) {
        if let Err(err) = self.try_mark_deleted(path) {
            std::eprintln!("blaze: could not index removal `{path}`: {err}");
        }
    }

    pub(crate) fn try_mark_deleted(&self, path: &str) -> Result<(), CodeDbError> {
        let path = normalize_rel(path);
        let mut guard = self.overlay.write().expect("source overlay lock");
        let before = guard.overlay.stats().hash_updates;
        guard.overlay.delete(path, Heap::process().alloc())?;
        if self.has_disk_backing || self.base.files.contains_key(path) {
            guard.entries.insert(path.to_owned(), None);
        } else {
            guard.entries.remove(path);
        }
        guard.dirty_paths.remove(path);
        self.stats
            .lthash_updates
            .fetch_add(guard.overlay.stats().hash_updates - before, Ordering::Relaxed);
        Ok(())
    }

    /// Marks `path` dirty (invalidating any `BaseTree` fast-path hit for `path` so disk is read).
    pub(crate) fn mark_dirty_path(&self, path: &str) {
        let norm = normalize_rel(path);
        if norm.is_empty() {
            return;
        }
        if let Ok(mut guard) = self.overlay.write() {
            guard.dirty_paths.insert(norm.to_owned());
            guard.entries.remove(norm);
        }
    }

    /// Records a file read from disk into the live overlay for the current request
    /// (so repeated reads of the same file within a single build avoid extra `open`/`read` calls).
    pub(crate) fn record_disk_read(&self, path: &str, bytes: &[u8], stamp: Option<sweep::Stamp>) {
        if !self.has_disk_backing {
            return;
        }
        let norm = normalize_rel(path);
        if norm.is_empty() || sweep::split_above(norm).is_some() {
            return;
        }
        let mut guard = self.overlay.write().expect("source overlay lock");
        if !guard.entries.contains_key(norm)
            && let Err(err) =
                self.apply_edit_locked(&mut guard, norm, bytes, inferred_rust_file(norm), stamp)
        {
            std::eprintln!("blaze: could not index disk read `{path}`: {err}");
        }
    }

    /// Returns whether this tree has local disk backing (`false` for zero-unpack remote PACK v2).
    #[inline]
    pub(crate) fn has_disk_backing(&self) -> bool {
        self.has_disk_backing
    }

    /// Number of files indexed in the immutable [`BaseTree`].
    #[inline]
    pub(crate) fn base_file_count(&self) -> usize {
        self.base.files.len()
    }

    /// Snapshot of fast-path hit counters.
    pub(crate) fn stats_snapshot(&self) -> SourceTreeStatsSnapshot {
        self.stats.snapshot()
    }

    /// Drain pending changes relative to the previous live observation boundary.
    /// The callback must not re-enter this tree because it borrows rows under the write lock.
    pub(crate) fn drain_deltas(&self, emit: impl FnMut(FileDelta<'_>)) -> usize {
        let mut guard = self.overlay.write().expect("source overlay lock");
        let before = guard.overlay.stats();
        let count = guard.overlay.drain_delta(emit, Heap::process().alloc());
        let after = guard.overlay.stats();
        self.stats
            .overlay_delta_hits
            .fetch_add(after.overlay_delta_hits - before.overlay_delta_hits, Ordering::Relaxed);
        self.stats
            .delta_files_drained
            .fetch_add(after.drained_files - before.drained_files, Ordering::Relaxed);
        self.stats
            .delta_items_drained
            .fetch_add(after.drained_items - before.drained_items, Ordering::Relaxed);
        count
    }

    pub(crate) fn workspace_lthash(&self) -> LtHash {
        self.overlay.read().expect("source overlay lock").overlay.root().clone()
    }

    pub(crate) fn workspace_lthash_checksum(&self) -> [u8; 32] {
        self.overlay.read().expect("source overlay lock").overlay.root_checksum()
    }

    pub(crate) fn overlay_stats(&self) -> OverlayStats {
        self.overlay.read().expect("source overlay lock").overlay.stats()
    }

    pub(crate) fn can_serve_authoritatively(&self) -> bool {
        self.overlay.read().expect("source overlay lock").is_authoritative(self.has_disk_backing)
    }

    /// Collect UTF-8 Rust files under `pkg_dir`, with workspace-relative paths in the output
    /// and in `excluded_subdirs`. Uses the same depth and per-file limits as the disk walker.
    pub(crate) fn collect_rs_files_under(
        &self,
        pkg_dir: &str,
        excluded_subdirs: &[&str],
        max_files: usize,
        max_total_bytes: usize,
    ) -> Vec<(String, String)> {
        let guard = self.overlay.read().expect("source overlay lock");
        let mut files = Vec::new();
        if !guard.is_authoritative(self.has_disk_backing) || sweep::split_above(pkg_dir).is_some() {
            return files;
        }
        let prefix = dir_prefix(normalize_rel(pkg_dir));
        let mut base_paths = paths_under(&self.base.files, &prefix)
            .filter(|path| !guard.entries.contains_key(*path))
            .peekable();
        let mut overlay_paths = paths_under(&guard.entries, &prefix).peekable();
        // A no-op observation must not move a base file behind every other base path:
        // callers apply file/byte limits to this order.
        let paths = core::iter::from_fn(|| match (base_paths.peek(), overlay_paths.peek()) {
            (Some(base), Some(overlay)) if base <= overlay => base_paths.next(),
            (_, Some(_)) => overlay_paths.next(),
            (Some(_), None) => base_paths.next(),
            (None, None) => None,
        });
        let mut remaining = max_total_bytes;
        for path in paths {
            if files.len() == max_files || remaining == 0 {
                break;
            }
            if !path.ends_with(".rs")
                || excluded_subdirs.iter().any(|dir| {
                    path.strip_prefix(normalize_rel(dir)).is_some_and(|rest| rest.starts_with('/'))
                })
            {
                continue;
            }
            let relative = &path[prefix.len()..];
            if let Some((parent, _)) = relative.rsplit_once('/') {
                let mut dirs = parent.split('/');
                if dirs.clone().count() >= crate::query_command::MAX_WALK_DEPTH
                    || dirs.any(crate::query_command::should_skip_dir)
                {
                    continue;
                }
            }
            let Some(bytes) = guard.overlay.lookup(path) else { continue };
            if bytes.len() > remaining.min(crate::query_command::MAX_SINGLE_FILE_BYTES) {
                continue;
            }
            let Ok(text) = core::str::from_utf8(bytes) else { continue };
            remaining -= bytes.len();
            files.push((path.to_owned(), text.to_owned()));
        }
        files
    }

    fn lookup_visible_file<'a>(
        &self,
        guard: &'a OverlayHolder,
        path: &str,
    ) -> Lookup<Option<(&'a [u8], FileMeta)>> {
        let (entry, hits) = if let Some(entry) = guard.entries.get(path) {
            (*entry, &self.stats.overlay_hits)
        } else if !guard.dirty_paths.contains(path)
            && (guard.complete_dirty_set || !self.has_disk_backing)
        {
            (self.base.files.get(path).copied(), &self.stats.base_hits)
        } else {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        };
        hits.fetch_add(1, Ordering::Relaxed);
        self.stats.stat_calls_avoided.fetch_add(1, Ordering::Relaxed);
        Lookup::Hit(entry.and_then(|meta| guard.overlay.lookup(path).map(|bytes| (bytes, meta))))
    }

    /// Answers `stat_checkout_entry` from the live workspace before falling back to disk.
    pub(crate) fn stat(&self, path: &str) -> Lookup<Option<Meta>> {
        if sweep::split_above(path).is_some() {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        }
        let norm = normalize_rel(path);
        let Ok(guard) = self.overlay.read() else {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        };

        // A dirty descendant may remove the last file beneath a directory. Only a
        // known file can be answered without resolving that incomplete directory view.
        let known_file = guard
            .entries
            .get(norm)
            .map_or_else(|| self.base.files.contains_key(norm), Option::is_some);
        if !known_file && !guard.is_authoritative(self.has_disk_backing) {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        }

        match self.lookup_visible_file(&guard, norm) {
            Lookup::Hit(Some((bytes, meta))) => Lookup::Hit(Some(virtual_file_meta(
                bytes.len() as u64,
                &meta.content_id,
                meta.stamp,
            ))),
            Lookup::Hit(None) if norm.is_empty() || self.dir_has_any_live_file(norm, &guard) => {
                Lookup::Hit(Some(virtual_dir_meta(norm)))
            }
            Lookup::Hit(None) => Lookup::Hit(None),
            Lookup::Miss => Lookup::Miss,
        }
    }

    /// Answers `read_checkout_file` from `DirtyOverlay` -> `BaseTree` before falling back to disk.
    pub(crate) fn read_file(&self, path: &str, into: &mut Bytes<'_>) -> Lookup<Option<usize>> {
        if sweep::split_above(path).is_some() {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        }
        let norm = normalize_rel(path);
        let Ok(guard) = self.overlay.read() else {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        };

        match self.lookup_visible_file(&guard, norm) {
            Lookup::Hit(Some((bytes, _))) => {
                into.truncate(0);
                if into.try_extend(bytes).is_err() {
                    return Lookup::Miss;
                }
                Lookup::Hit(Some(bytes.len()))
            }
            Lookup::Hit(None) => Lookup::Hit(None),
            Lookup::Miss => Lookup::Miss,
        }
    }

    /// Answers a directory listing from `BaseTree` merged with `DirtyOverlay` when complete or
    /// virtual (remote PACK v2). Returns sorted direct `(name, is_dir)` entries.
    pub(crate) fn list_dir(&self, dir: &str) -> Lookup<Option<Vec<(String, bool)>>> {
        if sweep::split_above(dir).is_some() {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        }
        let norm_dir = normalize_rel(dir);
        let Ok(guard) = self.overlay.read() else {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        };

        if !guard.is_authoritative(self.has_disk_backing) {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        }

        let base_exists = self.base.has_dir(norm_dir);
        if !base_exists && !self.dir_has_any_live_file(norm_dir, &guard) && !norm_dir.is_empty() {
            self.stats.base_hits.fetch_add(1, Ordering::Relaxed);
            self.stats.stat_calls_avoided.fetch_add(1, Ordering::Relaxed);
            return Lookup::Hit(None);
        }

        let mut merged: BTreeMap<String, bool> = BTreeMap::new();
        if let Some(entries) = self.base.dir_entries(norm_dir) {
            for (name, is_dir) in entries {
                let child_path = join_rel(norm_dir, name);
                if !is_dir && guard.overlay.lookup(&child_path).is_none() {
                    continue;
                }
                merged.insert(name.clone(), *is_dir);
            }
        }

        // Apply overlay additions (files and their implied parent directories).
        let prefix = dir_prefix(norm_dir);
        let mut touched_overlay = false;
        for (path, meta) in guard.entries.range::<str, _>((Included(prefix.as_str()), Unbounded)) {
            let Some(rest) = path.strip_prefix(prefix.as_str()) else { break };
            if meta.is_none() || rest.is_empty() {
                continue;
            }
            touched_overlay = true;
            match rest.split_once('/') {
                Some((sub_dir, _)) => {
                    merged.insert(sub_dir.to_owned(), true);
                }
                None => {
                    merged.insert(rest.to_owned(), false);
                }
            }
        }

        // Remove any subdirectories that became empty due to overlay deletions.
        merged.retain(|name, is_dir| {
            if !*is_dir {
                return true;
            }
            let sub = join_rel(norm_dir, name);
            self.dir_has_any_live_file(&sub, &guard)
        });

        if touched_overlay {
            self.stats.overlay_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            self.stats.base_hits.fetch_add(1, Ordering::Relaxed);
        }
        self.stats.stat_calls_avoided.fetch_add(1, Ordering::Relaxed);
        if merged.is_empty() && !norm_dir.is_empty() {
            return Lookup::Hit(None);
        }
        Lookup::Hit(Some(merged.into_iter().collect()))
    }

    fn dir_has_any_live_file(&self, dir: &str, guard: &OverlayHolder) -> bool {
        let prefix = dir_prefix(dir);
        paths_under(&guard.entries, &prefix).any(|path| guard.overlay.lookup(path).is_some())
            || paths_under(&self.base.files, &prefix)
                .any(|path| guard.overlay.lookup(path).is_some())
    }

    /// Fast-path leaf evaluator for [`sweep::Follow`] (`Slot`, `Manifest`, `MacroFile`, `Listing`):
    /// answers directly from `BaseTree` + `DirtyOverlay` with zero `stat()` calls when the path is
    /// covered authoritatively.
    pub(crate) fn follow_leaf(
        &self,
        kind: sweep::LeafKind,
        old_flags: u8,
        path: &str,
        frame: &Frame,
    ) -> Lookup<(u8, Option<sweep::Stamp>, ContentId)> {
        if sweep::split_above(path).is_some() {
            return Lookup::Miss;
        }
        let Ok(guard) = self.overlay.read() else {
            return Lookup::Miss;
        };
        if !guard.is_authoritative(self.has_disk_backing) {
            return Lookup::Miss;
        }
        drop(guard);

        match kind {
            sweep::LeafKind::Slot => {
                let is_mod = old_flags & sweep::MODULE != 0;
                let base_flag = if is_mod { sweep::MODULE } else { 0 };
                let rs = self.lookup_file_digest(path);
                if !is_mod {
                    return match rs {
                        Lookup::Hit(Some((stamp, id))) => Lookup::Hit((base_flag, stamp, id)),
                        Lookup::Hit(None) => {
                            Lookup::Hit((base_flag | sweep::ABSENT, None, ContentId([0; 32])))
                        }
                        Lookup::Miss => Lookup::Miss,
                    };
                }
                let mod_rs_bytes = sweep::mod_rs_of(path, frame);
                let Ok(mod_rs) = core::str::from_utf8(&mod_rs_bytes) else {
                    return Lookup::Miss;
                };
                let at_mod = self.lookup_file_digest(mod_rs);
                match (rs, at_mod) {
                    (Lookup::Hit(Some(_)), Lookup::Hit(Some(_))) => Lookup::Hit((
                        base_flag | sweep::BOTH,
                        None,
                        ContentId::of("blaze-cli module at both 1", path.as_bytes()),
                    )),
                    (Lookup::Hit(Some((stamp, id))), Lookup::Hit(None)) => {
                        Lookup::Hit((base_flag, stamp, id))
                    }
                    (Lookup::Hit(None), Lookup::Hit(Some((stamp, id)))) => {
                        Lookup::Hit((base_flag | sweep::AT_MOD_RS, stamp, id))
                    }
                    (Lookup::Hit(None), Lookup::Hit(None)) => {
                        Lookup::Hit((base_flag | sweep::ABSENT, None, ContentId([0; 32])))
                    }
                    _ => Lookup::Miss,
                }
            }
            sweep::LeafKind::Manifest | sweep::LeafKind::MacroFile => {
                let post_graph = old_flags & sweep::POST_GRAPH_MACRO;
                let root_marks = old_flags & sweep::ROOT_MARKS;
                if root_marks != 0 {
                    // Need file bytes to compute `root_marks_gate_id`.
                    let mut buf = Bytes::new_in(frame, "source_tree root marks");
                    return match self.read_file(path, &mut buf) {
                        Lookup::Hit(Some(_)) => {
                            let id = crate::units::root_marks_gate_id(buf.as_slice());
                            Lookup::Hit((
                                post_graph | root_marks,
                                Some(virtual_stamp(buf.as_slice().len() as u64, &id)),
                                id,
                            ))
                        }
                        Lookup::Hit(None) => Lookup::Hit((
                            sweep::ABSENT | post_graph | root_marks,
                            None,
                            ContentId([0; 32]),
                        )),
                        Lookup::Miss => Lookup::Miss,
                    };
                }
                match self.lookup_file_digest(path) {
                    Lookup::Hit(Some((stamp, id))) => Lookup::Hit((post_graph, stamp, id)),
                    Lookup::Hit(None) => {
                        Lookup::Hit((sweep::ABSENT | post_graph, None, ContentId([0; 32])))
                    }
                    Lookup::Miss => Lookup::Miss,
                }
            }
            sweep::LeafKind::Listing => match self.list_dir(path) {
                Lookup::Hit(Some(entries)) => {
                    let last = path.rsplit('/').next().unwrap_or(path);
                    let filtered = entries
                        .iter()
                        .filter(|(name, is_dir)| sweep::wanted(last, name, *is_dir, false))
                        .map(|(name, is_dir)| (name.as_str(), *is_dir));
                    let (flags, id) = sweep::listing_id(Some(filtered));
                    let stamp = if flags & sweep::ABSENT == 0 {
                        Some(virtual_stamp(entries.len() as u64, &id))
                    } else {
                        None
                    };
                    Lookup::Hit((flags, stamp, id))
                }
                Lookup::Hit(None) => Lookup::Hit((sweep::ABSENT, None, ContentId([0; 32]))),
                Lookup::Miss => Lookup::Miss,
            },
            _ => Lookup::Miss,
        }
    }

    fn lookup_file_digest(&self, path: &str) -> Lookup<Option<(Option<sweep::Stamp>, ContentId)>> {
        let norm = normalize_rel(path);
        let Ok(guard) = self.overlay.read() else {
            return Lookup::Miss;
        };
        match self.lookup_visible_file(&guard, norm) {
            Lookup::Hit(Some((bytes, meta))) => {
                let stamp = meta
                    .stamp
                    .or_else(|| Some(virtual_stamp(bytes.len() as u64, &meta.content_id)));
                Lookup::Hit(Some((stamp, meta.content_id)))
            }
            Lookup::Hit(None) => Lookup::Hit(None),
            Lookup::Miss => Lookup::Miss,
        }
    }
}

// ---------------------------------------------------------------------------
// Thread-local scoped binding (`ActiveSourceTreeGuard`)
// ---------------------------------------------------------------------------

std::thread_local! {
    static ACTIVE_SOURCE_TREE: RefCell<Option<SourceBinding>> = const { RefCell::new(None) };
}

#[derive(Clone)]
enum SourceBinding {
    Checkout(Arc<SourceTree>),
    Generated { tree: Arc<SourceTree>, checkout: DirName },
}

/// RAII guard binding the active [`SourceTree`] for the duration of a command or worker task,
/// restoring the previous binding on drop (including early return or panic).
pub(crate) struct ActiveSourceTreeGuard {
    prev: Option<SourceBinding>,
}

impl ActiveSourceTreeGuard {
    pub(crate) fn enter(tree: Option<Arc<SourceTree>>) -> Self {
        let prev = ACTIVE_SOURCE_TREE.with(|cell| {
            let mut active = cell.borrow_mut();
            // JIT startup opens its own local SourceTree after the caller binds the generated
            // workspace. Keep that caller's authoritative sources through this nested scope.
            if let Some(SourceBinding::Generated { checkout, .. }) = &*active
                && tree.as_ref().and_then(|tree| tree.checkout.as_ref()) == Some(checkout)
            {
                return active.clone();
            }
            core::mem::replace(&mut *active, tree.map(SourceBinding::Checkout))
        });
        Self { prev }
    }

    pub(crate) fn enter_generated(tree: Arc<SourceTree>, checkout: &DirName) -> Self {
        let prev = ACTIVE_SOURCE_TREE.with(|cell| {
            cell.borrow_mut().replace(SourceBinding::Generated { tree, checkout: checkout.clone() })
        });
        Self { prev }
    }
}

impl Drop for ActiveSourceTreeGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        ACTIVE_SOURCE_TREE.with(|cell| {
            *cell.borrow_mut() = prev;
        });
    }
}

/// Clones the currently bound [`SourceTree`] on this thread, if any.
pub(crate) fn active_source_tree() -> Option<Arc<SourceTree>> {
    ACTIVE_SOURCE_TREE.with(|cell| {
        cell.borrow().as_ref().map(|binding| match binding {
            SourceBinding::Checkout(tree) | SourceBinding::Generated { tree, .. } => {
                Arc::clone(tree)
            }
        })
    })
}

// ---------------------------------------------------------------------------
// Local Git `HEAD^{tree}` + `.git/index` detection via `blaze-git`
// ---------------------------------------------------------------------------

fn detect_local_git_tree(cx: &Cx, root: &Dir<ReadWrite>, frame: &Frame) -> Option<(Oid, usize)> {
    let git_path = Path::new(".git").ok()?;
    let meta = root.stat(cx, &git_path).ok()??;
    let mut scratch = Bytes::new_in(frame, "source_tree git metadata");

    if meta.dir {
        let head_path = Path::new(".git/HEAD").ok()?;
        let _ = root.read_all(cx, &head_path, &mut scratch).ok()?;
        let _head_oid = resolve_head_oid_in_dir(cx, root, scratch.as_slice(), frame);

        scratch.truncate(0);
        let index_path = Path::new(".git/index").ok()?;
        if root.read_all(cx, &index_path, &mut scratch).is_ok() {
            let erased = blaze_own::Erased::new(frame);
            if let Ok(parsed) = parse_index(
                scratch.as_slice(),
                blaze_git::Limits::SHIPPED,
                erased.handle(),
                NoPlant,
            ) {
                let tree_oid = parsed
                    .cache_tree
                    .as_ref()
                    .and_then(|ct| ct.root_oid())
                    .unwrap_or(EMPTY_TREE_SHA1);
                return Some((tree_oid, parsed.entries.len()));
            }
        }
        return Some((EMPTY_TREE_SHA1, 0));
    }

    // Linked worktree: `.git` is a regular file containing `gitdir: <path>`.
    let _ = root.read_all(cx, &git_path, &mut scratch).ok()?;
    let gitdir_str = parse_gitdir_file(scratch.as_slice()).ok()?;
    let gitdir_path = std::path::Path::new(gitdir_str);
    if !gitdir_path.is_dir() {
        return Some((EMPTY_TREE_SHA1, 0));
    }
    if let Ok(index_bytes) = std::fs::read(gitdir_path.join("index")) {
        let erased = blaze_own::Erased::new(frame);
        if let Ok(parsed) =
            parse_index(&index_bytes, blaze_git::Limits::SHIPPED, erased.handle(), NoPlant)
        {
            let tree_oid =
                parsed.cache_tree.as_ref().and_then(|ct| ct.root_oid()).unwrap_or(EMPTY_TREE_SHA1);
            return Some((tree_oid, parsed.entries.len()));
        }
    }
    Some((EMPTY_TREE_SHA1, 0))
}

fn resolve_head_oid_in_dir(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    head_bytes: &[u8],
    frame: &Frame,
) -> Option<Oid> {
    match parse_head(head_bytes).ok()? {
        HeadFile::Detached(oid) => Some(oid),
        HeadFile::Symbolic(ref_name) => {
            let mut buf = Bytes::new_in(frame, "source_tree git ref");
            let loose = format!(".git/{ref_name}");
            if let Ok(p) = Path::new(&loose)
                && root.read_all(cx, &p, &mut buf).is_ok()
                && let Ok(HeadFile::Detached(oid)) = parse_head(buf.as_slice())
            {
                return Some(oid);
            }
            buf.truncate(0);
            if let Ok(packed) = Path::new(".git/packed-refs")
                && root.read_all(cx, &packed, &mut buf).is_ok()
            {
                return lookup_packed_ref(buf.as_slice(), ref_name);
            }
            None
        }
    }
}

// ---------------------------------------------------------------------------
// `blaze-code-db` persistence helpers (`MappedFileIo` on Unix, `SimBlockIo` in tests)
// ---------------------------------------------------------------------------

fn remote_codedb_file_path(home_dir: &str, sha_hex: &str) -> String {
    format!("{}/.blaze/codedb/remote-{sha_hex}.blzdb", home_dir.trim_end_matches('/'))
}

fn local_tree_codedb_file_path(home_dir: &str, tree_oid_hex: &str) -> String {
    format!("{}/.blaze/codedb/tree-{tree_oid_hex}.blzdb", home_dir.trim_end_matches('/'))
}

fn try_open_cached_local_tree(home_dir: &str, head_tree_oid: Oid) -> Option<BaseTree> {
    let hex_bytes = head_tree_oid.hex();
    let oid_hex = core::str::from_utf8(&hex_bytes).ok()?;
    let db_path = local_tree_codedb_file_path(home_dir, oid_hex);
    if !std::path::Path::new(&db_path).is_file() {
        return None;
    }
    let ref_name = format!("refs/trees/{oid_hex}");
    open_base_tree_from_file(&db_path, &ref_name, head_tree_oid).ok()?
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
fn open_base_tree_from_file(
    db_path: &str,
    ref_name: &str,
    tree_oid: Oid,
) -> Result<Option<BaseTree>, String> {
    let cpath = std::ffi::CString::new(db_path).map_err(|_| String::from("invalid codedb path"))?;
    let sys_path = blaze_sys::Path::new(&cpath);
    let io = bstd::block::MappedFileIo::open_or_create(sys_path, CODEDB_MIN_BLOCKS)
        .map_err(|e| format!("open codedb `{db_path}`: {e}"))?;
    let heap = blaze_own::Heap::process();
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(heap.alloc(), brand);
        let mut db = CodeDb::open(io, CodeDbConfig::DEFAULT, &alloc)
            .map_err(|e| format!("CodeDb::open `{db_path}`: {e}"))?;
        let res = match db.get_ref(ref_name) {
            Some(snap) => match CodeDbBaseTree::over_snapshot(&mut db, snap, &alloc) {
                Ok(tree) => {
                    let base = BaseTree::from_codedb_tree(tree_oid, tree.into_workspace_overlay());
                    Ok(Some(base))
                }
                Err(e) => Err(format!("BaseTree::over_snapshot: {e}")),
            },
            None => Ok(None),
        };
        let _io = db.free(&alloc);
        res
    })
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn open_base_tree_from_file(
    _db_path: &str,
    _ref_name: &str,
    _tree_oid: Oid,
) -> Result<Option<BaseTree>, String> {
    Ok(None)
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
fn import_pack_into_mapped_file(
    db_path: &str,
    ref_name: &str,
    commit_oid: Oid,
    pack_bytes: &[u8],
    default_crate_name: &str,
) -> Result<BaseTree, String> {
    if let Some(parent) = std::path::Path::new(db_path).parent() {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("create codedb dir `{}`: {e}", parent.display()))?;
    }
    let min_pages = Blocks(
        CODEDB_MIN_BLOCKS
            .0
            .max(((pack_bytes.len() as u64).saturating_mul(4) / 4096).saturating_add(256)),
    );
    let cpath = std::ffi::CString::new(db_path).map_err(|_| String::from("invalid codedb path"))?;
    let sys_path = blaze_sys::Path::new(&cpath);
    let io = bstd::block::MappedFileIo::open_or_create(sys_path, min_pages)
        .map_err(|e| format!("open codedb `{db_path}`: {e}"))?;
    import_pack_over_io(io, ref_name, commit_oid, pack_bytes, default_crate_name)
}

fn import_pack_into_sim_db(
    ref_name: &str,
    commit_oid: Oid,
    pack_bytes: &[u8],
    default_crate_name: &str,
) -> Result<BaseTree, String> {
    let heap = blaze_own::Heap::process();
    let pages = (((pack_bytes.len() as u64).saturating_mul(4) / 4096).saturating_add(128))
        .clamp(256, SIM_CODEDB_BLOCKS);
    let io = SimBlockIo::new_4k(Blocks(pages), 0, heap.alloc())
        .map_err(|e| format!("SimBlockIo::new_4k: {e}"))?;
    import_pack_over_io(io, ref_name, commit_oid, pack_bytes, default_crate_name)
}

fn import_pack_over_io<B: bstd::block::BlockIoExt>(
    io: B,
    ref_name: &str,
    commit_oid: Oid,
    pack_bytes: &[u8],
    default_crate_name: &str,
) -> Result<BaseTree, String> {
    let heap = blaze_own::Heap::process();
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(heap.alloc(), brand);
        let mut db = CodeDb::open(io, CodeDbConfig::DEFAULT, &alloc)
            .map_err(|e| format!("CodeDb::open: {e}"))?;
        let snap = if let Some(existing) = db.get_ref(ref_name) {
            existing
        } else {
            let mut tx = db.begin_tx();
            let imported = import_git_pack_into_tx(
                &mut tx,
                pack_bytes,
                default_crate_name,
                IngestOpts { preserve_origin_map: true, ..IngestOpts::DEFAULT },
                &alloc,
            );
            let (snap, _trailers) = match imported {
                Ok(v) => v,
                Err(e) => {
                    tx.abort(&alloc);
                    let _io = db.free(&alloc);
                    return Err(format!("import_git_pack_into_tx: {e}"));
                }
            };
            if let Err(e) = tx.set_ref(ref_name, snap, &alloc) {
                tx.abort(&alloc);
                let _io = db.free(&alloc);
                return Err(format!("tx.set_ref `{ref_name}`: {e}"));
            }
            if let Err(e) = db.commit_tx(tx, &alloc) {
                let _io = db.free(&alloc);
                return Err(format!("CodeDb::commit_tx: {e}"));
            }
            snap
        };
        let tree = match CodeDbBaseTree::over_snapshot(&mut db, snap, &alloc) {
            Ok(t) => t,
            Err(e) => {
                let _io = db.free(&alloc);
                return Err(format!("BaseTree::over_snapshot: {e}"));
            }
        };
        let base = BaseTree::from_codedb_tree(commit_oid, tree.into_workspace_overlay());
        let _io = db.free(&alloc);
        Ok(base)
    })
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
fn ingest_workspace_into_mapped_file(
    db_path: &str,
    ref_name: &str,
    tree_oid: Oid,
    files: &[WorkspaceFile<'_>],
) -> Result<BaseTree, String> {
    if let Some(parent) = std::path::Path::new(db_path).parent() {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("create codedb dir `{}`: {e}", parent.display()))?;
    }
    let total_bytes: u64 = files.iter().map(|f| f.bytes.len() as u64).sum();
    let min_pages =
        Blocks(CODEDB_MIN_BLOCKS.0.max((total_bytes.saturating_mul(4) / 4096).saturating_add(256)));
    let cpath = std::ffi::CString::new(db_path).map_err(|_| String::from("invalid codedb path"))?;
    let sys_path = blaze_sys::Path::new(&cpath);
    let io = bstd::block::MappedFileIo::open_or_create(sys_path, min_pages)
        .map_err(|e| format!("open codedb `{db_path}`: {e}"))?;
    ingest_workspace_over_io(io, ref_name, tree_oid, files)
}

fn ingest_workspace_into_sim_db(
    ref_name: &str,
    tree_oid: Oid,
    files: &[WorkspaceFile<'_>],
) -> Result<BaseTree, String> {
    let heap = blaze_own::Heap::process();
    let io = SimBlockIo::new_4k(Blocks(SIM_CODEDB_BLOCKS), 0, heap.alloc())
        .map_err(|e| format!("SimBlockIo::new_4k: {e}"))?;
    ingest_workspace_over_io(io, ref_name, tree_oid, files)
}

fn ingest_workspace_over_io<B: bstd::block::BlockIoExt>(
    io: B,
    ref_name: &str,
    tree_oid: Oid,
    files: &[WorkspaceFile<'_>],
) -> Result<BaseTree, String> {
    let heap = blaze_own::Heap::process();
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(heap.alloc(), brand);
        let mut db = CodeDb::open(io, CodeDbConfig::DEFAULT, &alloc)
            .map_err(|e| format!("CodeDb::open: {e}"))?;
        let mut tx = db.begin_tx();
        let opts = IngestOpts { preserve_origin_map: true, ..IngestOpts::DEFAULT };
        let snap = match import_workspace(&mut tx, files, opts, &alloc) {
            Ok(s) => s,
            Err(e) => {
                tx.abort(&alloc);
                let _io = db.free(&alloc);
                return Err(format!("import_workspace: {e}"));
            }
        };
        if let Err(e) = tx.set_ref(ref_name, snap, &alloc) {
            tx.abort(&alloc);
            let _io = db.free(&alloc);
            return Err(format!("tx.set_ref `{ref_name}`: {e}"));
        }
        if let Err(e) = db.commit_tx(tx, &alloc) {
            let _io = db.free(&alloc);
            return Err(format!("CodeDb::commit_tx: {e}"));
        }
        let tree = match CodeDbBaseTree::over_snapshot(&mut db, snap, &alloc) {
            Ok(t) => t,
            Err(e) => {
                let _io = db.free(&alloc);
                return Err(format!("BaseTree::over_snapshot: {e}"));
            }
        };
        let base = BaseTree::from_codedb_tree(tree_oid, tree.into_workspace_overlay());
        let _io = db.free(&alloc);
        Ok(base)
    })
}

// ---------------------------------------------------------------------------
// Small path & metadata helpers
// ---------------------------------------------------------------------------

fn normalize_rel(path: &str) -> &str {
    let path = path.trim_start_matches("./").trim_end_matches('/');
    if path == "." { "" } else { path }
}

fn inferred_rust_file(path: &str) -> Option<RustFile<'_>> {
    if !path.ends_with(".rs") {
        return None;
    }
    let crate_name = path
        .strip_prefix("crates/")
        .and_then(|path| path.split_once('/'))
        .map_or("workspace", |(name, _)| name);
    Some(RustFile { crate_name, edition: Edition::E2024 })
}

fn dir_prefix(dir: &str) -> String {
    if dir.is_empty() { String::new() } else { format!("{dir}/") }
}

fn paths_under<'a, T>(
    files: &'a BTreeMap<String, T>,
    prefix: &'a str,
) -> impl Iterator<Item = &'a str> {
    files
        .range::<str, _>((Included(prefix), Unbounded))
        .map(|(path, _)| path.as_str())
        .take_while(move |path| path.starts_with(prefix))
}

fn join_rel(dir: &str, name: &str) -> String {
    if dir.is_empty() {
        name.to_owned()
    } else {
        let mut out = String::with_capacity(dir.len() + 1 + name.len());
        out.push_str(dir);
        out.push('/');
        out.push_str(name);
        out
    }
}

fn record_path_in_dirs(dirs: &mut BTreeMap<String, BTreeSet<(String, bool)>>, norm_path: &str) {
    let mut cur_dir = String::new();
    let mut parts = norm_path.split('/').peekable();
    while let Some(part) = parts.next() {
        let is_dir = parts.peek().is_some();
        dirs.entry(cur_dir.clone()).or_default().insert((part.to_owned(), is_dir));
        if is_dir {
            if !cur_dir.is_empty() {
                cur_dir.push('/');
            }
            cur_dir.push_str(part);
            dirs.entry(cur_dir.clone()).or_default();
        }
    }
}

fn synthetic_ino(id: &ContentId) -> u64 {
    let raw = u64::from_le_bytes([
        id.0[0], id.0[1], id.0[2], id.0[3], id.0[4], id.0[5], id.0[6], id.0[7],
    ]);
    if raw == 0 { 1 } else { raw }
}

fn virtual_stamp(len: u64, id: &ContentId) -> sweep::Stamp {
    sweep::Stamp { len, mtime_ns: 1, ctime_ns: 1, ino: synthetic_ino(id), dev: VIRTUAL_DEV }
}

fn virtual_file_meta(len: u64, id: &ContentId, stamp: Option<sweep::Stamp>) -> Meta {
    let st = stamp.unwrap_or_else(|| virtual_stamp(len, id));
    Meta {
        dir: false,
        len,
        stamp: bstd::fs::Stamp {
            len: st.len,
            modified_ns: st.mtime_ns,
            changed_ns: st.ctime_ns,
            ino: st.ino,
            dev: st.dev,
        },
    }
}

fn virtual_dir_meta(dir: &str) -> Meta {
    let id = ContentId::of("blaze-cli source_tree virtual dir 1", dir.as_bytes());
    Meta {
        dir: true,
        len: 0,
        stamp: bstd::fs::Stamp {
            len: 0,
            modified_ns: 1,
            changed_ns: 1,
            ino: synthetic_ino(&id),
            dev: VIRTUAL_DEV,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_code_db::export_snapshot_to_git_pack;
    use blaze_own::testing::heap as test_heap;
    use bstd::io::{Io, Limits, SimWorld};

    #[test]
    fn live_edits_match_cold_lthash_with_constant_delta_work() {
        fn run(file_count: usize) -> [(u64, u64, usize); 4] {
            let original = b"pub fn value() -> u32 { 1 }\n";
            let modified = b"pub fn value() -> u32 { 2 }\n";
            let paths: Vec<_> = (0..file_count).map(|i| format!("src/file_{i}.rs")).collect();
            let mut live: BTreeMap<&str, &[u8]> =
                paths.iter().map(|name| (name.as_str(), original.as_slice())).collect();
            let files: Vec<_> = live
                .iter()
                .map(|(&rel_path, &bytes)| WorkspaceFile { crate_name: "demo", rel_path, bytes })
                .collect();
            let base = SourceTree::ingest_workspace_base_tree(None, EMPTY_TREE_SHA1, &files)
                .expect("seed immutable workspace snapshot");
            let tree = SourceTree::from_base(TreeSource::LocalDir, base, false, true);
            let rust = Some(RustFile { crate_name: "demo", edition: Edition::E2024 });
            let changes = [
                ("src/extra.rs", Some(original.as_slice())),
                ("src/file_0.rs", Some(modified.as_slice())),
                ("src/extra.rs", None),
                ("src/file_0.rs", Some(original.as_slice())),
            ];
            changes.map(|(path, after)| {
                let before = tree.overlay_stats();
                if let Some(bytes) = after {
                    live.insert(path, bytes);
                    tree.apply_edit(path, bytes, rust, None).expect("apply live edit");
                } else {
                    live.remove(path);
                    tree.mark_deleted(path);
                }
                let mut cold = LtHash::zero();
                for (&path, &bytes) in &live {
                    cold.add_contribution(&blaze_code_db::file_contribution(path, bytes, true));
                }
                assert_eq!(tree.workspace_lthash().to_bytes(), cold.to_bytes());

                let mut items = 0;
                assert_eq!(
                    tree.drain_deltas(|row| {
                        assert_eq!(row.path, path);
                        items += row.items.len();
                    }),
                    1
                );
                assert_eq!(items, 1);
                let after = tree.overlay_stats();
                assert_eq!(after.overlay_delta_hits - before.overlay_delta_hits, 1);
                assert_eq!(tree.stats_snapshot().overlay_delta_hits, after.overlay_delta_hits);
                (
                    after.base_lookups - before.base_lookups,
                    after.hash_updates - before.hash_updates,
                    items,
                )
            })
        }

        let expected = [(1, 1, 1), (1, 2, 1), (1, 1, 1), (1, 2, 1)];
        assert_eq!(run(8), expected);
        assert_eq!(run(96), expected);
    }

    #[test]
    fn bounded_source_collection_is_stable_across_observation_and_deletion() {
        let files = sample_workspace_files();
        let base = SourceTree::ingest_workspace_base_tree(None, EMPTY_TREE_SHA1, &files)
            .expect("seed source snapshot");
        let tree = SourceTree::from_base(TreeSource::LocalDir, base, false, true);
        let before = tree.collect_rs_files_under("", &[], 1, usize::MAX);
        assert_eq!(before[0].0, "src/helper.rs");
        assert_eq!(before, tree.collect_rs_files_under(".", &[], 1, usize::MAX));
        tree.apply_edit(
            files[2].rel_path,
            files[2].bytes,
            Some(RustFile { crate_name: "demo", edition: Edition::E2024 }),
            None,
        )
        .expect("observe unchanged base file");
        assert_eq!(before, tree.collect_rs_files_under("", &[], 1, usize::MAX));
        assert_eq!(tree.drain_deltas(|_| panic!("unchanged bytes must have no delta")), 0);

        tree.try_mark_deleted("src/helper.rs").expect("delete base file");
        let prior = tree.stats_snapshot();
        assert!(matches!(tree.stat("src/helper.rs"), Lookup::Hit(None)));
        assert_eq!(tree.stats_snapshot().overlay_hits - prior.overlay_hits, 1);
        assert_eq!(tree.collect_rs_files_under("", &[], 1, usize::MAX)[0].0, "src/lib.rs");
        tree.try_mark_deleted("src/lib.rs").expect("delete last source");
        assert!(matches!(tree.stat("src"), Lookup::Hit(None)));
        assert!(matches!(tree.list_dir("src"), Lookup::Hit(None)));
        assert!(matches!(tree.stat("."), Lookup::Hit(Some(meta)) if meta.dir));
        assert!(
            matches!(tree.list_dir("."), Lookup::Hit(Some(entries)) if entries == vec![("Cargo.toml".to_owned(), false)])
        );
        let mut expected = LtHash::zero();
        expected.add_contribution(&blaze_code_db::file_contribution(
            "Cargo.toml",
            files[0].bytes,
            false,
        ));
        assert_eq!(tree.workspace_lthash().to_bytes(), expected.to_bytes());
    }

    #[test]
    fn unresolved_descendant_does_not_prove_a_directory_exists() {
        let tree = SourceTree::from_base(TreeSource::LocalDir, BaseTree::empty(), true, true);
        tree.apply_workspace_edit("src/lib.rs", b"fn value() {}", None).expect("seed source");
        assert!(matches!(tree.stat("src"), Lookup::Hit(Some(meta)) if meta.dir));
        tree.mark_dirty_path("src/lib.rs");
        assert!(!tree.can_serve_authoritatively());
        assert!(matches!(tree.stat("src"), Lookup::Miss));
        tree.try_mark_deleted("src/lib.rs").expect("resolve missing source");
        assert!(tree.can_serve_authoritatively());
        assert!(matches!(tree.stat("src"), Lookup::Hit(None)));
    }

    fn sample_workspace_files() -> [WorkspaceFile<'static>; 3] {
        [
            WorkspaceFile {
                crate_name: "demo",
                rel_path: "Cargo.toml",
                bytes: b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
            },
            WorkspaceFile {
                crate_name: "demo",
                rel_path: "src/lib.rs",
                bytes: b"pub mod helper;\npub fn answer() -> u32 { helper::value() }\n",
            },
            WorkspaceFile {
                crate_name: "demo",
                rel_path: "src/helper.rs",
                bytes: b"pub fn value() -> u32 { 42 }\n",
            },
        ]
    }

    /// Rule 23 + Rule 102 causal proof:
    /// - Clean files in `BaseTree` (`blaze-code-db`, keyed by `HEAD^{tree}`) are served with ZERO
    ///   disk files (`base_hits > 0`, `stat_calls_avoided > 0`, `disk_fallbacks == 0`).
    /// - Dirty, untracked, and deleted files in `DirtyOverlay` override `BaseTree` (`overlay_hits > 0`)
    ///   through real `units::lay`, `sweep::read_checkout_file`, `sweep::probe_slot`, and
    ///   `sweep::Follow`!
    #[test]
    fn local_git_base_tree_and_dirty_overlay_serve_sweep_and_units_with_zero_disk_stats() {
        let head_tree_oid = Oid([0x42; 20]);
        let files = sample_workspace_files();
        let base = SourceTree::ingest_workspace_base_tree(None, head_tree_oid, &files)
            .expect("ingest workspace into blaze-code-db");
        assert_eq!(base.file_count(), 3, "BaseTree must hold all 3 ingested workspace files");

        let tree = Arc::new(SourceTree::from_base(
            TreeSource::LocalGit { head_tree_oid, index_entry_count: 3, codedb_cached: true },
            base,
            false,
            true,
        ));
        // Layer a modified file + an untracked file in DirtyOverlay.
        tree.set_dirty_file("src/helper.rs", b"pub fn value() -> u32 { 99 }\n".to_vec(), None);
        tree.set_dirty_file("src/extra.rs", b"pub fn extra() -> u32 { 7 }\n".to_vec(), None);

        // Simulated filesystem with ZERO files on disk — any disk read/stat would fail or see absent!
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let root = io.need_fs().expect("fs").root();
        let clock = io.need_clock().expect("clock");
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
        let frame = cx.frame();
        let stamps = sweep::FromMeta::now(&clock);
        let heap = test_heap();
        let erased = blaze_own::Erased::new(frame);

        let _guard = ActiveSourceTreeGuard::enter(Some(Arc::clone(&tree)));

        // 1. `units::lay` reads Cargo.toml & lists src/ purely through `SourceTree`!
        let mut rows = sweep::Rows::new_in(frame);
        let laid = crate::units::lay(
            &cx,
            &root,
            &stamps,
            &mut rows,
            blaze_toolchain::PINNED,
            heap,
            frame,
            erased.handle(),
        )
        .expect("units::lay over virtual BaseTree + DirtyOverlay");
        assert_eq!(
            laid.members.len(),
            1,
            "units::lay must discover the package from BaseTree Cargo.toml"
        );

        // 2. `sweep::probe_slot` & `sweep::read_checkout_file` see clean BaseTree AND DirtyOverlay!
        let expected_lib = files[1].bytes;
        let expected_lib_text = core::str::from_utf8(expected_lib).expect("src/lib.rs utf8");
        assert!(
            expected_lib_text.contains("pub mod helper;")
                && expected_lib_text.contains("helper::value()"),
            "BaseTree src/lib.rs must preserve semantic items: {expected_lib_text:?}"
        );
        let Ok(lib_probed) = sweep::probe_slot(&cx, &root, &stamps, "src/lib.rs", false, frame)
        else {
            panic!("probe clean src/lib.rs failed");
        };
        let lib_id =
            sweep::opened("src/lib.rs", lib_probed, &mut rows).expect("src/lib.rs present");
        assert_eq!(lib_id, ContentId::of(sweep::FILE_DOMAIN, expected_lib));

        let Ok(helper_probed) =
            sweep::probe_slot(&cx, &root, &stamps, "src/helper.rs", true, frame)
        else {
            panic!("probe dirty src/helper.rs failed");
        };
        let helper_id = sweep::opened("src/helper.rs", helper_probed, &mut rows)
            .expect("src/helper.rs present");
        assert_eq!(
            helper_id,
            ContentId::of(sweep::FILE_DOMAIN, b"pub fn value() -> u32 { 99 }\n"),
            "DirtyOverlay must override BaseTree for modified src/helper.rs"
        );

        let mut extra_buf = Bytes::new_in(frame, "extra");
        assert!(
            sweep::read_checkout_file(&cx, &root, "src/extra.rs", &mut extra_buf).is_ok(),
            "read untracked src/extra.rs from DirtyOverlay"
        );
        assert_eq!(extra_buf.as_slice(), b"pub fn extra() -> u32 { 7 }\n");

        // 3. `sweep::Follow` hits BaseTree + DirtyOverlay fast path and detects subsequent edit!
        let leaves_bytes = sweep::Leaves::bytes_in(&rows, frame).expect("encode leaves");
        let (leaves, older) = sweep::Leaves::of(&leaves_bytes).expect("decode leaves");
        assert!(older.is_none());

        let follow = sweep::Follow { stamps, plant: sweep::Plant::None };
        let followed_clean = follow.follow(&cx, &root, None, &leaves, frame).expect("follow 1");
        for i in 0..leaves.len() {
            assert!(!followed_clean.changed(i), "row {i} ({}) should be unchanged", leaves.path(i));
        }

        // Now mutate `src/helper.rs` in DirtyOverlay and re-run `Follow`: ONLY `src/helper.rs` moves!
        tree.set_dirty_file("src/helper.rs", b"pub fn value() -> u32 { 123 }\n".to_vec(), None);
        let followed_edited = follow.follow(&cx, &root, None, &leaves, frame).expect("follow 2");
        let mut changed_paths = Vec::new();
        for i in 0..leaves.len() {
            if followed_edited.changed(i) {
                changed_paths.push(leaves.path(i).to_owned());
            }
        }
        assert_eq!(changed_paths, vec!["src/helper.rs".to_owned()]);

        // Causal proof (Rule 23): BOTH `BaseTree` AND `DirtyOverlay` fast-path hits > 0, zero disk fallbacks!
        let stats = tree.stats_snapshot();
        assert!(stats.base_hits > 0, "BaseTree fast-path hits MUST be > 0: {stats:?}");
        assert!(stats.overlay_hits > 0, "DirtyOverlay fast-path hits MUST be > 0: {stats:?}");
        assert!(stats.stat_calls_avoided > 0, "stat_calls_avoided MUST be > 0: {stats:?}");
        assert_eq!(stats.disk_fallbacks, 0, "disk_fallbacks MUST be 0: {stats:?}");
    }

    /// Non-Git local directory uses the exact same `SourceTree` (`EMPTY_TREE_SHA1` + `DirtyOverlay`).
    #[test]
    fn non_git_local_dir_uses_empty_tree_base_plus_dirty_overlay() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let root = io.need_fs().expect("fs").root();
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
        let frame = cx.frame();
        root.publish(
            &cx,
            &Path::new("Cargo.toml").unwrap(),
            bstd::fs::Content::bytes(b"[package]\nname = \"plain\"\nversion = \"0.1.0\"\n"),
            bstd::fs::Durable::No,
        )
        .unwrap();

        let tree = Arc::new(SourceTree::open_local(&cx, &root, None, frame));
        assert_eq!(tree.source, TreeSource::LocalDir);
        assert_eq!(tree.tree_oid, EMPTY_TREE_SHA1);
        assert_eq!(tree.base_file_count(), 0);

        let _guard = ActiveSourceTreeGuard::enter(Some(Arc::clone(&tree)));
        let mut buf = Bytes::new_in(frame, "manifest");
        assert!(
            sweep::read_checkout_file(&cx, &root, "Cargo.toml", &mut buf).is_ok(),
            "first read from disk"
        );
        assert!(buf.as_slice().starts_with(b"[package]"));
        // Second read hits lazy DirtyOverlay with 0 disk fallbacks!
        let before = tree.stats_snapshot();
        buf.truncate(0);
        assert!(
            sweep::read_checkout_file(&cx, &root, "Cargo.toml", &mut buf).is_ok(),
            "second read from overlay"
        );
        let after = tree.stats_snapshot();
        assert!(
            after.overlay_hits > before.overlay_hits,
            "second read on non-Git local dir MUST hit lazy DirtyOverlay: before={before:?} after={after:?}"
        );
    }

    /// Remote GitHub PACK v2 streams directly via `blaze-git` into `blaze-code-db`'s `BaseTree`
    /// with ZERO unpacked working-tree files on disk, serving `units::lay` and `sweep` identically
    /// to local builds.
    #[test]
    fn remote_github_pack_v2_streams_into_codedb_base_tree_with_zero_unpacked_files() {
        let heap = test_heap();
        let files = sample_workspace_files();
        // Produce a valid Git PACK v2 byte stream containing commit + tree + blobs via `blaze-code-db`.
        let pack_bytes: Vec<u8> = with_brand(|brand| {
            let alloc = BrandedAlloc::new(heap.alloc(), brand);
            let io =
                SimBlockIo::new_4k(Blocks(SIM_CODEDB_BLOCKS), 0, heap.alloc()).expect("sim io");
            let mut db = CodeDb::open(io, CodeDbConfig::DEFAULT, &alloc).expect("open export db");
            let mut tx = db.begin_tx();
            let opts = IngestOpts { preserve_origin_map: true, ..IngestOpts::DEFAULT };
            let snap = import_workspace(&mut tx, &files, opts, &alloc).expect("import");
            db.commit_tx(tx, &alloc).expect("commit");
            let author = blaze_git::storage::Signature {
                name: "Blaze",
                email: "blaze@ix.dev",
                timestamp: 1_700_000_000,
                tz: "+0000",
            };
            let exported =
                export_snapshot_to_git_pack(&mut db, None, snap, "remote commit", author, &alloc)
                    .expect("export git pack");
            let out = exported.pack_bytes.as_slice().to_vec();
            exported.free(&alloc);
            let _io = db.free(&alloc);
            out
        });
        assert!(pack_bytes.starts_with(b"PACK"), "exported bytes must be a Git PACK v2 stream");

        let commit_oid = Oid([0xab; 20]);
        let tree = Arc::new(
            SourceTree::open_or_import_remote_pack(None, commit_oid, &pack_bytes, "demo")
                .expect("stream PACK v2 into blaze-code-db BaseTree"),
        );
        assert!(
            matches!(tree.source, TreeSource::RemotePack { commit_oid: oid, .. } if oid == commit_oid)
        );
        assert!(
            !tree.has_disk_backing(),
            "RemotePack must have zero unpacked working-tree files on disk"
        );
        assert_eq!(tree.base_file_count(), 3);

        // Run `units::lay` + `sweep::read_checkout_file` against an EMPTY simulated Dir!
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let root = io.need_fs().expect("fs").root();
        let clock = io.need_clock().expect("clock");
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
        let frame = cx.frame();
        let stamps = sweep::FromMeta::now(&clock);
        let erased = blaze_own::Erased::new(frame);

        let _guard = ActiveSourceTreeGuard::enter(Some(Arc::clone(&tree)));
        let mut rows = sweep::Rows::new_in(frame);
        let laid = crate::units::lay(
            &cx,
            &root,
            &stamps,
            &mut rows,
            blaze_toolchain::PINNED,
            heap,
            frame,
            erased.handle(),
        )
        .expect("units::lay over zero-unpack remote PACK v2 BaseTree");
        assert_eq!(laid.members.len(), 1);

        let mut buf = Bytes::new_in(frame, "remote lib.rs");
        assert!(
            sweep::read_checkout_file(&cx, &root, "src/lib.rs", &mut buf).is_ok(),
            "read remote src/lib.rs"
        );
        let remote_text = core::str::from_utf8(buf.as_slice()).expect("remote src/lib.rs utf8");
        assert!(
            remote_text.contains("pub mod helper;") && remote_text.contains("helper::value()"),
            "remote BaseTree src/lib.rs must preserve semantic items: {remote_text:?}"
        );

        let stats = tree.stats_snapshot();
        assert!(stats.base_hits > 0, "Remote PACK v2 BaseTree hits MUST be > 0: {stats:?}");
        assert_eq!(stats.disk_fallbacks, 0, "Remote PACK v2 MUST do 0 disk fallbacks: {stats:?}");
    }
}
