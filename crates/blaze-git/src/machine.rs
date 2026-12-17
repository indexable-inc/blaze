//! Batched sans-IO state machine ([`StatusMachine`]) for Starship-class Git status.
//!
//! The machine never touches the filesystem, clock, or environment. Instead, [`StatusMachine::poll`]
//! returns either [`Step::Need`] with a batched [`Want`] request or [`Step::Done`] with the final
//! [`PromptStatus`]. The driver executes each batch (e.g. `bstd::fs::Dir::read_all_many`,
//! `Dir::map_read`, `Dir::entries` via `getattrlistbulk`, `Dir::facts_of`, `Dir::read_link`) and
//! passes the reply into [`StatusMachine::feed`].

#![blaze::sans_io]

use blaze_git_fetch::{
    Kind as ObjectKind, Oid, oid_of,
    store::{self, Base, Idx},
};
use blaze_hash::{BuildKeyHasher, cap::{Map, Set}};
use blaze_memchr::memchr;
use blaze_own::{Alloc, Vec as StoreVec, cap, planted::Planted};

use crate::{
    AheadBehindMode, ChangeKind, ChangedSample, Detail, Divergence, ErrorKind, FileKind, FileStat,
    FileStatus, GitError, GitFile, GitStatusPlant, Head, PromptStatus, RepoState, ShortOid,
    StatusCounts, StatusEntry, StatusOpts, TagMode, Truncated, UntrackedMode, Upstream,
    WorktreeKind,
    commit_graph::{OwnedCommitGraph, parse_graph_chain},
    guarded::{Guarded, Scratch, Text, guard},
    ignore::IgnoreStack,
    index::{IndexEntry, IndexView, OwnedIndex},
    objects::{AheadBehindWalker, CommitInfo, StagedDiff, WalkStep},
    pack_write::{MAX_PACK, format_usize_dec},
    refs::{
        AutoCrlf, HeadFile, RepoConfig, StateFiles, UpstreamRef, count_stashes, detect_repo_state,
        find_packed_tag_for_oid, lookup_packed_ref, parse_config, parse_head, parse_loose_ref,
    },
};

const MAX_CHANGED_SAMPLES: usize = 24;

fn unexpected_reply(file: GitFile) -> GitError {
    GitError { file, at: 0, kind: ErrorKind::UnexpectedReply }
}

/// Which capability directory a requested relative path belongs to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathScope {
    /// Relative to the working tree root (e.g. `src/lib.rs`, `.gitignore`, `""` for root).
    Worktree,
    /// Relative to the per-worktree git directory (e.g. `HEAD`, `index`, `MERGE_HEAD`).
    GitDir,
    /// Relative to the common git directory (e.g. `config`, `packed-refs`, `objects/...`).
    CommonDir,
}

/// A relative path scoped to one of the repository's three roots.
#[derive(PartialEq, Eq, Debug)]
pub struct ScopedPath<'a> {
    pub scope: PathScope,
    pub path: Text<'a>,
}

impl<'a> ScopedPath<'a> {
    pub fn new(scope: PathScope, path: &str, alloc: Alloc<'a>) -> ScopedPath<'a> {
        ScopedPath { scope, path: Text::from_str_in(path, alloc) }
    }
}

/// One byte-range read request (used for packed git objects inside `.pack` files).
#[derive(PartialEq, Eq, Debug)]
pub struct RangeRead<'a> {
    pub scope: PathScope,
    pub path: Text<'a>,
    pub offset: u64,
    pub len: u64,
}

/// A batched IO request emitted by [`StatusMachine::poll`].
#[derive(Debug)]
pub enum Want<'a> {
    /// Read small files whole (each missing file answered as `None`).
    ReadFiles(Scratch<'a, ScopedPath<'a>>),
    /// Read/map binary files along with their `FileStat` (`.git/index`, `commit-graph`, pack `.idx`).
    ReadWithStat(Scratch<'a, ScopedPath<'a>>),
    /// List directories (each returning sorted entries with full `FileStat`, e.g. `getattrlistbulk`).
    ListDirs(Scratch<'a, ScopedPath<'a>>),
    /// Batch `lstat` paths without following symlinks.
    StatPaths(Scratch<'a, ScopedPath<'a>>),
    /// Batch `readlink` targets without following symlinks.
    ReadLinks(Scratch<'a, ScopedPath<'a>>),
    /// Batch byte-range reads from files.
    ReadRanges(Scratch<'a, RangeRead<'a>>),
}

/// One entry span inside a flat packed [`DirListing`].
#[derive(Clone, Copy, Debug)]
pub struct DirEntry {
    pub name_start: u32,
    pub name_len: u32,
    pub stat: FileStat,
}

/// Flat packed directory listing (one byte buffer for all names + one array of [`DirEntry`] spans,
/// sorted by entry name bytes): zero per-entry heap allocations.
#[derive(Debug)]
pub struct DirListing<'a> {
    pub names: Scratch<'a, u8>,
    pub entries: Scratch<'a, DirEntry>,
}

impl<'a> DirListing<'a> {
    pub fn with_capacity(entry_cap: usize, name_bytes_cap: usize, alloc: Alloc<'a>) -> DirListing<'a> {
        DirListing {
            names: Scratch::with_capacity_in(name_bytes_cap, alloc),
            entries: Scratch::with_capacity_in(entry_cap, alloc),
        }
    }

    pub fn push(&mut self, name: &str, stat: FileStat) {
        // Preserve an invalid span for the fallible feed boundary if the listing
        // cannot be represented by DirEntry's fixed-width fields.
        let (Ok(name_start), Ok(name_len)) = (u32::try_from(self.names.len()), u32::try_from(name.len())) else {
            self.entries.push_in(DirEntry { name_start: 0, name_len: 0, stat });
            return;
        };
        with alloc = self.names.alloc() { self.names.extend_from_slice(name.as_bytes()) }
        self.entries.push_in(DirEntry { name_start, name_len, stat });
    }

    #[inline]
    pub fn name_bytes(&self, entry: &DirEntry) -> &[u8] {
        let s = crate::index32(entry.name_start);
        self.names.get(s..s.saturating_add(crate::index32(entry.name_len))).unwrap_or_default()
    }

    #[inline]
    pub fn name_str(&self, entry: &DirEntry) -> &str {
        core::str::from_utf8(self.name_bytes(entry)).unwrap_or("")
    }

    #[inline]
    pub fn has_name(&self, needle: &[u8]) -> bool {
        self.entries.binary_search_by(|e| self.name_bytes(e).cmp(needle)).is_ok()
    }
}

/// One file's bytes (if present) and optional stat.
#[derive(Debug)]
pub struct FileData<'a> {
    pub bytes: Option<Scratch<'a, u8>>,
    pub stat: Option<FileStat>,
}

/// One stat reply.
#[derive(Clone, Copy, Debug)]
pub struct StatEntry {
    pub stat: FileStat,
}

/// One byte-range reply.
#[derive(Debug)]
pub struct RangeData<'a> {
    pub bytes: Option<Scratch<'a, u8>>,
}

/// Driver reply matching the last [`Want`] emitted by [`StatusMachine::poll`].
#[derive(Debug)]
pub enum Got<'a> {
    Files(Scratch<'a, Option<Scratch<'a, u8>>>),
    FilesWithStat(Scratch<'a, FileData<'a>>),
    Dirs(Scratch<'a, Option<DirListing<'a>>>),
    Stats(Scratch<'a, StatEntry>),
    Links(Scratch<'a, Option<Scratch<'a, u8>>>),
    Ranges(Scratch<'a, RangeData<'a>>),
}

/// Result of one [`StatusMachine::poll`] call.
pub enum Step<'a> {
    Need(Want<'a>),
    Done(PromptStatus<'a>),
}

// ---------------------------------------------------------------------------
// Incremental snapshot helper (for FS journal drivers like `Dir::changes_since`)
// ---------------------------------------------------------------------------

/// Decision returned by [`IncrementalPlan::decide`] when given a list of changed worktree paths.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IncrementalPlan {
    /// No relevant path changed; the previous [`PromptStatus`] is still exact.
    Reuse,
    /// Only ordinary working-tree files changed (no `.git`, no `.gitignore`, no `.gitattributes`).
    WorktreeOnly,
    /// Repository metadata or ignore rules changed; run a fresh [`StatusMachine`].
    Full(FullReason),
}

/// Why an incremental check requires a full status run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FullReason {
    GitMetadataChanged,
    IgnoreOrAttributesChanged,
    RootInvalidated,
    BareOrLinkedOutside,
}

/// Lightweight fingerprint of a completed status run for incremental journal checks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Snapshot {
    pub head_oid: Option<Oid>,
    pub worktree: WorktreeKind,
    pub counts: StatusCounts,
    pub state: RepoState,
}

impl IncrementalPlan {
    /// Decide whether a journal's `changed_paths` (worktree-relative, `/`-separated) invalidate
    /// `prev` or allow reusing it directly.
    pub fn decide(prev: &Snapshot, changed_paths: &[&str]) -> IncrementalPlan {
        if prev.worktree != WorktreeKind::Normal {
            return IncrementalPlan::Full(FullReason::BareOrLinkedOutside);
        }
        if changed_paths.is_empty() {
            return IncrementalPlan::Reuse;
        }
        for &rel in changed_paths {
            if rel.is_empty() {
                return IncrementalPlan::Full(FullReason::RootInvalidated);
            }
            if !crate::valid_worktree_path(rel.as_bytes()) {
                return IncrementalPlan::Full(FullReason::GitMetadataChanged);
            }
            let base = rel.rsplit('/').next().unwrap_or(rel);
            if base == ".gitignore" || base == ".gitattributes" {
                return IncrementalPlan::Full(FullReason::IgnoreOrAttributesChanged);
            }
        }
        IncrementalPlan::WorktreeOnly
    }
}

// ---------------------------------------------------------------------------
// Internal state machine
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    Boot,
    ReadBinaryMeta,
    ResolveRefs,
    ScanTags,
    WorktreeStart,
    WalkDirs,
    WalkReadIgnores,
    StatRemaining,
    HashFiles,
    HashLinks,
    ObjectsStart,
    ObjectsReadLoose,
    ObjectsListPacks,
    ObjectsReadPackIdx,
    ObjectsReadPackRanges,
    Finish,
    Done,
}

/// A directory queued in the untracked wavefront walk, carrying its exact sorted slice
/// `[index_start..index_end)` in `.git/index` so entries are merged in O(1) with zero binary search.
struct WalkDir<'a> {
    path: Guarded<'a, cap::String>,
    depth: u16,
    index_start: usize,
    index_end: usize,
    /// When `Some(group_id)`, this directory is being probed only to discover if an untracked
    /// collapsed directory contains at least one non-ignored file.
    collapse_group: Option<usize>,
}

/// One packed object read currently in flight (may require resolving a delta chain).
struct PendingPackObj<'a> {
    want_oid: Oid,
    pack_idx: usize,
    offset: u64,
    /// Accumulated delta frames to apply once a whole base is decoded: innermost base last.
    deltas: Scratch<'a, (Oid, Guarded<'a, cap::Vec<u8>>)>,
}

/// Batched sans-IO Git prompt and status state machine.
pub struct StatusMachine<'a, P: Planted<GitStatusPlant>> {
    opts: StatusOpts,
    worktree_kind: WorktreeKind,
    alloc: Alloc<'a>,
    plant: P,
    phase: Phase,

    // Packed refs are reused after the initial control-file batch.
    packed_refs_raw: Option<Scratch<'a, u8>>,
    repo_state: RepoState,

    // Resolved repo metadata.
    branch_name: Option<Guarded<'a, cap::String>>,
    head_sym_ref: Option<Guarded<'a, cap::String>>,
    head_oid: Option<Oid>,
    ref_follow_depth: u8,
    config: RepoConfig<'a>,
    upstream_ref: Option<UpstreamRef<'a>>,
    upstream_oid: Option<Oid>,
    tag: Option<Guarded<'a, cap::String>>,

    // Binary metadata kept in memory for the duration of the run (index parsed ONCE!).
    index: Option<OwnedIndex<'a>>,
    index_mtime: (i64, u32),
    graph: Option<OwnedCommitGraph<'a>>,
    graph_layer_oids: Guarded<'a, cap::Vec<Oid>>,

    // Working-tree status tracking.
    counts: StatusCounts,
    changed_samples: Scratch<'a, ChangedSample<'a>>,
    entries: Scratch<'a, StatusEntry<'a>>,
    staged_entries_drained: bool,
    truncated: Truncated,
    ignores: IgnoreStack<'a>,

    // Unified single-pass directory walk state.
    /// Per stage-0 index entry: whether its worktree stat was already verified via `ListDirs`.
    verified_entries: Scratch<'a, bool>,
    /// Current wave of directories to list.
    walk_queue: Scratch<'a, WalkDir<'a>>,
    /// True during Round 1 when every tracked directory from `.git/index` was pre-queued in exact
    /// top-down pre-order so all tracked dirs saturate all CPU cores in ONE parallel batch instead
    /// of 18+ depth-by-depth barrier rounds.
    tracked_dirs_prequeued: bool,
    /// Listings buffered while waiting for newly discovered `.gitignore` files in those directories.
    buffered_dirs: Scratch<'a, (WalkDir<'a>, DirListing<'a>)>,
    /// Directories whose `.gitignore` was just requested.
    pending_ignore_dirs: Scratch<'a, Guarded<'a, cap::String>>,
    /// Next collapse group id and whether each collapse group has already found an untracked file.
    collapse_found: Scratch<'a, bool>,
    /// Root directory path (with trailing `/`) for each collapse group (populated in `Detail::Full`).
    collapse_roots: Scratch<'a, Guarded<'a, cap::String>>,
    worktree_entries_seen: u32,
    /// Reusable scratch path buffer for ignore checks (zero per-entry allocations).
    child_scratch: Guarded<'a, cap::String>,
    /// Indices into `ParsedIndex::entries` waiting for `StatPaths`.
    stat_pending_indices: Scratch<'a, usize>,
    /// Indices into `ParsedIndex::entries` waiting for content hashing (`ReadFiles` / `ReadLinks`).
    hash_file_indices: Scratch<'a, usize>,
    hash_link_indices: Scratch<'a, usize>,

    // Object store / staged diff / ahead-behind state.
    head_tree_oid: Option<Oid>,
    staged_diff: Option<StagedDiff<'a>>,
    ahead_behind: Option<AheadBehindWalker<'a>>,
    divergence: Divergence,
    /// Decoded objects cached for this single run: `oid -> (kind, body)`.
    objects: Guarded<'a, Map<Oid, (ObjectKind, Guarded<'a, cap::Vec<u8>>), BuildKeyHasher>>,
    /// OIDs currently being fetched from loose/pack store.
    fetching_oids: Scratch<'a, Oid>,
    /// Discovered packfile OIDs in `objects/pack`.
    packs_listed: bool,
    pack_oids: Scratch<'a, Oid>,
    pack_idx_bytes: Scratch<'a, Scratch<'a, u8>>,
    /// Sorted physical offsets with their rows in the OID-sorted index.
    pack_offsets: Scratch<'a, Scratch<'a, (u64, u32)>>,
    pack_sizes: Scratch<'a, u64>,
    pending_pack_objs: Scratch<'a, PendingPackObj<'a>>,
    pending_delta_bytes: u64,
    /// Expected byte lengths and index rows in request order.
    pack_range_map: Scratch<'a, (u64, u32)>,
}

const CONTROL_FILES: [(PathScope, &str); 18] = [
    (PathScope::GitDir, "HEAD"),
    (PathScope::CommonDir, "config"),
    (PathScope::CommonDir, "packed-refs"),
    (PathScope::CommonDir, "logs/refs/stash"),
    (PathScope::CommonDir, "info/exclude"),
    (PathScope::CommonDir, "objects/info/commit-graphs/commit-graph-chain"),
    (PathScope::GitDir, "rebase-merge/msgnum"),
    (PathScope::GitDir, "rebase-merge/end"),
    (PathScope::GitDir, "rebase-merge/interactive"),
    (PathScope::GitDir, "rebase-apply/rebasing"),
    (PathScope::GitDir, "rebase-apply/applying"),
    (PathScope::GitDir, "rebase-apply/next"),
    (PathScope::GitDir, "rebase-apply/last"),
    (PathScope::GitDir, "MERGE_HEAD"),
    (PathScope::GitDir, "CHERRY_PICK_HEAD"),
    (PathScope::GitDir, "REVERT_HEAD"),
    (PathScope::GitDir, "BISECT_LOG"),
    (PathScope::Worktree, ".gitignore"),
];

impl<'a, P: Planted<GitStatusPlant>> StatusMachine<'a, P> {
    /// Start a new sans-IO status computation with explicit options, worktree kind, allocator,
    /// and planted-bug controller (`NoPlant` in production).
    pub fn new(
        opts: StatusOpts,
        worktree_kind: WorktreeKind,
        alloc: Alloc<'a>,
        plant: P,
    ) -> StatusMachine<'a, P> {
        with alloc = alloc {
            Self::with_alloc(opts, worktree_kind, plant)
        }
    }

    fn with_alloc(mut opts: StatusOpts, worktree_kind: WorktreeKind, plant: P) -> Self
    using alloc: Alloc<'a> {
        let limits = &mut opts.limits;
        let shipped = crate::Limits::SHIPPED;
        limits.most_delta_depth = limits.most_delta_depth.min(shipped.most_delta_depth);
        limits.most_object_bytes = limits.most_object_bytes.min(MAX_PACK.most_object);
        limits.most_dir_depth = limits.most_dir_depth.min(shipped.most_dir_depth);
        limits.most_worktree_entries = limits.most_worktree_entries.min(shipped.most_worktree_entries);
        limits.most_packs = limits.most_packs.min(shipped.most_packs);
        StatusMachine {
            opts,
            worktree_kind,
            alloc,
            plant,
            phase: Phase::Boot,
            packed_refs_raw: None,
            repo_state: RepoState::Clean,
            branch_name: None,
            head_sym_ref: None,
            head_oid: None,
            ref_follow_depth: 0,
            config: RepoConfig::default_config(),
            upstream_ref: None,
            upstream_oid: None,
            tag: None,
            index: None,
            index_mtime: (0, 0),
            graph: None,
            graph_layer_oids: guard(cap::Vec::new(), alloc),
            counts: StatusCounts::default(),
            changed_samples: Scratch::new(),
            entries: Scratch::new(),
            staged_entries_drained: false,
            truncated: Truncated::default(),
            ignores: IgnoreStack::new(opts.limits, alloc),
            verified_entries: Scratch::new(),
            walk_queue: Scratch::new(),
            tracked_dirs_prequeued: false,
            buffered_dirs: Scratch::new(),
            pending_ignore_dirs: Scratch::new(),
            collapse_found: Scratch::new(),
            collapse_roots: Scratch::new(),
            worktree_entries_seen: 0,
            child_scratch: guard(cap::String::with_capacity(256), alloc),
            stat_pending_indices: Scratch::new(),
            hash_file_indices: Scratch::new(),
            hash_link_indices: Scratch::new(),
            head_tree_oid: None,
            staged_diff: None,
            ahead_behind: None,
            divergence: Divergence::Skipped,
            objects: guard(Map::with_capacity_and_hasher(32, BuildKeyHasher::default()), alloc),
            fetching_oids: Scratch::new(),
            packs_listed: false,
            pack_oids: Scratch::new(),
            pack_idx_bytes: Scratch::new(),
            pack_offsets: Scratch::new(),
            pack_sizes: Scratch::new(),
            pending_pack_objs: Scratch::new(),
            pending_delta_bytes: 0,
            pack_range_map: Scratch::new(),
        }
    }

    /// Supply optional global ignore file bytes (e.g. `~/.config/git/ignore`), keeping the core
    /// strictly sans-IO.
    pub fn set_global_exclude(&mut self, bytes: &[u8]) {
        self.ignores.set_global_exclude(bytes, self.plant);
    }

    /// Advance the state machine until it needs an IO batch or finishes.
    pub fn poll(&mut self) -> Result<Step<'a>, GitError> {
        let alloc = self.alloc;
        with alloc = alloc {
            self.poll_with_alloc()
        }
    }

    fn poll_with_alloc(&mut self) -> Result<Step<'a>, GitError> using alloc: Alloc<'a> {
        loop {
            match self.phase {
                Phase::Boot => {
                    let count = if self.worktree_kind == WorktreeKind::Bare { 17 } else { 18 };
                    let mut paths = Scratch::with_capacity(count);
                    for &(scope, rel) in CONTROL_FILES.iter().take(count) {
                        paths.push(ScopedPath::new(scope, rel, self.alloc));
                    }
                    return Ok(Step::Need(Want::ReadFiles(paths)));
                }
                Phase::ReadBinaryMeta => {
                    let mut paths = Scratch::new();
                    if self.worktree_kind != WorktreeKind::Bare {
                        paths.push(ScopedPath::new(PathScope::GitDir, "index", self.alloc));
                    }
                    if !self.graph_layer_oids.0.is_empty() {
                        for oid in self.graph_layer_oids.0.iter() {
                            let hex = oid.hex();
                            let mut p = guard(cap::String::from_str("objects/info/commit-graphs/graph-"), alloc);
                            for &byte in hex.iter() { p.0.push(char::from(byte)); }
                            p.0.push_str(".graph");
                            paths.push(ScopedPath { scope: PathScope::CommonDir, path: Text::from_guard(p) });
                        }
                    } else {
                        paths.push(ScopedPath::new(
                            PathScope::CommonDir,
                            "objects/info/commit-graph",
                            self.alloc,
                        ));
                    }
                    return Ok(Step::Need(Want::ReadWithStat(paths)));
                }
                Phase::ResolveRefs => {
                    let mut paths = Scratch::new();
                    if let Some(sym) = &self.head_sym_ref {
                        paths.push(ScopedPath::new(PathScope::CommonDir, sym.0.as_str(), self.alloc));
                    }
                    if let (None, Some(up)) = (self.upstream_oid, &self.upstream_ref) {
                        paths.push(ScopedPath::new(
                            PathScope::CommonDir,
                            up.ref_path.0.as_str(),
                            self.alloc,
                        ));
                    }
                    if paths.is_empty() {
                        self.phase = Phase::ScanTags;
                        continue;
                    }
                    return Ok(Step::Need(Want::ReadFiles(paths)));
                }
                Phase::ScanTags => {
                    let want_tag = match self.opts.tag {
                        TagMode::Always => true,
                        TagMode::DetachedOnly => self.branch_name.is_none(),
                        TagMode::Skipped => false,
                    };
                    if let (true, Some(oid), Some(packed)) = (want_tag, self.head_oid, &self.packed_refs_raw) {
                        if let Some(found) = find_packed_tag_for_oid(packed, oid) {
                            self.tag = Some(guard(cap::String::from_str(found), alloc));
                        }
                    }
                    self.phase = Phase::WorktreeStart;
                }
                Phase::WorktreeStart => {
                    if self.worktree_kind == WorktreeKind::Bare {
                        self.phase = Phase::ObjectsStart;
                        continue;
                    }
                    let Some(idx) = self.index.take() else {
                        // Fresh `git init` has no `.git/index` yet! Walk for untracked files only.
                        if self.opts.untracked != UntrackedMode::Off {
                            self.walk_queue.push(WalkDir {
                                path: guard(cap::String::new(), alloc),
                                depth: 0,
                                index_start: 0,
                                index_end: 0,
                                collapse_group: None,
                            });
                            self.phase = Phase::WalkDirs;
                        } else {
                            self.phase = Phase::ObjectsStart;
                        }
                        continue;
                    };
                    let view = idx.view();
                    self.counts.conflicted = crate::narrow(view.conflicts.len(), GitError {
                        file: GitFile::Index,
                        at: 8,
                        kind: ErrorKind::BudgetExceeded,
                    })?;
                    let n = view.entries.len();
                    self.verified_entries = Scratch::with_capacity(n);
                    // Raw index names may not be safe to hand to the host driver.
                    for entry in view.entries.iter() {
                        let path = view.path_bytes(entry);
                        let valid = if entry.is_sparse_dir() {
                            path.strip_suffix(b"/").is_some_and(|dir| crate::valid_entry_path(dir, entry.mode))
                        } else {
                            crate::valid_entry_path(path, entry.mode)
                        };
                        if !valid {
                            return Err(GitError {
                                file: GitFile::Index,
                                at: u64::from(entry.path_start),
                                kind: ErrorKind::Malformed,
                            });
                        }
                        self.verified_entries.push(false);
                    }

                    if self.opts.untracked == UntrackedMode::Off {
                        self.queue_unverified_stats(view)?;
                        self.phase = Phase::StatRemaining;
                    } else {
                        collect_tracked_dirs(
                            view,
                            0,
                            0,
                            0,
                            n,
                            self.opts.limits.most_dir_depth,
                            &mut self.walk_queue,
                        )?;
                        self.tracked_dirs_prequeued = true;
                        self.phase = Phase::WalkDirs;
                    }
                    self.index = Some(idx);
                }
                Phase::WalkDirs => {
                    if self.walk_queue.is_empty() {
                        // Wavefront complete! Sweep any remaining unverified index entries.
                        self.prepare_remaining_stats()?;
                        self.phase = Phase::StatRemaining;
                        continue;
                    }
                    let mut dirs = Scratch::with_capacity(self.walk_queue.len());
                    for wd in self.walk_queue.iter() {
                        dirs.push(ScopedPath::new(PathScope::Worktree, wd.path.0.as_str(), self.alloc));
                    }
                    return Ok(Step::Need(Want::ListDirs(dirs)));
                }
                Phase::WalkReadIgnores => {
                    let mut files = Scratch::with_capacity(self.pending_ignore_dirs.len());
                    for dir in self.pending_ignore_dirs.iter() {
                        let mut p = guard(cap::String::from_str(dir.0.as_str()), alloc);
                        if !p.0.is_empty() {
                            p.0.push('/');
                        }
                        p.0.push_str(".gitignore");
                        if !crate::valid_worktree_path(p.0.as_bytes()) {
                            return Err(GitError { file: GitFile::Worktree, at: 0, kind: ErrorKind::BudgetExceeded });
                        }
                        files.push(ScopedPath { scope: PathScope::Worktree, path: Text::from_guard(p) });
                    }
                    return Ok(Step::Need(Want::ReadFiles(files)));
                }
                Phase::StatRemaining => {
                    if self.stat_pending_indices.is_empty() {
                        self.phase = Phase::HashFiles;
                        continue;
                    }
                    let idx_view = self.index.as_ref().ok_or_else(|| unexpected_reply(GitFile::Index))?.view();
                    let mut paths = Scratch::with_capacity(self.stat_pending_indices.len());
                    for &idx in self.stat_pending_indices.iter() {
                        let p = idx_view.entries.get(idx).and_then(|entry| idx_view.path_str(entry)).ok_or(GitError {
                            file: GitFile::Index, at: crate::offset(idx), kind: ErrorKind::Malformed,
                        })?;
                        paths.push(ScopedPath::new(PathScope::Worktree, p, self.alloc));
                    }
                    return Ok(Step::Need(Want::StatPaths(paths)));
                }
                Phase::HashFiles => {
                    if self.hash_file_indices.is_empty()
                        || (self.opts.detail == Detail::Presence && self.counts.modified > 0)
                    {
                        self.hash_file_indices.clear();
                        self.phase = Phase::HashLinks;
                        continue;
                    }
                    let idx_view = self.index.as_ref().ok_or_else(|| unexpected_reply(GitFile::Index))?.view();
                    let mut paths = Scratch::with_capacity(self.hash_file_indices.len());
                    for &idx in self.hash_file_indices.iter() {
                        let p = idx_view.entries.get(idx).and_then(|entry| idx_view.path_str(entry)).ok_or(GitError {
                            file: GitFile::Index, at: crate::offset(idx), kind: ErrorKind::Malformed,
                        })?;
                        paths.push(ScopedPath::new(PathScope::Worktree, p, self.alloc));
                    }
                    return Ok(Step::Need(Want::ReadFiles(paths)));
                }
                Phase::HashLinks => {
                    if self.hash_link_indices.is_empty()
                        || (self.opts.detail == Detail::Presence && self.counts.modified > 0)
                    {
                        self.hash_link_indices.clear();
                        self.phase = Phase::ObjectsStart;
                        continue;
                    }
                    let idx_view = self.index.as_ref().ok_or_else(|| unexpected_reply(GitFile::Index))?.view();
                    let mut paths = Scratch::with_capacity(self.hash_link_indices.len());
                    for &idx in self.hash_link_indices.iter() {
                        let p = idx_view.entries.get(idx).and_then(|entry| idx_view.path_str(entry)).ok_or(GitError {
                            file: GitFile::Index, at: crate::offset(idx), kind: ErrorKind::Malformed,
                        })?;
                        paths.push(ScopedPath::new(PathScope::Worktree, p, self.alloc));
                    }
                    return Ok(Step::Need(Want::ReadLinks(paths)));
                }
                Phase::ObjectsStart => {
                    if let Some(want) = self.drive_objects_phase()? {
                        return Ok(Step::Need(want));
                    }
                    self.phase = Phase::Finish;
                }
                Phase::ObjectsReadLoose => return Ok(Step::Need(self.loose_files())),
                Phase::ObjectsListPacks => {
                    let mut dirs = Scratch::with_capacity(1);
                    dirs.push(ScopedPath::new(PathScope::CommonDir, "objects/pack", self.alloc));
                    return Ok(Step::Need(Want::ListDirs(dirs)));
                }
                Phase::ObjectsReadPackIdx => {
                    let mut paths = Scratch::with_capacity(self.pack_oids.len());
                    for oid in self.pack_oids.iter() {
                        let hex = oid.hex();
                        let mut idx_p = guard(cap::String::from_str("objects/pack/pack-"), alloc);
                        for &byte in hex.iter() { idx_p.0.push(char::from(byte)); }
                        idx_p.0.push_str(".idx");
                        paths.push(ScopedPath { scope: PathScope::CommonDir, path: Text::from_guard(idx_p) });
                    }
                    return Ok(Step::Need(Want::ReadWithStat(paths)));
                }
                Phase::ObjectsReadPackRanges => {
                    let mut reads = Scratch::new();
                    let mut remaining = MAX_PACK.most_object;
                    self.pack_range_map.clear();
                    for pending in self.pending_pack_objs.iter() {
                        let pack_oid = *self.pack_oids.get(pending.pack_idx).ok_or_else(|| unexpected_reply(GitFile::Worktree))?;
                        let pack_end = self.pack_sizes.get(pending.pack_idx).ok_or_else(|| unexpected_reply(GitFile::Worktree))?.saturating_sub(20);
                        let offsets = self.pack_offsets.get(pending.pack_idx).ok_or_else(|| unexpected_reply(GitFile::Worktree))?;
                        let pos = offsets.partition_point(|row| row.0 < pending.offset);
                        let row = offsets.get(pos).filter(|row| row.0 == pending.offset)
                            .ok_or(GitError {
                                file: GitFile::PackIndex(pack_oid),
                                at: pending.offset,
                                kind: ErrorKind::Malformed,
                            })?;
                        let end = offsets.get(pos + 1).map_or(pack_end, |row| row.0);
                        let len = end.checked_sub(pending.offset).ok_or(GitError {
                            file: GitFile::PackIndex(pack_oid), at: pending.offset, kind: ErrorKind::Malformed,
                        })?;
                        if len > crate::Limits::SHIPPED.most_object_bytes * 2 || len > remaining {
                            return Err(GitError {
                                file: GitFile::PackData(pack_oid), at: pending.offset, kind: ErrorKind::BudgetExceeded,
                            });
                        }
                        remaining -= len;
                        let hex = pack_oid.hex();
                        let mut p = guard(cap::String::from_str("objects/pack/pack-"), alloc);
                        for &byte in hex.iter() { p.0.push(char::from(byte)); }
                        p.0.push_str(".pack");
                        reads.push(RangeRead {
                            scope: PathScope::CommonDir,
                            path: Text::from_guard(p),
                            offset: pending.offset,
                            len,
                        });
                        self.pack_range_map.push((len, row.1));
                    }
                    if reads.is_empty() {
                        self.phase = Phase::ObjectsStart;
                        continue;
                    }
                    return Ok(Step::Need(Want::ReadRanges(reads)));
                }
                Phase::Finish => {
                    self.phase = Phase::Done;
                    return Ok(Step::Done(self.build_result()));
                }
                Phase::Done => {
                    return Err(unexpected_reply(GitFile::Worktree));
                }
            }
        }
    }

    /// Feed the driver's reply matching the last [`Want`] returned by [`StatusMachine::poll`].
    pub fn feed(&mut self, got: Got<'a>) -> Result<(), GitError> {
        let alloc = self.alloc;
        with alloc = alloc {
            self.feed_with_alloc(got)
        }
    }

    fn feed_with_alloc(&mut self, got: Got<'a>) -> Result<(), GitError> using alloc: Alloc<'a> {
        match (self.phase, got) {
            (Phase::Boot, Got::Files(mut files)) => {
                let want_len = if self.worktree_kind == WorktreeKind::Bare { 17 } else { 18 };
                if files.len() != want_len {
                    return Err(unexpected_reply(GitFile::Head));
                }
                self.packed_refs_raw = files.get_mut(2).ok_or_else(|| unexpected_reply(GitFile::Head))?.take();
                let file = |i: usize| files.get(i).and_then(Option::as_ref).map(|bytes| bytes.as_slice());

                let state_files = StateFiles {
                    rebase_merge_msgnum: file(6),
                    rebase_merge_end: file(7),
                    rebase_merge_interactive: file(8).is_some(),
                    rebase_apply_rebasing: file(9).is_some(),
                    rebase_apply_applying: file(10).is_some(),
                    rebase_apply_next: file(11),
                    rebase_apply_last: file(12),
                    merge_head: file(13).is_some(),
                    cherry_pick_head: file(14).is_some(),
                    revert_head: file(15).is_some(),
                    bisect_log: file(16).is_some(),
                };
                self.repo_state = detect_repo_state(&state_files)?;

                let root_gitignore = file(17);
                if let Some(excl) = file(4) {
                    self.ignores.set_info_exclude(excl, self.plant);
                }
                if let Some(root_ig) = root_gitignore {
                    self.ignores.add_folder_gitignore("", root_ig, self.plant);
                }
                if let Some(stash) = file(3) {
                    self.counts.stashed = count_stashes(stash);
                }

                // Parse HEAD.
                let head_bytes = file(0).ok_or(GitError {
                    file: GitFile::Head,
                    at: 0,
                    kind: ErrorKind::Missing,
                })?;
                match parse_head(head_bytes)? {
                    HeadFile::Symbolic(ref_name) => {
                        let branch = ref_name.strip_prefix("refs/heads/").unwrap_or(ref_name);
                        self.branch_name = Some(guard(cap::String::from_str(branch), alloc));
                        self.head_sym_ref = Some(guard(cap::String::from_str(ref_name), alloc));
                    }
                    HeadFile::Detached(oid) => {
                        self.head_oid = Some(oid);
                    }
                }

                // Parse `.git/config`.
                if let Some(cfg_bytes) = file(1) {
                    let branch = self.branch_name.as_ref().map(|name| name.0.as_str());
                    self.config = parse_config(cfg_bytes, branch, self.alloc);
                    if self.config.bare {
                        self.worktree_kind = WorktreeKind::Bare;
                    }
                }
                self.upstream_ref = self.config.upstream_ref(self.alloc);

                // Parse optional commit-graph-chain.
                if let Some(chain_bytes) = file(5) {
                    self.graph_layer_oids = parse_graph_chain(chain_bytes)?;
                }

                self.phase = Phase::ReadBinaryMeta;
                Ok(())
            }

            (Phase::ReadBinaryMeta, Got::FilesWithStat(mut items)) => {
                let cursor = usize::from(self.worktree_kind != WorktreeKind::Bare);
                let expected = &self.graph_layer_oids.0;
                if items.len() != cursor + expected.len().max(1) {
                    return Err(unexpected_reply(GitFile::CommitGraph));
                }
                // Validate the complete chain before retaining any layer. Split graph
                // positions include all preceding layers, even for the first parent.
                {
                    let mut layers = Scratch::with_capacity(expected.len().max(1));
                    for (i, item) in items.iter_mut().skip(cursor).enumerate() {
                        if let Some(bytes) = item.bytes.take() {
                            if let Some(hash) = expected.get(i) {
                                if !bytes.ends_with(&hash.0) {
                                    return Err(GitError {
                                        file: GitFile::CommitGraph,
                                        at: crate::offset(bytes.len().saturating_sub(20)),
                                        kind: ErrorKind::ChecksumMismatch,
                                    });
                                }
                            }
                            layers.push(bytes);
                        } else if !expected.is_empty() {
                            return Err(GitError {
                                file: GitFile::CommitGraph,
                                at: 0,
                                kind: ErrorKind::Missing,
                            });
                        }
                    }
                    if !layers.is_empty() {
                        self.graph = Some(OwnedCommitGraph::parse(layers)?);
                    }
                }
                if cursor != 0 {
                    let idx_data = items.first_mut().ok_or_else(|| unexpected_reply(GitFile::Index))?;
                    if let Some(bytes) = idx_data.bytes.take() {
                        self.index = Some(OwnedIndex::parse(bytes, self.opts.limits, self.plant)?);
                    }
                    if let Some(st) = idx_data.stat {
                        self.index_mtime = (st.mtime_sec, st.mtime_nsec);
                    }
                }
                self.phase = Phase::ResolveRefs;
                Ok(())
            }

            (Phase::ResolveRefs, Got::Files(files)) => {
                let expected = usize::from(self.head_sym_ref.is_some())
                    + usize::from(self.upstream_oid.is_none() && self.upstream_ref.is_some());
                if files.len() != expected {
                    return Err(unexpected_reply(GitFile::Ref));
                }
                let mut idx = 0usize;
                let mut follow_again = false;

                if let Some(sym) = self.head_sym_ref.take() {
                    let loose = files.get(idx).and_then(|o| o.as_deref());
                    idx += 1;
                    if let Some(bytes) = loose {
                        match parse_loose_ref(bytes)? {
                            HeadFile::Detached(oid) => self.head_oid = Some(oid),
                            HeadFile::Symbolic(next) => {
                                self.ref_follow_depth = self.ref_follow_depth.saturating_add(1);
                                if self.ref_follow_depth > 8 {
                                    return Err(GitError {
                                        file: GitFile::Ref,
                                        at: 0,
                                        kind: ErrorKind::RefCycle,
                                    });
                                }
                                self.head_sym_ref = Some(guard(cap::String::from_str(next), alloc));
                                follow_again = true;
                            }
                        }
                    } else if let Some(packed) = &self.packed_refs_raw {
                        self.head_oid = lookup_packed_ref(packed, sym.0.as_str());
                    }
                }

                if let (None, Some(up), Some(file)) = (self.upstream_oid, &self.upstream_ref, files.get(idx)) {
                    let loose = file.as_deref();
                    if let Some(bytes) = loose {
                        if let HeadFile::Detached(oid) = parse_loose_ref(bytes)? {
                            self.upstream_oid = Some(oid);
                        }
                    } else if let Some(packed) = &self.packed_refs_raw {
                        self.upstream_oid = lookup_packed_ref(packed, up.ref_path.0.as_str());
                    }
                }

                if !follow_again {
                    self.phase = Phase::ScanTags;
                }
                Ok(())
            }

            (Phase::WalkDirs, Got::Dirs(mut listings)) => {
                let mut dirs = core::mem::replace(&mut self.walk_queue, Scratch::new());
                if listings.len() != dirs.len() {
                    return Err(unexpected_reply(GitFile::Worktree));
                }
                self.buffered_dirs.clear();
                self.pending_ignore_dirs.clear();

                dirs.reverse();
                for listing in listings.iter_mut() {
                    let wd = dirs.pop().ok_or_else(|| unexpected_reply(GitFile::Worktree))?;
                    let Some(entries) = listing.take() else {
                        continue;
                    };
                    // Check if a non-root directory has a `.gitignore` file to load before processing!
                    if !wd.path.0.is_empty() && entries.entries
                        .binary_search_by(|e| entries.name_bytes(e).cmp(b".gitignore"))
                        .is_ok_and(|i| entries.entries.get(i).is_some_and(|e| e.stat.kind == FileKind::File))
                    {
                        self.pending_ignore_dirs
                            .push(guard(cap::String::from_str(wd.path.0.as_str()), alloc));
                    }
                    self.buffered_dirs.push((wd, entries));
                }

                if !self.pending_ignore_dirs.is_empty() {
                    self.phase = Phase::WalkReadIgnores;
                } else {
                    self.process_buffered_dirs()?;
                    self.phase = Phase::WalkDirs;
                }
                Ok(())
            }

            (Phase::WalkReadIgnores, Got::Files(files)) => {
                if files.len() != self.pending_ignore_dirs.len() {
                    return Err(unexpected_reply(GitFile::Worktree));
                }
                for (dir, maybe_bytes) in self.pending_ignore_dirs.iter().zip(files.iter()) {
                    if let Some(bytes) = maybe_bytes {
                        self.ignores.add_folder_gitignore(dir.0.as_str(), bytes, self.plant);
                    }
                }
                self.truncated.ignore_rules_capped |= self.ignores.rules_capped;
                self.pending_ignore_dirs.clear();
                self.process_buffered_dirs()?;
                self.phase = Phase::WalkDirs;
                Ok(())
            }

            (Phase::StatRemaining, Got::Stats(stats)) => {
                if stats.len() != self.stat_pending_indices.len() {
                    return Err(unexpected_reply(GitFile::Worktree));
                }
                let owned_idx = self.index.take().ok_or_else(|| unexpected_reply(GitFile::Index))?;
                let view = owned_idx.view();
                let pending =
                    core::mem::replace(&mut self.stat_pending_indices, Scratch::new());
                for (&idx, st) in pending.iter().zip(stats.iter()) {
                    let entry = view.entries.get(idx).ok_or_else(|| unexpected_reply(GitFile::Index))?;
                    let path = view.path_bytes(entry);
                    if !matches!(st.stat.kind, FileKind::Gone | FileKind::File)
                        && path.rsplit(|&b| b == b'/').next().is_some_and(|name| {
                            !crate::git_name_allows_kind(name, false)
                        })
                    {
                        return Err(GitError {
                            file: GitFile::Worktree, at: u64::from(entry.path_start), kind: ErrorKind::Malformed,
                        });
                    }
                    self.check_tracked_stat(idx, entry, path, st.stat);
                }
                self.index = Some(owned_idx);
                self.phase = Phase::HashFiles;
                Ok(())
            }

            (Phase::HashFiles, Got::Files(files)) => {
                if files.len() != self.hash_file_indices.len() {
                    return Err(unexpected_reply(GitFile::Worktree));
                }
                let owned_idx = self.index.take().ok_or_else(|| unexpected_reply(GitFile::Index))?;
                let view = owned_idx.view();
                let indices =
                    core::mem::replace(&mut self.hash_file_indices, Scratch::new());
                let autocrlf = self.config.autocrlf;
                for (&idx, maybe_bytes) in indices.iter().zip(files.iter()) {
                    if self.opts.detail == Detail::Presence && self.counts.modified > 0 {
                        break;
                    }
                    let entry = view.entries.get(idx).ok_or_else(|| unexpected_reply(GitFile::Index))?;
                    let path_bytes = view.path_bytes(entry);
                    let Some(bytes) = maybe_bytes.as_deref() else {
                        self.counts.deleted = self.counts.deleted.saturating_add(1);
                        self.record_sample_bytes(path_bytes, ChangeKind::Deleted);
                        self.record_worktree_entry(path_bytes, FileStatus::Deleted);
                        continue;
                    };
                    let blob_oid = hash_worktree_blob(bytes, autocrlf);
                    if blob_oid != entry.oid {
                        self.counts.modified = self.counts.modified.saturating_add(1);
                        self.record_sample_bytes(path_bytes, ChangeKind::Modified);
                        self.record_worktree_entry(path_bytes, FileStatus::Modified);
                    }
                }
                self.index = Some(owned_idx);
                self.phase = Phase::HashLinks;
                Ok(())
            }

            (Phase::HashLinks, Got::Links(links)) => {
                if links.len() != self.hash_link_indices.len() {
                    return Err(unexpected_reply(GitFile::Worktree));
                }
                let owned_idx = self.index.take().ok_or_else(|| unexpected_reply(GitFile::Index))?;
                let view = owned_idx.view();
                let indices =
                    core::mem::replace(&mut self.hash_link_indices, Scratch::new());
                for (&idx, maybe_target) in indices.iter().zip(links.iter()) {
                    if self.opts.detail == Detail::Presence && self.counts.modified > 0 {
                        break;
                    }
                    let entry = view.entries.get(idx).ok_or_else(|| unexpected_reply(GitFile::Index))?;
                    let path_bytes = view.path_bytes(entry);
                    let Some(target) = maybe_target.as_deref() else {
                        self.counts.typechanged = self.counts.typechanged.saturating_add(1);
                        self.record_sample_bytes(path_bytes, ChangeKind::Modified);
                        self.record_worktree_entry(path_bytes, FileStatus::TypeChanged);
                        continue;
                    };
                    let depth = path_bytes.iter().filter(|&&b| b == b'/').count();
                    if !crate::valid_symlink_target(target, depth) {
                        return Err(GitError {
                            file: GitFile::Worktree, at: u64::from(entry.path_start), kind: ErrorKind::Malformed,
                        });
                    }
                    if oid_of(ObjectKind::Blob, target) != entry.oid {
                        self.counts.modified = self.counts.modified.saturating_add(1);
                        self.record_sample_bytes(path_bytes, ChangeKind::Modified);
                        self.record_worktree_entry(path_bytes, FileStatus::Modified);
                    }
                }
                self.index = Some(owned_idx);
                self.phase = Phase::ObjectsStart;
                Ok(())
            }

            (Phase::ObjectsReadLoose, Got::Files(files)) => {
                if files.len() != self.fetching_oids.len() {
                    return Err(unexpected_reply(GitFile::Worktree));
                }
                let mut still_missing = Scratch::new();
                let oids = core::mem::replace(&mut self.fetching_oids, Scratch::new());
                let mut whole = StoreVec::new_in(self.alloc);
                for (&oid, maybe_bytes) in oids.iter().zip(files.iter()) {
                    if let Some(compressed) = maybe_bytes.as_deref() {
                        whole.clear();
                        let (kind, body_start) = store::loose(
                            compressed,
                            &oid,
                            self.opts.limits.most_object_bytes,
                            self.alloc,
                            &mut whole,
                        )
                        .map_err(|(at, why)| GitError {
                            file: GitFile::LooseObject(oid),
                            at,
                            kind: ErrorKind::ObjectStore(why),
                        })?;
                        let body = guard(cap::Vec::from_slice(whole.get(body_start..)
                            .ok_or_else(|| unexpected_reply(GitFile::LooseObject(oid)))?), alloc);
                        self.objects.0.insert(oid, (kind, body));
                    } else {
                        still_missing.push(oid);
                    }
                }
                self.fetching_oids = still_missing;
                if self.fetching_oids.is_empty() {
                    self.phase = Phase::ObjectsStart;
                } else if !self.packs_listed {
                    self.phase = Phase::ObjectsListPacks;
                } else {
                    self.locate_in_packs()?;
                }
                Ok(())
            }

            (Phase::ObjectsListPacks, Got::Dirs(dirs)) => {
                if dirs.len() != 1 {
                    return Err(unexpected_reply(GitFile::Worktree));
                }
                self.packs_listed = true;
                let mut pack_sizes_map =
                    guard(Map::with_capacity_and_hasher(16, BuildKeyHasher::default()), alloc);
                if let Some(Some(listing)) = dirs.first() {
                    for entry in listing.entries.iter() {
                        let name = listing.name_str(entry);
                        if let Some(oid) = name.strip_prefix("pack-")
                            .and_then(|s| s.strip_suffix(".pack"))
                            .and_then(|hex| Oid::parse_hex(hex.as_bytes()))
                        {
                            if entry.stat.kind != FileKind::File {
                                return Err(GitError { file: GitFile::PackData(oid), at: 0, kind: ErrorKind::Malformed });
                            }
                            if pack_sizes_map.0.len() >= self.opts.limits.most_packs {
                                return Err(GitError { file: GitFile::PackData(oid), at: 0, kind: ErrorKind::BudgetExceeded });
                            }
                            pack_sizes_map.0.insert(oid, entry.stat.size);
                        }
                    }
                    for entry in listing.entries.iter() {
                        let name = listing.name_str(entry);
                        let Some(oid) = name.strip_prefix("pack-")
                            .and_then(|s| s.strip_suffix(".idx"))
                            .and_then(|hex| Oid::parse_hex(hex.as_bytes()))
                        else { continue };
                        if let Some(&pack_size) = pack_sizes_map.0.get(&oid) {
                            if entry.stat.kind != FileKind::File {
                                return Err(GitError { file: GitFile::PackIndex(oid), at: 0, kind: ErrorKind::Malformed });
                            }
                            if self.pack_oids.len() >= self.opts.limits.most_packs {
                                break;
                            }
                            self.pack_oids.push(oid);
                            self.pack_sizes.push(pack_size);
                        }
                    }
                }
                if self.pack_oids.is_empty() {
                    let &missing = self.fetching_oids.first().ok_or_else(|| unexpected_reply(GitFile::Worktree))?;
                    return Err(GitError {
                        file: GitFile::LooseObject(missing),
                        at: 0,
                        kind: ErrorKind::ObjectMissing(missing),
                    });
                }
                self.phase = Phase::ObjectsReadPackIdx;
                Ok(())
            }

            (Phase::ObjectsReadPackIdx, Got::FilesWithStat(mut items)) => {
                if items.len() != self.pack_oids.len() {
                    return Err(unexpected_reply(GitFile::Worktree));
                }
                self.pack_idx_bytes.clear();
                self.pack_offsets.clear();
                for (i, item) in items.iter_mut().enumerate() {
                    let pack_oid = *self.pack_oids.get(i).ok_or_else(|| unexpected_reply(GitFile::Worktree))?;
                    let bytes = item.bytes.take().ok_or(GitError {
                        file: GitFile::PackIndex(pack_oid),
                        at: 0,
                        kind: ErrorKind::Missing,
                    })?;
                    let error = |(at, why)| GitError {
                        file: GitFile::PackIndex(pack_oid),
                        at,
                        kind: ErrorKind::ObjectStore(why),
                    };
                    let idx = Idx::parse(&bytes, MAX_PACK.most_objects).map_err(error)?;
                    idx.verify_checksum().map_err(error)?;
                    idx.verify_ordering().map_err(error)?;
                    // Both index versions end in the pack digest followed by the index digest.
                    let digest = bytes.len().checked_sub(40)
                        .ok_or_else(|| unexpected_reply(GitFile::PackIndex(pack_oid)))?;
                    if bytes.get(digest..digest + 20) != Some(pack_oid.0.as_slice()) {
                        return Err(GitError {
                            file: GitFile::PackIndex(pack_oid),
                            at: crate::offset(digest),
                            kind: ErrorKind::ChecksumMismatch,
                        });
                    }
                    let end = self.pack_sizes.get(i).ok_or_else(|| unexpected_reply(GitFile::Worktree))?.saturating_sub(20);
                    let mut offsets = Scratch::with_capacity(crate::index32(idx.len()).min(bytes.len() / 20));
                    for row in 0..idx.len() {
                        offsets.push((idx.offset(row, end).map_err(error)?, row));
                    }
                    offsets.sort_unstable();
                    for pair in offsets.windows(2) {
                        if let [left, right] = pair {
                            if left.0 == right.0 {
                                return Err(error((right.0, store::StoreWhy::IdxOffset { entry: right.1 })));
                            }
                        }
                    }
                    self.pack_offsets.push(offsets);
                    self.pack_idx_bytes.push(bytes);
                }
                self.locate_in_packs()?;
                Ok(())
            }

            (Phase::ObjectsReadPackRanges, Got::Ranges(ranges)) => {
                if ranges.len() != self.pack_range_map.len() || ranges.len() != self.pending_pack_objs.len() {
                    return Err(unexpected_reply(GitFile::Worktree));
                }
                self.process_pack_ranges(&ranges)?;
                Ok(())
            }

            (Phase::Boot | Phase::ReadBinaryMeta | Phase::ResolveRefs | Phase::ScanTags
                | Phase::WorktreeStart | Phase::WalkDirs | Phase::WalkReadIgnores | Phase::StatRemaining
                | Phase::HashFiles | Phase::HashLinks | Phase::ObjectsStart | Phase::ObjectsReadLoose
                | Phase::ObjectsListPacks | Phase::ObjectsReadPackIdx | Phase::ObjectsReadPackRanges
                | Phase::Finish | Phase::Done, Got::Files(_) | Got::FilesWithStat(_) | Got::Dirs(_) | Got::Stats(_)
                | Got::Links(_) | Got::Ranges(_)) => Err(unexpected_reply(GitFile::Worktree)),
        }
    }

    // -----------------------------------------------------------------------
    // Worktree & tracked file helpers
    // -----------------------------------------------------------------------

    fn queue_unverified_stats(&mut self, parsed: IndexView<'_>) -> Result<(), GitError> using alloc: Alloc<'a> {
        self.stat_pending_indices.clear();
        if parsed.entries.len() != self.verified_entries.len() {
            return Err(unexpected_reply(GitFile::Index));
        }
        for (i, (entry, verified)) in parsed.entries.iter().zip(self.verified_entries.iter_mut()).enumerate() {
            if entry.assume_valid || entry.skip_worktree || entry.is_sparse_dir() || entry.is_gitlink() {
                *verified = true;
            } else if !*verified {
                self.stat_pending_indices.push(i);
            }
        }
        Ok(())
    }

    fn prepare_remaining_stats(&mut self) -> Result<(), GitError> using alloc: Alloc<'a> {
        let Some(owned) = self.index.take() else {
            return Ok(());
        };
        self.queue_unverified_stats(owned.view())?;
        self.index = Some(owned);
        Ok(())
    }

    fn process_buffered_dirs(&mut self) -> Result<(), GitError> using alloc: Alloc<'a> {
        let buffered = core::mem::replace(&mut self.buffered_dirs, Scratch::new());
        let prequeued = core::mem::replace(&mut self.tracked_dirs_prequeued, false);
        let owned_opt = self.index.take();
        let parsed = owned_opt.as_ref().map(OwnedIndex::view);

        // When `prequeued`, `buffered` is in exact top-down pre-order (every parent precedes its
        // descendants). Track the current ignored ancestor path and any non-dir (e.g. symlink)
        // ancestor that replaced a tracked directory so descendants never produce spurious entries.
        let mut ignored_path: Option<&str> = None;
        let mut non_dir_prefixes: Scratch<'_, Guarded<'_, cap::String>> = Scratch::new();

        for (wd, listing) in buffered.iter() {
            if let Some(id) = wd.collapse_group {
                if *self.collapse_found.get(id).ok_or_else(|| unexpected_reply(GitFile::Worktree))? {
                    continue;
                }
            }

            if prequeued && !non_dir_prefixes.is_empty() {
                let path = wd.path.0.as_str();
                if non_dir_prefixes.iter().any(|p| {
                    let ps = p.0.as_str();
                    path == ps
                        || (path.len() > ps.len()
                            && path.starts_with(ps)
                            && path.as_bytes().get(ps.len()) == Some(&b'/'))
                }) {
                    continue;
                }
            }

            let dir_is_ignored = if prequeued && !wd.path.0.is_empty() {
                let under_ignored = ignored_path.is_some_and(|anc| {
                    wd.path.0.len() > anc.len()
                        && wd.path.0.as_str().starts_with(anc)
                        && wd.path.0.as_bytes().get(anc.len()) == Some(&b'/')
                });
                if under_ignored {
                    true
                } else if self.ignores.is_ignored(wd.path.0.as_str(), true) {
                    ignored_path = Some(wd.path.0.as_str());
                    true
                } else {
                    ignored_path = None;
                    false
                }
            } else {
                false
            };

            let prefix_len = if wd.path.0.is_empty() { 0 } else { wd.path.0.len() + 1 };
            let idx_slice = match parsed {
                Some(idx) => idx.entries.get(wd.index_start..wd.index_end).ok_or_else(|| unexpected_reply(GitFile::Index))?,
                None => &[],
            };

            for entry in listing.entries.iter() {
                self.worktree_entries_seen = self.worktree_entries_seen.saturating_add(1);
                if self.worktree_entries_seen > self.opts.limits.most_worktree_entries {
                    self.truncated.untracked_capped = true;
                    self.index = owned_opt;
                    return Ok(());
                }

                let name_bytes = listing.name_bytes(entry);
                if name_bytes.eq_ignore_ascii_case(b".git") || name_bytes.eq_ignore_ascii_case(b".bgit") {
                    continue;
                }
                if !crate::valid_worktree_component(name_bytes)
                    || !crate::git_name_allows_kind(name_bytes, entry.stat.kind == FileKind::File)
                    || prefix_len + name_bytes.len() > crate::MAX_PATH_BYTES
                    || usize::from(wd.depth) >= crate::MAX_PATH_DEPTH
                    || core::str::from_utf8(name_bytes).is_err()
                {
                    return Err(GitError {
                        file: GitFile::Worktree,
                        at: u64::from(entry.name_start),
                        kind: ErrorKind::Malformed,
                    });
                }

                // Search only the local suffix within this directory's index range.
                let tracked = parsed.and_then(|idx| {
                    match idx_slice.binary_search_by(|ie| idx.path_bytes(ie).get(prefix_len..).cmp(&Some(name_bytes))) {
                        Ok(pos) => Some((idx, pos)),
                        Err(_) => None,
                    }
                });
                if let Some((idx, rel_pos)) = tracked {
                    let idx_pos = wd.index_start + rel_pos;
                    *self.verified_entries.get_mut(idx_pos).ok_or_else(|| unexpected_reply(GitFile::Index))? = true;
                    let idx_entry = idx.entries.get(idx_pos).ok_or_else(|| unexpected_reply(GitFile::Index))?;
                    if !idx_entry.assume_valid
                        && !idx_entry.skip_worktree
                        && !idx_entry.is_sparse_dir()
                        && !idx_entry.is_gitlink()
                    {
                        let path_bytes = idx.path_bytes(idx_entry);
                        self.check_tracked_stat(idx_pos, idx_entry, path_bytes, entry.stat);
                    }
                    continue;
                }

                let name = listing.name_str(entry);
                let is_dir = entry.stat.kind == FileKind::Dir;
                let presence_untracked_done =
                    self.opts.detail == Detail::Presence && self.counts.untracked > 0;

                // Build child path in reusable scratch buffer (ZERO allocation unless queued!).
                self.child_scratch.0.clear();
                if !wd.path.0.is_empty() {
                    self.child_scratch.0.push_str(wd.path.0.as_str());
                    self.child_scratch.0.push('/');
                }
                self.child_scratch.0.push_str(name);

                // Check for a tracked subtree even under a non-directory when its
                // listing may have been prequeued before seeing this entry.
                let (sub_start, sub_end) = if let Some(idx) = parsed
                    .filter(|_| (is_dir || prequeued) && !idx_slice.is_empty())
                {
                    let lo = idx_slice.partition_point(|ie| {
                        let rel = idx.path_bytes(ie).get(prefix_len..).unwrap_or_default();
                        rel.iter().copied().cmp(name_bytes.iter().copied().chain(core::iter::once(b'/')))
                            == core::cmp::Ordering::Less
                    });
                    let under_child = |ie: &IndexEntry| {
                        let rel = idx.path_bytes(ie).get(prefix_len..).unwrap_or_default();
                        rel.starts_with(name_bytes) && rel.get(name_bytes.len()) == Some(&b'/')
                    };
                    let count = if prequeued {
                        // Only need to know whether any entry is tracked.
                        if idx_slice.get(lo).is_some_and(under_child) { 1 } else { 0 }
                    } else {
                        idx_slice.get(lo..).ok_or_else(|| unexpected_reply(GitFile::Index))?.partition_point(under_child)
                    };
                    (wd.index_start + lo, wd.index_start + lo + count)
                } else {
                    (0, 0)
                };

                if is_dir {
                    if dir_is_ignored || self.ignores.is_ignored(self.child_scratch.0.as_str(), true) {
                        continue;
                    }
                    if wd.depth >= self.opts.limits.most_dir_depth {
                        self.truncated.untracked_capped = true;
                        continue;
                    }
                    if sub_start < sub_end {
                        if !prequeued {
                            self.walk_queue.push(WalkDir {
                                path: guard(cap::String::from_str(self.child_scratch.0.as_str()), alloc),
                                depth: wd.depth + 1,
                                index_start: sub_start,
                                index_end: sub_end,
                                collapse_group: None,
                            });
                        }
                        continue;
                    }
                    if presence_untracked_done {
                        continue;
                    }
                    let collapse_group = if self.opts.untracked == UntrackedMode::Normal {
                        let group = match wd.collapse_group {
                            Some(g) => g,
                            None => {
                                let g = self.collapse_found.len();
                                self.collapse_found.push(false);
                                if self.opts.detail == Detail::Full {
                                    let mut root = guard(
                                        cap::String::with_capacity(self.child_scratch.0.len() + 1),
                                        alloc,
                                    );
                                    root.0.push_str(self.child_scratch.0.as_str());
                                    root.0.push('/');
                                    self.collapse_roots.push(root);
                                }
                                g
                            }
                        };
                        Some(group)
                    } else {
                        None
                    };
                    self.walk_queue.push(WalkDir {
                        path: guard(cap::String::from_str(self.child_scratch.0.as_str()), alloc),
                        depth: wd.depth + 1,
                        index_start: 0,
                        index_end: 0,
                        collapse_group,
                    });
                } else {
                    // If a non-directory (e.g. symlink to another dir) replaced a tracked subtree,
                    // suppress any pre-queued listings beneath it so its tracked files stay Deleted.
                    if sub_start < sub_end {
                        non_dir_prefixes.push(guard(
                            cap::String::from_str(self.child_scratch.0.as_str()),
                            alloc,
                        ));
                    }
                    if dir_is_ignored {
                        continue;
                    }
                    // Skip unmerged conflicted paths (present at index stage 1..=3): never untracked.
                    if parsed.is_some_and(|idx| idx.has_conflict(self.child_scratch.0.as_bytes())) {
                        continue;
                    }
                    if presence_untracked_done {
                        continue;
                    }
                    if self.ignores.is_ignored(self.child_scratch.0.as_str(), false) {
                        continue;
                    }
                    if let Some(group_id) = wd.collapse_group {
                        let found = self.collapse_found.get_mut(group_id).ok_or_else(|| unexpected_reply(GitFile::Worktree))?;
                        if !*found {
                            *found = true;
                            self.counts.untracked = self.counts.untracked.saturating_add(1);
                            self.record_child_scratch(ChangeKind::Untracked);
                            if let Some(root) = self.collapse_roots.get(group_id)
                                .filter(|_| self.opts.detail == Detail::Full)
                            {
                                self.entries.push(StatusEntry {
                                    path: Text::new(root.0.as_str()),
                                    index: FileStatus::Untracked,
                                    worktree: FileStatus::Untracked,
                                    unmerged: false,
                                });
                            }
                        }
                        break;
                    } else {
                        self.counts.untracked = self.counts.untracked.saturating_add(1);
                        self.record_child_scratch(ChangeKind::Untracked);
                        if self.opts.detail == Detail::Full && !self.child_scratch.0.is_empty() {
                            self.entries.push(StatusEntry {
                                path: Text::new(self.child_scratch.0.as_str()),
                                index: FileStatus::Untracked,
                                worktree: FileStatus::Untracked,
                                unmerged: false,
                            });
                        }
                    }
                }
            }

            // Detect direct tracked files deleted from this listed directory without any `lstat`!
            if let (None, Some(idx)) = (wd.collapse_group, parsed) {
                let mut i = wd.index_start;
                while i < wd.index_end {
                    let entry = idx.entries.get(i).ok_or_else(|| unexpected_reply(GitFile::Index))?;
                    let rel = idx.path_bytes(entry).get(prefix_len..).ok_or_else(|| unexpected_reply(GitFile::Index))?;
                    if let Some(slash) = memchr(b'/', rel) {
                        let sub = rel.get(..slash).ok_or_else(|| unexpected_reply(GitFile::Index))?;
                        // O(log block) binary search to find end of `sub/` block instead of O(N) scan!
                        let rest = idx.entries.get(i..wd.index_end).ok_or_else(|| unexpected_reply(GitFile::Index))?;
                        let block_len = rest.partition_point(|e2| {
                            let r2 = idx.path_bytes(e2).get(prefix_len..).unwrap_or_default();
                            r2.starts_with(sub) && r2.get(slash) == Some(&b'/')
                        });
                        if !listing.has_name(sub) {
                            for k in i..i + block_len {
                                let e2 = idx.entries.get(k).ok_or_else(|| unexpected_reply(GitFile::Index))?;
                                if !*self.verified_entries.get(k).ok_or_else(|| unexpected_reply(GitFile::Index))?
                                    && !e2.assume_valid
                                    && !e2.skip_worktree
                                    && !e2.is_sparse_dir()
                                    && !e2.is_gitlink()
                                {
                                    let p2 = idx.path_bytes(e2);
                                    self.counts.deleted = self.counts.deleted.saturating_add(1);
                                    *self.verified_entries.get_mut(k).ok_or_else(|| unexpected_reply(GitFile::Index))? = true;
                                    self.record_sample_bytes(p2, ChangeKind::Deleted);
                                    self.record_worktree_entry(p2, FileStatus::Deleted);
                                }
                            }
                        }
                        i += block_len.max(1);
                    } else {
                        if !*self.verified_entries.get(i).ok_or_else(|| unexpected_reply(GitFile::Index))?
                            && !entry.assume_valid
                            && !entry.skip_worktree
                            && !entry.is_sparse_dir()
                            && !entry.is_gitlink()
                        {
                            let p = idx.path_bytes(entry);
                            self.counts.deleted = self.counts.deleted.saturating_add(1);
                            *self.verified_entries.get_mut(i).ok_or_else(|| unexpected_reply(GitFile::Index))? = true;
                            self.record_sample_bytes(p, ChangeKind::Deleted);
                            self.record_worktree_entry(p, FileStatus::Deleted);
                        }
                        i += 1;
                    }
                }
            }
        }
        self.index = owned_opt;
        Ok(())
    }

    fn record_worktree_entry(&mut self, path: &[u8], status: FileStatus) using alloc: Alloc<'a> {
        if self.opts.detail != Detail::Full || path.is_empty() {
            return;
        }
        if let Ok(s) = core::str::from_utf8(path) {
            self.entries.push(StatusEntry {
                path: Text::new(s),
                index: FileStatus::Unmodified,
                worktree: status,
                unmerged: false,
            });
        }
    }

    fn record_child_scratch(&mut self, kind: ChangeKind) using alloc: Alloc<'a> {
        if self.changed_samples.len() >= MAX_CHANGED_SAMPLES || self.child_scratch.0.is_empty() {
            return;
        }
        self.changed_samples.push(ChangedSample {
            path: Text::new(self.child_scratch.0.as_str()),
            kind,
        });
    }

    fn record_sample_bytes(&mut self, path: &[u8], kind: ChangeKind) using alloc: Alloc<'a> {
        if self.changed_samples.len() >= MAX_CHANGED_SAMPLES || path.is_empty() {
            return;
        }
        if let Ok(s) = core::str::from_utf8(path) {
            self.changed_samples.push(ChangedSample {
                path: Text::new(s),
                kind,
            });
        }
    }

    fn check_tracked_stat(
        &mut self,
        idx_pos: usize,
        entry: &IndexEntry,
        path_bytes: &[u8],
        stat: FileStat,
    ) using alloc: Alloc<'a> {
        if stat.kind == FileKind::Gone {
            self.counts.deleted = self.counts.deleted.saturating_add(1);
            self.record_sample_bytes(path_bytes, ChangeKind::Deleted);
            self.record_worktree_entry(path_bytes, FileStatus::Deleted);
            return;
        }
        if entry.intent_to_add {
            self.counts.modified = self.counts.modified.saturating_add(1);
            self.record_sample_bytes(path_bytes, ChangeKind::Modified);
            self.record_worktree_entry(path_bytes, FileStatus::Added);
            return;
        }
        let want_kind = if entry.is_symlink() {
            FileKind::Symlink
        } else if entry.is_regular() {
            FileKind::File
        } else {
            return;
        };
        if stat.kind != want_kind {
            self.counts.typechanged = self.counts.typechanged.saturating_add(1);
            self.record_sample_bytes(path_bytes, ChangeKind::Modified);
            self.record_worktree_entry(path_bytes, FileStatus::TypeChanged);
            return;
        }

        let mode_differs = self.config.filemode
            && want_kind == FileKind::File
            && stat.executable() != entry.is_executable();
        if mode_differs {
            self.counts.modified = self.counts.modified.saturating_add(1);
            self.record_sample_bytes(path_bytes, ChangeKind::Modified);
            self.record_worktree_entry(path_bytes, FileStatus::Modified);
            return;
        }

        // Hardware-floor short-circuit: when no line-ending conversion applies (`autocrlf == False`
        // or symlink), any regular file < 4 GiB whose byte length differs from its index entry
        // cannot hash to the same Git blob OID -> guaranteed modified with 0 reads & 0 SHA-1!
        let size_differs_definitively = stat.size < (1u64 << 32)
            && u64::from(entry.size) != stat.size
            && (want_kind == FileKind::Symlink || self.config.autocrlf == AutoCrlf::False);
        if size_differs_definitively {
            self.counts.modified = self.counts.modified.saturating_add(1);
            self.record_sample_bytes(path_bytes, ChangeKind::Modified);
            self.record_worktree_entry(path_bytes, FileStatus::Modified);
            return;
        }

        // Fast stat match (Git's `ce_match_stat_basic` + racy-git rule).
        let size_match = u64::from(entry.size) == (stat.size & 0xffff_ffff);
        let mtime_match = i64::from(entry.mtime_sec) == (stat.mtime_sec & 0xffff_ffff)
            && (entry.mtime_nsec == 0 || entry.mtime_nsec == stat.mtime_nsec);
        let ctime_match = i64::from(entry.ctime_sec) == (stat.ctime_sec & 0xffff_ffff)
            && (entry.ctime_nsec == 0 || entry.ctime_nsec == stat.ctime_nsec);
        let ino_match = entry.ino == 0 || u64::from(entry.ino) == (stat.ino & 0xffff_ffff);

        // Nanosecond-precision racy-git check: when both the index entry and `.git/index` carry
        // sub-second timestamps (APFS, ext4, xfs, btrfs), compare `(sec, nsec)` so files written
        // milliseconds before `.git/index` during `git merge`/`checkout` don't trigger spurious
        // SHA-1 re-hashing; fall back to whole-second conservatism on coarse filesystems.
        let racy = !self.plant.has(GitStatusPlant::SkipRacyHashCheck)
            && self.index_mtime.0 > 0
            && if entry.mtime_nsec > 0 && self.index_mtime.1 > 0 {
                (i64::from(entry.mtime_sec), entry.mtime_nsec) >= self.index_mtime
            } else {
                i64::from(entry.mtime_sec) >= self.index_mtime.0
            };

        if size_match && mtime_match && ctime_match && ino_match && !racy {
            return;
        }

        if want_kind == FileKind::Symlink {
            self.hash_link_indices.push(idx_pos);
        } else {
            self.hash_file_indices.push(idx_pos);
        }
    }

    // -----------------------------------------------------------------------
    // Object store / staged diff / ahead-behind orchestration
    // -----------------------------------------------------------------------

    fn drive_objects_phase(&mut self) -> Result<Option<Want<'a>>, GitError> using alloc: Alloc<'a> {
        let mut needed = Scratch::new();
        let mut requested = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);

        // 1. Resolve HEAD's root tree OID (for staged diff).
        if self.worktree_kind != WorktreeKind::Bare && self.staged_diff.is_none() {
            if let Some(head_oid) = self.head_oid {
                if self.head_tree_oid.is_none() {
                    // Try commit-graph first (O(log N), 0 object reads!).
                    self.head_tree_oid = self.graph.as_ref().map(OwnedCommitGraph::view)
                        .and_then(|cg| cg.lookup(&head_oid).map(|gc| gc.tree));
                    // Else check already-fetched commit object.
                    if self.head_tree_oid.is_none() {
                        if let Some((kind, body)) = self.objects.0.get(&head_oid) {
                            if *kind != ObjectKind::Commit {
                                return Err(GitError {
                                    file: GitFile::CommitObject(head_oid),
                                    at: 0,
                                    kind: ErrorKind::WrongObjectKind {
                                        want: ObjectKind::Commit,
                                        got: *kind,
                                    },
                                });
                            }
                            let commit = crate::objects::parse_commit(head_oid, &body.0)?;
                            self.head_tree_oid = Some(commit.tree);
                        } else if requested.0.insert(head_oid) {
                            needed.push(head_oid);
                        }
                    }
                }
                if let Some(head_tree) = self.head_tree_oid {
                    if let Some(owned) = &self.index {
                        self.staged_diff = Some(StagedDiff::start(
                            Some(head_tree),
                            owned.view(),
                            self.opts.detail,
                            self.opts.limits,
                            self.alloc,
                            self.plant,
                        ));
                    }
                }
            } else if let Some(owned) = &self.index {
                // Unborn HEAD: staged_added = stage-0 entries.
                self.staged_diff = Some(StagedDiff::start(
                    None,
                    owned.view(),
                    self.opts.detail,
                    self.opts.limits,
                    self.alloc,
                    self.plant,
                ));
            }
        }

        // 2. Step staged diff (cache-tree pruned!).
        if let Some(diff) = self.staged_diff.as_mut() {
            loop {
                if diff.is_done() {
                    let sc = diff.counts;
                    self.counts.staged_added = sc.added;
                    self.counts.staged_modified = sc.modified;
                    self.counts.staged_deleted = sc.deleted;
                    self.counts.staged_typechanged = sc.typechanged;
                    if self.opts.detail == Detail::Full && !self.staged_entries_drained {
                        self.staged_entries_drained = true;
                        diff.staged_entries.0.reverse();
                        while let Some((path, st)) = diff.staged_entries.0.pop() {
                            self.entries.push(StatusEntry {
                                path: Text::from_guard(path),
                                index: st,
                                worktree: FileStatus::Unmodified,
                                unmerged: false,
                            });
                        }
                    }
                    break;
                }
                diff.append_missing_trees(
                    &mut needed,
                    &mut requested.0,
                    |oid| self.objects.0.contains_key(oid),
                )?;
                if !needed.is_empty() {
                    break;
                }
                let owned = self.index.as_ref().ok_or_else(|| unexpected_reply(GitFile::Index))?;
                let objects = &self.objects.0;
                diff.step(owned.view(), |oid| {
                    objects.get(&oid).and_then(|(k, b)| (*k == ObjectKind::Tree).then_some(b.0.as_slice()))
                })?;
            }
        }

        // 3. Step ahead/behind divergence walker!
        if self.opts.ahead_behind == AheadBehindMode::Enabled && self.upstream_ref.is_some() {
            match (self.head_oid, self.upstream_oid) {
                (None, Some(_) | None) => self.divergence = Divergence::Unborn,
                (Some(_), None) => self.divergence = Divergence::UpstreamMissing,
                (Some(head), Some(upstream)) => {
                    if self.ahead_behind.is_none() {
                        self.ahead_behind = Some(AheadBehindWalker::new(
                            head,
                            upstream,
                            self.opts.limits,
                            self.alloc,
                        ));
                    }
                    // Supply any newly fetched commit objects.
                    let mut walker = self.ahead_behind.take().ok_or_else(|| unexpected_reply(GitFile::CommitObject(head)))?;
                    let missing_prev = guard(cap::Vec::from_slice(walker.missing_commits()), alloc);
                    for oid in missing_prev.0.iter() {
                        if let Some((kind, body)) = self.objects.0.get(oid) {
                            if *kind != ObjectKind::Commit {
                                self.ahead_behind = Some(walker);
                                return Err(GitError {
                                    file: GitFile::CommitObject(*oid),
                                    at: 0,
                                    kind: ErrorKind::WrongObjectKind {
                                        want: ObjectKind::Commit,
                                        got: *kind,
                                    },
                                });
                            }
                            let commit = crate::objects::parse_commit(*oid, &body.0)?;
                            walker.supply_commit(*oid, CommitInfo::from_raw_commit(&commit));
                        }
                    }

                    let cg = self.graph.as_ref().map(OwnedCommitGraph::view);
                    let step = walker.advance(cg.as_ref(), self.plant);
                    match step {
                        WalkStep::Done(div) => {
                            if matches!(div, Divergence::Capped { .. }) {
                                self.truncated.commits_capped = true;
                            }
                            self.divergence = div;
                        }
                        WalkStep::NeedCommits => {
                            for &oid in walker.missing_commits() {
                                if requested.0.insert(oid) {
                                    needed.push(oid);
                                }
                            }
                        }
                    }
                    self.ahead_behind = Some(walker);
                }
            }
        }

        if needed.is_empty() {
            Ok(None)
        } else {
            self.fetching_oids = needed;
            self.phase = Phase::ObjectsReadLoose;
            Ok(Some(self.loose_files()))
        }
    }

    fn loose_files(&self) -> Want<'a> using alloc: Alloc<'a> {
        let mut paths = Scratch::with_capacity(self.fetching_oids.len());
        for oid in self.fetching_oids.iter() {
            let hex = oid.hex();
            let mut p = guard(cap::String::from_str("objects/"), alloc);
            for (i, byte) in hex.iter().enumerate() {
                if i == 2 { p.0.push('/'); }
                p.0.push(char::from(*byte));
            }
            paths.push(ScopedPath { scope: PathScope::CommonDir, path: Text::from_guard(p) });
        }
        Want::ReadFiles(paths)
    }

    fn pack_location(&self, oid: &Oid) -> Result<Option<(usize, u64)>, GitError> {
        for (p_idx, idx_raw) in self.pack_idx_bytes.iter().enumerate() {
            let file = GitFile::PackIndex(*self.pack_oids.get(p_idx).ok_or_else(|| unexpected_reply(GitFile::Worktree))?);
            let error = |(at, why)| GitError { file, at, kind: ErrorKind::ObjectStore(why) };
            let idx = Idx::parse(idx_raw, MAX_PACK.most_objects).map_err(error)?;
            if let Ok(pos) = idx.search(oid) {
                let end = self.pack_sizes.get(p_idx).ok_or_else(|| unexpected_reply(GitFile::Worktree))?.saturating_sub(20);
                return Ok(Some((p_idx, idx.offset(pos, end).map_err(error)?)));
            }
        }
        Ok(None)
    }

    fn locate_in_packs(&mut self) -> Result<(), GitError> using alloc: Alloc<'a> {
        let missing = core::mem::replace(&mut self.fetching_oids, Scratch::new());
        self.pending_pack_objs.clear();

        for &oid in missing.iter() {
            let Some((pack_idx, offset)) = self.pack_location(&oid)? else {
                return Err(GitError {
                    file: GitFile::LooseObject(oid),
                    at: 0,
                    kind: ErrorKind::ObjectMissing(oid),
                });
            };
            self.pending_pack_objs.push(PendingPackObj {
                want_oid: oid,
                pack_idx,
                offset,
                deltas: Scratch::new(),
            });
        }
        self.phase = Phase::ObjectsReadPackRanges;
        Ok(())
    }

    fn process_pack_ranges(&mut self, ranges: &[RangeData<'a>]) -> Result<(), GitError>
    using alloc: Alloc<'a> {
        let mut prev = core::mem::replace(&mut self.pending_pack_objs, Scratch::new());
        let mut next_pending = Scratch::new();
        let mut buf = StoreVec::new_in(self.alloc);

        prev.reverse();
        for (range, &(len, row)) in ranges.iter().zip(self.pack_range_map.iter()) {
            let mut pending = prev.pop().ok_or_else(|| unexpected_reply(GitFile::Worktree))?;
            let pack_oid = *self.pack_oids.get(pending.pack_idx).ok_or_else(|| unexpected_reply(GitFile::Worktree))?;
            let window = range.bytes.as_deref().ok_or(GitError {
                file: GitFile::PackData(pack_oid),
                at: pending.offset,
                kind: ErrorKind::Missing,
            })?;
            if crate::offset(window.len()) != len {
                return Err(unexpected_reply(GitFile::PackData(pack_oid)));
            }
            let raw = self.pack_idx_bytes.get(pending.pack_idx).ok_or_else(|| unexpected_reply(GitFile::Worktree))?;
            let idx = Idx::parse(raw, MAX_PACK.most_objects).map_err(|(at, why)| GitError {
                file: GitFile::PackIndex(pack_oid),
                at,
                kind: ErrorKind::ObjectStore(why),
            })?;
            let expected = Oid(crate::read_array(idx.id(row))
                .ok_or_else(|| unexpected_reply(GitFile::PackIndex(pack_oid)))?);
            if raw.starts_with(b"\xfftOc") {
                // Idx::parse checked the full v2 layout and row is from the verified offset table.
                let at = 8 + 256 * 4 + u64::from(idx.len()) * 20 + u64::from(row) * 4;
                let at: usize = crate::narrow(at, unexpected_reply(GitFile::PackIndex(pack_oid)))?;
                if raw.get(at..at.saturating_add(4)) != Some(blaze_deflate::crc32(window).to_be_bytes().as_slice()) {
                    return Err(GitError {
                        file: GitFile::PackData(pack_oid),
                        at: pending.offset,
                        kind: ErrorKind::ChecksumMismatch,
                    });
                }
            }
            let head = store::entry_head(window).map_err(|why| GitError {
                file: GitFile::PackData(pack_oid),
                at: pending.offset,
                kind: ErrorKind::ObjectStore(why),
            })?;
            if !matches!(head.base, Base::Whole(_)) {
                if pending.deltas.iter().any(|frame| frame.0 == expected) {
                    return Err(GitError {
                        file: GitFile::PackData(pack_oid), at: pending.offset, kind: ErrorKind::Malformed,
                    });
                }
                if pending.deltas.len() >= self.opts.limits.most_delta_depth {
                    return Err(GitError {
                        file: GitFile::PackData(pack_oid),
                        at: pending.offset,
                        kind: match u16::try_from(self.opts.limits.most_delta_depth) {
                            Ok(most) => ErrorKind::DepthExceeded { most },
                            Err(_) => ErrorKind::BudgetExceeded,
                        },
                    });
                }
                if head.size > MAX_PACK.most_cache - self.pending_delta_bytes {
                    return Err(GitError {
                        file: GitFile::PackData(pack_oid), at: pending.offset, kind: ErrorKind::BudgetExceeded,
                    });
                }
                self.pending_delta_bytes += head.size;
            }
            buf.clear();
            store::inflate_entry(window, &head, self.opts.limits.most_object_bytes, &mut buf)
                .map_err(|why| GitError {
                    file: GitFile::PackData(pack_oid),
                    at: pending.offset,
                    kind: ErrorKind::ObjectStore(why),
                })?;
            let kind = match head.base {
                Base::Whole(kind) => {
                    if oid_of(kind, &buf) != expected {
                        return Err(GitError {
                            file: GitFile::PackData(pack_oid),
                            at: pending.offset,
                            kind: ErrorKind::ObjectStore(store::StoreWhy::Id { want: expected }),
                        });
                    }
                    kind
                }
                Base::Ofs { back } => {
                    let base_offset = pending.offset.checked_sub(back).ok_or(GitError {
                        file: GitFile::PackData(pack_oid),
                        at: pending.offset,
                        kind: ErrorKind::Malformed,
                    })?;
                    pending.deltas.push((expected, guard(cap::Vec::from_slice(&buf), alloc)));
                    pending.offset = base_offset;
                    next_pending.push(pending);
                    continue;
                }
                Base::Ref { base } => {
                    if let Some((kind, body)) = self.objects.0.get(&base) {
                        pending.deltas.push((expected, guard(cap::Vec::from_slice(&buf), alloc)));
                        buf.clear();
                        buf.extend_from_slice(&body.0);
                        *kind
                    } else {
                        let Some((base_pack, base_off)) = self.pack_location(&base)? else {
                            return Err(GitError {
                                file: GitFile::PackData(pack_oid),
                                at: pending.offset,
                                kind: ErrorKind::ObjectMissing(base),
                            });
                        };
                        pending.deltas.push((expected, guard(cap::Vec::from_slice(&buf), alloc)));
                        pending.pack_idx = base_pack;
                        pending.offset = base_off;
                        next_pending.push(pending);
                        continue;
                    }
                }
            };

            let mut scratch = StoreVec::new_in(self.alloc);
            // Apply accumulated deltas in reverse (deepest base first).
            for (want, delta) in pending.deltas.iter().rev() {
                self.pending_delta_bytes -= crate::offset(delta.0.len());
                scratch.clear();
                store::apply_delta(
                    &buf,
                    delta.0.as_slice(),
                    self.opts.limits.most_object_bytes,
                    &mut scratch,
                )
                .map_err(|why| GitError {
                    file: GitFile::PackData(pack_oid),
                    at: pending.offset,
                    kind: ErrorKind::ObjectStore(why),
                })?;
                if oid_of(kind, &scratch) != *want {
                    return Err(GitError {
                        file: GitFile::PackData(pack_oid),
                        at: pending.offset,
                        kind: ErrorKind::ObjectStore(store::StoreWhy::Id { want: *want }),
                    });
                }
                core::mem::swap(&mut buf, &mut scratch);
            }
            if pending.deltas.first().map_or(expected, |frame| frame.0) != pending.want_oid {
                return Err(GitError {
                    file: GitFile::PackData(pack_oid),
                    at: pending.offset,
                    kind: ErrorKind::ObjectStore(store::StoreWhy::Id {
                        want: pending.want_oid,
                    }),
                });
            }
            let body = guard(cap::Vec::from_slice(&buf), alloc);
            self.objects.0.insert(pending.want_oid, (kind, body));
        }

        self.pending_pack_objs = next_pending;
        if self.pending_pack_objs.is_empty() {
            self.phase = Phase::ObjectsStart;
        } else {
            self.phase = Phase::ObjectsReadPackRanges;
        }
        Ok(())
    }

    fn build_result(&mut self) -> PromptStatus<'a> using alloc: Alloc<'a> {
        let head = match self.branch_name.take() {
            Some(name) => Head::Branch {
                name: Text::from_guard(name),
                oid: self.head_oid,
                short: self.head_oid.map(|o| ShortOid::from_oid(o, self.opts.short_oid_len)),
            },
            None => {
                let oid = self.head_oid.unwrap_or(Oid([0u8; 20]));
                Head::Detached { oid, short: ShortOid::from_oid(oid, self.opts.short_oid_len) }
            }
        };

        let upstream = self.upstream_ref.take().map(|up| Upstream {
            remote: Text::from_guard(up.remote),
            branch: Text::from_guard(up.branch),
            oid: self.upstream_oid,
            divergence: self.divergence,
        });

        let mut entries = core::mem::replace(&mut self.entries, Scratch::new());
        if self.opts.detail == Detail::Full {
            if let Some(owned) = &self.index {
                let view = owned.view();
                for c in view.conflicts.iter() {
                    if let Ok(s) = core::str::from_utf8(view.conflict_path_bytes(c)) {
                        let (x, y) = conflict_xy(c.stage_mask);
                        entries.push(StatusEntry {
                            path: Text::new(s),
                            index: x,
                            worktree: y,
                            unmerged: true,
                        });
                    }
                }
            }
            if entries.len() > 1 {
                entries.sort_unstable_by(|a, b| a.path.as_str().cmp(b.path.as_str()));
                // Coalesce entries sharing the exact same path (e.g. staged + unstaged edit -> MM).
                let mut merged: Scratch<'_, StatusEntry<'a>> = Scratch::with_capacity(entries.len());
                entries.reverse();
                while let Some(e) = entries.pop() {
                    if let Some(prev) = merged.last_mut().filter(|prev| prev.path == e.path) {
                        if e.unmerged {
                            prev.index = e.index;
                            prev.worktree = e.worktree;
                            prev.unmerged = true;
                        } else if !prev.unmerged {
                            if e.index != FileStatus::Unmodified
                                && e.index != FileStatus::Untracked
                            {
                                prev.index = e.index;
                            }
                            if e.worktree != FileStatus::Unmodified
                                && e.worktree != FileStatus::Untracked
                            {
                                prev.worktree = e.worktree;
                            }
                        }
                    } else {
                        merged.push(e);
                    }
                }
                entries = merged;
            }
        }

        PromptStatus {
            head,
            tag: self.tag.take().map(Text::from_guard),
            state: self.repo_state,
            upstream,
            counts: self.counts,
            worktree: self.worktree_kind,
            truncated: self.truncated,
            changed_samples: core::mem::replace(&mut self.changed_samples, Scratch::new()),
            entries,
        }
    }
}

/// Map Git index conflict stage bitmask (bit 1 = base, bit 2 = ours, bit 3 = theirs)
/// to exact Git porcelain v1 `(X, Y)` codes.
fn conflict_xy(stage_mask: u8) -> (FileStatus, FileStatus) {
    match stage_mask & 0b1110 {
        0b0010 => (FileStatus::Deleted, FileStatus::Deleted),     // DD: both deleted
        0b0100 => (FileStatus::Added, FileStatus::Unmerged),      // AU: added by us
        0b0110 => (FileStatus::Unmerged, FileStatus::Deleted),    // UD: deleted by them
        0b1000 => (FileStatus::Unmerged, FileStatus::Added),      // UA: added by them
        0b1010 => (FileStatus::Deleted, FileStatus::Unmerged),    // DU: deleted by us
        0b1100 => (FileStatus::Added, FileStatus::Added),         // AA: both added
        _ => (FileStatus::Unmerged, FileStatus::Unmerged),        // UU: both modified
    }
}

/// Hash a working-tree regular file as a Git blob, applying `core.autocrlf` CRLF-to-LF
/// conversion for non-binary files when configured.
pub fn hash_worktree_blob(bytes: &[u8], autocrlf: AutoCrlf) -> Oid using alloc: Alloc<'_> {
    if autocrlf == AutoCrlf::False || memchr(b'\r', bytes).is_none() || is_binary(bytes) {
        return oid_of(ObjectKind::Blob, bytes);
    }
    // Git hashes the normalized length before the body. Count CRLFs first
    // and stream the unchanged spans without allocating a second file.
    let len = bytes.len() - bytes.windows(2).filter(|pair| *pair == b"\r\n").count();
    let mut digits = [0u8; 20];
    let mut hash = blaze_sha1::Sha1::new();
    hash.update(b"blob ").update(format_usize_dec(len, &mut digits)).update(b"\0");
    for line in bytes.split_inclusive(|&b| b == b'\n') {
        if let Some(body) = line.strip_suffix(b"\r\n") {
            hash.update(body).update(b"\n");
        } else {
            hash.update(line);
        }
    }
    Oid(hash.finish())
}

/// Git's standard binary sniff (`buffer_is_binary`): NUL byte in the first 8000 bytes.
fn is_binary(bytes: &[u8]) -> bool {
    let probe = bytes.get(..8000).unwrap_or(bytes);
    memchr(0, probe).is_some()
}

/// Extracts every tracked directory from the lexicographically sorted `.git/index` in exact
/// top-down pre-order with each directory's contiguous `[index_start..index_end)` slice.
///
/// Pre-queuing all tracked directories lets `Want::ListDirs` saturate all CPU cores in ONE
/// parallel `getattrlistbulk` batch instead of 18+ depth-by-depth wavefront round-trips.
fn collect_tracked_dirs<'a>(
    idx: IndexView<'_>,
    prefix_len: usize,
    depth: u16,
    start: usize,
    end: usize,
    max_depth: u16,
    out: &mut cap::Vec<WalkDir<'a>>,
) -> Result<(), GitError> using alloc: Alloc<'a> {
    let path = if prefix_len == 0 {
        guard(cap::String::new(), alloc)
    } else {
        let first = idx.entries.get(start).ok_or_else(|| unexpected_reply(GitFile::Index))?;
        let dir_bytes = idx.path_bytes(first).get(..prefix_len - 1).ok_or_else(|| unexpected_reply(GitFile::Index))?;
        let Ok(s) = core::str::from_utf8(dir_bytes) else {
            return Ok(());
        };
        guard(cap::String::from_str(s), alloc)
    };
    out.push(WalkDir {
        path,
        depth,
        index_start: start,
        index_end: end,
        collapse_group: None,
    });
    if depth >= max_depth {
        return Ok(());
    }

    let mut i = start;
    while i < end {
        let entry = idx.entries.get(i).ok_or_else(|| unexpected_reply(GitFile::Index))?;
        let path = idx.path_bytes(entry);
        let rel = path.get(prefix_len..).ok_or_else(|| unexpected_reply(GitFile::Index))?;
        let Some(slash) = memchr(b'/', rel) else {
            i += 1;
            continue;
        };
        if slash == 0 {
            i += 1;
            continue;
        }
        let sub = rel.get(..slash).ok_or_else(|| unexpected_reply(GitFile::Index))?;
        let rest = idx.entries.get(i..end).ok_or_else(|| unexpected_reply(GitFile::Index))?;
        let block_len = rest.partition_point(|e2| {
            let r2 = idx.path_bytes(e2).get(prefix_len..).unwrap_or_default();
            r2.starts_with(sub) && r2.get(slash) == Some(&b'/')
        });
        let child_end = i + block_len;
        // Skip degenerate sparse-dir entries whose path ends right at the trailing `/`.
        let child_prefix = prefix_len + slash + 1;
        if child_end > i && path.len() > child_prefix {
            collect_tracked_dirs(
                idx,
                child_prefix,
                depth + 1,
                i,
                child_end,
                max_depth,
                out,
            )?;
        }
        i = child_end.max(i + 1);
    }
    Ok(())
}
