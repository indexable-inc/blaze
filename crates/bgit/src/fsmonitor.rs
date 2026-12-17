//! In-process FSEvents / kernel journal dirty-path monitor for O(dirty) `bgit status` and `bgit diff`.
//!
//! Dogfoods [`blaze_core::Native`] directly (`Effect::Journal` + `Effect::Flush` cookie barrier)
//! with `#![forbid(unsafe_code)]`:
//! - One-shot CLI invocations never start a watch (zero startup overhead).
//! - Long-lived hosts (such as `blaze-shell`) call [`ensure_watching`] once per repository; every
//!   subsequent `bgit status` and `bgit diff` flushes the kernel journal barrier (`Effect::Flush`)
//!   and touches **only** the `K` dirty paths instead of scanning the entire working tree.
//! - Linked worktrees are handled cleanly: working-tree events come from `Effect::Journal` on the
//!   worktree root, while `.git/index`, `HEAD`, active branch ref, `packed-refs`, `MERGE_HEAD`,
//!   and `.bgit/refs.bgref` are validated via lightweight metadata stamps (~10 µs).

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs, io,
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    sync::{Arc, Mutex, MutexGuard, OnceLock, TryLockError},
    time::{Duration, Instant},
};

use blaze_core::{
    Completion, Cursor, DirName, Done, Driver, Effect, Native, Tag, wait::Deadline,
};
use blaze_git::{
    ChangeKind, ChangedSample, Detail, FileStatus, Head, PromptStatus, RepoState, ShortOid,
    StatusCounts, StatusEntry, StatusOpts, Truncated, Upstream, WorktreeKind,
    guarded::{Scratch, Text},
};
use blaze_git_fetch::{Kind as ObjectKind, Oid, oid_of};
use blaze_own::Alloc;

use crate::{
    disk::worktree_target,
    error::{BgitError, FsOp, MonitorLock, fs_err},
    index_io::{WritableIndexEntry, index_path_for, load_index},
};

const MAX_WATCHED_REPOS: usize = 8;
const WATCH_TAG: Tag = Tag(1);
const START_TIMEOUT: Duration = Duration::from_secs(2);
const FLUSH_TIMEOUT: Duration = Duration::from_millis(400);
const MAX_INCREMENTAL_PATHS: usize = 64;

static REGISTRY: OnceLock<Mutex<WatchRegistry>> = OnceLock::new();

#[derive(Default)]
struct WatchRegistry {
    watches: HashMap<PathBuf, Arc<Mutex<RepoMonitor>>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct FileSig {
    mtime_sec: i64,
    mtime_nsec: i64,
    ctime_sec: i64,
    ctime_nsec: i64,
    size: u64,
    ino: u64,
}

/// Stat signature of `path`; `Ok(None)` when it does not exist (an absent `MERGE_HEAD` is a
/// state, not a failure). Any other stat failure is an error, never "absent".
fn file_sig(path: &Path) -> io::Result<Option<FileSig>> {
    if let Some(parent) = path.parent() {
        crate::check_dir(parent).map_err(io::Error::other)?;
    }
    let m = match fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(fs_err(FsOp::ReadStateFile, path)(e)),
    };
    Ok(Some(FileSig {
        mtime_sec: m.mtime(),
        mtime_nsec: m.mtime_nsec(),
        ctime_sec: m.ctime(),
        ctime_nsec: m.ctime_nsec(),
        size: m.size(),
        ino: m.ino(),
    }))
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct RepoMetaStamp {
    pub(crate) index_sig: Option<FileSig>,
    head_sig: Option<FileSig>,
    head_ref_sig: Option<FileSig>,
    packed_refs_sig: Option<FileSig>,
    logs_head_sig: Option<FileSig>,
    bgit_refs_sig: Option<FileSig>,
    merge_head_sig: Option<FileSig>,
    rebase_merge_sig: Option<FileSig>,
    rebase_apply_sig: Option<FileSig>,
    cherry_pick_sig: Option<FileSig>,
    revert_sig: Option<FileSig>,
    stash_log_sig: Option<FileSig>,
}

pub(crate) fn compute_meta_stamp(
    git_dir: &Path,
    common_dir: &Path,
    bgit_dir: Option<&Path>,
) -> io::Result<RepoMetaStamp> {
    let head_path = git_dir.join("HEAD");
    let head_sig = file_sig(&head_path)?;
    let head_text = match crate::read_bounded_text(&head_path, 64 << 10) {
        Ok(s) => Some(s),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(fs_err(FsOp::ReadStateFile, &head_path)(e)),
    };
    let head_ref = head_text
        .as_deref()
        .and_then(|s| s.trim().strip_prefix("ref:").map(|r| r.trim().to_owned()));
    // A symbolic HEAD's branch lives in the common dir, or (per-worktree refs) in the git dir.
    let head_ref_sig = match head_ref {
        Some(rel) if !crate::disk::valid_ref_name(&rel) => {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid symbolic HEAD"));
        }
        Some(rel) => match file_sig(&common_dir.join(&rel))? {
            Some(sig) => Some(sig),
            None => file_sig(&git_dir.join(&rel))?,
        },
        None => None,
    };
    let bgit_refs_sig = match bgit_dir {
        Some(b) => file_sig(&b.join("refs.bgref"))?,
        None => None,
    };
    Ok(RepoMetaStamp {
        index_sig: file_sig(&git_dir.join("index"))?,
        head_sig,
        head_ref_sig,
        packed_refs_sig: file_sig(&common_dir.join("packed-refs"))?,
        logs_head_sig: file_sig(&git_dir.join("logs/HEAD"))?,
        bgit_refs_sig,
        merge_head_sig: file_sig(&git_dir.join("MERGE_HEAD"))?,
        rebase_merge_sig: file_sig(&git_dir.join("rebase-merge"))?,
        rebase_apply_sig: file_sig(&git_dir.join("rebase-apply"))?,
        cherry_pick_sig: file_sig(&git_dir.join("CHERRY_PICK_HEAD"))?,
        revert_sig: file_sig(&git_dir.join("REVERT_HEAD"))?,
        stash_log_sig: file_sig(&common_dir.join("logs/refs/stash"))?,
    })
}

/// Owned snapshot of `PromptStatus<'a>` stored inside `RepoMonitor` across arena lifetimes.
#[derive(Clone)]
struct CachedPromptStatus {
    head: CachedHead,
    tag: Option<String>,
    state: RepoState,
    upstream: Option<CachedUpstream>,
    counts: StatusCounts,
    worktree: WorktreeKind,
    truncated: Truncated,
    changed_samples: Vec<(String, ChangeKind)>,
    entries: Vec<CachedStatusEntry>,
}

#[derive(Clone)]
enum CachedHead {
    Branch { name: String, oid: Option<Oid>, short: Option<ShortOid> },
    Detached { oid: Oid, short: ShortOid },
}

#[derive(Clone)]
struct CachedUpstream {
    remote: String,
    branch: String,
    oid: Option<Oid>,
    divergence: blaze_git::Divergence,
}

#[derive(Clone)]
struct CachedStatusEntry {
    path: String,
    index: FileStatus,
    worktree: FileStatus,
    unmerged: bool,
}

impl CachedPromptStatus {
    fn from_status(s: &PromptStatus<'_>) -> Self {
        let head = match &s.head {
            Head::Branch { name, oid, short } => {
                CachedHead::Branch { name: name.as_str().to_owned(), oid: *oid, short: *short }
            }
            Head::Detached { oid, short } => CachedHead::Detached { oid: *oid, short: *short },
        };
        let upstream = s.upstream.as_ref().map(|u| CachedUpstream {
            remote: u.remote.as_str().to_owned(),
            branch: u.branch.as_str().to_owned(),
            oid: u.oid,
            divergence: u.divergence,
        });
        let changed_samples = s
            .changed_samples
            .iter()
            .map(|c| (c.path.as_str().to_owned(), c.kind))
            .collect();
        let entries = s
            .entries
            .iter()
            .map(|e| CachedStatusEntry {
                path: e.path.as_str().to_owned(),
                index: e.index,
                worktree: e.worktree,
                unmerged: e.unmerged,
            })
            .collect();
        Self {
            head,
            tag: s.tag.as_ref().map(|t| t.as_str().to_owned()),
            state: s.state,
            upstream,
            counts: s.counts,
            worktree: s.worktree,
            truncated: s.truncated,
            changed_samples,
            entries,
        }
    }

    fn materialize<'a>(&self, want_entries: bool, alloc: Alloc<'a>) -> PromptStatus<'a> {
        let head = match &self.head {
            CachedHead::Branch { name, oid, short } => Head::Branch {
                name: Text::from_str_in(name, alloc),
                oid: *oid,
                short: *short,
            },
            CachedHead::Detached { oid, short } => Head::Detached { oid: *oid, short: *short },
        };
        let upstream = self.upstream.as_ref().map(|u| Upstream {
            remote: Text::from_str_in(&u.remote, alloc),
            branch: Text::from_str_in(&u.branch, alloc),
            oid: u.oid,
            divergence: u.divergence,
        });
        let mut changed_samples = Scratch::with_capacity_in(self.changed_samples.len(), alloc);
        for (p, k) in &self.changed_samples {
            changed_samples
                .push_in(ChangedSample { path: Text::from_str_in(p, alloc), kind: *k });
        }
        let mut entries = if want_entries {
            Scratch::with_capacity_in(self.entries.len(), alloc)
        } else {
            Scratch::new_in(alloc)
        };
        if want_entries {
            for e in &self.entries {
                entries.push_in(StatusEntry {
                    path: Text::from_str_in(&e.path, alloc),
                    index: e.index,
                    worktree: e.worktree,
                    unmerged: e.unmerged,
                });
            }
        }
        PromptStatus {
            head,
            tag: self.tag.as_deref().map(|t| Text::from_str_in(t, alloc)),
            state: self.state,
            upstream,
            counts: self.counts,
            worktree: self.worktree,
            truncated: self.truncated,
            changed_samples,
            entries,
        }
    }

    /// Recomputes counts and samples after merging the changed paths.
    fn recompute_summaries(&mut self) {
        let stashed = self.counts.stashed;
        let mut c = StatusCounts { stashed, ..StatusCounts::default() };
        self.changed_samples.clear();
        for e in &self.entries {
            if e.unmerged {
                c.conflicted = c.conflicted.saturating_add(1);
                if self.changed_samples.len() < 24 {
                    self.changed_samples.push((e.path.clone(), ChangeKind::Conflicted));
                }
                continue;
            }
            if e.index == FileStatus::Untracked && e.worktree == FileStatus::Untracked {
                c.untracked = c.untracked.saturating_add(1);
                if self.changed_samples.len() < 24 {
                    self.changed_samples.push((e.path.clone(), ChangeKind::Untracked));
                }
                continue;
            }
            match e.index {
                FileStatus::Added => c.staged_added = c.staged_added.saturating_add(1),
                FileStatus::Modified => c.staged_modified = c.staged_modified.saturating_add(1),
                FileStatus::Deleted => c.staged_deleted = c.staged_deleted.saturating_add(1),
                FileStatus::TypeChanged => c.staged_typechanged = c.staged_typechanged.saturating_add(1),
                FileStatus::Unmodified | FileStatus::Untracked | FileStatus::Unmerged => {}
            }
            let kind = match e.worktree {
                FileStatus::Modified => {
                    c.modified = c.modified.saturating_add(1);
                    ChangeKind::Modified
                }
                FileStatus::Deleted => {
                    c.deleted = c.deleted.saturating_add(1);
                    ChangeKind::Deleted
                }
                FileStatus::TypeChanged => {
                    c.typechanged = c.typechanged.saturating_add(1);
                    ChangeKind::Modified
                }
                FileStatus::Unmodified
                | FileStatus::Added
                | FileStatus::Untracked
                | FileStatus::Unmerged => {
                    if e.index == FileStatus::Unmodified {
                        continue;
                    }
                    ChangeKind::Staged
                }
            };
            if self.changed_samples.len() < 24 {
                self.changed_samples.push((e.path.clone(), kind));
            }
        }
        self.counts = c;
    }
}

struct DiffBaseline {
    index_sig: FileSig,
    known_dirty: BTreeSet<String>,
    pending_paths: BTreeSet<String>,
    needs_full: bool,
}

struct StatusBaseline {
    meta_stamp: RepoMetaStamp,
    opts: StatusOpts,
    snapshot: CachedPromptStatus,
    pending_paths: BTreeSet<String>,
    needs_full: bool,
}

struct CachedIndex {
    sig: FileSig,
    entries: BTreeMap<String, WritableIndexEntry>,
}

struct RepoMonitor {
    root: PathBuf,
    driver: Native,
    /// When the kernel driver only journals named subdirectories (Linux io_uring / Windows IOCP),
    /// the driver is rooted at `root.parent()` and watches `DirName::Named(leaf)`, so incoming
    /// journal event paths are prefixed with `leaf/` and stripped back to repo-relative paths.
    watch_leaf: Option<blaze_core::FileName>,
    next_tag: u64,
    alive: bool,
    last_used: Instant,
    generation: u64,
    cached_index: Option<CachedIndex>,
    diff_baseline: Option<DiffBaseline>,
    status_baseline: Option<StatusBaseline>,
}

/// Resolves `(driver_root, watch_dir, watch_leaf)` for kernel drivers that only journal named
/// subdirectories (Linux io_uring / Windows IOCP).
#[cfg(any(test, not(target_os = "macos")))]
fn named_watch_target(root: &Path) -> io::Result<(&Path, DirName, Option<blaze_core::FileName>)> {
    let parent = root.parent().ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidInput, "cannot watch filesystem root")
    })?;
    let leaf_str = root.file_name().and_then(|n| n.to_str()).ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidInput, "repository directory name is not valid UTF-8")
    })?;
    let dir_name = blaze_core::FileName::new(leaf_str).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "repository directory name is not a valid FileName",
        )
    })?;
    let watch_leaf = blaze_core::FileName::new(leaf_str).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "repository directory name is not a valid FileName",
        )
    })?;
    Ok((parent, DirName::Named(dir_name), Some(watch_leaf)))
}

/// Strips the watched-directory prefix when watching `DirName::Named(leaf)` under `root.parent()`.
fn strip_watch_leaf<'a>(path: &'a str, leaf: Option<&blaze_core::FileName>) -> Option<&'a str> {
    match leaf {
        Some(leaf) => path.strip_prefix(leaf.as_str())?.strip_prefix('/'),
        None => Some(path),
    }
}

impl Drop for RepoMonitor {
    fn drop(&mut self) {
        if self.alive {
            let mut effects = vec![Effect::Unwatch { tag: WATCH_TAG }];
            self.driver.submit(&mut effects);
            let mut out = Vec::new();
            let until = Deadline::at(self.driver.now() + Duration::from_millis(50));
            // Teardown: the driver closes its kernel handles when dropped right after, so a
            // late or missing Unwatch completion changes nothing.
            self.driver.poll(&mut out, until);
            self.alive = false;
        }
    }
}

impl RepoMonitor {
    fn start(root: PathBuf) -> io::Result<Self> {
        #[cfg(target_os = "macos")]
        let (driver_root, watch_dir, watch_leaf) = (root.as_path(), DirName::Root, None);

        #[cfg(not(target_os = "macos"))]
        let (driver_root, watch_dir, watch_leaf) = named_watch_target(&root)?;

        let mut driver = blaze_core::native(driver_root, 1)?;
        let mut effects =
            vec![Effect::Journal { dir: watch_dir, since: Cursor::None, tag: WATCH_TAG }];
        driver.submit(&mut effects);

        let deadline = Deadline::at(driver.now() + START_TIMEOUT);
        let mut out: Vec<Completion> = Vec::new();
        let mut caught_up = false;
        while !caught_up {
            out.clear();
            let n = driver.poll(&mut out, deadline);
            if n == 0 {
                break;
            }
            for comp in out.drain(..) {
                if comp.tag != WATCH_TAG {
                    continue;
                }
                if let Done::Journaled(batch) = comp.done {
                    caught_up |= batch.caught_up || batch.cursor != Cursor::None;
                } else if let Done::Failed(e) = comp.done {
                    return Err(io::Error::other(format!("journal watch failed: {e}")));
                }
            }
        }
        if !caught_up {
            let mut stop = vec![Effect::Unwatch { tag: WATCH_TAG }];
            driver.submit(&mut stop);
            return Err(io::Error::new(io::ErrorKind::TimedOut, "journal start timed out"));
        }

        Ok(Self {
            root,
            driver,
            watch_leaf,
            next_tag: 2,
            alive: true,
            last_used: Instant::now(),
            generation: 1,
            cached_index: None,
            diff_baseline: None,
            status_baseline: None,
        })
    }

    /// Flushes the kernel journal via [`Effect::Flush`] cookie barrier so every filesystem write
    /// issued before this call is guaranteed to have been ingested into `diff_baseline` and
    /// `status_baseline`.
    fn flush(&mut self) -> io::Result<()> {
        if !self.alive {
            return Err(io::Error::new(io::ErrorKind::BrokenPipe, "fsmonitor stopped"));
        }
        self.last_used = Instant::now();
        let flush_tag = Tag(self.next_tag);
        self.next_tag = self.next_tag.wrapping_add(1).max(2);

        let mut effects = vec![Effect::Flush { watch: WATCH_TAG, tag: flush_tag }];
        self.driver.submit(&mut effects);

        let deadline = Deadline::at(self.driver.now() + FLUSH_TIMEOUT);
        let mut out: Vec<Completion> = Vec::new();
        let mut flushed = false;
        while !flushed {
            out.clear();
            let n = self.driver.poll(&mut out, deadline);
            if n == 0 {
                break;
            }
            for comp in out.drain(..) {
                if comp.tag == WATCH_TAG {
                    if let Done::Journaled(batch) = comp.done {
                        self.ingest_batch(*batch);
                    } else if let Done::Failed(e) = comp.done {
                        self.alive = false;
                        return Err(io::Error::other(format!("journal failed: {e}")));
                    }
                } else if comp.tag == flush_tag {
                    if let Done::Flushed = comp.done {
                        flushed = true;
                    } else if let Done::Failed(e) = comp.done {
                        self.alive = false;
                        return Err(io::Error::other(format!("journal flush failed: {e}")));
                    }
                }
            }
        }

        if !flushed {
            self.invalidate_all();
            return Err(io::Error::new(io::ErrorKind::TimedOut, "journal flush timed out"));
        }
        Ok(())
    }

    /// Non-blocking drain of any completions already queued in the kernel driver (0 µs, no cookie).
    fn drain_ready(&mut self) -> io::Result<()> {
        if !self.alive {
            return Err(io::Error::new(io::ErrorKind::BrokenPipe, "fsmonitor stopped"));
        }
        let mut out: Vec<Completion> = Vec::new();
        while self.driver.poll(&mut out, Deadline::PASSED) > 0 {
            for comp in out.drain(..) {
                if comp.tag != WATCH_TAG {
                    continue;
                }
                if let Done::Journaled(batch) = comp.done {
                    self.ingest_batch(*batch);
                } else if let Done::Failed(e) = comp.done {
                    self.alive = false;
                    self.invalidate_all();
                    return Err(io::Error::other(format!("journal failed: {e}")));
                }
            }
        }
        Ok(())
    }

    fn invalidate_all(&mut self) {
        if let Some(d) = self.diff_baseline.as_mut() {
            d.needs_full = true;
        }
        if let Some(s) = self.status_baseline.as_mut() {
            s.needs_full = true;
        }
    }

    fn ingest_batch(&mut self, batch: blaze_core::Journaled) {
        let lost = batch.whole.is_some() || !batch.lost.is_empty();
        if lost {
            self.generation = self.generation.wrapping_add(1);
            self.invalidate_all();
            return;
        }
        if batch.files.is_empty() {
            return;
        }
        self.generation = self.generation.wrapping_add(1);

        for f in &batch.files {
            let Some(rel) = strip_watch_leaf(f.as_str(), self.watch_leaf.as_ref()) else {
                continue;
            };
            // Ignore `.bgit/` internal slabs/refs/cookies so our own reads/writes never thrash.
            if rel == ".bgit" || rel.starts_with(".bgit/") {
                continue;
            }
            if rel == ".git" || rel.starts_with(".git/") {
                if let Some(s) = self.status_baseline.as_mut() {
                    s.needs_full = true;
                }
                continue;
            }
            if !crate::valid_path(rel.as_bytes()) {
                self.invalidate_all();
                return;
            }
            let is_ignore_or_submod = rel == ".gitignore"
                || rel.ends_with("/.gitignore")
                || rel == ".gitmodules"
                || rel == ".gitattributes";
            if let Some(d) = self.diff_baseline.as_mut().filter(|d| !d.needs_full) {
                let limit = usize::try_from(blaze_git::Limits::SHIPPED.most_worktree_entries)
                    .unwrap_or(usize::MAX);
                if d.pending_paths.len() >= limit {
                    d.needs_full = true;
                    d.pending_paths.clear();
                } else {
                    d.pending_paths.insert(rel.to_owned());
                }
            }
            if let Some(s) = self.status_baseline.as_mut().filter(|s| !s.needs_full) {
                if is_ignore_or_submod || s.pending_paths.len() >= MAX_INCREMENTAL_PATHS {
                    s.needs_full = true;
                } else {
                    s.pending_paths.insert(rel.to_owned());
                }
            }
        }
    }

    fn index_for_sig<'a>(
        &mut self,
        sig: FileSig,
        alloc: Alloc<'a>,
    ) -> io::Result<&BTreeMap<String, WritableIndexEntry>> {
        let fresh = self.cached_index.as_ref().is_some_and(|ci| ci.sig == sig);
        if !fresh {
            let entries = load_index(&self.root, alloc)?;
            self.cached_index = Some(CachedIndex { sig, entries });
        }
        self.cached_index.as_ref().map(|ci| &ci.entries)
            .ok_or_else(|| io::Error::other("missing fsmonitor index after load"))
    }
}

fn canonical_root(repo_root: &Path) -> io::Result<PathBuf> {
    fs::canonicalize(repo_root).map_err(fs_err(FsOp::Canonicalize, repo_root))
}

/// Locks a monitor mutex; a lock poisoned by a panicking holder is an error naming the lock.
fn lock_named<T>(m: &Mutex<T>, lock: MonitorLock) -> io::Result<MutexGuard<'_, T>> {
    // PoisonError owns a borrowed, non-Send guard. Retain its diagnostic and release the lock.
    m.lock().map_err(|source| {
        BgitError::MonitorLockPoisoned { lock, cause: source.to_string() }.into()
    })
}

/// The monitor for `repo_root`. `Ok(None)` means no monitor was started for it (one-shot CLI
/// runs never start one): the designed answer then is the full scan, chosen by the caller up
/// front. Every other `None` below (`Ok(None)` from a `try_*`) is likewise a stated "the
/// monitor cannot answer this", never a swallowed error.
fn get_watch(repo_root: &Path) -> io::Result<Option<Arc<Mutex<RepoMonitor>>>> {
    let Some(reg) = REGISTRY.get() else {
        return Ok(None);
    };
    let canon = canonical_root(repo_root)?;
    let guard = lock_named(reg, MonitorLock::Registry)?;
    Ok(guard.watches.get(&canon).cloned())
}

/// Ensures an in-process FSEvents / kernel journal monitor is running for `repo_root`.
///
/// Safe to call repeatedly (O(1) hash lookup once started). A monitor that cannot be started
/// (the kernel journal refused or timed out) is an error, not a silent "not watching".
pub(crate) fn ensure_watching(repo_root: &Path) -> io::Result<()> {
    let canon = canonical_root(repo_root)?;
    let reg = REGISTRY.get_or_init(|| Mutex::new(WatchRegistry::default()));
    {
        let guard = lock_named(reg, MonitorLock::Registry)?;
        if let Some(existing) = guard.watches.get(&canon) {
            let mut mon = lock_named(existing, MonitorLock::Repo)?;
            if mon.alive {
                mon.last_used = Instant::now();
                return Ok(());
            }
        }
    }

    let monitor = RepoMonitor::start(canon.clone())?;
    let arc = Arc::new(Mutex::new(monitor));

    let mut guard = lock_named(reg, MonitorLock::Registry)?;
    if guard.watches.len() >= MAX_WATCHED_REPOS && !guard.watches.contains_key(&canon) {
        // Evict least-recently-used watch to keep OS handles strictly bounded. A watch in use
        // right now (`WouldBlock`) is not a candidate; a poisoned one is evicted like any other.
        let oldest = guard
            .watches
            .iter()
            .filter_map(|(k, v)| match v.try_lock() {
                Ok(m) => Some((k.clone(), m.last_used)),
                Err(TryLockError::Poisoned(p)) => Some((k.clone(), p.into_inner().last_used)),
                Err(TryLockError::WouldBlock) => None,
            })
            .min_by_key(|(_, ts)| *ts)
            .map(|(k, _)| k);
        if let Some(evict) = oldest {
            guard.watches.remove(&evict);
        }
    }
    guard.watches.insert(canon, arc);
    Ok(())
}

/// Returns whether an in-process FSEvents monitor is currently active for `repo_root`.
pub(crate) fn is_watching(repo_root: &Path) -> io::Result<bool> {
    match get_watch(repo_root)? {
        Some(w) => Ok(lock_named(&w, MonitorLock::Repo)?.alive),
        None => Ok(false),
    }
}

/// Snapshot the monitor generation so that a concurrent write invalidates a full scan.
/// `Ok(None)` when no monitor watches `repo_root`; a failed flush is an error.
pub(crate) fn begin_full_scan(repo_root: &Path) -> io::Result<Option<u64>> {
    let Some(watch) = get_watch(repo_root)? else {
        return Ok(None);
    };
    let mut mon = lock_named(&watch, MonitorLock::Repo)?;
    // With no baseline yet there is nothing a late event could make stale, so the cookie round
    // trip (which a just-started stream can take up to FLUSH_TIMEOUT to answer) is skipped: an
    // event from before the scan heard afterwards only marks its path pending, which costs a
    // re-stat later, never a wrong answer.
    if mon.status_baseline.is_some() || mon.diff_baseline.is_some() {
        mon.flush()?;
    }
    Ok(Some(mon.generation))
}

// ============================================================================
// O(dirty) `bgit diff` (Working tree vs Index)
// ============================================================================

/// Result of querying the in-process FSEvents monitor for `bgit diff` (Worktree vs Index).
pub(crate) enum DiffFastPath {
    /// Clean working tree — 0 files dirty, 0 index parsing needed!
    Clean,
    /// Only these specific tracked entries could possibly be dirty (O(K) instead of O(N)).
    Candidates(Vec<WritableIndexEntry>),
}

/// Attempts an O(dirty) `bgit diff` candidate lookup using the active FSEvents watch.
///
/// Returns `Ok(None)` when no watch is active, on the first scan before baseline priming, after
/// an FSEvents overflow, when there is no index file, or when the index file changed since the
/// last scan: each is "the monitor cannot answer", and the caller runs the full scan. A failed
/// journal flush, index read or poisoned lock is an error.
pub(crate) fn try_diff_candidates<'a>(
    repo_root: &Path,
    alloc: Alloc<'a>,
) -> io::Result<Option<DiffFastPath>> {
    let Some(watch) = get_watch(repo_root)? else {
        return Ok(None);
    };
    let mut mon = lock_named(&watch, MonitorLock::Repo)?;
    mon.flush()?;

    let Some(cur_sig) = file_sig(&index_path_for(repo_root)?)? else {
        return Ok(None);
    };
    let candidates: Vec<String> = {
        let Some(base) = mon.diff_baseline.as_mut() else {
            return Ok(None);
        };
        if base.needs_full || base.index_sig != cur_sig {
            return Ok(None);
        }
        if base.known_dirty.is_empty() && base.pending_paths.is_empty() {
            return Ok(Some(DiffFastPath::Clean));
        }
        // Keep candidates dirty until the caller successfully checks them. A failed
        // index read or interrupted diff must never consume the last event for a file.
        base.known_dirty.append(&mut base.pending_paths);
        base.known_dirty.iter().cloned().collect()
    };

    let idx = mon.index_for_sig(cur_sig, alloc)?;
    let mut entries = Vec::with_capacity(candidates.len());
    for p in &candidates {
        if let Some(e) = idx.get(p) {
            entries.push(e.clone());
        } else {
            // Directory renames and removals can arrive as a single parent event.
            let prefix = format!("{p}/");
            if idx.range(prefix.clone()..).next().is_some_and(|(k, _)| k.starts_with(&prefix)) {
                return Ok(None);
            }
        }
    }
    if entries.is_empty() {
        if let Some(base) = mon.diff_baseline.as_mut() {
            base.known_dirty.clear();
        }
        return Ok(Some(DiffFastPath::Clean));
    }
    Ok(Some(DiffFastPath::Candidates(entries)))
}

/// Updates `known_dirty` after checking the candidate paths returned by [`try_diff_candidates`],
/// preserving any new FSEvents that arrived concurrently (zero extra cookie flush!).
pub(crate) fn update_diff_known_dirty(repo_root: &Path, dirty_paths: BTreeSet<String>) -> io::Result<()> {
    let Some(watch) = get_watch(repo_root)? else {
        return Ok(());
    };
    let mut mon = lock_named(&watch, MonitorLock::Repo)?;
    mon.drain_ready()?;
    if let Some(base) = mon.diff_baseline.as_mut().filter(|base| !base.needs_full) {
        base.known_dirty = dirty_paths;
    }
    Ok(())
}

/// Records the exact set of dirty tracked worktree paths after a full `bgit diff` scan. With no
/// monitor, or no index file to sign the baseline with, there is no baseline to record.
pub(crate) fn record_diff_baseline(
    repo_root: &Path,
    dirty_paths: BTreeSet<String>,
    start_gen: Option<u64>,
) -> io::Result<()> {
    let Some(watch) = get_watch(repo_root)? else {
        return Ok(());
    };
    let Some(sig) = file_sig(&index_path_for(repo_root)?)? else {
        return Ok(());
    };
    let mut mon = lock_named(&watch, MonitorLock::Repo)?;
    mon.drain_ready()?;
    // An overflow or a first scan with no prior baseline has no complete path list.
    if start_gen != Some(mon.generation) {
        mon.diff_baseline = None;
        return Ok(());
    }
    mon.diff_baseline = Some(DiffBaseline {
        index_sig: sig,
        known_dirty: dirty_paths,
        pending_paths: BTreeSet::new(),
        needs_full: false,
    });
    Ok(())
}

// ============================================================================
// O(dirty) `bgit status`
// ============================================================================

/// Evaluates the worktree-vs-index `FileStatus` for one tracked index entry.
/// A file that is gone is `Deleted`; one that exists but cannot be read is an error naming it
/// (it used to be reported as `Deleted`).
fn check_tracked_worktree_status(repo_root: &Path, e: &WritableIndexEntry) -> io::Result<FileStatus> {
    let full = worktree_target(repo_root, &e.path)?;
    let gone_or_err = |err: io::Error| -> io::Result<FileStatus> {
        if err.kind() == io::ErrorKind::NotFound {
            Ok(FileStatus::Deleted)
        } else {
            Err(fs_err(FsOp::ReadWorktreeFile, &full)(err))
        }
    };
    let meta = match fs::symlink_metadata(&full) {
        Ok(meta) => meta,
        Err(err) => return gone_or_err(err),
    };
    let is_link = meta.file_type().is_symlink();
    let expected_link = (e.mode & 0o170000) == 0o120000;
    if (!meta.is_file() && !is_link) || is_link != expected_link {
        return Ok(FileStatus::TypeChanged);
    }
    // The journal reported this path changed. A same-size rewrite with restored
    // mtime can still match the index stat tuple, so always hash these candidates.
    let bytes = if is_link {
        match fs::read_link(&full) {
            Ok(t) => t.as_os_str().as_encoded_bytes().to_vec(),
            Err(err) => return gone_or_err(err),
        }
    } else {
        match crate::read_bounded(&full, blaze_git::Limits::SHIPPED.most_object_bytes) {
            Ok(b) => b,
            Err(err) => return gone_or_err(err),
        }
    };
    Ok(if oid_of(ObjectKind::Blob, &bytes) == e.oid {
        FileStatus::Unmodified
    } else {
        FileStatus::Modified
    })
}

/// Attempts an O(dirty) `bgit status` lookup using the active FSEvents watch.
///
/// - Case A (0 worktree events, unchanged `.git` metadata): returns cached snapshot in ~0.5 ms!
/// - Case B (1..=64 touched paths, all tracked files in `.git/index`, `Detail::Full` baseline):
///   stats/hashes only those files and merges the changes into the sorted snapshot.
/// - Otherwise returns `Ok(None)` (no monitor, no baseline, changed `.git` metadata, options the
///   baseline cannot answer, an untracked or unmerged path) so the caller runs the full
///   multi-core `StatusMachine` scan. A failed flush, stat, index read or poisoned lock is an
///   error.
pub(crate) fn try_cached_status<'a>(
    repo_root: &Path,
    git_dir: &Path,
    common_dir: &Path,
    bgit_dir: Option<&Path>,
    opts: StatusOpts,
    alloc: Alloc<'a>,
) -> io::Result<Option<PromptStatus<'a>>> {
    let Some(watch) = get_watch(repo_root)? else {
        return Ok(None);
    };
    let mut mon = lock_named(&watch, MonitorLock::Repo)?;
    // No snapshot to answer from: the caller scans fully, so don't wait on the cookie first.
    if mon.status_baseline.is_none() {
        return Ok(None);
    }
    mon.flush()?;

    let cur_stamp = compute_meta_stamp(git_dir, common_dir, bgit_dir)?;

    // First check whether the baseline is valid and compatible with `opts`.
    let (pending, can_patch_incremental) = {
        let Some(base) = mon.status_baseline.as_ref() else {
            return Ok(None);
        };
        if base.needs_full || base.meta_stamp != cur_stamp {
            return Ok(None);
        }
        let mut available = base.opts;
        if available.detail == Detail::Full {
            available.detail = opts.detail;
        }
        if available != opts {
            return Ok(None);
        }
        if base.pending_paths.is_empty() {
            return Ok(Some(base.snapshot.materialize(opts.detail == Detail::Full, alloc)));
        }
        let can_inc = base.opts.detail == Detail::Full
            && base.pending_paths.len() <= MAX_INCREMENTAL_PATHS
            && !base.snapshot.truncated.untracked_capped;
        (base.pending_paths.iter().cloned().collect::<Vec<_>>(), can_inc)
    };

    if !can_patch_incremental {
        return Ok(None);
    }

    // Case B: verify every touched path is a known tracked file in `.git/index` (not a new
    // untracked file or directory). If any path is untracked or a directory, do a full scan so
    // `.gitignore` rules are evaluated with 100% fidelity.
    let Some(index_sig) = cur_stamp.index_sig else {
        return Ok(None);
    };
    let root = mon.root.clone();
    let updates: Vec<(String, FileStatus)> = {
        let idx = mon.index_for_sig(index_sig, alloc)?;
        let mut ups = Vec::with_capacity(pending.len());
        for p in &pending {
            let Some(entry) = idx.get(p) else {
                // Newly created untracked file or directory -> full scan.
                return Ok(None);
            };
            // Ask the full machine to apply core.filemode and to walk any
            // directory replacing a file (it may contain untracked children).
            if requires_full_scan(&worktree_target(&root, p)?, entry.mode)? {
                return Ok(None);
            }
            let st = check_tracked_worktree_status(&root, entry)?;
            ups.push((p.clone(), st));
        }
        ups
    };

    let Some(base) = mon.status_baseline.as_mut() else {
        return Ok(None);
    };
    // Both the full snapshot and the pending BTreeSet use bytewise path order.
    // Validate before touching the snapshot, then merge in a single pass.
    let old = &mut base.snapshot.entries;
    if updates.iter().any(|(path, _)| {
        old.binary_search_by(|e| e.path.cmp(path))
            .is_ok_and(|i| old.get(i).map_or(true, |entry| entry.unmerged))
    }) {
        return Ok(None);
    }
    let mut merged = Vec::with_capacity(old.len() + updates.len());
    let mut prior = old.drain(..).peekable();
    for (path, worktree) in updates {
        while let Some(entry) = prior.next_if(|e| e.path < path) {
            merged.push(entry);
        }
        let index = prior.next_if(|e| e.path == path).map_or(FileStatus::Unmodified, |e| e.index);
        if index != FileStatus::Unmodified || worktree != FileStatus::Unmodified {
            merged.push(CachedStatusEntry { path, index, worktree, unmerged: false });
        }
    }
    merged.extend(prior);
    *old = merged;
    base.snapshot.recompute_summaries();
    base.pending_paths.clear();

    Ok(Some(base.snapshot.materialize(opts.detail == Detail::Full, alloc)))
}

fn requires_full_scan(path: &Path, mode: u32) -> io::Result<bool> {
    match fs::symlink_metadata(path) {
        Ok(m) => Ok(m.is_dir() || (m.is_file() && (m.mode() & 0o111 != 0) != (mode & 0o111 != 0))),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(fs_err(FsOp::ReadWorktreeFile, path)(e)),
    }
}

/// Records a freshly computed `PromptStatus` snapshot into the active FSEvents monitor.
pub(crate) fn record_status_baseline(
    repo_root: &Path,
    git_dir: &Path,
    common_dir: &Path,
    bgit_dir: Option<&Path>,
    opts: StatusOpts,
    status: &PromptStatus<'_>,
    start_gen: Option<u64>,
) -> io::Result<()> {
    let Some(watch) = get_watch(repo_root)? else {
        return Ok(());
    };
    let mut mon = lock_named(&watch, MonitorLock::Repo)?;
    mon.drain_ready()?;
    let meta_stamp = compute_meta_stamp(git_dir, common_dir, bgit_dir)?;
    if start_gen != Some(mon.generation) {
        mon.status_baseline = None;
        return Ok(());
    }
    mon.status_baseline = Some(StatusBaseline {
        meta_stamp,
        opts,
        snapshot: CachedPromptStatus::from_status(status),
        pending_paths: BTreeSet::new(),
        needs_full: false,
    });
    Ok(())
}

#[cfg(test)]
mod tests {
    use blaze_core::{DirName, FileName};

    use super::{Path, named_watch_target, strip_watch_leaf};

    #[test]
    fn journal_change_outweighs_matching_index_stat() {
        use super::{FileStatus, ObjectKind, check_tracked_worktree_status, oid_of, requires_full_scan};
        use crate::index_io::stat_to_index_entry;

        let dir = std::env::temp_dir().join(format!("bgit-fsmon-hash-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("tracked");
        std::fs::write(&path, b"new").unwrap();
        let mut entry = stat_to_index_entry(&dir, "tracked", oid_of(ObjectKind::Blob, b"old")).unwrap();
        assert_eq!(check_tracked_worktree_status(&dir, &entry).unwrap(), FileStatus::Modified);
        entry.oid = oid_of(ObjectKind::Blob, b"new");
        assert_eq!(check_tracked_worktree_status(&dir, &entry).unwrap(), FileStatus::Unmodified);
        assert!(!requires_full_scan(&path, entry.mode).unwrap());
        assert!(requires_full_scan(&path, entry.mode ^ 0o111).unwrap());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn named_watch_target_and_strip_normalize_linux_events() {
        let (parent, dir, leaf) = named_watch_target(Path::new("/tmp/ws/repo")).unwrap();
        assert_eq!(parent, Path::new("/tmp/ws"));
        assert_eq!(dir, DirName::Named(FileName::new("repo").unwrap()));
        let leaf = leaf.as_ref();
        assert_eq!(strip_watch_leaf("a.txt", None), Some("a.txt"));
        assert_eq!(strip_watch_leaf("repo/a.txt", leaf), Some("a.txt"));
        assert_eq!(strip_watch_leaf("repo/sub/b.rs", leaf), Some("sub/b.rs"));
        assert_eq!(strip_watch_leaf("repo/.bgit/refs.bgref", leaf), Some(".bgit/refs.bgref"));
        assert_eq!(strip_watch_leaf("repo", leaf), None);
        assert_eq!(strip_watch_leaf("other/a.txt", leaf), None);
        assert!(named_watch_target(Path::new("/")).is_err());
    }

    /// Class: "the monitor could not answer" is decided up front (`Ok(None)` only when no monitor
    /// or no state exists); a broken lock or an unreadable `.git` file is an error, not a quiet
    /// full scan. Removing the cause (no poison, a readable file) removes the error.
    #[test]
    fn monitor_failures_are_errors_and_absence_is_none() {
        use std::sync::Mutex;

        use super::{MonitorLock, file_sig, lock_named};
        use crate::error::{BgitError, bgit_error};

        let healthy = Mutex::new(0u8);
        assert!(lock_named(&healthy, MonitorLock::Repo).is_ok());
        let poisoned = Mutex::new(0u8);
        let panic_result = std::thread::scope(|s| {
            s.spawn(|| {
                let _held = poisoned.lock().unwrap();
                panic!("poison the repo lock");
            })
            .join()
        });
        assert!(panic_result.is_err());
        let err = lock_named(&poisoned, MonitorLock::Repo).unwrap_err();
        assert!(matches!(
            bgit_error(&err),
            Some(BgitError::MonitorLockPoisoned { lock: MonitorLock::Repo, cause })
                if !cause.is_empty()
        ));

        let dir = std::env::temp_dir().join(format!("bgit-fsmon-sig-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        // Absent: a state, not a failure.
        assert!(file_sig(&dir.join("MERGE_HEAD")).unwrap().is_none());
        std::fs::write(dir.join("MERGE_HEAD"), b"x").unwrap();
        assert!(file_sig(&dir.join("MERGE_HEAD")).unwrap().is_some());
        // A path through a regular file cannot be stat'ed (ENOTDIR): an error, not "absent".
        let err = file_sig(&dir.join("MERGE_HEAD").join("child")).unwrap_err();
        assert!(matches!(bgit_error(&err), Some(BgitError::Fs { .. })));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
