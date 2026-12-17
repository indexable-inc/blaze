//! Sans-IO worktree manager, `BGWT` v1 manifest codec, automatic tracked-branch merge evaluator,
//! and filesystem-aware 3-way worktree update planner.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, explicit [`Alloc`].
//!
//! - **Tracked-branch auto-merge**: [`evaluate_worktree_sync`] checks each worktree's branch
//!   against its `track_branch` (using O(log N) `CGPH` commit-graph ancestry), fast-forwarding
//!   uncommitted branches or running an ORT 3-way [`merge_commits`] for diverged branches.
//! - **Filesystem-aware 3-way projection**: [`plan_worktree_fs_update`] walks ONLY subtrees that
//!   changed between `base_tree` and `target_tree` (skipping unchanged subtrees in O(1)), reads
//!   the live worktree file ONLY for changed paths, preserves clean/dirty untouched files, and
//!   runs a 3-way line-level [`merge_blobs`] when both the local filesystem and the tracked branch
//!   edited the same file.
//! - **Auto-delete on merge**: when a worktree branch's commits have been merged into another
//!   branch (either detected via `is_ancestor` with `branch_oid != base_commit`, or explicitly
//!   after `bgit merge <ours> <theirs>`), emits [`WorktreeSyncDecision::MergedIntoTracked`] so
//!   the driver can safely remove the worktree folder by default (unless dirty or opted out).

#![blaze::sans_io]

use core::cmp::Ordering;

use blaze_git_fetch::{Kind as ObjectKind, Oid, oid_of};
use blaze_own::Alloc;
use blaze_own::cap::String as CapString;

use crate::{
    ErrorKind, GitError, GitFile,
    commit_graph::CommitGraph,
    guarded::{Scratch, Text, guard},
    merge::{
        BlobMerge, MergeConflict, MergeLimits, MergeOpts, MergeStatus, find_merge_bases_in,
        commit_tree, merge_blobs, merge_commits, read_blob, read_tree,
    },
    objects::{TreeEntry, TreeIter},
    storage::{ObjectStore, RefStore, git_tree_name_cmp},
};

const BGWT_MAGIC: &[u8; 4] = b"BGWT";
const BGWT_VERSION: u32 = 1;
const MAX_WORKTREES: usize = 4096;

const FLAG_IS_VFS: u8 = 1 << 0;
const FLAG_AUTO_DELETE_ON_MERGE: u8 = 1 << 1;

/// One registered worktree stored in `.bgit/worktrees.bgwt`.
#[derive(PartialEq, Eq, Debug)]
pub struct WorktreeRecord<'a> {
    /// Short identifier (usually directory basename).
    pub name: Text<'a>,
    /// Canonical filesystem path of the worktree folder.
    pub path: Text<'a>,
    /// Full ref name checked out in this worktree (e.g. `refs/heads/feat/foo`).
    pub branch: Text<'a>,
    /// Full ref name tracked for automatic updates & merge detection (e.g. `refs/heads/main`).
    pub track_branch: Text<'a>,
    /// Commit OID from which this branch started (advanced on fast-forward when untouched).
    /// Distinguishes "brand-new branch with 0 commits behind main" from "branch with commits
    /// that were merged into main".
    pub base_commit: Oid,
    /// Last commit OID synced/projected onto this worktree folder.
    pub head_commit: Oid,
    /// Last tree OID synced/projected onto this worktree folder (base for FS 3-way merge!).
    pub head_tree: Oid,
    /// Whether this worktree is mounted lazily via `bgit mount` (NFSv3 VFS).
    pub is_vfs: bool,
    /// Automatically delete this worktree folder when its branch is merged into another branch.
    pub auto_delete_on_merge: bool,
}

fn valid_record(name: &str, path: &str, branch: &str, track: &str) -> bool {
    // Registry roots are absolute. Paths projected below them are relative.
    crate::valid_git_entry(name.as_bytes(), 0o040000)
        && path.len() <= crate::MAX_PATH_BYTES
        && path.strip_prefix('/').is_some_and(|rel| crate::valid_entry_path(rel.as_bytes(), 0o040000))
        && branch.len() <= crate::MAX_PATH_BYTES
        && track.len() <= crate::MAX_PATH_BYTES
        && crate::refs::valid_ref_name(branch.as_bytes())
        && (track.is_empty() || crate::refs::valid_ref_name(track.as_bytes()))
}

/// Encode `records` into `BGWT` v1 binary format protected by a trailing CRC-32 checksum.
/// Returns an empty (invalid) manifest for invalid or oversized records.
pub fn encode_worktrees<'a>(records: &[WorktreeRecord<'_>]) -> Scratch<'a, u8> using alloc: Alloc<'a> {
    if records.len() > MAX_WORKTREES || records.iter().any(|r| {
        !valid_record(&r.name, &r.path, &r.branch, &r.track_branch)
    }) {
        return Scratch::new();
    }
    let mut out = Scratch::new();
    out.extend_from_slice(BGWT_MAGIC);
    out.extend_from_slice(&BGWT_VERSION.to_le_bytes());
    let Ok(count) = u32::try_from(records.len()) else { return Scratch::new() };
    out.extend_from_slice(&count.to_le_bytes());

    for r in records {
        for field in [&r.name, &r.path, &r.branch, &r.track_branch] {
            let Ok(len) = u32::try_from(field.len()) else { return Scratch::new() };
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(field.as_bytes());
        }
        out.extend_from_slice(&r.base_commit.0);
        out.extend_from_slice(&r.head_commit.0);
        out.extend_from_slice(&r.head_tree.0);
        let mut flags = 0u8;
        if r.is_vfs {
            flags |= FLAG_IS_VFS;
        }
        if r.auto_delete_on_merge {
            flags |= FLAG_AUTO_DELETE_ON_MERGE;
        }
        out.push(flags);
    }

    let crc = blaze_deflate::crc32(&out);
    out.extend_from_slice(&crc.to_le_bytes());
    out
}

/// Decode and CRC-32 verify a `BGWT` v1 worktree registry manifest (`verify-once`).
pub fn decode_worktrees<'a>(
    bytes: &[u8],
    most_records: usize,
) -> Result<Scratch<'a, WorktreeRecord<'a>>, GitError> using alloc: Alloc<'a> {
    let mal = |at: usize| GitError {
        file: GitFile::Worktree,
        at: at as u64,
        kind: ErrorKind::Malformed,
    };
    if bytes.len() < 16 {
        return Err(mal(0));
    }
    if &bytes[0..4] != BGWT_MAGIC {
        return Err(mal(0));
    }
    let ver = u32::from_le_bytes(bytes[4..8].try_into().map_err(|_| mal(4))?);
    if ver != BGWT_VERSION {
        return Err(GitError {
            file: GitFile::Worktree,
            at: 4,
            kind: ErrorKind::UnsupportedVersion(ver),
        });
    }
    let body_end = bytes.len() - 4;
    let stored_crc = u32::from_le_bytes(bytes[body_end..].try_into().map_err(|_| mal(body_end))?);
    if blaze_deflate::crc32(&bytes[..body_end]) != stored_crc {
        return Err(GitError {
            file: GitFile::Worktree,
            at: body_end as u64,
            kind: ErrorKind::ChecksumMismatch,
        });
    }

    let count = u32::from_le_bytes(bytes[8..12].try_into().map_err(|_| mal(8))?) as usize;
    let most_records = most_records.min(MAX_WORKTREES);
    if count > most_records {
        return Err(GitError {
            file: GitFile::Worktree,
            at: 8,
            kind: ErrorKind::TooManyEntries { count: count as u32, most: most_records as u32 },
        });
    }

    let mut at = 12usize;
    // Four length prefixes, three OIDs and one flag byte per record, at minimum.
    let mut out = Scratch::with_capacity(count.min((body_end - at) / 77));
    for _ in 0..count {
        let name = read_str(bytes, &mut at, body_end)?;
        let path = read_str(bytes, &mut at, body_end)?;
        let branch = read_str(bytes, &mut at, body_end)?;
        let track_branch = read_str(bytes, &mut at, body_end)?;
        if !valid_record(name, path, branch, track_branch) || body_end - at < 61 {
            return Err(mal(at));
        }
        let mut base_raw = [0u8; 20];
        let mut head_raw = [0u8; 20];
        let mut tree_raw = [0u8; 20];
        base_raw.copy_from_slice(&bytes[at..at + 20]);
        head_raw.copy_from_slice(&bytes[at + 20..at + 40]);
        tree_raw.copy_from_slice(&bytes[at + 40..at + 60]);
        let flags = bytes[at + 60];
        if flags & !(FLAG_IS_VFS | FLAG_AUTO_DELETE_ON_MERGE) != 0 {
            return Err(mal(at + 60));
        }
        at += 61;

        out.push(WorktreeRecord {
            name: Text::new(name),
            path: Text::new(path),
            branch: Text::new(branch),
            track_branch: Text::new(track_branch),
            base_commit: Oid(base_raw),
            head_commit: Oid(head_raw),
            head_tree: Oid(tree_raw),
            is_vfs: (flags & FLAG_IS_VFS) != 0,
            auto_delete_on_merge: (flags & FLAG_AUTO_DELETE_ON_MERGE) != 0,
        });
    }
    if at != body_end {
        return Err(mal(at));
    }
    Ok(out)
}

fn read_str<'a>(
    bytes: &'a [u8],
    at: &mut usize,
    end: usize,
) -> Result<&'a str, GitError> {
    if end.saturating_sub(*at) < 4 {
        return Err(GitError {
            file: GitFile::Worktree,
            at: *at as u64,
            kind: ErrorKind::Malformed,
        });
    }
    let len = u32::from_le_bytes(bytes[*at..*at + 4].try_into().map_err(|_| GitError {
        file: GitFile::Worktree, at: *at as u64, kind: ErrorKind::Malformed,
    })?) as usize;
    *at += 4;
    if len > end - *at {
        return Err(GitError {
            file: GitFile::Worktree,
            at: *at as u64,
            kind: ErrorKind::Malformed,
        });
    }
    let s = core::str::from_utf8(&bytes[*at..*at + len]).map_err(|_| GitError {
        file: GitFile::Worktree,
        at: *at as u64,
        kind: ErrorKind::Malformed,
    })?;
    *at += len;
    Ok(s)
}

// ---------------------------------------------------------------------------
// Ancestry & Tracked-Branch Auto-Merge / Auto-Delete Decision Engine
// ---------------------------------------------------------------------------

/// Returns `true` iff `ancestor` is reachable from `descendant` in the commit DAG.
pub fn is_ancestor<'a>(
    store: &impl ObjectStore<'a>,
    graph: Option<&CommitGraph<'_, 'a>>,
    ancestor: Oid,
    descendant: Oid,
    limits: MergeLimits,
    alloc: Alloc<'a>,
) -> Result<bool, GitError> {
    if ancestor == descendant {
        return Ok(true);
    }
    with alloc = alloc {
        let bases = find_merge_bases_in(store, graph, ancestor, descendant, limits)?;
        Ok(bases.len() == 1 && bases[0] == ancestor)
    }
}

/// Decision produced by [`evaluate_worktree_sync`] for one worktree.
#[derive(Debug)]
pub enum WorktreeSyncDecision<'a> {
    /// Worktree branch already contains the latest tracked branch commit.
    UpToDate,
    /// Worktree's own branch ref no longer exists.
    MissingBranch,
    /// Tracked upstream branch ref does not exist.
    MissingTrackedBranch,
    /// Worktree's branch had commits that are now merged into `track_branch`: delete the folder!
    MergedIntoTracked {
        branch_oid: Oid,
        track_oid: Oid,
    },
    /// Worktree's branch can cleanly fast-forward to `track_oid` (no local commits yet, or ff).
    FastForward {
        old_commit: Oid,
        new_commit: Oid,
        old_tree: Oid,
        new_tree: Oid,
    },
    /// Worktree's branch and `track_branch` diverged: ORT 3-way merge result ready to project!
    AutoMerge {
        old_commit: Oid,
        track_oid: Oid,
        old_tree: Oid,
        merged_tree: Oid,
        status: MergeStatus,
        conflicts: Scratch<'a, MergeConflict<'a>>,
    },
}

/// Read the root tree OID of commit `commit_oid`.
pub fn commit_tree_oid<'a>(
    store: &impl ObjectStore<'a>,
    commit_oid: Oid,
    alloc: Alloc<'a>,
) -> Result<Oid, GitError> {
    with alloc = alloc { commit_tree(store, None, commit_oid) }
}

/// Evaluate whether `record` should be fast-forwarded, 3-way auto-merged from `track_branch`,
/// or auto-deleted because its commits were merged into `track_branch`.
pub fn evaluate_worktree_sync<'a, S>(
    record: &WorktreeRecord<'_>,
    store: &mut S,
    graph: Option<&CommitGraph<'_, 'a>>,
    opts: MergeOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<WorktreeSyncDecision<'a>, GitError>
where
    S: ObjectStore<'a> + RefStore<'a>,
{
    if !valid_record(&record.name, &record.path, &record.branch, &record.track_branch) {
        return Err(GitError { file: GitFile::Worktree, at: 0, kind: ErrorKind::Malformed });
    }
    let Some(branch_oid) = store.resolve_ref(record.branch.as_str())? else {
        return Ok(WorktreeSyncDecision::MissingBranch);
    };
    if record.track_branch.is_empty() {
        return Ok(WorktreeSyncDecision::UpToDate);
    }
    let Some(track_oid) = store.resolve_ref(record.track_branch.as_str())? else {
        return Ok(WorktreeSyncDecision::MissingTrackedBranch);
    };

    // A merged branch with local commits may be deleted. An untouched branch follows its track.
    let new_commit = if is_ancestor(store, graph, branch_oid, track_oid, opts.limits, alloc)? {
        if record.auto_delete_on_merge
            && record.branch.as_str() != record.track_branch.as_str()
            && branch_oid != record.base_commit
        {
            return Ok(WorktreeSyncDecision::MergedIntoTracked { branch_oid, track_oid });
        }
        track_oid
    } else if is_ancestor(store, graph, track_oid, branch_oid, opts.limits, alloc)? {
        branch_oid
    } else {
        let merge_res = merge_commits(store, graph, branch_oid, track_oid, opts, alloc)?;
        return Ok(WorktreeSyncDecision::AutoMerge {
            old_commit: branch_oid,
            track_oid,
            old_tree: record.head_tree,
            merged_tree: merge_res.tree,
            status: merge_res.status,
            conflicts: merge_res.conflicts,
        });
    };

    if new_commit == branch_oid && record.head_commit == branch_oid {
        return Ok(WorktreeSyncDecision::UpToDate);
    }
    Ok(WorktreeSyncDecision::FastForward {
        old_commit: record.head_commit,
        new_commit,
        old_tree: record.head_tree,
        new_tree: commit_tree_oid(store, new_commit, alloc)?,
    })
}

// ---------------------------------------------------------------------------
// Filesystem-Aware 3-Way Worktree Projection (`plan_worktree_fs_update`)
// ---------------------------------------------------------------------------

/// One filesystem mutation emitted by [`plan_worktree_fs_update`].
#[derive(PartialEq, Eq, Debug)]
pub enum FsAction<'a> {
    WriteFile { path: Text<'a>, mode: u32, bytes: Scratch<'a, u8> },
    WriteSymlink { path: Text<'a>, target: Scratch<'a, u8> },
    DeleteFile { path: Text<'a> },
}

/// Reason a filesystem-aware 3-way update could not apply cleanly without clobbering local work.
#[derive(PartialEq, Eq, Debug)]
pub enum FsConflictKind {
    /// Upstream added a file where an untracked local file with different content already exists.
    UntrackedOverwrite,
    /// Upstream deleted a file that was modified locally on disk.
    ModifyDelete,
    /// Upstream modified a file that was deleted locally on disk.
    DeleteModify,
    /// Both the local filesystem and upstream modified overlapping lines (or binary content).
    ContentConflict,
}

/// One filesystem-level merge conflict reported by [`plan_worktree_fs_update`].
#[derive(PartialEq, Eq, Debug)]
pub struct FsConflict<'a> {
    pub path: Text<'a>,
    pub kind: FsConflictKind,
    /// For `ContentConflict`, the 3-way merged bytes with Git conflict markers.
    pub merged_with_markers: Option<Scratch<'a, u8>>,
}

/// Live file snapshot returned by the driver's `read_disk` callback for one changed path.
#[derive(PartialEq, Eq, Debug)]
pub struct DiskFile<'a> {
    pub mode: u32,
    pub bytes: Scratch<'a, u8>,
}

/// Result of [`plan_worktree_fs_update`].
#[derive(Debug)]
pub struct WorktreeFsPlan<'a> {
    pub actions: Scratch<'a, FsAction<'a>>,
    pub conflicts: Scratch<'a, FsConflict<'a>>,
    /// Number of dirty files on disk cleanly 3-way line-merged with upstream changes.
    pub auto_merged_files: u32,
    /// Number of unchanged subtrees skipped in O(1) without reading a single tree or disk file!
    pub subtrees_skipped: u32,
}

impl WorktreeFsPlan<'_> {
    #[inline]
    pub fn is_clean(&self) -> bool {
        self.conflicts.is_empty()
    }
}

/// Charge each occurrence, including repeated subtrees and blobs in the DAG.
struct Projection<'a> {
    output: WorktreeFsPlan<'a>,
    remaining: usize,
}

impl Projection<'_> {
    fn charge(&mut self, bytes: usize) -> Result<(), GitError> {
        self.remaining = self.remaining.checked_sub(bytes).ok_or(GitError {
            file: GitFile::Worktree, at: 0, kind: ErrorKind::BudgetExceeded,
        })?;
        Ok(())
    }
}

/// Plan the minimal filesystem updates to move a live worktree from `base_tree` to `target_tree`,
/// preserving untouched dirty files and 3-way line-merging files edited both locally and upstream!
///
/// Only subtrees where `base_tree != target_tree` are descended; `read_disk(path)` is invoked
/// ONLY for files that actually changed between `base_tree` and `target_tree`.
pub fn plan_worktree_fs_update<'a, F>(
    store: &impl ObjectStore<'a>,
    base_tree: Oid,
    target_tree: Oid,
    mut read_disk: F,
    opts: MergeOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<WorktreeFsPlan<'a>, GitError>
where
    F: FnMut(&str) -> Option<DiskFile<'a>>,
{
    let output = WorktreeFsPlan {
        actions: Scratch::new_in(alloc),
        conflicts: Scratch::new_in(alloc),
        auto_merged_files: 0,
        subtrees_skipped: 0,
    };
    let mut plan = Projection { output, remaining: crate::slab::MAX_OBJECT_BYTES };
    with alloc = alloc {
        diff_trees_for_fs(
            store,
            Some(base_tree),
            Some(target_tree),
            "",
            0,
            &mut read_disk,
            opts,
            &mut plan,
        )
    }?;
    Ok(plan.output)
}

fn diff_trees_for_fs<'a, F>(
    store: &impl ObjectStore<'a>,
    base_tree: Option<Oid>,
    target_tree: Option<Oid>,
    prefix: &str,
    depth: u16,
    read_disk: &mut F,
    opts: MergeOpts<'_>,
    plan: &mut Projection<'a>,
) -> Result<(), GitError> using alloc: Alloc<'a>
where
    F: FnMut(&str) -> Option<DiskFile<'a>>,
{
    if base_tree == target_tree {
        plan.output.subtrees_skipped = plan.output.subtrees_skipped.saturating_add(1);
        return Ok(());
    }
    let most = opts.limits.most_tree_depth.min(crate::MAX_PATH_DEPTH as u16);
    if depth > most || usize::from(depth) >= crate::MAX_PATH_DEPTH {
        return Err(GitError {
            file: GitFile::Worktree,
            at: 0,
            kind: ErrorKind::DepthExceeded { most },
        });
    }

    let base_raw = match base_tree {
        Some(oid) => read_tree(store, oid)?,
        None => Scratch::new(),
    };
    let target_raw = match target_tree {
        Some(oid) => read_tree(store, oid)?,
        None => Scratch::new(),
    };

    plan.charge(base_raw.len())?;
    plan.charge(target_raw.len())?;
    let mut bi = base_tree.map(|oid| TreeIter::new(oid, &base_raw));
    let mut ti = target_tree.map(|oid| TreeIter::new(oid, &target_raw));
    let mut next_b = match &mut bi {
        Some(it) => it.next_entry()?,
        None => None,
    };
    let mut next_t = match &mut ti {
        Some(it) => it.next_entry()?,
        None => None,
    };

    loop {
        if next_b.is_some() || next_t.is_some() {
            plan.charge(prefix.len() + core::mem::size_of::<FsAction<'_>>())?;
        }
        match (next_b, next_t) {
            (None, None) => break,
            (Some(b), None) => {
                handle_base_only(store, b, prefix, depth, read_disk, opts, plan)?;
                next_b = bi.as_mut().map(TreeIter::next_entry).transpose()?.flatten();
            }
            (None, Some(t)) => {
                handle_target_only(store, t, prefix, depth, read_disk, opts, plan)?;
                next_t = ti.as_mut().map(TreeIter::next_entry).transpose()?.flatten();
            }
            (Some(b), Some(t)) => {
                match git_tree_name_cmp(b.name, b.is_dir(), t.name, t.is_dir()) {
                    Ordering::Less => {
                        handle_base_only(store, b, prefix, depth, read_disk, opts, plan)?;
                        next_b = bi.as_mut().map(TreeIter::next_entry).transpose()?.flatten();
                    }
                    Ordering::Greater => {
                        handle_target_only(store, t, prefix, depth, read_disk, opts, plan)?;
                        next_t = ti.as_mut().map(TreeIter::next_entry).transpose()?.flatten();
                    }
                    Ordering::Equal => {
                        if b.oid == t.oid && b.mode == t.mode {
                            if b.is_dir() {
                                plan.output.subtrees_skipped = plan.output.subtrees_skipped.saturating_add(1);
                            }
                        } else if b.is_dir() && t.is_dir() {
                            let sub = join_rel(prefix, b)?;
                            diff_trees_for_fs(
                                store,
                                Some(b.oid),
                                Some(t.oid),
                                sub.as_str(),
                                depth + 1,
                                read_disk,
                                opts,
                                plan,
                            )?;
                        } else if b.is_dir() != t.is_dir() {
                            handle_base_only(store, b, prefix, depth, read_disk, opts, plan)?;
                            handle_target_only(store, t, prefix, depth, read_disk, opts, plan)?;
                        } else {
                            let path = join_rel(prefix, b)?;
                            reconcile_modified_file(
                                store, path, b, t, read_disk, opts, plan,
                            )?;
                        }
                        next_b = bi.as_mut().map(TreeIter::next_entry).transpose()?.flatten();
                        next_t = ti.as_mut().map(TreeIter::next_entry).transpose()?.flatten();
                    }
                }
            }
        }
    }

    Ok(())
}

fn handle_base_only<'a, F>(
    store: &impl ObjectStore<'a>,
    b: TreeEntry<'_>,
    prefix: &str,
    depth: u16,
    read_disk: &mut F,
    opts: MergeOpts<'_>,
    plan: &mut Projection<'a>,
) -> Result<(), GitError> using alloc: Alloc<'a>
where
    F: FnMut(&str) -> Option<DiskFile<'a>>,
{
    let path = join_rel(prefix, b)?;
    if b.is_dir() {
        return diff_trees_for_fs(
            store,
            Some(b.oid),
            None,
            path.as_str(),
            depth + 1,
            read_disk,
            opts,
            plan,
        );
    }
    let Some(disk) = read_disk(path.as_str()) else {
        // Already deleted locally.
        return Ok(());
    };
    if normalize_mode(disk.mode) == normalize_mode(b.mode) && oid_of(ObjectKind::Blob, &disk.bytes) == b.oid {
        plan.output.actions.push(FsAction::DeleteFile { path });
    } else {
        plan.output.conflicts.push(FsConflict {
            path,
            kind: FsConflictKind::ModifyDelete,
            merged_with_markers: None,
        });
    }
    Ok(())
}

fn handle_target_only<'a, F>(
    store: &impl ObjectStore<'a>,
    t: TreeEntry<'_>,
    prefix: &str,
    depth: u16,
    read_disk: &mut F,
    opts: MergeOpts<'_>,
    plan: &mut Projection<'a>,
) -> Result<(), GitError> using alloc: Alloc<'a>
where
    F: FnMut(&str) -> Option<DiskFile<'a>>,
{
    let path = join_rel(prefix, t)?;
    if t.is_dir() {
        return diff_trees_for_fs(
            store,
            None,
            Some(t.oid),
            path.as_str(),
            depth + 1,
            read_disk,
            opts,
            plan,
        );
    }
    let t_bytes = read_target(store, &path, t)?;
    plan.charge(t_bytes.len())?;
    if let Some(disk) = read_disk(path.as_str()) {
        if normalize_mode(disk.mode) == normalize_mode(t.mode) && disk.bytes.as_slice() == t_bytes.as_slice() {
            return Ok(());
        }
        plan.output.conflicts.push(FsConflict {
            path,
            kind: FsConflictKind::UntrackedOverwrite,
            merged_with_markers: None,
        });
        return Ok(());
    }
    plan.output.actions.push(write_action(path, t.mode, t_bytes));
    Ok(())
}

fn reconcile_modified_file<'a, F>(
    store: &impl ObjectStore<'a>,
    path: Text<'a>,
    b: TreeEntry<'_>,
    t: TreeEntry<'_>,
    read_disk: &mut F,
    opts: MergeOpts<'_>,
    plan: &mut Projection<'a>,
) -> Result<(), GitError> using alloc: Alloc<'a>
where
    F: FnMut(&str) -> Option<DiskFile<'a>>,
{
    let t_bytes = read_target(store, &path, t)?;
    plan.charge(t_bytes.len())?;

    let Some(disk) = read_disk(path.as_str()) else {
        plan.output.conflicts.push(FsConflict {
            path,
            kind: FsConflictKind::DeleteModify,
            merged_with_markers: None,
        });
        return Ok(());
    };

    let disk_oid = oid_of(ObjectKind::Blob, &disk.bytes);
    // Already matches target bytes & mode -> no-op.
    if disk_oid == t.oid && normalize_mode(disk.mode) == normalize_mode(t.mode) {
        return Ok(());
    }
    // Untouched on disk relative to `base_tree` -> fast-path direct write!
    if disk_oid == b.oid && normalize_mode(disk.mode) == normalize_mode(b.mode) {
        plan.output.actions.push(write_action(path, t.mode, t_bytes));
        return Ok(());
    }

    // A symlink target is one value, never a file to line-merge or write as text.
    if [disk.mode, b.mode, t.mode].iter().any(|&mode| normalize_mode(mode) == 0o120000) {
        plan.output.conflicts.push(FsConflict {
            path,
            kind: FsConflictKind::ContentConflict,
            merged_with_markers: None,
        });
        return Ok(());
    }

    // Both local disk and upstream modified this file! Run 3-way line-level merge!
    let b_bytes = read_blob(store, b.oid)?;
    match merge_blobs(&b_bytes, &disk.bytes, &t_bytes, opts, alloc) {
        BlobMerge::Clean(merged) => {
            plan.charge(merged.len())?;
            plan.output.auto_merged_files = plan.output.auto_merged_files.saturating_add(1);
            let mode = if normalize_mode(disk.mode) != normalize_mode(b.mode) {
                normalize_mode(disk.mode)
            } else {
                t.mode
            };
            plan.output.actions.push(FsAction::WriteFile { path, mode, bytes: merged });
        }
        BlobMerge::Conflicted(marked) => {
            plan.charge(marked.len())?;
            plan.output.conflicts.push(FsConflict {
                path,
                kind: FsConflictKind::ContentConflict,
                merged_with_markers: Some(marked),
            });
        }
        BlobMerge::BinaryConflict => {
            plan.output.conflicts.push(FsConflict {
                path,
                kind: FsConflictKind::ContentConflict,
                merged_with_markers: None,
            });
        }
    }
    Ok(())
}

fn read_target<'a>(
    store: &impl ObjectStore<'a>,
    path: &str,
    entry: TreeEntry<'_>,
) -> Result<Scratch<'a, u8>, GitError> using alloc: Alloc<'a> {
    let bytes = read_blob(store, entry.oid)?;
    if entry.mode == 0o120000 && !crate::valid_symlink_target(&bytes, path.matches('/').count()) {
        return Err(GitError { file: GitFile::Worktree, at: 0, kind: ErrorKind::Malformed });
    }
    Ok(bytes)
}

fn write_action<'a>(path: Text<'a>, mode: u32, bytes: Scratch<'a, u8>) -> FsAction<'a> {
    if (mode & 0o170000) == 0o120000 {
        FsAction::WriteSymlink { path, target: bytes }
    } else {
        FsAction::WriteFile { path, mode, bytes }
    }
}

fn normalize_mode(mode: u32) -> u32 {
    match mode & 0o170000 {
        0o120000 => 0o120000,
        _ if mode & 0o111 != 0 => 0o100755,
        _ => 0o100644,
    }
}

fn join_rel<'a>(prefix: &str, entry: TreeEntry<'_>) -> Result<Text<'a>, GitError>
using alloc: Alloc<'a> {
    let name = entry.name;
    if !crate::valid_git_entry(name, entry.mode)
        || prefix.len() + usize::from(!prefix.is_empty()) + name.len() > crate::MAX_PATH_BYTES
    {
        return Err(GitError { file: GitFile::Worktree, at: 0, kind: ErrorKind::Malformed });
    }
    let name_str = core::str::from_utf8(name).map_err(|_| GitError {
        file: GitFile::Worktree,
        at: 0,
        kind: ErrorKind::Malformed,
    })?;
    if prefix.is_empty() {
        return Ok(Text::new(name_str));
    }
    let mut s = guard(CapString::with_capacity(prefix.len() + 1 + name_str.len()), alloc);
    s.0.push_str(prefix);
    s.0.push('/');
    s.0.push_str(name_str);
    Ok(Text::from_guard(s))
}
