//! Git tree parsing, cache-tree-pruned `HEAD`-vs-index staged diff, and symmetric ahead/behind
//! commit-graph divergence solver.
//!
//! All algorithms are strictly bounded by [`Limits`] and allocate only in the caller's [`Alloc`].

#![blaze::sans_io]

use core::cmp::Ordering;

use blaze_git_fetch::{Kind as ObjectKind, Oid, oid_of};
use blaze_hash::{BuildKeyHasher, cap::{Map, Set}};
use blaze_memchr::memchr;
use blaze_own::{
    Alloc,
    cap::{Heap4, String, Vec},
    planted::Planted,
};

use crate::{
    Detail, Divergence, ErrorKind, FileStatus, GitError, GitFile, GitStatusPlant, Limits,
    commit_graph::CommitGraph,
    guarded::{Guarded, Scratch, guard},
    index::{IndexEntry, IndexView},
    storage::git_tree_name_cmp,
};

pub(crate) fn parse_commit(oid: Oid, body: &[u8]) -> Result<blaze_git_fetch::store::Commit<'_>, GitError> {
    if oid_of(ObjectKind::Commit, body) != oid {
        return Err(GitError {
            file: GitFile::CommitObject(oid), at: 0, kind: ErrorKind::ChecksumMismatch,
        });
    }
    parse_commit_body(oid, body)
}

pub(crate) fn parse_commit_body(oid: Oid, body: &[u8]) -> Result<blaze_git_fetch::store::Commit<'_>, GitError> {
    let parsed = blaze_git_fetch::store::Commit::parse(body).map_err(|(at, why)| GitError {
        file: GitFile::CommitObject(oid),
        at,
        kind: ErrorKind::CommitParse(why),
    })?;
    // The fetch parser stops after the committer. Require a complete header
    // block and keep extension headers from redefining the parsed fields.
    let malformed = |at| GitError {
        file: GitFile::CommitObject(oid), at: crate::offset(at), kind: ErrorKind::Malformed,
    };
    if parsed.tree == crate::storage::ZERO_OID {
        return Err(malformed(0usize));
    }
    for (i, parent) in parsed.parents().enumerate() {
        if i >= crate::commit_graph::MAX_PARENTS {
            return Err(GitError {
                file: GitFile::CommitObject(oid), at: crate::offset(i), kind: ErrorKind::BudgetExceeded,
            });
        }
        if parent == crate::storage::ZERO_OID {
            return Err(malformed(0usize));
        }
    }
    let mut pos = 0usize;
    let mut extensions = false;
    while pos < body.len() {
        let rest = body.get(pos..).ok_or_else(|| malformed(pos))?;
        let n = memchr(b'\n', rest).ok_or_else(|| malformed(pos))?;
        let line = rest.get(..n).ok_or_else(|| malformed(pos))?;
        if line.is_empty() {
            return Ok(parsed);
        }
        if line.contains(&0) || (extensions && (line.starts_with(b"tree ")
            || line.starts_with(b"parent ") || line.starts_with(b"author ")
            || line.starts_with(b"committer "))) {
            return Err(malformed(pos));
        }
        extensions |= line.starts_with(b"committer ");
        pos += n + 1;
    }
    Err(malformed(pos))
}

/// One entry in a raw Git tree object (`<octal-mode> <name>\0<20-byte-oid>`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TreeEntry<'b> {
    pub mode: u32,
    pub name: &'b [u8],
    pub oid: Oid,
}

impl TreeEntry<'_> {
    #[inline]
    pub const fn is_dir(self) -> bool {
        self.mode == 0o040000
    }
}

/// Zero-copy streaming parser over a Git tree object's body bytes.
pub struct TreeIter<'b> {
    bytes: &'b [u8],
    pos: usize,
    tree_oid: Oid,
    previous: Option<TreeEntry<'b>>,
}

impl<'b> TreeIter<'b> {
    pub fn new(tree_oid: Oid, bytes: &'b [u8]) -> TreeIter<'b> {
        TreeIter { bytes, pos: 0, tree_oid, previous: None }
    }

    pub fn next_entry(&mut self) -> Result<Option<TreeEntry<'b>>, GitError> {
        if self.pos == 0 && oid_of(ObjectKind::Tree, self.bytes) != self.tree_oid {
            return Err(GitError {
                file: GitFile::TreeObject(self.tree_oid), at: 0, kind: ErrorKind::ChecksumMismatch,
            });
        }
        if self.pos >= self.bytes.len() {
            return Ok(None);
        }
        let start = self.pos;
        let malformed = |at: usize| GitError {
            file: GitFile::TreeObject(self.tree_oid), at: crate::offset(at), kind: ErrorKind::Malformed,
        };
        let rest = self.bytes.get(start..).ok_or_else(|| malformed(start))?;
        let sp = memchr(b' ', rest).ok_or_else(|| malformed(start))?;
        let mode = match rest.get(..sp).ok_or_else(|| malformed(start))? {
            b"40000" => 0o040000,
            b"100644" => 0o100644,
            b"100755" => 0o100755,
            b"120000" => 0o120000,
            b"160000" => 0o160000,
            _ => return Err(malformed(start)),
        };
        let name_start = start + sp + 1;
        let bad_name = malformed(name_start);
        let tail = self.bytes.get(name_start..).ok_or(bad_name)?;
        let nul = memchr(0, tail).ok_or(bad_name)?;
        let name = tail.get(..nul).ok_or(bad_name)?;
        if !crate::valid_git_entry(name, mode) {
            return Err(bad_name);
        }
        if let Some(prev) = self.previous {
            if prev.name == name
                || git_tree_name_cmp(prev.name, prev.is_dir(), name, mode == 0o040000) != Ordering::Less
                || (mode == 0o040000 && prev.name.starts_with(name) && self.has_file(name)?)
            {
                return Err(bad_name);
            }
        }
        let oid_start = name_start + nul + 1;
        let oid = Oid(self.bytes.get(oid_start..).and_then(crate::read_array)
            .ok_or_else(|| malformed(oid_start))?);
        if oid == crate::storage::ZERO_OID {
            return Err(malformed(oid_start));
        }
        self.pos = oid_start + 20;
        self.previous = Some(TreeEntry { mode, name, oid });
        Ok(self.previous)
    }

    // Only a file and directory can be separated in Git order, and every intervening
    // name must extend the file name (e.g. a, a.c, a/). Revisit the validated prefix
    // only in this case so the streaming API needs no allocator.
    fn has_file(&self, name: &[u8]) -> Result<bool, GitError> {
        let mut prior = self.bytes.get(..self.pos).ok_or(GitError {
            file: GitFile::TreeObject(self.tree_oid), at: crate::offset(self.pos), kind: ErrorKind::Malformed,
        })?;
        while !prior.is_empty() {
            let malformed = GitError {
                file: GitFile::TreeObject(self.tree_oid),
                at: crate::offset(self.pos - prior.len()),
                kind: ErrorKind::Malformed,
            };
            let nul = memchr(0, prior).ok_or(malformed)?;
            // All accepted leaf modes are six digits followed by a space.
            if prior.get(5) != Some(&b' ') && prior.get(7..nul).ok_or(malformed)? == name {
                return Ok(true);
            }
            prior = prior.get(nul + 21..).ok_or(malformed)?;
        }
        Ok(false)
    }
}

/// Normalize mode for comparing tree entries against index entries.
#[inline]
const fn normalize_mode(mode: u32) -> u32 {
    match mode & 0o170000 {
        0o100000 => {
            if mode & 0o111 != 0 {
                0o100755
            } else {
                0o100644
            }
        }
        other => other,
    }
}

/// Staged diff counts computed between `HEAD` tree and `.git/index`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct StagedCounts {
    pub added: u32,
    pub modified: u32,
    pub deleted: u32,
    pub typechanged: u32,
}

impl StagedCounts {
    #[inline]
    pub const fn total(self) -> u32 {
        self.added.saturating_add(self.modified).saturating_add(self.deleted).saturating_add(self.typechanged)
    }
}

/// One pending directory comparison between a `HEAD` tree object and a slice of `.git/index`.
pub struct DiffDir<'a> {
    pub prefix: Guarded<'a, String>,
    pub tree_oid: Oid,
    pub cache_node: Option<u32>,
    pub index_start: usize,
    pub index_end: usize,
    pub depth: u16,
}

impl<'a> DiffDir<'a> {
    fn child_path(&self, name: &[u8]) -> Result<Guarded<'a, String>, GitError> using alloc: Alloc<'a> {
        if self.prefix.0.len() + usize::from(!self.prefix.0.is_empty()) + name.len() > crate::MAX_PATH_BYTES {
            return Err(GitError {
                file: GitFile::TreeObject(self.tree_oid), at: 0, kind: ErrorKind::BudgetExceeded,
            });
        }
        let name = core::str::from_utf8(name).map_err(|e| GitError {
            file: GitFile::TreeObject(self.tree_oid), at: crate::offset(e.valid_up_to()), kind: ErrorKind::Malformed,
        })?;
        let mut path = guard(String::from_str(self.prefix.0.as_str()), alloc);
        if !path.0.is_empty() {
            path.0.push('/');
        }
        path.0.push_str(name);
        Ok(path)
    }
}

/// Incremental sans-IO staged-diff engine with `TREE` cache-tree subtree pruning.
pub struct StagedDiff<'a> {
    queue: Guarded<'a, Vec<DiffDir<'a>>>,
    pub counts: StagedCounts,
    /// Per-path staged changes (populated only when `detail == Detail::Full`).
    pub staged_entries: Guarded<'a, Vec<(Guarded<'a, String>, FileStatus)>>,
    detail: Detail,
    limits: Limits,
    remaining_entries: u32,
}

impl<'a> StagedDiff<'a> {
    /// Start diffing `head_tree` against `index`.
    ///
    /// Returns immediately with an empty queue (0 tree reads!) when `index`'s root cache-tree OID
    /// equals `head_tree`.
    pub fn start(
        head_tree: Option<Oid>,
        index: IndexView<'_>,
        detail: Detail,
        limits: Limits,
        alloc: Alloc<'a>,
        plant: impl Planted<GitStatusPlant>,
    ) -> StagedDiff<'a> {
        with alloc = alloc {
            Self::start_inner(head_tree, index, detail, limits, plant)
        }
    }

    fn start_inner(
        head_tree: Option<Oid>,
        index: IndexView<'_>,
        detail: Detail,
        limits: Limits,
        plant: impl Planted<GitStatusPlant>,
    ) -> StagedDiff<'a> using alloc: Alloc<'a> {
        let mut diff = StagedDiff {
            queue: guard(Vec::new(), alloc),
            counts: StagedCounts::default(),
            staged_entries: guard(Vec::new(), alloc),
            detail,
            limits,
            // The caller's untracked scan budget does not apply to staged paths.
            remaining_entries: Limits::SHIPPED.most_worktree_entries,
        };
        if plant.has(GitStatusPlant::SkipStagedDiff) {
            return diff;
        }

        let Some(root_tree) = head_tree else {
            // Unborn HEAD: all stage-0 paths are index-only.
            diff.record_index_only(index, index.entries);
            return diff;
        };
        if index.cache_tree_root_oid() == Some(root_tree) {
            return diff;
        }

        let root_node = index.cache_tree.and_then(|nodes| (!nodes.is_empty()).then_some(0u32));
        diff.queue.0.push(DiffDir {
            prefix: guard(String::new(), alloc),
            tree_oid: root_tree,
            cache_node: root_node,
            index_start: 0,
            index_end: index.entries.len(),
            depth: 0,
        });
        diff
    }

    pub fn is_done(&self) -> bool {
        self.queue.0.is_empty() || (self.detail == Detail::Presence && self.counts.total() > 0)
    }

    /// Collect all tree OIDs needed by currently queued directories.
    pub fn needed_trees(&self, out: &mut Vec<Oid>) -> Result<(), GitError> using alloc: Alloc<'_> {
        out.clear();
        let mut seen = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);
        self.append_missing_trees(out, &mut seen.0, |_| false)
    }

    /// Preserve queue order across repeated subtrees, sharing the request set with
    /// the commit walker. Cached trees need no slot in the batch.
    pub(crate) fn append_missing_trees(
        &self,
        out: &mut Vec<Oid>,
        seen: &mut Set<Oid, BuildKeyHasher>,
        cached: impl Fn(&Oid) -> bool,
    ) -> Result<(), GitError> using alloc: Alloc<'_> {
        if self.is_done() {
            return Ok(());
        }
        for item in self.queue.0.iter() {
            if !cached(&item.tree_oid) && !seen.contains(&item.tree_oid) {
                let file = GitFile::TreeObject(item.tree_oid);
                out.try_reserve(1).map_err(|why| GitError::allocation(file, out.len(), why))?;
                seen.try_insert(item.tree_oid).map_err(|err| GitError::allocation(file, out.len(), err.why))?;
                out.push(item.tree_oid);
            }
        }
        Ok(())
    }

    /// Advance all currently queued directories using `resolve_tree` (which returns the raw tree
    /// object body for each OID requested in [`Self::needed_trees`]).
    pub fn step<'t>(
        &mut self,
        index: IndexView<'_>,
        resolve_tree: impl FnMut(Oid) -> Option<&'t [u8]>,
    ) -> Result<(), GitError> {
        with alloc = self.queue.1 {
            self.step_inner(index, resolve_tree)
        }
    }

    fn step_inner<'t>(
        &mut self,
        index: IndexView<'_>,
        mut resolve_tree: impl FnMut(Oid) -> Option<&'t [u8]>,
    ) -> Result<(), GitError> using alloc: Alloc<'a>
    {
        if self.is_done() {
            self.queue.0.clear();
            return Ok(());
        }
        let batch = core::mem::replace(&mut self.queue, guard(Vec::new(), alloc));
        for dir in batch.0.iter() {
            if self.detail == Detail::Presence && self.counts.total() > 0 {
                break;
            }
            let Some(tree_bytes) = resolve_tree(dir.tree_oid) else {
                return Err(GitError {
                    file: GitFile::TreeObject(dir.tree_oid),
                    at: 0,
                    kind: ErrorKind::ObjectMissing(dir.tree_oid),
                });
            };
            if crate::offset(tree_bytes.len()) > self.limits.most_object_bytes {
                return Err(GitError {
                    file: GitFile::TreeObject(dir.tree_oid), at: 0, kind: ErrorKind::BudgetExceeded,
                });
            }
            self.diff_one_dir(index, dir, tree_bytes)?;
        }
        Ok(())
    }

    fn diff_one_dir(
        &mut self,
        index: IndexView<'_>,
        dir: &DiffDir<'a>,
        tree_bytes: &[u8],
    ) -> Result<(), GitError> using alloc: Alloc<'a>
    {
        let prefix_len = if dir.prefix.0.is_empty() { 0 } else { dir.prefix.0.len() + 1 };
        let mut tree_iter = TreeIter::new(dir.tree_oid, tree_bytes);
        let mut next_tree = tree_iter.next_entry()?;
        let mut idx_pos = dir.index_start;
        let mut pending_group: Option<(&[u8], bool, usize, usize)> = None;
        let bad_index = GitError { file: GitFile::Index, at: crate::offset(idx_pos), kind: ErrorKind::Malformed };
        if dir.index_end > index.entries.len() {
            return Err(bad_index);
        }

        loop {
            if self.detail == Detail::Presence && self.counts.total() > 0 {
                return Ok(());
            }

            // Determine next index group (either a direct file entry or a subdirectory span).
            let idx_group = if pending_group.is_some() {
                pending_group.take()
            } else if idx_pos < dir.index_end {
                let first_path = index.path_bytes(index.entries.get(idx_pos).ok_or(bad_index)?);
                let rel = first_path.get(prefix_len..).ok_or(bad_index)?;
                if let Some(slash) = memchr(b'/', rel) {
                    let sub_name = rel.get(..slash).ok_or(bad_index)?;
                    let sub_full_len = prefix_len + slash;
                    let mut group_end = idx_pos + 1;
                    while group_end < dir.index_end {
                        let p = index.path_bytes(index.entries.get(group_end).ok_or(bad_index)?);
                        if p.get(prefix_len..sub_full_len) == Some(sub_name)
                            && p.get(sub_full_len) == Some(&b'/')
                        {
                            group_end += 1;
                        } else {
                            break;
                        }
                    }
                    Some((sub_name, true, idx_pos, group_end))
                } else {
                    Some((rel, false, idx_pos, idx_pos + 1))
                }
            } else {
                None
            };

            // Repeated subtrees can expand into many more files than directory nodes.
            if next_tree.is_some() || idx_group.is_some() {
                self.remaining_entries = self.remaining_entries.checked_sub(1).ok_or(GitError {
                    file: GitFile::TreeObject(dir.tree_oid), at: 0, kind: ErrorKind::BudgetExceeded,
                })?;
            }
            match (next_tree, idx_group) {
                (None, None) => break,
                (Some(te), None) => {
                    self.record_head_only(index, te, dir)?;
                    next_tree = tree_iter.next_entry()?;
                }
                (None, Some((_, _, g_start, g_end))) => {
                    self.record_index_only(index, index.entries.get(g_start..g_end).ok_or(bad_index)?);
                    idx_pos = g_end;
                }
                (Some(te), Some((idx_name, idx_is_dir, g_start, g_end))) => {
                    match git_tree_name_cmp(te.name, te.is_dir(), idx_name, idx_is_dir) {
                        Ordering::Less => {
                            // A run of HEAD-only siblings must not rescan the same index span.
                            pending_group = idx_group;
                            self.record_head_only(index, te, dir)?;
                            next_tree = tree_iter.next_entry()?;
                        }
                        Ordering::Greater => {
                            self.record_index_only(index, index.entries.get(g_start..g_end).ok_or(bad_index)?);
                            idx_pos = g_end;
                        }
                        Ordering::Equal => {
                            if te.is_dir() && idx_is_dir {
                                // Check cache-tree subtree pruning!
                                let child_cache = dir
                                    .cache_node
                                    .and_then(|parent_node| index.cache_tree_find_child(parent_node, te.name));
                                let pruned = child_cache.is_some_and(|c_idx| {
                                    index
                                        .cache_tree
                                        .and_then(|nodes| nodes.get(crate::index32(c_idx)))
                                        .and_then(|node| node.oid)
                                        == Some(te.oid)
                                });
                                if !pruned {
                                    self.enqueue_subdir(
                                        dir,
                                        te.name,
                                        te.oid,
                                        child_cache,
                                        g_start,
                                        g_end,
                                    )?;
                                }
                            } else if !te.is_dir() && !idx_is_dir {
                                let entry = index.entries.get(g_start).ok_or(bad_index)?;
                                if !entry.intent_to_add {
                                    let head_type = te.mode & 0o170000;
                                    let idx_type = entry.mode & 0o170000;
                                    if head_type != idx_type {
                                        self.counts.typechanged =
                                            self.counts.typechanged.saturating_add(1);
                                        self.record_staged_bytes(
                                            index.path_bytes(entry),
                                            FileStatus::TypeChanged,
                                        );
                                    } else if te.oid != entry.oid
                                        || normalize_mode(te.mode) != normalize_mode(entry.mode)
                                    {
                                        self.counts.modified =
                                            self.counts.modified.saturating_add(1);
                                        self.record_staged_bytes(
                                            index.path_bytes(entry),
                                            FileStatus::Modified,
                                        );
                                    }
                                }
                            } else if te.is_dir() && !idx_is_dir {
                                // Directory replaced by file in index.
                                self.record_head_only(index, te, dir)?;
                                self.record_index_only(index, index.entries.get(g_start..g_end).ok_or(bad_index)?);
                            } else {
                                // File replaced by directory in index.
                                self.record_head_only(index, te, dir)?;
                                self.record_index_only(index, index.entries.get(g_start..g_end).ok_or(bad_index)?);
                            }
                            next_tree = tree_iter.next_entry()?;
                            idx_pos = g_end;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn record_staged_bytes(&mut self, path: &[u8], status: FileStatus) using alloc: Alloc<'a> {
        if self.detail != Detail::Full {
            return;
        }
        if let Ok(s) = core::str::from_utf8(path) {
            self.staged_entries.0.push((guard(String::from_str(s), alloc), status));
        }
    }

    fn record_head_only(
        &mut self,
        index: IndexView<'_>,
        te: TreeEntry<'_>,
        dir: &DiffDir<'a>,
    ) -> Result<(), GitError> using alloc: Alloc<'a>
    {
        if te.is_dir() {
            // Even a non-empty Git tree may consist entirely of empty directories.
            self.enqueue_subdir(dir, te.name, te.oid, None, 0, 0)
        } else {
            // Skip paths that are unmerged conflicts in the index (stages 1..=3): Git reports
            // them as unmerged (`UU`/`UD`/etc.), not as staged deletions.
            if !index.conflicts.is_empty() || self.detail == Detail::Full {
                let full = dir.child_path(te.name)?;
                if !index.conflicts.is_empty() && index.has_conflict(full.0.as_bytes()) {
                    return Ok(());
                }
                self.counts.deleted = self.counts.deleted.saturating_add(1);
                if self.detail == Detail::Full && !full.0.is_empty() {
                    self.staged_entries.0.push((full, FileStatus::Deleted));
                }
            } else {
                self.counts.deleted = self.counts.deleted.saturating_add(1);
            }
            Ok(())
        }
    }

    fn record_index_only(&mut self, index: IndexView<'_>, entries: &[IndexEntry]) using alloc: Alloc<'a> {
        for entry in entries {
            if !entry.intent_to_add {
                self.counts.added = self.counts.added.saturating_add(1);
                if self.detail == Detail::Full {
                    self.record_staged_bytes(index.path_bytes(entry), FileStatus::Added);
                }
                if self.detail == Detail::Presence {
                    return;
                }
            }
        }
    }

    fn enqueue_subdir(
        &mut self,
        parent: &DiffDir<'a>,
        name: &[u8],
        tree_oid: Oid,
        cache_node: Option<u32>,
        index_start: usize,
        index_end: usize,
    ) -> Result<(), GitError> using alloc: Alloc<'a>
    {
        let most = self.limits.most_dir_depth.min(u16::try_from(crate::MAX_PATH_DEPTH - 1).unwrap_or(u16::MAX));
        if parent.depth >= most {
            return Err(GitError {
                file: GitFile::TreeObject(tree_oid),
                at: 0,
                kind: ErrorKind::DepthExceeded { most },
            });
        }
        self.queue.0.push(DiffDir {
            prefix: parent.child_path(name)?,
            tree_oid,
            cache_node,
            index_start,
            index_end,
            depth: parent.depth + 1,
        });
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Symmetric Ahead/Behind Commit-Graph Divergence Solver
// ---------------------------------------------------------------------------

const COLOR_HEAD: u8 = 1;
const COLOR_UPSTREAM: u8 = 2;
const COLOR_COMMON: u8 = 3;
const COLOR_MASK: u8 = 3;
/// Bit set on a commit in `colors` while it is queued in `heap` as a non-common commit.
/// Cleared either when popped or when upgraded to `COLOR_COMMON`, guaranteeing `non_common_in_heap`
/// stays exact even when a queued `HEAD`/`UPSTREAM` commit becomes `COMMON` before it is popped.
const IN_HEAP_NON_COMMON: u8 = 4;

/// Priority-queue key for commit traversal: highest `(generation, commit_time)` pops first
/// (`Heap4` is a min-heap, so we invert the order via `Reverse`-like wrapper).
#[derive(Clone, Copy, PartialEq, Eq)]
struct QueueItem {
    generation: u32,
    commit_time: u64,
    oid: Oid,
}

impl Ord for QueueItem {
    fn cmp(&self, other: &Self) -> Ordering {
        // Min-heap pops smallest: invert so largest (generation, commit_time) pops first!
        other
            .generation
            .cmp(&self.generation)
            .then_with(|| other.commit_time.cmp(&self.commit_time))
            .then_with(|| self.oid.cmp(&other.oid))
    }
}

impl PartialOrd for QueueItem {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Parent links and ordering hints for one commit, from either `CommitGraph` or a raw commit object.
#[derive(Clone, Copy)]
pub struct CommitInfo {
    pub generation: u32,
    pub commit_time: u64,
    /// Values above eight mean the fixed array cannot represent this commit.
    pub parent_count: u8,
    pub parents: [Oid; 8],
}

impl CommitInfo {
    pub fn from_raw_commit(commit: &blaze_git_fetch::store::Commit<'_>) -> CommitInfo {
        let mut parents = [Oid([0u8; 20]); 8];
        let mut count = 0u8;
        for p in commit.parents() {
            let Some(slot) = parents.get_mut(usize::from(count)) else {
                count += 1;
                break;
            };
            *slot = p;
            count += 1;
        }
        CommitInfo {
            generation: 0,
            commit_time: u64::try_from(commit.committed).unwrap_or(0),
            parent_count: count,
            parents,
        }
    }

    pub fn from_graph(graph: &CommitGraph<'_, '_>, oid: &Oid) -> Option<CommitInfo> {
        let gc = graph.lookup(oid)?;
        let (_, layer, _) = graph.locate(gc.graph_pos)?;
        let mut parents = [Oid([0u8; 20]); 8];
        let mut count = 0u8;
        let mut valid = Some(());
        layer.visit_parents(&gc, |pos| {
            if let Some(slot) = parents.get_mut(usize::from(count)) {
                if let Some(parent) = graph.oid_of(pos) {
                    *slot = parent;
                } else {
                    valid = None;
                }
            }
            // Nine marks an octopus merge beyond the walker's inline limit.
            count = (count + 1).min(9);
        });
        valid?;
        Some(CommitInfo {
            generation: gc.generation,
            commit_time: gc.commit_time,
            parent_count: count,
            parents,
        })
    }
}

/// Outcome of one step of [`AheadBehindWalker`].
pub enum WalkStep {
    /// Need parent metadata for these commits (not found in `CommitGraph`).
    NeedCommits,
    /// Finished computing divergence.
    Done(Divergence),
}

/// Incremental sans-IO symmetric ahead/behind walker (`paint_down_to_common` + count).
///
/// Uses `CommitGraph` for O(1) zero-IO lookup whenever available, and only requests raw commit
/// objects when a commit is absent from the commit-graph.
pub struct AheadBehindWalker<'a> {
    head: Oid,
    upstream: Oid,
    colors: Guarded<'a, Map<Oid, u8, BuildKeyHasher>>,
    info_cache: Guarded<'a, Map<Oid, CommitInfo, BuildKeyHasher>>,
    heap: Guarded<'a, Heap4<QueueItem>>,
    /// Commits we need raw commit objects for before continuing.
    pending_lookup: Scratch<'a, Oid>,
    /// Commits queued to be pushed once their `CommitInfo` arrives.
    pending_push: Scratch<'a, (Oid, u8)>,
    non_common_in_heap: usize,
    explored: u32,
    most_commits: u32,
    done: Option<Divergence>,
}

impl<'a> AheadBehindWalker<'a> {
    pub fn new(head: Oid, upstream: Oid, limits: Limits, alloc: Alloc<'a>) -> AheadBehindWalker<'a> {
        with alloc = alloc {
            Self::new_inner(head, upstream, limits)
        }
    }

    fn new_inner(head: Oid, upstream: Oid, limits: Limits) -> Self using alloc: Alloc<'a> {
        let mut colors = guard(Map::with_capacity_and_hasher(64, BuildKeyHasher::default()), alloc);
        let info_cache = guard(Map::with_capacity_and_hasher(64, BuildKeyHasher::default()), alloc);
        let heap = guard(Heap4::new(), alloc);
        let pending_lookup = Scratch::new();
        let mut pending_push = Scratch::new();

        let done = if head == upstream {
            Some(Divergence::Equal)
        } else {
            colors.0.insert(head, COLOR_HEAD);
            colors.0.insert(upstream, COLOR_UPSTREAM);
            pending_push.push((head, COLOR_HEAD));
            pending_push.push((upstream, COLOR_UPSTREAM));
            None
        };

        AheadBehindWalker {
            head,
            upstream,
            colors,
            info_cache,
            heap,
            pending_lookup,
            pending_push,
            non_common_in_heap: 0,
            explored: 0,
            most_commits: limits.most_commits.min(crate::merge::MergeLimits::SHIPPED.most_commits),
            done,
        }
    }

    pub fn missing_commits(&self) -> &[Oid] {
        &self.pending_lookup
    }

    /// Supply `CommitInfo` parsed from loose/pack commit objects for previously requested OIDs.
    pub fn supply_commit(&mut self, oid: Oid, info: CommitInfo) {
        with alloc = self.info_cache.1 {
            if self.colors.0.get(&oid).is_some() {
                self.info_cache.0.insert(oid, info);
            }
        }
    }

    /// Run as far as possible using `graph` (if present) and cached commit metadata.
    pub fn advance(
        &mut self,
        graph: Option<&CommitGraph<'_, '_>>,
        plant: impl Planted<GitStatusPlant>,
    ) -> WalkStep {
        with alloc = self.colors.1 {
            self.advance_inner(graph, plant)
        }
    }

    fn advance_inner(
        &mut self,
        graph: Option<&CommitGraph<'_, '_>>,
        plant: impl Planted<GitStatusPlant>,
    ) -> WalkStep using alloc: Alloc<'a> {
        if let Some(div) = self.done {
            return WalkStep::Done(div);
        }

        // First flush any `pending_push` whose CommitInfo is now available.
        self.pending_lookup.clear();
        let mut still_waiting = Scratch::new();
        let mut i = 0;
        while let Some(&(oid, color)) = self.pending_push.get(i) {
            i += 1;
            if let Some(info) = self.lookup_info(oid, graph) {
                self.heap.0.push(QueueItem {
                    generation: info.generation,
                    commit_time: info.commit_time,
                    oid,
                });
                let cur = self.colors.0.get(&oid).copied().unwrap_or(0);
                if (cur & COLOR_MASK) != COLOR_COMMON && (cur & IN_HEAP_NON_COMMON) == 0 {
                    self.colors.0.insert(oid, cur | IN_HEAP_NON_COMMON);
                    self.non_common_in_heap += 1;
                }
            } else {
                still_waiting.push((oid, color));
                // Filtering a distinct batch preserves first-seen order and uniqueness.
                self.pending_lookup.push(oid);
            }
        }
        self.pending_push = still_waiting;
        if !self.pending_lookup.is_empty() {
            return WalkStep::NeedCommits;
        }

        // Main paint-down-to-common loop.
        while self.non_common_in_heap > 0 {
            if self.explored >= self.most_commits {
                return self.capped();
            }
            let Some(item) = self.heap.0.pop() else {
                break;
            };
            let raw_flags = self.colors.0.get(&item.oid).copied().unwrap_or(0);
            let my_color = raw_flags & COLOR_MASK;
            if raw_flags & IN_HEAP_NON_COMMON != 0 {
                self.colors.0.insert(item.oid, my_color);
                self.non_common_in_heap -= 1;
            }
            self.explored += 1;

            let Some(info) = self.lookup_info(item.oid, graph) else {
                // Re-queue to fetch info.
                self.pending_push.push((item.oid, my_color));
                self.pending_lookup.push(item.oid);
                return WalkStep::NeedCommits;
            };

            if usize::from(info.parent_count) > info.parents.len() {
                return self.capped();
            }
            let parent_limit = if plant.has(GitStatusPlant::SkipMergeSecondParent) {
                usize::from(info.parent_count.min(1))
            } else {
                usize::from(info.parent_count)
            };

            let mut need_fetch = false;
            for &parent in info.parents.iter().take(parent_limit) {
                let prev_flags = self.colors.0.get(&parent).copied().unwrap_or(0);
                let prev_color = prev_flags & COLOR_MASK;
                let next_color = prev_color | my_color;
                if next_color == prev_color {
                    continue;
                }
                let mut next_flags = next_color;
                if next_color == COLOR_COMMON && (prev_flags & IN_HEAP_NON_COMMON) != 0 {
                    // This parent was already sitting in the heap as non-common: cancel its count!
                    self.non_common_in_heap -= 1;
                } else if prev_flags & IN_HEAP_NON_COMMON != 0 {
                    next_flags |= IN_HEAP_NON_COMMON;
                }
                self.colors.0.insert(parent, next_flags);
                if let Some(p_info) = self.lookup_info(parent, graph) {
                    self.heap.0.push(QueueItem {
                        generation: p_info.generation,
                        commit_time: p_info.commit_time,
                        oid: parent,
                    });
                    if next_color != COLOR_COMMON && (next_flags & IN_HEAP_NON_COMMON) == 0 {
                        self.colors.0.insert(parent, next_flags | IN_HEAP_NON_COMMON);
                        self.non_common_in_heap += 1;
                    }
                } else {
                    self.pending_push.push((parent, next_color));
                    // Each batch comes from one commit. A repeated parent already
                    // has my_color and skips this branch at the color comparison.
                    self.pending_lookup.push(parent);
                    need_fetch = true;
                }
            }
            if need_fetch {
                return WalkStep::NeedCommits;
            }
        }

        let (ahead, behind) = self.tally();
        let div = if ahead == 0 && behind == 0 && self.head == self.upstream {
            Divergence::Equal
        } else {
            Divergence::Counted { ahead, behind }
        };
        self.done = Some(div);
        WalkStep::Done(div)
    }

    fn lookup_info(&mut self, oid: Oid, graph: Option<&CommitGraph<'_, '_>>) -> Option<CommitInfo>
        using alloc: Alloc<'a>
    {
        if let Some(&info) = self.info_cache.0.get(&oid) {
            return Some(info);
        }
        if let Some(g) = graph {
            if let Some(info) = CommitInfo::from_graph(g, &oid) {
                self.info_cache.0.insert(oid, info);
                return Some(info);
            }
        }
        None
    }

    fn capped(&mut self) -> WalkStep {
        // Pending walks can still repaint every observed single-sided ancestor as common.
        let div = Divergence::Capped { ahead_at_least: 0, behind_at_least: 0 };
        self.done = Some(div);
        WalkStep::Done(div)
    }

    fn tally(&self) -> (u32, u32) {
        let mut ahead = 0u32;
        let mut behind = 0u32;
        for (_, &flags) in self.colors.0.iter() {
            let color = flags & COLOR_MASK;
            if color == COLOR_HEAD {
                ahead = ahead.saturating_add(1);
            } else if color == COLOR_UPSTREAM {
                behind = behind.saturating_add(1);
            }
        }
        (ahead, behind)
    }
}
