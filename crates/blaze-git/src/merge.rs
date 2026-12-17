//! Sans-IO, ORT-style (Ostensibly Recursive's Twin) 3-way Git merge engine.
//!
//! Operates directly over any [`ObjectStore`] with zero working-tree IO, zero `std`, and zero
//! third-party dependencies:
//! - **Merge-base / LCA solver** ([`find_merge_bases`]): finds minimal lowest common ancestors
//!   using optional [`CommitGraph`] generation numbers (O(d log N), zero commit decompression) or
//!   commit objects in `ObjectStore`, and handles criss-cross merges via virtual merge-base trees.
//! - **O(changed-subtrees) 3-way tree merge** ([`merge_trees`]): skips any subtree where
//!   `ours == theirs`, `base == ours`, or `base == theirs` in O(1) without reading a single child
//!   tree or blob, and records `MergeStats::subtrees_skipped` for floor verification.
//! - **Content-level 3-way line merge** ([`merge_blobs`]): binary detection (`NUL` in first 8 KiB),
//!   bounded Myers O(ND) shortest-edit-script line diff, and 3-way hunk reconciliation emitting
//!   standard Git conflict markers (`merge` or `diff3`).

#![blaze::sans_io]

use core::cmp::Reverse;

use blaze_git_fetch::{Kind as ObjectKind, Oid, store::Commit};
use blaze_hash::{BuildKeyHasher, cap::{Map, Set}};
use blaze_memchr::memchr;
use blaze_own::{
    Alloc,
    cap::{Heap4, String as CapString, Vec as CapVec},
    planted::{NoPlant, Planted},
};

use crate::{
    ErrorKind, GitError, GitFile,
    commit_graph::CommitGraph,
    guarded::{Guarded, Scratch, Text, guard},
    objects::TreeIter,
    plant::GitEnginePlant,
    storage::{ObjectStore, TreeBuildEntry, encode_tree_into, read_verified},
};

/// Bounds on every merge walk and diff step (rule `bounded-progress`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MergeLimits {
    /// Maximum commits explored when computing merge bases.
    pub most_commits: u32,
    /// Maximum tree nesting depth.
    pub most_tree_depth: u16,
    /// Maximum recursive virtual merge-base depth for criss-cross histories.
    pub most_virtual_depth: u8,
    /// Maximum Myers diff edit distance `d` per file before falling back to whole-file conflict.
    pub most_diff_d: usize,
    /// Maximum lines per blob for line-level diff.
    pub most_lines: usize,
}

impl MergeLimits {
    pub const SHIPPED: MergeLimits = MergeLimits {
        most_commits: 65_536,
        most_tree_depth: 128,
        most_virtual_depth: 8,
        most_diff_d: 4_096,
        most_lines: 250_000,
    };
}

/// Conflict marker rendering style.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConflictStyle {
    /// Standard two-way markers (`<<<<<<<`, `=======`, `>>>>>>>`).
    Merge,
    /// Three-way markers including the base section (`|||||||`).
    Diff3,
}

/// Options for [`merge_commits`] and [`merge_trees`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MergeOpts<'b> {
    pub ours_label: &'b str,
    pub base_label: &'b str,
    pub theirs_label: &'b str,
    pub conflict_style: ConflictStyle,
    pub detect_exact_renames: bool,
    pub limits: MergeLimits,
}

impl<'b> MergeOpts<'b> {
    pub const DEFAULT: MergeOpts<'static> = MergeOpts {
        ours_label: "ours",
        base_label: "base",
        theirs_label: "theirs",
        conflict_style: ConflictStyle::Merge,
        detect_exact_renames: true,
        limits: MergeLimits::SHIPPED,
    };
}

/// Kind of conflict detected during a 3-way tree merge.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConflictKind {
    /// Both sides modified the same text file with overlapping differing edits.
    Content,
    /// Both sides modified the same binary file differently.
    Binary,
    /// Both sides added different content at the same path with no base entry.
    AddAdd,
    /// One side modified a file while the other side deleted it.
    ModifyDelete,
    /// One side has a directory and the other side has a file/symlink at the same path.
    DirectoryFile,
    /// Both sides changed the entry mode incompatibly (e.g. file vs symlink or 644 vs 755).
    Mode,
}

/// One tree entry reference `(mode, oid)` stored for conflict stage 1 (base), 2 (ours), 3 (theirs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StageEntry {
    pub mode: u32,
    pub oid: Oid,
}

/// One structured conflict emitted by [`merge_trees`] or [`merge_commits`].
#[derive(PartialEq, Eq, Debug)]
pub struct MergeConflict<'a> {
    pub path: Text<'a>,
    pub kind: ConflictKind,
    pub base: Option<StageEntry>,
    pub ours: Option<StageEntry>,
    pub theirs: Option<StageEntry>,
}

/// High-level outcome of [`merge_commits`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MergeStatus {
    /// `theirs` is already an ancestor of `ours` (or equal): no work needed.
    AlreadyUpToDate,
    /// `ours` is a strict ancestor of `theirs`: fast-forward to `theirs`.
    FastForward,
    /// Clean 3-way merge with zero conflicts.
    MergedClean,
    /// 3-way merge completed with one or more conflicts recorded in `conflicts`.
    Conflicted,
}

/// Cost counters proving O(changed) subtree pruning.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct MergeStats {
    pub subtrees_skipped: u32,
    pub subtrees_merged: u32,
    pub blobs_merged: u32,
    pub renames_detected: u32,
}

/// Complete output of [`merge_commits`] or [`merge_trees`].
#[derive(PartialEq, Eq, Debug)]
pub struct MergeResult<'a> {
    pub status: MergeStatus,
    pub tree: Oid,
    pub bases: Scratch<'a, Oid>,
    pub conflicts: Scratch<'a, MergeConflict<'a>>,
    pub stats: MergeStats,
}

// ---------------------------------------------------------------------------
// Merge-base / LCA solver
// ---------------------------------------------------------------------------

const FLAG_OURS: u8 = 1 << 0;
const FLAG_THEIRS: u8 = 1 << 1;
const FLAG_BOTH: u8 = FLAG_OURS | FLAG_THEIRS;
const FLAG_STALE: u8 = 1 << 2;

struct AncNode<'a> {
    flags: u8,
    queued: bool,
    generation: u32,
    commit_time: u64,
    parents: Scratch<'a, Oid>,
}

fn load_commit_meta<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    graph: Option<&CommitGraph<'_, 'a>>,
    oid: Oid,
    discovered: usize,
    most_commits: u32,
    remaining_edges: &mut usize,
    scratch: &mut CapVec<u8>,
) -> Result<(u32, u64, Scratch<'a, Oid>), GitError> using alloc: Alloc<'a> {
    // A wide merge can discover many commits before the next queue pop.
    let most = most_commits.min(MergeLimits::SHIPPED.most_commits);
    if discovered >= crate::index32(most) {
        return Err(GitError {
            file: GitFile::Merge, at: crate::offset(discovered) + 1, kind: ErrorKind::BudgetExceeded,
        });
    }
    if let Some((g, c, layer_idx)) = graph.and_then(|g| {
        let c = g.lookup(&oid)?;
        let (layer_idx, _) = g.get(c.graph_pos)?;
        Some((g, c, layer_idx))
    }) {
        let mut parents = Scratch::new();
        let mut p_positions = Scratch::new();
        g.parents_into(layer_idx, &c, &mut p_positions)?;
        *remaining_edges = remaining_edges.checked_sub(p_positions.len()).ok_or(GitError {
            file: GitFile::Merge, at: crate::offset(discovered), kind: ErrorKind::BudgetExceeded,
        })?;
        for &p in p_positions.iter() {
            parents.push(g.oid_of(p).ok_or(GitError {
                file: GitFile::Merge, at: u64::from(p), kind: ErrorKind::Malformed,
            })?);
        }
        return Ok((c.generation, c.commit_time, parents));
    }
    let parsed = read_commit(store, oid, scratch)?;
    let mut parents = Scratch::new();
    for p in parsed.parents() {
        *remaining_edges = remaining_edges.checked_sub(1).ok_or(GitError {
            file: GitFile::Merge, at: crate::offset(discovered), kind: ErrorKind::BudgetExceeded,
        })?;
        parents.push(p);
    }
    Ok((0, u64::try_from(parsed.committed).unwrap_or(0), parents))
}

/// Finds all minimal Lowest Common Ancestors (merge bases) of `ours` and `theirs`, ordered
/// deterministically (newest commit time / OID first).
pub fn find_merge_bases<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    graph: Option<&CommitGraph<'_, 'a>>,
    ours: Oid,
    theirs: Oid,
    limits: MergeLimits,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, Oid>, GitError> {
    with alloc = alloc { find_merge_bases_in(store, graph, ours, theirs, limits) }
}

pub(crate) fn find_merge_bases_in<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    graph: Option<&CommitGraph<'_, 'a>>,
    ours: Oid,
    theirs: Oid,
    limits: MergeLimits,
) -> Result<Scratch<'a, Oid>, GitError> using alloc: Alloc<'a> {
    if ours == theirs {
        let mut out = Scratch::with_capacity(1);
        out.push(ours);
        return Ok(out);
    }

    let mut nodes = guard(Map::<Oid, AncNode<'a>, _>::with_capacity_and_hasher(
        64, BuildKeyHasher::default(),
    ), alloc);
    let mut scratch = Scratch::new();

    // Queue of commits to propagate flags from; always pop highest (generation, commit_time) first
    // so common ancestors are discovered before exploring arbitrarily deep history.
    let mut queue = guard(Heap4::new(), alloc);
    // One slot per queued commit. A flag change never alters its priority.
    let mut live = 0usize;
    // A commit count alone does not bound the retained edges of wide merges.
    let mut remaining_edges = 1usize << 20;
    for (seed, flag) in [(ours, FLAG_OURS), (theirs, FLAG_THEIRS)] {
        let (generation, time, parents) =
            load_commit_meta(store, graph, seed, nodes.0.len(), limits.most_commits,
                &mut remaining_edges, &mut scratch)?;
        nodes.0.insert(seed, AncNode {
            flags: flag, queued: true, generation, commit_time: time, parents,
        });
        queue.0.push(Reverse((generation, time, seed)));
        live += 1;
    }

    let mut visited = 0u64;
    let mut common = Scratch::new();

    while live != 0 {
        let malformed = GitError { file: GitFile::Merge, at: visited, kind: ErrorKind::Malformed };
        let Reverse((_, _, cur_oid)) = queue.0.pop().ok_or(malformed)?;
        visited += 1;
        if visited > u64::from(limits.most_commits) {
            return Err(GitError {
                file: GitFile::Merge,
                at: visited,
                kind: ErrorKind::BudgetExceeded,
            });
        }

        let (prop_flags, parents_copy) = {
            let node = nodes.0.get_mut(&cur_oid).ok_or(malformed)?;
            node.queued = false;
            if node.flags & FLAG_STALE == 0 {
                live = live.checked_sub(1).ok_or(malformed)?;
                if node.flags & FLAG_BOTH == FLAG_BOTH {
                    common.push(cur_oid);
                    node.flags |= FLAG_STALE;
                }
            }
            let mut ps = Scratch::with_capacity(node.parents.len());
            ps.extend_from_slice(&node.parents);
            (node.flags, ps)
        };

        for &p_oid in parents_copy.iter() {
            if let Some(parent) = nodes.0.get_mut(&p_oid) {
                let before = parent.flags;
                parent.flags |= prop_flags;
                if parent.queued {
                    if before & FLAG_STALE == 0 && parent.flags & FLAG_STALE != 0 {
                        live = live.checked_sub(1).ok_or(malformed)?;
                    }
                    continue;
                }
                if before == parent.flags {
                    continue;
                }
            } else {
                let (generation, time, parents) =
                    load_commit_meta(store, graph, p_oid, nodes.0.len(), limits.most_commits,
                        &mut remaining_edges, &mut scratch)?;
                nodes.0.insert(p_oid, AncNode {
                    flags: prop_flags, queued: false, generation, commit_time: time, parents,
                });
            }
            let parent = nodes.0.get_mut(&p_oid).ok_or(malformed)?;
            parent.queued = true;
            if parent.flags & FLAG_STALE == 0 {
                live += 1;
            }
            queue.0.push(Reverse((parent.generation, parent.commit_time, p_oid)));
        }
    }

    if common.len() <= 1 {
        return Ok(common);
    }

    // In a DAG, a candidate is redundant exactly when reachable from the parents
    // of any candidate. Walk the union once, even for wide criss-cross histories.
    let mut stack = Scratch::new();
    let mut seen = guard(Set::with_capacity_and_hasher(32, BuildKeyHasher::default()), alloc);
    for oid in common.iter() {
        let node = nodes.0.get(oid).ok_or(GitError {
            file: GitFile::Merge, at: visited, kind: ErrorKind::Malformed,
        })?;
        stack.extend_from_slice(&node.parents);
    }
    while let Some(cur) = stack.pop() {
        if seen.0.insert(cur) {
            if let Some(node) = nodes.0.get(&cur) {
                stack.extend_from_slice(&node.parents);
            }
        }
    }

    let mut out = Scratch::new();
    for &oid in common.iter() {
        if !seen.0.contains(&oid) {
            out.push(oid);
        }
    }
    // Sort deterministically by (commit_time desc, oid asc).
    out.sort_unstable_by(|a, b| {
        let ta = nodes.0.get(a).map_or(0, |n| n.commit_time);
        let tb = nodes.0.get(b).map_or(0, |n| n.commit_time);
        tb.cmp(&ta).then_with(|| a.cmp(b))
    });
    Ok(out)
}

// ---------------------------------------------------------------------------
// Content-level 3-way line merge (Myers O(ND) diff + 3-way hunk reconciliation)
// ---------------------------------------------------------------------------

/// Result of 3-way blob merge.
#[derive(PartialEq, Eq, Debug)]
pub enum BlobMerge<'a> {
    Clean(Scratch<'a, u8>),
    Conflicted(Scratch<'a, u8>),
    BinaryConflict,
}

/// Returns `true` if `bytes` looks binary (contains a NUL byte in the first 8,000 bytes, matching
/// Git's `buffer_is_binary` heuristic).
pub fn is_binary(bytes: &[u8]) -> bool {
    let probe = bytes.get(..8_000).unwrap_or(bytes);
    memchr(0, probe).is_some()
}

fn split_lines<'b, 'a>(bytes: &'b [u8], most: usize) -> Option<Scratch<'a, &'b [u8]>> using alloc: Alloc<'a> {
    let mut lines = Scratch::new();
    for line in bytes.split_inclusive(|&b| b == b'\n') {
        if lines.len() == most {
            return None;
        }
        lines.push(line);
    }
    Some(lines)
}

/// One changed hunk, with half-open ranges in the base and target.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct DiffHunk {
    base_start: usize,
    base_end: usize,
    target_start: usize,
    target_end: usize,
}

impl DiffHunk {
    fn precedes(&self, next: &Self) -> bool {
        self.base_end < next.base_start
            || (self.base_end == next.base_start
                && self.base_start < self.base_end
                && next.base_start < next.base_end)
    }
}

/// Bounded Myers O(ND) shortest-edit-script diff producing minimal [`DiffHunk`]s from `a` to `b`.
/// Returns `None` if edit distance exceeds `max_d` (caller degrades gracefully to whole-file hunk).
fn myers_diff_hunks<'a>(
    a: &[&[u8]],
    b: &[&[u8]],
    max_d: usize,
) -> Option<Scratch<'a, DiffHunk>> using alloc: Alloc<'a> {
    // Trim common prefix and common suffix in O(N) first!
    let prefix = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    let a_tail = a.get(prefix..)?;
    let b_tail = b.get(prefix..)?;
    let suffix = a_tail.iter().rev().zip(b_tail.iter().rev()).take_while(|(x, y)| x == y).count();
    let a_mid = a_tail.get(..a_tail.len().checked_sub(suffix)?)?;
    let b_mid = b_tail.get(..b_tail.len().checked_sub(suffix)?)?;
    let n = a_mid.len();
    let m = b_mid.len();
    if n.abs_diff(m) > max_d {
        return None;
    }

    let mut hunks = Scratch::new();
    if n == 0 && m == 0 {
        return Some(hunks);
    }
    if n == 0 || m == 0 {
        hunks.push(DiffHunk {
            base_start: prefix,
            base_end: prefix + n,
            target_start: prefix,
            target_end: prefix + m,
        });
        return Some(hunks);
    }

    let limit = (n + m).min(max_d).min(MergeLimits::SHIPPED.most_diff_d);
    if limit == 0 {
        return None;
    }
    let offset = isize::try_from(limit).ok()?;
    let n_end = isize::try_from(n).ok()?;
    let m_end = isize::try_from(m).ok()?;
    let width = 2 * limit + 1;
    let mut v = guard(CapVec::from_elem(0isize, width), alloc);
    // Store snapshots of V for backtracking: only the active window `[-d..=d]` per step d!
    let mut trace_data = Scratch::new();
    let mut trace_starts = Scratch::with_capacity(limit + 1);

    let mut found_d: Option<usize> = None;
    'outer: for d in 0..=limit {
        trace_starts.push(trace_data.len());
        let d_i = isize::try_from(d).ok()?;
        let mut k = -d_i;
        while k <= d_i {
            let idx = usize::try_from(k + offset).ok()?;
            let mut x = if k == -d_i {
                *v.0.get(idx + 1)?
            } else {
                let left = *v.0.get(idx.checked_sub(1)?)?;
                if k != d_i && left < *v.0.get(idx + 1)? {
                    *v.0.get(idx + 1)?
                } else {
                    left + 1
                }
            };
            let mut y = x - k;
            while x < n_end && y < m_end
                && a_mid.get(usize::try_from(x).ok()?)? == b_mid.get(usize::try_from(y).ok()?)?
            {
                x += 1;
                y += 1;
            }
            *v.0.get_mut(idx)? = x;
            if x >= n_end && y >= m_end {
                // Backtracking only reads snapshots before the final step.
                found_d = Some(d);
                break 'outer;
            }
            k += 2;
        }
        trace_data.extend_from_slice(v.0.get(limit - d..=limit + d)?);
    }

    let final_d = found_d?;

    // Backtrack matching pairs `(ax, by)` from `(n, m)` to `(0, 0)`.
    let mut matches = Scratch::new();
    let mut x = n_end;
    let mut y = m_end;
    for d in (1..=final_d).rev() {
        let d_i = isize::try_from(d).ok()?;
        let prev_start = *trace_starts.get(d - 1)?;
        let prev_v = |diag: isize| -> Option<isize> {
            let shift = usize::try_from(diag + d_i - 1).ok()?;
            trace_data.get(prev_start.checked_add(shift)?).copied()
        };

        let k = x - y;
        let prev_k = if k == -d_i || (k != d_i && prev_v(k - 1)? < prev_v(k + 1)?) {
            k + 1
        } else {
            k - 1
        };
        let prev_x = prev_v(prev_k)?;
        let prev_y = prev_x - prev_k;

        while x > prev_x && y > prev_y {
            x -= 1;
            y -= 1;
            matches.push((usize::try_from(x).ok()?, usize::try_from(y).ok()?));
        }
        x = prev_x;
        y = prev_y;
    }
    while x > 0 && y > 0 {
        x -= 1;
        y -= 1;
        matches.push((usize::try_from(x).ok()?, usize::try_from(y).ok()?));
    }
    matches.reverse();

    // Convert matching diagonal runs into non-matching diff hunks.
    let mut cur_a = 0usize;
    let mut cur_b = 0usize;
    // A sentinel match at EOF emits any remaining trailing hunk.
    for (ma, mb) in matches.iter().copied().chain(core::iter::once((n, m))) {
        if cur_a < ma || cur_b < mb {
            hunks.push(DiffHunk {
                base_start: prefix + cur_a,
                base_end: prefix + ma,
                target_start: prefix + cur_b,
                target_end: prefix + mb,
            });
        }
        cur_a = ma + 1;
        cur_b = mb + 1;
    }
    Some(hunks)
}

/// 3-way content merge over raw blob bytes (production checks).
pub fn merge_blobs<'a>(
    base: &[u8],
    ours: &[u8],
    theirs: &[u8],
    opts: MergeOpts<'_>,
    alloc: Alloc<'a>,
) -> BlobMerge<'a> {
    merge_blobs_planted(base, ours, theirs, opts, alloc, NoPlant)
}

/// 3-way content merge with optional planted-bug seam for DST oracle controls.
pub fn merge_blobs_planted<'a, P: Planted<GitEnginePlant>>(
    base: &[u8],
    ours: &[u8],
    theirs: &[u8],
    opts: MergeOpts<'_>,
    alloc: Alloc<'a>,
    plant: P,
) -> BlobMerge<'a> {
    with alloc = alloc { merge_blobs_in(base, ours, theirs, opts, plant) }
}

fn merge_blobs_in<'a>(
    base: &[u8],
    ours: &[u8],
    theirs: &[u8],
    opts: MergeOpts<'_>,
    plant: impl Planted<GitEnginePlant>,
) -> BlobMerge<'a> using alloc: Alloc<'a> {
    if ours.len().max(theirs.len()) > crate::slab::MAX_OBJECT_BYTES {
        return BlobMerge::BinaryConflict;
    }
    if ours == theirs {
        return BlobMerge::Clean(copy_bytes(ours));
    }
    if base == ours {
        return BlobMerge::Clean(copy_bytes(theirs));
    }
    if base == theirs {
        return BlobMerge::Clean(copy_bytes(ours));
    }
    // Oversized blobs and labels cannot be materialized as text conflicts.
    let most_bytes = usize::try_from(crate::Limits::SHIPPED.most_object_bytes).unwrap_or(usize::MAX);
    if base.len().max(ours.len()).max(theirs.len()) > most_bytes
        || opts.ours_label.len().max(opts.base_label.len()).max(opts.theirs_label.len()) > crate::MAX_PATH_BYTES
        || is_binary(base) || is_binary(ours) || is_binary(theirs)
    {
        return BlobMerge::BinaryConflict;
    }

    let most = opts.limits.most_lines.min(MergeLimits::SHIPPED.most_lines);
    let Some(base_lines) = split_lines(base, most) else {
        return emit_whole_conflict(base, ours, theirs, opts);
    };
    let Some(ours_lines) = split_lines(ours, most) else {
        return emit_whole_conflict(base, ours, theirs, opts);
    };
    let Some(theirs_lines) = split_lines(theirs, most) else {
        return emit_whole_conflict(base, ours, theirs, opts);
    };

    let Some(h_ours) = myers_diff_hunks(&base_lines, &ours_lines, opts.limits.most_diff_d)
    else {
        return emit_whole_conflict(base, ours, theirs, opts);
    };
    let Some(h_theirs) =
        myers_diff_hunks(&base_lines, &theirs_lines, opts.limits.most_diff_d)
    else {
        return emit_whole_conflict(base, ours, theirs, opts);
    };

    let mut out = Scratch::with_capacity(ours.len().max(theirs.len()) + 64);
    let mut conflicted = false;
    let mut oi = 0usize;
    let mut ti = 0usize;
    let mut base_pos = 0usize;

    while oi < h_ours.len() || ti < h_theirs.len() {
        let next_o = h_ours.get(oi).map_or(usize::MAX, |h| h.base_start);
        let next_t = h_theirs.get(ti).map_or(usize::MAX, |h| h.base_start);
        let region_start = next_o.min(next_t);

        // Emit unchanged base lines before this region.
        let Some(unchanged) = base_lines.get(base_pos..region_start) else {
            return emit_whole_conflict(base, ours, theirs, opts);
        };
        for line in unchanged {
            out.extend_from_slice(line);
        }

        // Check whether only one side acts cleanly before the other starts.
        let single = match (h_ours.get(oi), h_theirs.get(ti)) {
            (Some(h), None) => Some((h, &ours_lines, &mut oi)),
            (None, Some(h)) => Some((h, &theirs_lines, &mut ti)),
            (Some(a), Some(b)) if a.precedes(b) => Some((a, &ours_lines, &mut oi)),
            (Some(a), Some(b)) if b.precedes(a) => Some((b, &theirs_lines, &mut ti)),
            (Some(_), Some(_)) | (None, None) => None,
        };
        if let Some((h, lines, index)) = single {
            let Some(changed) = lines.get(h.target_start..h.target_end) else {
                return emit_whole_conflict(base, ours, theirs, opts);
            };
            for line in changed {
                out.extend_from_slice(line);
            }
            base_pos = h.base_end;
            *index += 1;
            continue;
        }

        // Overlapping / touching edits on both sides: coalesce maximal overlapping region!
        let mut region_end = region_start;
        let oi_start = oi;
        let ti_start = ti;
        loop {
            let before = (oi, ti);
            for (hunks, index) in [(&h_ours, &mut oi), (&h_theirs, &mut ti)] {
                while let Some(hunk) = hunks.get(*index) {
                    if hunk.base_start > region_end {
                        break;
                    }
                    region_end = region_end.max(hunk.base_end);
                    *index += 1;
                }
            }
            if before == (oi, ti) {
                break;
            }
        }

        // Materialize ours and theirs slices over [region_start..region_end].
        let region = region_start..region_end;
        let (Some(base_region), Some(ours_hunks), Some(theirs_hunks)) = (
            base_lines.get(region.clone()), h_ours.get(oi_start..oi), h_theirs.get(ti_start..ti),
        ) else {
            return emit_whole_conflict(base, ours, theirs, opts);
        };
        let Some(ours_region) = apply_hunks(&base_lines, &ours_lines, ours_hunks, region.clone()) else {
            return emit_whole_conflict(base, ours, theirs, opts);
        };
        let Some(theirs_region) = apply_hunks(&base_lines, &theirs_lines, theirs_hunks, region) else {
            return emit_whole_conflict(base, ours, theirs, opts);
        };

        if ours_region.as_slice() == theirs_region.as_slice()
            || plant.has(GitEnginePlant::SkipThreeWayConflict)
        {
            // Both sides made the exact same change!
            out.extend_from_slice(&ours_region);
        } else {
            conflicted = true;
            append_conflict(&mut out, base_region, &ours_region, &theirs_region, opts);
        }
        base_pos = region_end;
    }

    for line in base_lines.iter().skip(base_pos) {
        out.extend_from_slice(line);
    }

    if conflicted { BlobMerge::Conflicted(out) } else { BlobMerge::Clean(out) }
}

fn apply_hunks<'a>(
    base: &[&[u8]],
    target: &[&[u8]],
    hunks: &[DiffHunk],
    region: core::ops::Range<usize>,
) -> Option<Scratch<'a, u8>> using alloc: Alloc<'a> {
    let mut out = Scratch::new();
    let mut cur = region.start;
    for h in hunks {
        for line in base.get(cur..h.base_start)? {
            out.extend_from_slice(line);
        }
        for line in target.get(h.target_start..h.target_end)? {
            out.extend_from_slice(line);
        }
        cur = h.base_end;
    }
    for line in base.get(cur..region.end)? {
        out.extend_from_slice(line);
    }
    Some(out)
}

fn append_conflict_marker(prefix: &[u8], label: &str, out: &mut CapVec<u8>) using alloc: Alloc<'_> {
    out.extend_from_slice(prefix);
    out.extend_from_slice(label.as_bytes());
    out.push(b'\n');
}

fn ensure_newline(out: &mut CapVec<u8>) using alloc: Alloc<'_> {
    if out.last().is_some_and(|&byte| byte != b'\n') {
        out.push(b'\n');
    }
}

fn append_conflict(
    out: &mut CapVec<u8>,
    base: &[&[u8]],
    ours: &[u8],
    theirs: &[u8],
    opts: MergeOpts<'_>,
) using alloc: Alloc<'_> {
    append_conflict_marker(b"<<<<<<< ", opts.ours_label, out);
    out.extend_from_slice(ours);
    ensure_newline(out);
    if opts.conflict_style == ConflictStyle::Diff3 {
        append_conflict_marker(b"||||||| ", opts.base_label, out);
        for line in base {
            out.extend_from_slice(line);
        }
        ensure_newline(out);
    }
    out.extend_from_slice(b"=======\n");
    out.extend_from_slice(theirs);
    ensure_newline(out);
    append_conflict_marker(b">>>>>>> ", opts.theirs_label, out);
}

fn emit_whole_conflict<'a>(
    base: &[u8],
    ours: &[u8],
    theirs: &[u8],
    opts: MergeOpts<'_>,
) -> BlobMerge<'a> using alloc: Alloc<'a> {
    let mut out = Scratch::with_capacity(ours.len() + theirs.len() + 64);
    append_conflict(&mut out, &[base], ours, theirs, opts);
    BlobMerge::Conflicted(out)
}

// ---------------------------------------------------------------------------
// O(changed-subtrees) ORT-style 3-way tree merge
// ---------------------------------------------------------------------------

struct OwnedTreeEntry<'a> {
    mode: u32,
    name: Scratch<'a, u8>,
    oid: Oid,
}

impl OwnedTreeEntry<'_> {
    #[inline]
    fn is_dir(&self) -> bool {
        self.mode == 0o040000
    }

    #[inline]
    fn as_stage(&self) -> StageEntry {
        StageEntry { mode: self.mode, oid: self.oid }
    }
}

fn read_tree_entries<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    tree_oid: Option<Oid>,
    prefix: &str,
    depth: u16,
    remaining: &mut usize,
) -> Result<Scratch<'a, OwnedTreeEntry<'a>>, GitError> using alloc: Alloc<'a> {
    let mut out = Scratch::new();
    let Some(oid) = tree_oid else {
        return Ok(out);
    };
    let buf = read_tree(store, oid)?;
    let mut iter = TreeIter::new(oid, &buf);
    while let Some(e) = iter.next_entry()? {
        let path_len = prefix.len() + usize::from(!prefix.is_empty()) + e.name.len();
        if path_len > crate::MAX_PATH_BYTES {
            return Err(GitError { file: GitFile::TreeObject(oid), at: crate::offset(path_len), kind: ErrorKind::Malformed });
        }
        // Charge each expanded path, including repeated visits to shared subtrees.
        *remaining = remaining.checked_sub(path_len + core::mem::size_of::<OwnedTreeEntry<'a>>()).ok_or(GitError {
            file: GitFile::TreeObject(oid), at: crate::offset(out.len()), kind: ErrorKind::BudgetExceeded,
        })?;
        if e.mode == 0o120000 {
            let target = read_blob(store, e.oid)?;
            if !crate::valid_symlink_target(&target, usize::from(depth)) {
                return Err(GitError { file: GitFile::LooseObject(e.oid), at: 0, kind: ErrorKind::Malformed });
            }
        }
        let name = copy_bytes(e.name);
        out.push(OwnedTreeEntry { mode: e.mode, name, oid: e.oid });
    }
    // Compare by bare name here. Git's wire order can place "foo.txt" between
    // "foo" and "foo/", hiding a directory/file conflict from the merge cursors.
    out.sort_unstable_by(|a, b| a.name.as_slice().cmp(b.name.as_slice()));
    if out.windows(2).any(|pair| matches!(pair, [a, b] if a.name == b.name)) {
        return Err(GitError { file: GitFile::TreeObject(oid), at: 0, kind: ErrorKind::Malformed });
    }
    Ok(out)
}

fn empty_tree_oid<'a, S: ObjectStore<'a> + ?Sized>(store: &mut S) -> Result<Oid, GitError> {
    store.write_object(ObjectKind::Tree, b"")
}

fn join_path<'a>(prefix: &str, name: &[u8]) -> Result<Guarded<'a, CapString>, GitError> using alloc: Alloc<'a> {
    let name_str = core::str::from_utf8(name).map_err(|e| GitError {
        file: GitFile::Merge,
        at: crate::offset(prefix.len() + usize::from(!prefix.is_empty()) + e.valid_up_to()),
        kind: ErrorKind::Malformed,
    })?;
    let mut s = guard(CapString::with_capacity(prefix.len() + name_str.len() + 1), alloc);
    if !prefix.is_empty() {
        s.0.push_str(prefix);
        s.0.push('/');
    }
    s.0.push_str(name_str);
    Ok(s)
}

/// Performs an ORT-style 3-way merge of three tree OIDs (`base`, `ours`, `theirs`), writing all
/// newly created blobs and trees into `store`.
///
/// Any subtree where `ours == theirs`, `base == ours`, or `base == theirs` is skipped in O(1)
/// without reading its children.
pub fn merge_trees<'a, S: ObjectStore<'a> + ?Sized>(
    store: &mut S,
    base: Option<Oid>,
    ours: Option<Oid>,
    theirs: Option<Oid>,
    opts: MergeOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<MergeResult<'a>, GitError> {
    merge_trees_planted(store, base, ours, theirs, opts, alloc, NoPlant)
}

/// Same as [`merge_trees`] with an optional planted-bug control seam.
pub fn merge_trees_planted<'a, S: ObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    store: &mut S,
    base: Option<Oid>,
    ours: Option<Oid>,
    theirs: Option<Oid>,
    opts: MergeOpts<'_>,
    alloc: Alloc<'a>,
    plant: P,
) -> Result<MergeResult<'a>, GitError> {
    let mut conflicts = Scratch::new_in(alloc);
    let mut stats = MergeStats::default();
    let mut remaining = 256usize << 20;

    let merged = with alloc = alloc {
        merge_tree_rec(
            store,
            base,
            ours,
            theirs,
            "",
            0,
            opts,
            &mut |conflict| conflicts.push_in(conflict),
            &mut stats,
            &mut remaining,
            plant,
        )
    }?;
    let tree = match merged {
        Some(oid) => oid,
        None => empty_tree_oid(store)?,
    };
    let status = if conflicts.is_empty() { MergeStatus::MergedClean } else { MergeStatus::Conflicted };
    Ok(MergeResult { status, tree, bases: Scratch::new_in(alloc), conflicts, stats })
}

fn merge_tree_rec<'a, S: ObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    store: &mut S,
    base: Option<Oid>,
    ours: Option<Oid>,
    theirs: Option<Oid>,
    prefix: &str,
    depth: u16,
    opts: MergeOpts<'_>,
    conflict_out: &mut impl FnMut(MergeConflict<'a>),
    stats: &mut MergeStats,
    remaining: &mut usize,
    plant: P,
) -> Result<Option<Oid>, GitError> using alloc: Alloc<'a> {
    // O(1) ORT subtree pruning: zero child object reads!
    if ours == theirs || base == ours || base == theirs {
        stats.subtrees_skipped = stats.subtrees_skipped.saturating_add(1);
        return Ok(if base == ours { theirs } else { ours });
    }
    let most = opts.limits.most_tree_depth.min(MergeLimits::SHIPPED.most_tree_depth);
    if depth > most || usize::from(depth) >= crate::MAX_PATH_DEPTH {
        return Err(GitError {
            file: GitFile::Merge,
            at: u64::from(depth),
            kind: ErrorKind::DepthExceeded { most },
        });
    }

    stats.subtrees_merged = stats.subtrees_merged.saturating_add(1);
    let b_entries = read_tree_entries(store, base, prefix, depth, remaining)?;
    let o_entries = read_tree_entries(store, ours, prefix, depth, remaining)?;
    let t_entries = read_tree_entries(store, theirs, prefix, depth, remaining)?;

    // Optional exact-OID rename map within this directory:
    // If ours deleted `(oid -> name)` and added `(oid -> new_name)` while theirs modified `name`,
    // we detect the exact move and resolve cleanly!
    let mut ours_renames = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
    let mut theirs_renames = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
    let mut skip_ours_idx = guard(Set::new(), alloc);
    let mut skip_theirs_idx = guard(Set::new(), alloc);
    if opts.detect_exact_renames {
        index_exact_additions(&b_entries, &o_entries, &t_entries, &mut ours_renames.0);
        index_exact_additions(&b_entries, &t_entries, &o_entries, &mut theirs_renames.0);
        // A destination may sort before its source. Reserve it before emitting any entries.
        for (_, &idx) in ours_renames.0.iter() {
            skip_ours_idx.0.insert(idx);
        }
        for (_, &idx) in theirs_renames.0.iter() {
            skip_theirs_idx.0.insert(idx);
        }
    }

    let mut bi = 0usize;
    let mut oi = 0usize;
    let mut ti = 0usize;
    let mut result_entries = Scratch::new();

    while let Some(name_slice) = [b_entries.get(bi), o_entries.get(oi), t_entries.get(ti)]
        .into_iter()
        .flatten()
        .map(|e| e.name.as_slice())
        .min()
    {
        let b_e = b_entries.get(bi).filter(|e| e.name.as_slice() == name_slice);
        let o_e = o_entries.get(oi).filter(|e| e.name.as_slice() == name_slice);
        let t_e = t_entries.get(ti).filter(|e| e.name.as_slice() == name_slice);
        let o_cur_idx = oi;
        let t_cur_idx = ti;
        if b_e.is_some() {
            bi += 1;
        }
        if o_e.is_some() {
            oi += 1;
        }
        if t_e.is_some() {
            ti += 1;
        }

        if o_e.is_some() && skip_ours_idx.0.contains(&o_cur_idx) && b_e.is_none() && t_e.is_none() {
            continue;
        }
        if t_e.is_some() && skip_theirs_idx.0.contains(&t_cur_idx) && b_e.is_none() && o_e.is_none()
        {
            continue;
        }

        // Fast equality checks on `(mode, oid)`.
        let b_s = b_e.map(OwnedTreeEntry::as_stage);
        let o_s = o_e.map(OwnedTreeEntry::as_stage);
        let t_s = t_e.map(OwnedTreeEntry::as_stage);

        if o_s == t_s || b_s == o_s || b_s == t_s {
            let keep = if b_s == o_s { t_e } else { o_e };
            if let Some(entry) = keep {
                if entry.is_dir() {
                    stats.subtrees_skipped = stats.subtrees_skipped.saturating_add(1);
                }
                result_entries.push(clone_entry(entry));
            }
            continue;
        }

        // Both sides diverged from base for `name_slice`!
        let path = join_path(prefix, name_slice)?;

        // Case 1: Both present and both are directories -> recurse!
        let any_dir = b_e.is_some_and(OwnedTreeEntry::is_dir)
            || o_e.is_some_and(OwnedTreeEntry::is_dir)
            || t_e.is_some_and(OwnedTreeEntry::is_dir);
        let any_non_dir = b_e.is_some_and(|e| !e.is_dir())
            || o_e.is_some_and(|e| !e.is_dir())
            || t_e.is_some_and(|e| !e.is_dir());

        if any_dir && !any_non_dir {
            let sub = merge_tree_rec(
                store,
                b_e.map(|e| e.oid),
                o_e.map(|e| e.oid),
                t_e.map(|e| e.oid),
                path.0.as_str(),
                depth + 1,
                opts,
                conflict_out,
                stats,
                remaining,
                plant,
            )?;
            if let Some(sub_oid) = sub {
                let name_copy = copy_bytes(name_slice);
                result_entries.push(OwnedTreeEntry { mode: 0o040000, name: name_copy, oid: sub_oid });
            }
            continue;
        }

        let conflict = |kind| MergeConflict {
            path: Text::from_guard(path),
            kind,
            base: b_s,
            ours: o_s,
            theirs: t_s,
        };

        // Case 2: Directory/File (D/F) conflict!
        if any_dir && any_non_dir {
            conflict_out(conflict(ConflictKind::DirectoryFile));
            if let Some(keep) = o_e.or(t_e) {
                result_entries.push(clone_entry(keep));
            }
            continue;
        }

        // Case 3: Modify/Delete (including exact-OID rename resolution!).
        match (b_e, o_e, t_e) {
            (Some(b), None, Some(modified)) | (Some(b), Some(modified), None) => {
                // Look for the original OID under a new name on the side that deleted it.
                let (renames, entries) = if o_e.is_none() {
                    (&ours_renames.0, &o_entries)
                } else {
                    (&theirs_renames.0, &t_entries)
                };
                if let Some(&dst_idx) = renames.get(&b.oid) {
                    stats.renames_detected = stats.renames_detected.saturating_add(1);
                    let dst = entries.get(dst_idx).ok_or(GitError {
                        file: GitFile::Merge, at: crate::offset(dst_idx), kind: ErrorKind::Malformed,
                    })?;
                    let name = copy_bytes(&dst.name);
                    result_entries.push(OwnedTreeEntry { mode: modified.mode, name, oid: modified.oid });
                } else {
                    conflict_out(conflict(ConflictKind::ModifyDelete));
                    result_entries.push(clone_entry(modified));
                }
            }
            (base_opt, Some(o), Some(t)) => {
                // Both sides present (either modify/modify or add/add).
                let mode = if o.mode == t.mode {
                    o.mode
                } else if base_opt.is_some_and(|b| b.mode == o.mode) {
                    t.mode
                } else if base_opt.is_some_and(|b| b.mode == t.mode) {
                    o.mode
                } else {
                    conflict_out(conflict(ConflictKind::Mode));
                    result_entries.push(clone_entry(o));
                    continue;
                };

                let content_kind = if base_opt.is_none() { ConflictKind::AddAdd } else { ConflictKind::Content };
                // Only regular files (`0o100644`/`0o100755`) get line-level 3-way merge.
                if (mode & 0o170000) != 0o100000 {
                    conflict_out(conflict(content_kind));
                    result_entries.push(clone_entry(o));
                    continue;
                }

                let base_bytes = match base_opt {
                    Some(b) => read_blob(store, b.oid)?,
                    None => Scratch::new(),
                };
                let ours_bytes = read_blob(store, o.oid)?;
                let theirs_bytes = read_blob(store, t.oid)?;

                stats.blobs_merged = stats.blobs_merged.saturating_add(1);
                match merge_blobs_in(&base_bytes, &ours_bytes, &theirs_bytes, opts, plant)
                {
                    BlobMerge::Clean(merged_bytes) => {
                        let new_oid = store.write_object(ObjectKind::Blob, &merged_bytes)?;
                        let name_copy = copy_bytes(name_slice);
                        result_entries.push(OwnedTreeEntry { mode, name: name_copy, oid: new_oid });
                    }
                    BlobMerge::Conflicted(marked_bytes) => {
                        let new_oid = store.write_object(ObjectKind::Blob, &marked_bytes)?;
                        conflict_out(conflict(content_kind));
                        let name_copy = copy_bytes(name_slice);
                        result_entries.push(OwnedTreeEntry { mode, name: name_copy, oid: new_oid });
                    }
                    BlobMerge::BinaryConflict => {
                        conflict_out(conflict(ConflictKind::Binary));
                        result_entries.push(clone_entry(o));
                    }
                }
            }
            (None, None, Some(_)) | (None, Some(_), None)
            | (Some(_), None, None) | (None, None, None) => {}
        }
    }

    if result_entries.is_empty() && depth > 0 {
        return Ok(None);
    }

    let mut build = Scratch::with_capacity(result_entries.len());
    for e in result_entries.iter() {
        build.push(TreeBuildEntry { mode: e.mode, name: e.name.as_slice(), oid: e.oid });
    }
    let mut tree_bytes = Scratch::new();
    encode_tree_into(&build, &mut tree_bytes)?;
    let tree_oid = store.write_object(ObjectKind::Tree, &tree_bytes)?;
    Ok(Some(tree_oid))
}

pub(crate) fn copy_bytes<'a>(bytes: &[u8]) -> Scratch<'a, u8> using alloc: Alloc<'a> {
    let mut out = Scratch::with_capacity(bytes.len());
    out.extend_from_slice(bytes);
    out
}

fn clone_entry<'a>(e: &OwnedTreeEntry<'a>) -> OwnedTreeEntry<'a> using alloc: Alloc<'a> {
    OwnedTreeEntry { mode: e.mode, name: copy_bytes(&e.name), oid: e.oid }
}

fn index_exact_additions<'a>(
    base: &[OwnedTreeEntry<'a>],
    side: &[OwnedTreeEntry<'a>],
    other: &[OwnedTreeEntry<'a>],
    out: &mut Map<Oid, usize, BuildKeyHasher>,
) using alloc: Alloc<'a> {
    // Accept only one-to-one moves with a modified source and an unoccupied destination.
    let mut sources = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
    let mut ambiguous = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);
    for b in base {
        if b.is_dir() || side.binary_search_by(|e| e.name.as_slice().cmp(b.name.as_slice())).is_ok() {
            continue;
        }
        if sources.0.insert(b.oid, b.mode).is_some() {
            ambiguous.0.insert(b.oid);
        }
        match other.binary_search_by(|e| e.name.as_slice().cmp(b.name.as_slice())) {
            Ok(idx) if other.get(idx).is_some_and(|e| !e.is_dir() && e.as_stage() != b.as_stage()) => {}
            Ok(_) | Err(_) => { ambiguous.0.insert(b.oid); }
        }
    }
    for (idx, s) in side.iter().enumerate() {
        if sources.0.get(&s.oid) == Some(&s.mode)
            && base.binary_search_by(|e| e.name.as_slice().cmp(s.name.as_slice())).is_err()
            && other.binary_search_by(|e| e.name.as_slice().cmp(s.name.as_slice())).is_err()
        {
            if out.insert(s.oid, idx).is_some() {
                ambiguous.0.insert(s.oid);
            }
        }
    }
    for oid in ambiguous.0.iter() {
        out.remove(oid);
    }
}

fn read_object<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oid: Oid,
    want: ObjectKind,
    file: GitFile,
    out: &mut CapVec<u8>,
) -> Result<(), GitError> using alloc: Alloc<'a> {
    match read_verified(store, &oid, out)? {
        Some(got) if got == want => Ok(()),
        Some(got) => Err(GitError { file, at: 0, kind: ErrorKind::WrongObjectKind { want, got } }),
        None => Err(GitError { file, at: 0, kind: ErrorKind::ObjectMissing(oid) }),
    }
}

pub(crate) fn read_blob<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oid: Oid,
) -> Result<Scratch<'a, u8>, GitError> using alloc: Alloc<'a> {
    let mut buf = Scratch::new();
    read_object(store, oid, ObjectKind::Blob, GitFile::LooseObject(oid), &mut buf)?;
    Ok(buf)
}

pub(crate) fn read_tree<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oid: Oid,
) -> Result<Scratch<'a, u8>, GitError> using alloc: Alloc<'a> {
    let mut buf = Scratch::new();
    read_object(store, oid, ObjectKind::Tree, GitFile::TreeObject(oid), &mut buf)?;
    Ok(buf)
}

fn read_commit<'a, 'b, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oid: Oid,
    buf: &'b mut CapVec<u8>,
) -> Result<Commit<'b>, GitError> using alloc: Alloc<'a> {
    read_object(store, oid, ObjectKind::Commit, GitFile::CommitObject(oid), buf)?;
    crate::objects::parse_commit(oid, buf)
}

pub(crate) fn commit_tree<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    graph: Option<&CommitGraph<'_, 'a>>,
    commit_oid: Oid,
) -> Result<Oid, GitError> using alloc: Alloc<'a> {
    if let Some(c) = graph.and_then(|g| g.lookup(&commit_oid)) {
        return Ok(c.tree);
    }
    let mut buf = Scratch::new();
    Ok(read_commit(store, commit_oid, &mut buf)?.tree)
}

/// Full ORT-style 3-way commit merge (`ours` + `theirs`), handling fast-forward, already-up-to-date,
/// disjoint histories, single LCA, and criss-cross multi-LCA virtual merge bases!
pub fn merge_commits<'a, S: ObjectStore<'a> + ?Sized>(
    store: &mut S,
    graph: Option<&CommitGraph<'_, 'a>>,
    ours: Oid,
    theirs: Oid,
    opts: MergeOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<MergeResult<'a>, GitError> {
    merge_commits_planted(store, graph, ours, theirs, opts, alloc, NoPlant)
}

pub fn merge_commits_planted<'a, S: ObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    store: &mut S,
    graph: Option<&CommitGraph<'_, 'a>>,
    ours: Oid,
    theirs: Oid,
    opts: MergeOpts<'_>,
    alloc: Alloc<'a>,
    plant: P,
) -> Result<MergeResult<'a>, GitError> {
    with alloc = alloc { merge_commits_in(store, graph, ours, theirs, opts, plant) }
}

fn merge_commits_in<'a, S: ObjectStore<'a> + ?Sized>(
    store: &mut S,
    graph: Option<&CommitGraph<'_, 'a>>,
    ours: Oid,
    theirs: Oid,
    opts: MergeOpts<'_>,
    plant: impl Planted<GitEnginePlant>,
) -> Result<MergeResult<'a>, GitError> using alloc: Alloc<'a> {
    let bases = find_merge_bases_in(store, graph, ours, theirs, opts.limits)?;
    let ours_tree = commit_tree(store, graph, ours)?;
    let theirs_tree = commit_tree(store, graph, theirs)?;

    if ours == theirs || bases.as_slice() == [theirs] {
        return Ok(MergeResult {
            status: MergeStatus::AlreadyUpToDate,
            tree: ours_tree,
            bases,
            conflicts: Scratch::new(),
            stats: MergeStats::default(),
        });
    }
    if bases.as_slice() == [ours] {
        return Ok(MergeResult {
            status: MergeStatus::FastForward,
            tree: theirs_tree,
            bases,
            conflicts: Scratch::new(),
            stats: MergeStats::default(),
        });
    }

    let base_tree = if let Some((&first, rest)) = bases.split_first() {
        // Criss-cross merge: fold multiple LCAs into a virtual merge base tree.
        let mut virtual_tree = commit_tree(store, graph, first)?;
        if rest.len() > usize::from(opts.limits.most_virtual_depth) {
            return Err(GitError {
                file: GitFile::Merge, at: crate::offset(bases.len()), kind: ErrorKind::BudgetExceeded,
            });
        }
        for &next_base in rest {
            let next_tree = commit_tree(store, graph, next_base)?;
            let sub = merge_trees_planted(
                store,
                None,
                Some(virtual_tree),
                Some(next_tree),
                opts,
                alloc,
                plant,
            )?;
            virtual_tree = sub.tree;
        }
        Some(virtual_tree)
    } else {
        None
    };

    let mut res = merge_trees_planted(
        store,
        base_tree,
        Some(ours_tree),
        Some(theirs_tree),
        opts,
        alloc,
        plant,
    )?;
    res.bases = bases;
    Ok(res)
}
