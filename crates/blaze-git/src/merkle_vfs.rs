//! Pure sans-IO BLAKE3 Merkle Virtual Filesystem ([`MerkleVfs`]), linear transaction typestate
//! ([`VfsTx`]), O(K * depth) Merkle tree diff, O(dirty) 3-way Merkle merge, and pure POSIX
//! `ustar` tar exporter over any [`DualObjectStore`].
//!
//! Zero OS filesystem calls, zero FUSE/FSKit/NFS dependency, zero `std`, `#![blaze::sans_io]`.

#![blaze::sans_io]

use core::{cmp::Ordering, fmt};

use blaze_git_fetch::{Kind as ObjectKind, Oid};
use blaze_own::{
    AString, AVec, Alloc, String,
    cap::{String as CapString, Vec as CapVec},
    planted::{NoPlant, Planted},
};

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Guarded, Scratch, dedup_sorted, guard},
    merge::{BlobMerge, ConflictKind, MergeOpts, merge_blobs},
    merkle::{
        B3CommitInput, B3Id, B3TreeBuildEntry, DualId, DualObjectStore, empty_tree_b3,
        empty_tree_dual, encode_b3_tree_into_planted, tree_name_valid,
    },
    plant::GitEnginePlant,
    slab::SlabPayload,
    ssh_sign::{Ed25519SigningKey, sign_git_commit_ssh},
    storage::{Signature, encode_commit_into, git_tree_name_cmp},
    vfs::VfsError,
};

/// Maximum directory nesting depth enforced on all Merkle VFS walks (rule `bounded-progress`).
pub const MAX_VFS_DEPTH: u16 = 128;

/// One file, symlink, submodule, or directory entry returned by [`MerkleVfs::lookup`] / `list_dir`.
#[derive(PartialEq, Eq, Debug)]
pub struct MerkleVfsEntry<'a> {
    pub name: AString<'a>,
    pub mode: u32,
    pub b3: B3Id,
    pub sha1: Oid,
    pub size: u64,
    pub is_dir: bool,
    pub subtree_files: u32,
    pub subtree_bytes: u64,
}

/// Kind of change reported by [`MerkleVfs::diff_trees`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MerkleDiffKind {
    Added,
    Removed,
    Modified,
    ModeChanged,
    TypeChanged,
}

/// One changed leaf entry emitted by [`MerkleVfs::diff_trees`].
#[derive(PartialEq, Eq, Debug)]
pub struct MerkleDiffEntry<'a> {
    pub path: AString<'a>,
    pub kind: MerkleDiffKind,
    pub old_mode: u32,
    pub new_mode: u32,
    pub old_b3: Option<B3Id>,
    pub new_b3: Option<B3Id>,
    pub old_sha1: Option<Oid>,
    pub new_sha1: Option<Oid>,
}

/// One structured conflict emitted by [`MerkleVfs::merge_trees`].
pub struct MerkleMergeConflict<'a> {
    path: Guarded<'a, CapString>,
    pub kind: ConflictKind,
    pub base: Option<(u32, DualId)>,
    pub ours: Option<(u32, DualId)>,
    pub theirs: Option<(u32, DualId)>,
}

impl MerkleMergeConflict<'_> {
    pub fn path(&self) -> &str {
        self.path.0.as_str()
    }
}

impl PartialEq for MerkleMergeConflict<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.path() == other.path()
            && self.kind == other.kind
            && self.base == other.base
            && self.ours == other.ours
            && self.theirs == other.theirs
    }
}

impl Eq for MerkleMergeConflict<'_> {}

impl fmt::Debug for MerkleMergeConflict<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("MerkleMergeConflict")
            .field("path", &self.path())
            .field("kind", &self.kind)
            .field("base", &self.base)
            .field("ours", &self.ours)
            .field("theirs", &self.theirs)
            .finish()
    }
}

/// Outcome of an O(dirty) 3-way Merkle tree merge ([`MerkleVfs::merge_trees`]).
#[derive(PartialEq, Eq, Debug)]
pub struct MerkleMergeOutcome<'a> {
    pub tree: DualId,
    pub conflicts: Scratch<'a, MerkleMergeConflict<'a>>,
    pub subtrees_skipped: u32,
    pub blobs_merged: u32,
}

impl MerkleMergeOutcome<'_> {
    #[inline]
    pub fn is_clean(&self) -> bool {
        self.conflicts.is_empty()
    }
}

/// Splits a VFS relative path (`"a/b/c"`) into validated component slices.
///
/// Rejects empty interior segments (`"a//b"`), `"."`, `".."`, NUL bytes, and excessive depth.
fn split_path<'a, 'p>(path: &'p str) -> Result<Scratch<'a, &'p str>, VfsError> using alloc: Alloc<'a> {
    let trimmed = path.trim_matches('/');
    let mut parts = Scratch::new();
    if trimmed.is_empty() {
        return Ok(parts);
    }
    for comp in trimmed.split('/') {
        if !tree_name_valid(comp.as_bytes()) {
            return Err(VfsError::Inval);
        }
        if parts.len() >= usize::from(MAX_VFS_DEPTH) {
            return Err(VfsError::NameTooLong);
        }
        parts.push(comp);
    }
    Ok(parts)
}

/// Owned mutable tree entry used during O(depth) CoW path-copying edits.
struct OwnedB3Entry<'a> {
    mode: u32,
    name: Scratch<'a, u8>,
    child_b3: B3Id,
    child_sha1: Oid,
    subtree_files: u32,
    subtree_bytes: u64,
}

impl OwnedB3Entry<'_> {
    #[inline]
    fn is_dir(&self) -> bool {
        self.mode == 0o040000
    }
}

/// Loads all entries of `tree_b3` with recursive `(subtree_files, subtree_bytes)` metadata.
fn load_tree_entries<'a>(
    store: &impl DualObjectStore<'a>,
    tree_b3: B3Id,
) -> Result<Scratch<'a, OwnedB3Entry<'a>>, VfsError> using alloc: Alloc<'a> {
    let mut out = Scratch::new();
    if tree_b3 == empty_tree_b3() {
        return Ok(out);
    }
    let mut buf = Scratch::new();
    let Some(view) = store.read_tree_b3_into(&tree_b3, &mut buf)? else {
        return Err(VfsError::Io(GitError {
            file: GitFile::MerkleTree,
            at: 0,
            kind: ErrorKind::Missing,
        }));
    };
    out.reserve(view.len() as usize);
    let mut child_buf = Scratch::new();
    for i in 0..view.len() {
        let e = view.entry(i)?;
        let (sub_files, sub_bytes) = if e.is_dir() {
            if e.child_b3 == empty_tree_b3() {
                (0, 0)
            } else if let Some(sub_view) = store.read_tree_b3_into(&e.child_b3, &mut child_buf)? {
                (sub_view.subtree_files(), sub_view.subtree_bytes())
            } else {
                return Err(VfsError::Io(GitError {
                    file: GitFile::MerkleTree,
                    at: 0,
                    kind: ErrorKind::Missing,
                }));
            }
        } else if e.mode == 0o160000 {
            (1, 0)
        } else {
            (1, store.blob_len_b3(&e.child_b3).unwrap_or(0))
        };
        let name = scratch_name(e.name);
        out.push(OwnedB3Entry {
            mode: e.mode,
            name,
            child_b3: e.child_b3,
            child_sha1: e.child_sha1,
            subtree_files: sub_files,
            subtree_bytes: sub_bytes,
        });
    }
    Ok(out)
}

fn scratch_name<'a>(name: &[u8]) -> Scratch<'a, u8> using alloc: Alloc<'a> {
    let mut copy = Scratch::with_capacity(name.len());
    copy.extend_from_slice(name);
    copy
}

fn write_owned_tree_planted<'a, P: Planted<GitEnginePlant>>(
    store: &mut impl DualObjectStore<'a>,
    entries: &[OwnedB3Entry<'a>],
    old_root_sha1: Option<Oid>,
    plant: P,
) -> Result<DualId, VfsError> using alloc: Alloc<'a> {
    let mut build = Scratch::with_capacity(entries.len());
    for e in entries {
        build.push(B3TreeBuildEntry {
            mode: e.mode,
            name: e.name.as_slice(),
            child_b3: e.child_b3,
            child_sha1: e.child_sha1,
            subtree_files: e.subtree_files,
            subtree_bytes: e.subtree_bytes,
        });
    }
    let mut encoded = Scratch::new();
    let mut dual = encode_b3_tree_into_planted(&build, &mut encoded, plant)?;
    if plant.has(GitEnginePlant::SkipSha1RecomputeOnTreeEdit)
        && let Some(stale) = old_root_sha1
    {
        dual.sha1 = stale;
    }
    if !store.has_b3(&dual.b3) {
        store.write_raw_dual(dual, ObjectKind::Tree, &encoded)?;
    }
    Ok(dual)
}

/// Pure sans-IO Merkle VFS operations over any [`DualObjectStore`].
pub struct MerkleVfs;

impl MerkleVfs {
    /// Looks up `path` in `root` in O(depth * log K). Returns `Ok(None)` if absent.
    pub fn lookup<'a>(
        store: &impl DualObjectStore<'a>,
        root: B3Id,
        path: &str,
        alloc: Alloc<'a>,
    ) -> Result<Option<MerkleVfsEntry<'a>>, VfsError> {
        let parts = (with alloc = alloc { split_path(path) })?;
        let mut buf = with alloc = alloc { Scratch::new() };
        if parts.is_empty() {
            let (sub_files, sub_bytes, sha1) = if root == empty_tree_b3() {
                (0, 0, empty_tree_dual().sha1)
            } else {
                let Some(view) = (with alloc = alloc { store.read_tree_b3_into(&root, &mut buf) })? else {
                    return Ok(None);
                };
                let sha1 = store.b3_to_sha1(&root).unwrap_or(empty_tree_dual().sha1);
                (view.subtree_files(), view.subtree_bytes(), sha1)
            };
            return Ok(Some(MerkleVfsEntry {
                name: String::new_in(alloc),
                mode: 0o040000,
                b3: root,
                sha1,
                size: sub_bytes,
                is_dir: true,
                subtree_files: sub_files,
                subtree_bytes: sub_bytes,
            }));
        }

        let mut cur_tree = root;
        for (i, &comp) in parts.iter().enumerate() {
            if cur_tree == empty_tree_b3() {
                return Ok(None);
            }
            let found = {
                let Some(view) = (with alloc = alloc { store.read_tree_b3_into(&cur_tree, &mut buf) })? else {
                    return Ok(None);
                };
                let Some(entry) = view.lookup(comp.as_bytes())? else {
                    return Ok(None);
                };
                (entry.mode, entry.child_b3, entry.child_sha1, entry.is_dir())
            };
            let (mode, b3, sha1, is_dir) = found;
            let is_last = i + 1 == parts.len();
            if is_last {
                let name = String::from_str_in(comp, alloc);
                if is_dir {
                    let (sub_files, sub_bytes) = if b3 == empty_tree_b3() {
                        (0, 0)
                    } else if let Some(sub_v) = (with alloc = alloc { store.read_tree_b3_into(&b3, &mut buf) })? {
                        (sub_v.subtree_files(), sub_v.subtree_bytes())
                    } else {
                        return Err(VfsError::Io(GitError {
                            file: GitFile::MerkleTree,
                            at: 0,
                            kind: ErrorKind::Missing,
                        }));
                    };
                    return Ok(Some(MerkleVfsEntry {
                        name,
                        mode,
                        b3,
                        sha1,
                        size: sub_bytes,
                        is_dir: true,
                        subtree_files: sub_files,
                        subtree_bytes: sub_bytes,
                    }));
                } else {
                    let size = if mode == 0o160000 {
                        0
                    } else {
                        store.blob_len_b3(&b3).unwrap_or(0)
                    };
                    return Ok(Some(MerkleVfsEntry {
                        name,
                        mode,
                        b3,
                        sha1,
                        size,
                        is_dir: false,
                        subtree_files: 1,
                        subtree_bytes: size,
                    }));
                }
            } else {
                if !is_dir {
                    return Ok(None);
                }
                cur_tree = b3;
            }
        }
        Ok(None)
    }

    /// Reads the file bytes at `path` into `out` (cleared first), returning its metadata.
    pub fn read_file<'a>(
        store: &impl DualObjectStore<'a>,
        root: B3Id,
        path: &str,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, u8>,
    ) -> Result<Option<MerkleVfsEntry<'a>>, VfsError> {
        out.clear();
        let Some(entry) = MerkleVfs::lookup(store, root, path, alloc)? else {
            return Ok(None);
        };
        if entry.is_dir {
            return Err(VfsError::IsDir);
        }
        let Some(kind) = store.read_b3_into(&entry.b3, out)? else {
            return Err(VfsError::Io(GitError {
                file: GitFile::Slab,
                at: 0,
                kind: ErrorKind::Missing,
            }));
        };
        if kind != ObjectKind::Blob {
            return Err(VfsError::Io(GitError {
                file: GitFile::Slab,
                at: 0,
                kind: ErrorKind::WrongObjectKind { want: ObjectKind::Blob, got: kind },
            }));
        }
        Ok(Some(entry))
    }

    /// Lists direct children of directory `dir` (`""` or `"/"` for root) into `out`.
    pub fn list_dir<'a>(
        store: &impl DualObjectStore<'a>,
        root: B3Id,
        dir: &str,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, MerkleVfsEntry<'a>>,
    ) -> Result<(), VfsError> {
        out.clear();
        let dir_b3 = if dir.trim_matches('/').is_empty() {
            root
        } else {
            let Some(ent) = MerkleVfs::lookup(store, root, dir, alloc)? else {
                return Err(VfsError::NoEnt);
            };
            if !ent.is_dir {
                return Err(VfsError::NotDir);
            }
            ent.b3
        };
        if dir_b3 == empty_tree_b3() {
            return Ok(());
        }
        let mut buf = with alloc = alloc { Scratch::new() };
        let Some(view) = (with alloc = alloc { store.read_tree_b3_into(&dir_b3, &mut buf) })? else {
            return Err(VfsError::NoEnt);
        };
        out.reserve(view.len() as usize);
        let mut sub_buf = with alloc = alloc { Scratch::new() };
        for i in 0..view.len() {
            let e = view.entry(i)?;
            let name_str = core::str::from_utf8(e.name).map_err(|_| VfsError::Inval)?;
            let (size, sub_files, sub_bytes) = if e.is_dir() {
                if e.child_b3 == empty_tree_b3() {
                    (0, 0, 0)
                } else if let Some(sv) = (with alloc = alloc { store.read_tree_b3_into(&e.child_b3, &mut sub_buf) })? {
                    (sv.subtree_bytes(), sv.subtree_files(), sv.subtree_bytes())
                } else {
                    (0, 0, 0)
                }
            } else {
                let sz = if e.mode == 0o160000 { 0 } else { store.blob_len_b3(&e.child_b3).unwrap_or(0) };
                (sz, 1, sz)
            };
            out.push(MerkleVfsEntry {
                name: String::from_str_in(name_str, alloc),
                mode: e.mode,
                b3: e.child_b3,
                sha1: e.child_sha1,
                size,
                is_dir: e.is_dir(),
                subtree_files: sub_files,
                subtree_bytes: sub_bytes,
            });
        }
        Ok(())
    }

    /// Writes `bytes` at `path` with Git file mode (`0o100644`, `0o100755`, `0o120000`),
    /// performing O(depth) CoW path-copying and returning the new root [`DualId`].
    pub fn put_file<'a>(
        store: &mut impl DualObjectStore<'a>,
        root: B3Id,
        path: &str,
        mode: u32,
        bytes: &[u8],
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        MerkleVfs::put_file_planted(store, root, path, mode, bytes, alloc, NoPlant)
    }

    /// [`MerkleVfs::put_file`] with an optional planted bug control (for DSTs).
    pub fn put_file_planted<'a, P: Planted<GitEnginePlant>>(
        store: &mut impl DualObjectStore<'a>,
        root: B3Id,
        path: &str,
        mode: u32,
        bytes: &[u8],
        alloc: Alloc<'a>,
        plant: P,
    ) -> Result<DualId, VfsError> {
        if mode == 0o040000 {
            return Err(VfsError::IsDir);
        }
        let parts = (with alloc = alloc { split_path(path) })?;
        if parts.is_empty() {
            return Err(VfsError::IsDir);
        }
        let blob_id = store.write_blob(bytes)?;
        let leaf = LeafInsert {
            mode,
            child_b3: blob_id.b3,
            child_sha1: blob_id.sha1,
            subtree_files: 1,
            subtree_bytes: bytes.len() as u64,
        };
        insert_rec_planted(store, root, &parts, leaf, true, alloc, plant)
    }

    /// Creates a virtual directory at `path` (idempotent if already a directory).
    pub fn mkdir<'a>(
        store: &mut impl DualObjectStore<'a>,
        root: B3Id,
        path: &str,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let parts = (with alloc = alloc { split_path(path) })?;
        if parts.is_empty() {
            let sha1 = store.b3_to_sha1(&root).unwrap_or(empty_tree_dual().sha1);
            return Ok(DualId { b3: root, sha1 });
        }
        let empty = empty_tree_dual();
        if !store.has_b3(&empty.b3) {
            let _ = store.write_tree(&[], alloc)?;
        }
        let leaf = LeafInsert {
            mode: 0o040000,
            child_b3: empty.b3,
            child_sha1: empty.sha1,
            subtree_files: 0,
            subtree_bytes: 0,
        };
        insert_rec_planted(store, root, &parts, leaf, false, alloc, NoPlant)
    }

    /// Removes `path` from `root` in O(depth), pruning any empty ancestor subdirectories.
    pub fn remove_path<'a>(
        store: &mut impl DualObjectStore<'a>,
        root: B3Id,
        path: &str,
        recursive: bool,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let parts = (with alloc = alloc { split_path(path) })?;
        if parts.is_empty() {
            return Err(VfsError::Inval);
        }
        match remove_rec(store, root, &parts, recursive, alloc)? {
            Some(dual) => Ok(dual),
            None => {
                let empty = empty_tree_dual();
                if !store.has_b3(&empty.b3) {
                    let _ = store.write_tree(&[], alloc)?;
                }
                Ok(empty)
            }
        }
    }

    /// Renames/moves `src` to `dst` in O(depth) without touching any child blobs!
    pub fn rename_path<'a>(
        store: &mut impl DualObjectStore<'a>,
        root: B3Id,
        src: &str,
        dst: &str,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let src_parts = (with alloc = alloc { split_path(src) })?;
        let dst_parts = (with alloc = alloc { split_path(dst) })?;
        if src_parts.is_empty() || dst_parts.is_empty() {
            return Err(VfsError::Inval);
        }
        if src_parts == dst_parts {
            let sha1 = store.b3_to_sha1(&root).unwrap_or(empty_tree_dual().sha1);
            return Ok(DualId { b3: root, sha1 });
        }
        // Prevent moving a directory inside itself.
        if dst_parts.len() > src_parts.len() && dst_parts[..src_parts.len()] == src_parts[..] {
            return Err(VfsError::Inval);
        }
        let Some(found) = MerkleVfs::lookup(store, root, src, alloc)? else {
            return Err(VfsError::NoEnt);
        };
        let leaf = LeafInsert {
            mode: found.mode,
            child_b3: found.b3,
            child_sha1: found.sha1,
            subtree_files: found.subtree_files,
            subtree_bytes: found.subtree_bytes,
        };
        let after_rm = MerkleVfs::remove_path(store, root, src, true, alloc)?;
        insert_rec_planted(store, after_rm.b3, &dst_parts, leaf, true, alloc, NoPlant)
    }

    /// Copies a file or subtree at `path` from `src_root` into `dst_root` in O(depth) (or removes
    /// it from `dst_root` if absent in `src_root`) — powers O(K) `bgit vfs add <path>`!
    pub fn sync_path_between_trees<'a>(
        store: &mut impl DualObjectStore<'a>,
        src_root: B3Id,
        dst_root: B3Id,
        path: &str,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let parts = (with alloc = alloc { split_path(path) })?;
        if parts.is_empty() {
            let sha1 = store.b3_to_sha1(&src_root).unwrap_or(empty_tree_dual().sha1);
            return Ok(DualId { b3: src_root, sha1 });
        }
        match MerkleVfs::lookup(store, src_root, path, alloc)? {
            Some(found) => {
                let leaf = LeafInsert {
                    mode: found.mode,
                    child_b3: found.b3,
                    child_sha1: found.sha1,
                    subtree_files: found.subtree_files,
                    subtree_bytes: found.subtree_bytes,
                };
                insert_rec_planted(store, dst_root, &parts, leaf, true, alloc, NoPlant)
            }
            None => match MerkleVfs::remove_path(store, dst_root, path, true, alloc) {
                Ok(updated) => Ok(updated),
                Err(VfsError::NoEnt) => {
                    let sha1 = store.b3_to_sha1(&dst_root).unwrap_or(empty_tree_dual().sha1);
                    Ok(DualId { b3: dst_root, sha1 })
                }
                Err(e) => Err(e),
            },
        }
    }

    /// Prunes any empty subdirectories so the resulting tree is 100% canonical for Git commits
    /// (`git fsck --strict` clean).
    pub fn prune_empty_dirs<'a>(
        store: &mut impl DualObjectStore<'a>,
        root: B3Id,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        match prune_empty_rec(store, root, 0, alloc)? {
            Some(dual) => Ok(dual),
            None => {
                let empty = empty_tree_dual();
                if !store.has_b3(&empty.b3) {
                    let _ = store.write_tree(&[], alloc)?;
                }
                Ok(empty)
            }
        }
    }

    /// O(K * depth) Merkle tree diff: prunes every unchanged subtree in O(1) by comparing
    /// `child_b3`, emitting deterministic path-sorted [`MerkleDiffEntry`] rows.
    pub fn diff_trees<'a>(
        store: &impl DualObjectStore<'a>,
        old_root: B3Id,
        new_root: B3Id,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, MerkleDiffEntry<'a>>,
    ) -> Result<(), VfsError> {
        out.clear();
        with alloc = alloc {
            diff_trees_rec(store, Some(old_root), Some(new_root), "", 0, &mut |entry| out.push(entry), NoPlant)?;
        }
        out.sort_unstable_by(|a, b| a.path.as_str().cmp(b.path.as_str()));
        Ok(())
    }

    /// [`MerkleVfs::diff_trees`] with an optional planted-bug control (`SkipDiffWhenModeChanged`).
    pub fn diff_trees_planted<'a, P: Planted<GitEnginePlant>>(
        store: &impl DualObjectStore<'a>,
        old_root: B3Id,
        new_root: B3Id,
        out: &mut CapVec<MerkleDiffEntry<'a>>,
        plant: P,
    ) -> Result<(), VfsError> using alloc: Alloc<'a> {
        out.clear();
        diff_trees_rec(store, Some(old_root), Some(new_root), "", 0, &mut |entry| {
            with alloc = alloc { out.push(entry); }
        }, plant)?;
        out.sort_unstable_by(|a, b| a.path.as_str().cmp(b.path.as_str()));
        Ok(())
    }

    /// O(dirty) 3-way Merkle tree merge: skips every subtree where `ours == theirs`,
    /// `base == ours`, or `base == theirs` in O(1), and reuses `blaze_git::merge::merge_blobs`
    /// for colliding text files.
    pub fn merge_trees<'a>(
        store: &mut impl DualObjectStore<'a>,
        base: B3Id,
        ours: B3Id,
        theirs: B3Id,
        opts: MergeOpts<'_>,
        alloc: Alloc<'a>,
    ) -> Result<MerkleMergeOutcome<'a>, VfsError> {
        let mut conflicts = with alloc = alloc { Scratch::new() };
        let mut subtrees_skipped = 0u32;
        let mut blobs_merged = 0u32;
        let merged = with alloc = alloc {
            merge_trees_rec(
                store,
                Some(base),
                Some(ours),
                Some(theirs),
                "",
                0,
                opts,
                &mut conflicts,
                &mut subtrees_skipped,
                &mut blobs_merged,
            )
        }?;
        let tree = match merged {
            Some(d) => d,
            None => {
                let empty = empty_tree_dual();
                if !store.has_b3(&empty.b3) {
                    let _ = store.write_tree(&[], alloc)?;
                }
                empty
            }
        };
        Ok(MerkleMergeOutcome { tree, conflicts, subtrees_skipped, blobs_merged })
    }

    /// Pure sans-IO POSIX `ustar` tar encoder directly from `root: B3Id` (zero OS disk IO!).
    ///
    /// Emits standard 512-byte ustar headers (regular files, executable bits, symlinks,
    /// directories), 512-byte-padded file bodies, and the standard 1024-byte EOF trailer.
    /// Returns the number of archive entries written.
    pub fn export_tar<'a>(
        store: &impl DualObjectStore<'a>,
        root: B3Id,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, u8>,
    ) -> Result<u32, VfsError> {
        out.clear();
        let mut count = 0u32;
        export_tar_rec(store, root, "", 0, alloc, out, &mut count)?;
        // Standard tar EOF trailer: two 512-byte zero blocks.
        for _ in 0..1024 {
            out.push(0);
        }
        Ok(count)
    }

    /// Explicit opt-in commit squashing: creates a single Git commit (`B3Commit` + SHA-1 `Oid`,
    /// optionally SSH-signed) whose tree is `tip_tree` and whose sole parent is `base_parent`.
    ///
    /// Never invoked automatically — only via explicit `bgit squash` / `bgit vfs squash`.
    pub fn squash_to_parent<'a>(
        store: &mut impl DualObjectStore<'a>,
        base_parent: Option<DualId>,
        tip_tree: DualId,
        author: Signature<'_>,
        committer: Signature<'_>,
        message: &str,
        signing_key: Option<&Ed25519SigningKey>,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let parents_slice: [DualId; 1];
        let parents: &[DualId] = match base_parent {
            Some(p) if !p.is_zero() => {
                parents_slice = [p];
                &parents_slice
            }
            _ => &[],
        };
        with alloc = alloc {
            write_signed_or_unsigned_commit(store, tip_tree, parents, author, committer, message, signing_key)
        }
    }
}

// ---------------------------------------------------------------------------
// Linear VFS Transaction (`#[blaze::linear] VfsTx`) — proper Git commit on every `commit()`!
// ---------------------------------------------------------------------------

/// Result returned when a linear [`VfsTx`] is committed (always creates a real Git `B3Commit`!).
#[derive(PartialEq, Eq, Debug)]
pub struct CommittedTx<'a> {
    pub commit: DualId,
    pub tree: DualId,
    pub parent: DualId,
    pub head_ref: AString<'a>,
    pub signed: bool,
    pub edits: u32,
}

/// Result returned when a linear [`VfsTx`] is explicitly aborted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AbortedTx {
    pub discarded_edits: u32,
}

/// Linear open VFS transaction over [`MerkleVfs`] (rule 73 / `linear.md`).
///
/// An open transaction MUST be explicitly consumed by [`VfsTx::commit`] (which atomically writes
/// a proper Git `B3Commit` + SHA-1 `Oid`, optionally Ed25519 SSH-signed) or [`VfsTx::abort`].
/// Silently dropping an open `VfsTx` is refused at compile time by Blaze's linearity checker!
#[blaze::linear]
#[must_use = "an open VfsTx must be consumed by commit() or abort()"]
pub struct VfsTx<'a> {
    base_commit: DualId,
    base_tree: DualId,
    staged_tree: DualId,
    head_ref: Guarded<'a, CapString>,
    edits: u32,
}

impl<'a> VfsTx<'a> {
    /// Begins a new linear VFS transaction rooted at `(base_commit, base_tree)` on `head_ref`.
    pub fn begin(
        base_commit: DualId,
        base_tree: DualId,
        head_ref: &str,
        alloc: Alloc<'a>,
    ) -> VfsTx<'a> {
        VfsTx {
            base_commit,
            base_tree,
            staged_tree: base_tree,
            head_ref: with alloc = alloc { guard(CapString::from_str(head_ref), alloc) },
            edits: 0,
        }
    }

    /// Resumes a persisted in-progress transaction (e.g. across CLI `bgit tx write` / `bgit tx commit` steps).
    pub fn resume(
        base_commit: DualId,
        base_tree: DualId,
        staged_tree: DualId,
        head_ref: &str,
        edits: u32,
        alloc: Alloc<'a>,
    ) -> VfsTx<'a> {
        VfsTx {
            base_commit,
            base_tree,
            staged_tree,
            head_ref: with alloc = alloc { guard(CapString::from_str(head_ref), alloc) },
            edits,
        }
    }

    #[inline]
    pub const fn base_commit(&self) -> DualId {
        self.base_commit
    }

    #[inline]
    pub const fn base_tree(&self) -> DualId {
        self.base_tree
    }

    #[inline]
    pub const fn staged_tree(&self) -> DualId {
        self.staged_tree
    }

    #[inline]
    pub fn head_ref(&self) -> &str {
        self.head_ref.0.as_str()
    }

    #[inline]
    pub const fn edits(&self) -> u32 {
        self.edits
    }

    pub fn put_file(
        &mut self,
        store: &mut impl DualObjectStore<'a>,
        path: &str,
        mode: u32,
        bytes: &[u8],
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let next = MerkleVfs::put_file(store, self.staged_tree.b3, path, mode, bytes, alloc)?;
        self.staged_tree = next;
        self.edits = self.edits.saturating_add(1);
        Ok(next)
    }

    pub fn mkdir(
        &mut self,
        store: &mut impl DualObjectStore<'a>,
        path: &str,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let next = MerkleVfs::mkdir(store, self.staged_tree.b3, path, alloc)?;
        self.staged_tree = next;
        self.edits = self.edits.saturating_add(1);
        Ok(next)
    }

    pub fn remove_path(
        &mut self,
        store: &mut impl DualObjectStore<'a>,
        path: &str,
        recursive: bool,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let next = MerkleVfs::remove_path(store, self.staged_tree.b3, path, recursive, alloc)?;
        self.staged_tree = next;
        self.edits = self.edits.saturating_add(1);
        Ok(next)
    }

    pub fn rename_path(
        &mut self,
        store: &mut impl DualObjectStore<'a>,
        src: &str,
        dst: &str,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let next = MerkleVfs::rename_path(store, self.staged_tree.b3, src, dst, alloc)?;
        self.staged_tree = next;
        self.edits = self.edits.saturating_add(1);
        Ok(next)
    }

    pub fn diff_against_base(
        &self,
        store: &impl DualObjectStore<'a>,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, MerkleDiffEntry<'a>>,
    ) -> Result<(), VfsError> {
        MerkleVfs::diff_trees(store, self.base_tree.b3, self.staged_tree.b3, alloc, out)
    }

    /// Suspends this open transaction so a CLI driver can persist its staged root in a
    /// transaction superblock (`tx.bgws`) between separate CLI invocations.
    #[blaze::consumes]
    pub fn suspend(self) -> (DualId, DualId, DualId, AString<'a>, u32) {
        let head_ref = String::from_str_in(self.head_ref.0.as_str(), self.head_ref.1);
        (self.base_commit, self.base_tree, self.staged_tree, head_ref, self.edits)
    }

    /// Commits this transaction by creating a **proper unsquashed Git commit** (`B3Commit` +
    /// SHA-1 `Oid`, optionally signed via Ed25519 `SSHSIG` when `signing_key` is `Some`),
    /// consuming `self`.
    #[blaze::consumes]
    pub fn commit(
        self,
        store: &mut impl DualObjectStore<'a>,
        author: Signature<'_>,
        committer: Signature<'_>,
        message: &str,
        signing_key: Option<&Ed25519SigningKey>,
        alloc: Alloc<'a>,
    ) -> Result<CommittedTx<'a>, VfsError> {
        let clean_tree = MerkleVfs::prune_empty_dirs(store, self.staged_tree.b3, alloc)?;
        let parent_arr: [DualId; 1];
        let parents: &[DualId] = if self.base_commit.is_zero() {
            &[]
        } else {
            parent_arr = [self.base_commit];
            &parent_arr
        };
        let commit = with alloc = alloc {
            write_signed_or_unsigned_commit(
                store,
                clean_tree,
                parents,
                author,
                committer,
                message,
                signing_key,
            )
        }?;
        Ok(CommittedTx {
            commit,
            tree: clean_tree,
            parent: self.base_commit,
            head_ref: String::from_str_in(self.head_ref.0.as_str(), self.head_ref.1),
            signed: signing_key.is_some(),
            edits: self.edits,
        })
    }

    /// Explicitly aborts and consumes this transaction, discarding uncommitted staged edits.
    #[blaze::consumes]
    pub fn abort(self) -> AbortedTx {
        AbortedTx { discarded_edits: self.edits }
    }
}

fn write_signed_or_unsigned_commit<'a>(
    store: &mut impl DualObjectStore<'a>,
    tree: DualId,
    parents: &[DualId],
    author: Signature<'_>,
    committer: Signature<'_>,
    message: &str,
    signing_key: Option<&Ed25519SigningKey>,
) -> Result<DualId, VfsError> using alloc: Alloc<'a> {
    let mut parent_sha1s = Scratch::with_capacity(parents.len());
    let mut parent_b3s = Scratch::with_capacity(parents.len());
    for p in parents {
        parent_sha1s.push(p.sha1);
        parent_b3s.push(p.b3);
    }
    let mut raw_commit = Scratch::new();
    encode_commit_into(tree.sha1, &parent_sha1s, author, committer, message, &mut raw_commit);

    let mut signed_commit = Scratch::new();
    let final_body: &[u8] = if let Some(key) = signing_key {
        sign_git_commit_ssh(&raw_commit, key, &mut signed_commit).map_err(|_| {
            VfsError::Io(GitError {
                file: GitFile::CommitObject(tree.sha1),
                at: 0,
                kind: ErrorKind::Malformed,
            })
        })?;
        &signed_commit
    } else {
        &raw_commit
    };

    let input = B3CommitInput {
        tree_b3: tree.b3,
        parent_b3s: &parent_b3s,
        raw_git_commit: final_body,
    };
    Ok(store.write_commit(&input, alloc)?)
}

// ---------------------------------------------------------------------------
// Internal recursive CoW / diff / merge / tar helpers
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct LeafInsert {
    mode: u32,
    child_b3: B3Id,
    child_sha1: Oid,
    subtree_files: u32,
    subtree_bytes: u64,
}

fn insert_rec_planted<'a, P: Planted<GitEnginePlant>>(
    store: &mut impl DualObjectStore<'a>,
    cur_tree: B3Id,
    parts: &[&str],
    leaf: LeafInsert,
    allow_overwrite_file: bool,
    alloc: Alloc<'a>,
    plant: P,
) -> Result<DualId, VfsError> {
    let old_sha1 = store.b3_to_sha1(&cur_tree);
    let mut entries = (with alloc = alloc { load_tree_entries(store, cur_tree) })?;
    let comp = parts[0].as_bytes();

    if parts.len() == 1 {
        let mut replaced = false;
        for e in entries.iter_mut() {
            if e.name.as_slice() == comp {
                if leaf.mode == 0o040000 {
                    if e.is_dir() {
                        // `mkdir` on an existing directory is a no-op.
                        let sha1 = old_sha1.unwrap_or(empty_tree_dual().sha1);
                        return Ok(DualId { b3: cur_tree, sha1 });
                    }
                    return Err(VfsError::Exist);
                }
                if e.is_dir() && !allow_overwrite_file {
                    return Err(VfsError::IsDir);
                }
                if e.is_dir() && leaf.mode != 0o040000 {
                    return Err(VfsError::IsDir);
                }
                e.mode = leaf.mode;
                e.child_b3 = leaf.child_b3;
                e.child_sha1 = leaf.child_sha1;
                e.subtree_files = leaf.subtree_files;
                e.subtree_bytes = leaf.subtree_bytes;
                replaced = true;
                break;
            }
        }
        if !replaced {
            with alloc = alloc {
            let name = scratch_name(comp);
            entries.push(OwnedB3Entry {
                mode: leaf.mode,
                name,
                child_b3: leaf.child_b3,
                child_sha1: leaf.child_sha1,
                subtree_files: leaf.subtree_files,
                subtree_bytes: leaf.subtree_bytes,
            });
            }
        }
        return (with alloc = alloc { write_owned_tree_planted(store, &entries, old_sha1, plant) });
    }

    // Intermediate directory component.
    let mut existing_idx: Option<usize> = None;
    for (idx, e) in entries.iter().enumerate() {
        if e.name.as_slice() == comp {
            if !e.is_dir() {
                return Err(VfsError::NotDir);
            }
            existing_idx = Some(idx);
            break;
        }
    }
    let child_root = existing_idx.map_or_else(empty_tree_b3, |i| entries[i].child_b3);
    let new_child = insert_rec_planted(
        store,
        child_root,
        &parts[1..],
        leaf,
        allow_overwrite_file,
        alloc,
        plant,
    )?;
    let mut sub_buf = with alloc = alloc { Scratch::new() };
    let (sub_files, sub_bytes) = if let Some(sv) = (with alloc = alloc { store.read_tree_b3_into(&new_child.b3, &mut sub_buf) })? {
        (sv.subtree_files(), sv.subtree_bytes())
    } else {
        (0, 0)
    };
    match existing_idx {
        Some(idx) => {
            entries[idx].child_b3 = new_child.b3;
            entries[idx].child_sha1 = new_child.sha1;
            entries[idx].subtree_files = sub_files;
            entries[idx].subtree_bytes = sub_bytes;
        }
        None => {
            with alloc = alloc {
            let name = scratch_name(comp);
            entries.push(OwnedB3Entry {
                mode: 0o040000,
                name,
                child_b3: new_child.b3,
                child_sha1: new_child.sha1,
                subtree_files: sub_files,
                subtree_bytes: sub_bytes,
            });
            }
        }
    }
    (with alloc = alloc { write_owned_tree_planted(store, &entries, old_sha1, plant) })
}

fn remove_rec<'a>(
    store: &mut impl DualObjectStore<'a>,
    cur_tree: B3Id,
    parts: &[&str],
    recursive: bool,
    alloc: Alloc<'a>,
) -> Result<Option<DualId>, VfsError> {
    if cur_tree == empty_tree_b3() {
        return Err(VfsError::NoEnt);
    }
    let mut entries = (with alloc = alloc { load_tree_entries(store, cur_tree) })?;
    let comp = parts[0].as_bytes();
    let mut pos: Option<usize> = None;
    for (idx, e) in entries.iter().enumerate() {
        if e.name.as_slice() == comp {
            pos = Some(idx);
            break;
        }
    }
    let Some(idx) = pos else {
        return Err(VfsError::NoEnt);
    };

    if parts.len() == 1 {
        if entries[idx].is_dir() && entries[idx].subtree_files > 0 && !recursive {
            return Err(VfsError::NotEmpty);
        }
        entries.remove_swap(idx);
    } else {
        if !entries[idx].is_dir() {
            return Err(VfsError::NotDir);
        }
        let child_root = entries[idx].child_b3;
        match remove_rec(store, child_root, &parts[1..], recursive, alloc)? {
            Some(new_child) => {
                let mut sub_buf = with alloc = alloc { Scratch::new() };
                let (sf, sb) = if let Some(sv) = (with alloc = alloc { store.read_tree_b3_into(&new_child.b3, &mut sub_buf) })? {
                    (sv.subtree_files(), sv.subtree_bytes())
                } else {
                    (0, 0)
                };
                entries[idx].child_b3 = new_child.b3;
                entries[idx].child_sha1 = new_child.sha1;
                entries[idx].subtree_files = sf;
                entries[idx].subtree_bytes = sb;
            }
            None => {
                entries.remove_swap(idx);
            }
        }
    }

    if entries.is_empty() {
        return Ok(None);
    }
    let dual = (with alloc = alloc { write_owned_tree_planted(store, &entries, None, NoPlant) })?;
    Ok(Some(dual))
}

fn prune_empty_rec<'a>(
    store: &mut impl DualObjectStore<'a>,
    tree_b3: B3Id,
    depth: u16,
    alloc: Alloc<'a>,
) -> Result<Option<DualId>, VfsError> {
    if depth > MAX_VFS_DEPTH {
        return Err(VfsError::Io(GitError {
            file: GitFile::MerkleTree,
            at: 0,
            kind: ErrorKind::DepthExceeded { most: MAX_VFS_DEPTH },
        }));
    }
    if tree_b3 == empty_tree_b3() {
        return Ok(None);
    }
    let mut entries = (with alloc = alloc { load_tree_entries(store, tree_b3) })?;
    let mut changed = false;
    let mut sub_buf = with alloc = alloc { Scratch::new() };
    let mut index = 0;
    while index < entries.len() {
        let e = &mut entries[index];
        if e.is_dir() {
            match prune_empty_rec(store, e.child_b3, depth + 1, alloc)? {
                None => {
                    changed = true;
                    entries.remove_swap(index);
                    continue;
                }
                Some(pruned) => {
                    if pruned.b3 != e.child_b3 {
                        changed = true;
                        e.child_b3 = pruned.b3;
                        e.child_sha1 = pruned.sha1;
                        if let Some(sv) = (with alloc = alloc { store.read_tree_b3_into(&pruned.b3, &mut sub_buf) })? {
                            e.subtree_files = sv.subtree_files();
                            e.subtree_bytes = sv.subtree_bytes();
                        }
                    }
                }
            }
        }
        index += 1;
    }
    if entries.is_empty() {
        return Ok(None);
    }
    if !changed {
        let sha1 = store.b3_to_sha1(&tree_b3).unwrap_or(empty_tree_dual().sha1);
        return Ok(Some(DualId { b3: tree_b3, sha1 }));
    }
    let dual = with alloc = alloc { write_owned_tree_planted(store, &entries, None, NoPlant) }?;
    Ok(Some(dual))
}

fn join_rel_path<'a>(prefix: &str, name: &[u8]) -> Result<Guarded<'a, CapString>, VfsError>
    using alloc: Alloc<'a>
{
    let name_str = core::str::from_utf8(name).map_err(|_| VfsError::Inval)?;
    let mut s = guard(CapString::with_capacity(prefix.len() + 1 + name_str.len()), alloc);
    if !prefix.is_empty() {
        s.0.push_str(prefix);
        s.0.push('/');
    }
    s.0.push_str(name_str);
    Ok(s)
}

#[allow(clippy::too_many_arguments)]
fn diff_trees_rec<'a, P: Planted<GitEnginePlant>>(
    store: &impl DualObjectStore<'a>,
    old_opt: Option<B3Id>,
    new_opt: Option<B3Id>,
    prefix: &str,
    depth: u16,
    emit: &mut impl FnMut(MerkleDiffEntry<'a>),
    plant: P,
) -> Result<(), VfsError> using alloc: Alloc<'a> {
    if depth > MAX_VFS_DEPTH {
        return Err(VfsError::Io(GitError {
            file: GitFile::MerkleTree,
            at: 0,
            kind: ErrorKind::DepthExceeded { most: MAX_VFS_DEPTH },
        }));
    }
    let empty = empty_tree_b3();
    let old_b3 = old_opt.filter(|&b| b != empty);
    let new_b3 = new_opt.filter(|&b| b != empty);
    if old_b3 == new_b3 {
        return Ok(());
    }

    let mut old_buf = Scratch::new();
    let mut new_buf = Scratch::new();
    let old_view = match old_b3 {
        Some(id) => store.read_tree_b3_into(&id, &mut old_buf)?,
        None => None,
    };
    let new_view = match new_b3 {
        Some(id) => store.read_tree_b3_into(&id, &mut new_buf)?,
        None => None,
    };

    let old_len = old_view.map_or(0, |v| v.len());
    let new_len = new_view.map_or(0, |v| v.len());
    let mut i = 0u32;
    let mut j = 0u32;

    while i < old_len || j < new_len {
        let ord = match (i < old_len, j < new_len) {
            (true, true) => {
                let eo = old_view.expect("old").entry(i)?;
                let en = new_view.expect("new").entry(j)?;
                git_tree_name_cmp(eo.name, eo.is_dir(), en.name, en.is_dir())
            }
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => break,
        };

        match ord {
            Ordering::Less => {
                let eo = old_view.expect("old").entry(i)?;
                let path = join_rel_path(prefix, eo.name)?;
                if eo.is_dir() {
                    diff_trees_rec(store, Some(eo.child_b3), None, path.0.as_str(), depth + 1, emit, plant)?;
                } else {
                    emit(MerkleDiffEntry {
                        path: String::from_str_in(path.0.as_str(), alloc),
                        kind: MerkleDiffKind::Removed,
                        old_mode: eo.mode,
                        new_mode: 0,
                        old_b3: Some(eo.child_b3),
                        new_b3: None,
                        old_sha1: Some(eo.child_sha1),
                        new_sha1: None,
                    });
                }
                i += 1;
            }
            Ordering::Greater => {
                let en = new_view.expect("new").entry(j)?;
                let path = join_rel_path(prefix, en.name)?;
                if en.is_dir() {
                    diff_trees_rec(store, None, Some(en.child_b3), path.0.as_str(), depth + 1, emit, plant)?;
                } else {
                    emit(MerkleDiffEntry {
                        path: String::from_str_in(path.0.as_str(), alloc),
                        kind: MerkleDiffKind::Added,
                        old_mode: 0,
                        new_mode: en.mode,
                        old_b3: None,
                        new_b3: Some(en.child_b3),
                        old_sha1: None,
                        new_sha1: Some(en.child_sha1),
                    });
                }
                j += 1;
            }
            Ordering::Equal => {
                let eo = old_view.expect("old").entry(i)?;
                let en = new_view.expect("new").entry(j)?;
                if eo.child_b3 == en.child_b3 {
                    if eo.mode != en.mode && !plant.has(GitEnginePlant::SkipDiffWhenModeChanged) {
                        let path = join_rel_path(prefix, en.name)?;
                        let kind = if (eo.mode & 0o170000) != (en.mode & 0o170000) {
                            MerkleDiffKind::TypeChanged
                        } else {
                            MerkleDiffKind::ModeChanged
                        };
                        emit(MerkleDiffEntry {
                            path: String::from_str_in(path.0.as_str(), alloc),
                            kind,
                            old_mode: eo.mode,
                            new_mode: en.mode,
                            old_b3: Some(eo.child_b3),
                            new_b3: Some(en.child_b3),
                            old_sha1: Some(eo.child_sha1),
                            new_sha1: Some(en.child_sha1),
                        });
                    }
                } else if eo.is_dir() && en.is_dir() {
                    let path = join_rel_path(prefix, en.name)?;
                    diff_trees_rec(
                        store,
                        Some(eo.child_b3),
                        Some(en.child_b3),
                        path.0.as_str(),
                        depth + 1,
                        emit,
                        plant,
                    )?;
                } else {
                    let path = join_rel_path(prefix, en.name)?;
                    let kind = if (eo.mode & 0o170000) != (en.mode & 0o170000) {
                        MerkleDiffKind::TypeChanged
                    } else {
                        MerkleDiffKind::Modified
                    };
                    emit(MerkleDiffEntry {
                        path: String::from_str_in(path.0.as_str(), alloc),
                        kind,
                        old_mode: eo.mode,
                        new_mode: en.mode,
                        old_b3: Some(eo.child_b3),
                        new_b3: Some(en.child_b3),
                        old_sha1: Some(eo.child_sha1),
                        new_sha1: Some(en.child_sha1),
                    });
                }
                i += 1;
                j += 1;
            }
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn merge_trees_rec<'a>(
    store: &mut impl DualObjectStore<'a>,
    base_opt: Option<B3Id>,
    ours_opt: Option<B3Id>,
    theirs_opt: Option<B3Id>,
    prefix: &str,
    depth: u16,
    opts: MergeOpts<'_>,
    conflicts: &mut CapVec<MerkleMergeConflict<'a>>,
    subtrees_skipped: &mut u32,
    blobs_merged: &mut u32,
) -> Result<Option<DualId>, VfsError> using alloc: Alloc<'a> {
    if depth > opts.limits.most_tree_depth {
        return Err(VfsError::Io(GitError {
            file: GitFile::MerkleTree,
            at: 0,
            kind: ErrorKind::DepthExceeded { most: opts.limits.most_tree_depth },
        }));
    }
    let empty = empty_tree_b3();
    let b = base_opt.filter(|&id| id != empty);
    let o = ours_opt.filter(|&id| id != empty);
    let t = theirs_opt.filter(|&id| id != empty);

    // O(1) Merkle subtree pruning!
    if o == t {
        *subtrees_skipped = subtrees_skipped.saturating_add(1);
        return Ok(o.map(|b3| DualId { b3, sha1: store.b3_to_sha1(&b3).unwrap_or(empty_tree_dual().sha1) }));
    }
    if b == o {
        *subtrees_skipped = subtrees_skipped.saturating_add(1);
        return Ok(t.map(|b3| DualId { b3, sha1: store.b3_to_sha1(&b3).unwrap_or(empty_tree_dual().sha1) }));
    }
    if b == t {
        *subtrees_skipped = subtrees_skipped.saturating_add(1);
        return Ok(o.map(|b3| DualId { b3, sha1: store.b3_to_sha1(&b3).unwrap_or(empty_tree_dual().sha1) }));
    }

    let b_entries = match b {
        Some(id) => load_tree_entries(store, id)?,
        None => Scratch::new(),
    };
    let o_entries = match o {
        Some(id) => load_tree_entries(store, id)?,
        None => Scratch::new(),
    };
    let t_entries = match t {
        Some(id) => load_tree_entries(store, id)?,
        None => Scratch::new(),
    };

    // Collect sorted unique entry names across all 3 sides.
    let mut names = Scratch::new();
    for slice in [&b_entries, &o_entries, &t_entries] {
        names.extend_from_iter(slice.iter().map(|e| e.name.as_slice()));
    }
    names.sort_unstable();
    dedup_sorted(&mut names);

    let mut result_entries = Scratch::new();
    let mut b_blob = Scratch::new();
    let mut o_blob = Scratch::new();
    let mut t_blob = Scratch::new();
    let mut sub_buf = Scratch::new();

    for &name_sl in names.iter() {
        let be = b_entries.iter().find(|e| e.name.as_slice() == name_sl);
        let oe = o_entries.iter().find(|e| e.name.as_slice() == name_sl);
        let te = t_entries.iter().find(|e| e.name.as_slice() == name_sl);

        let same_ot = match (oe, te) {
            (None, None) => true,
            (Some(x), Some(y)) => x.mode == y.mode && x.child_b3 == y.child_b3,
            _ => false,
        };
        if same_ot {
            if let Some(x) = oe {
                result_entries.push(clone_owned_entry(x));
            }
            continue;
        }
        let same_bo = match (be, oe) {
            (None, None) => true,
            (Some(x), Some(y)) => x.mode == y.mode && x.child_b3 == y.child_b3,
            _ => false,
        };
        if same_bo {
            if let Some(y) = te {
                result_entries.push(clone_owned_entry(y));
            }
            continue;
        }
        let same_bt = match (be, te) {
            (None, None) => true,
            (Some(x), Some(y)) => x.mode == y.mode && x.child_b3 == y.child_b3,
            _ => false,
        };
        if same_bt {
            if let Some(x) = oe {
                result_entries.push(clone_owned_entry(x));
            }
            continue;
        }

        let path = join_rel_path(prefix, name_sl)?;
        let stage = |e: Option<&OwnedB3Entry<'a>>| {
            e.map(|x| (x.mode, DualId { b3: x.child_b3, sha1: x.child_sha1 }))
        };

        let any_dir = [be, oe, te].iter().any(|x| x.is_some_and(|e| e.is_dir()));
        let any_non_dir = [be, oe, te].iter().any(|x| x.is_some_and(|e| !e.is_dir()));

        if any_dir && !any_non_dir {
            if let Some(sub) = merge_trees_rec(
                store,
                be.map(|e| e.child_b3),
                oe.map(|e| e.child_b3),
                te.map(|e| e.child_b3),
                path.0.as_str(),
                depth + 1,
                opts,
                conflicts,
                subtrees_skipped,
                blobs_merged,
            )? {
                let (sf, sb) = if let Some(sv) = store.read_tree_b3_into(&sub.b3, &mut sub_buf)? {
                    (sv.subtree_files(), sv.subtree_bytes())
                } else {
                    (0, 0)
                };
                let ncopy = scratch_name(name_sl);
                result_entries.push(OwnedB3Entry {
                    mode: 0o040000,
                    name: ncopy,
                    child_b3: sub.b3,
                    child_sha1: sub.sha1,
                    subtree_files: sf,
                    subtree_bytes: sb,
                });
            }
            continue;
        }

        if any_dir && any_non_dir {
            conflicts.push(MerkleMergeConflict {
                path,
                kind: ConflictKind::DirectoryFile,
                base: stage(be),
                ours: stage(oe),
                theirs: stage(te),
            });
            if let Some(keep) = oe.or(te) {
                result_entries.push(clone_owned_entry(keep));
            }
            continue;
        }

        match (be, oe, te) {
            (Some(_), None, Some(t_e)) => {
                conflicts.push(MerkleMergeConflict {
                    path,
                    kind: ConflictKind::ModifyDelete,
                    base: stage(be),
                    ours: None,
                    theirs: stage(te),
                });
                result_entries.push(clone_owned_entry(t_e));
            }
            (Some(_), Some(o_e), None) => {
                conflicts.push(MerkleMergeConflict {
                    path,
                    kind: ConflictKind::ModifyDelete,
                    base: stage(be),
                    ours: stage(oe),
                    theirs: None,
                });
                result_entries.push(clone_owned_entry(o_e));
            }
            (b_e, Some(o_e), Some(t_e)) => {
                let mode = if o_e.mode == t_e.mode {
                    o_e.mode
                } else if b_e.is_some_and(|x| x.mode == o_e.mode) {
                    t_e.mode
                } else if b_e.is_some_and(|x| x.mode == t_e.mode) {
                    o_e.mode
                } else {
                    conflicts.push(MerkleMergeConflict {
                        path,
                        kind: ConflictKind::Mode,
                        base: stage(be),
                        ours: stage(oe),
                        theirs: stage(te),
                    });
                    result_entries.push(clone_owned_entry(o_e));
                    continue;
                };

                if (mode & 0o170000) != 0o100000 {
                    conflicts.push(MerkleMergeConflict {
                        path,
                        kind: if b_e.is_none() { ConflictKind::AddAdd } else { ConflictKind::Content },
                        base: stage(be),
                        ours: stage(oe),
                        theirs: stage(te),
                    });
                    result_entries.push(clone_owned_entry(o_e));
                    continue;
                }

                b_blob.clear();
                if let Some(bx) = b_e {
                    let _ = store.read_canonical_into(&bx.child_b3, &mut b_blob)?;
                }
                let _ = store.read_canonical_into(&o_e.child_b3, &mut o_blob)?;
                let _ = store.read_canonical_into(&t_e.child_b3, &mut t_blob)?;

                *blobs_merged = blobs_merged.saturating_add(1);
                match merge_blobs(&b_blob, &o_blob, &t_blob, opts, alloc) {
                    BlobMerge::Clean(merged) => {
                        let dual = store.write_blob(&merged)?;
                        let ncopy = scratch_name(name_sl);
                        result_entries.push(OwnedB3Entry {
                            mode,
                            name: ncopy,
                            child_b3: dual.b3,
                            child_sha1: dual.sha1,
                            subtree_files: 1,
                            subtree_bytes: merged.len() as u64,
                        });
                    }
                    BlobMerge::Conflicted(marked) => {
                        let dual = store.write_blob(&marked)?;
                        conflicts.push(MerkleMergeConflict {
                            path,
                            kind: if b_e.is_none() { ConflictKind::AddAdd } else { ConflictKind::Content },
                            base: stage(be),
                            ours: stage(oe),
                            theirs: stage(te),
                        });
                        let ncopy = scratch_name(name_sl);
                        result_entries.push(OwnedB3Entry {
                            mode,
                            name: ncopy,
                            child_b3: dual.b3,
                            child_sha1: dual.sha1,
                            subtree_files: 1,
                            subtree_bytes: marked.len() as u64,
                        });
                    }
                    BlobMerge::BinaryConflict => {
                        conflicts.push(MerkleMergeConflict {
                            path,
                            kind: ConflictKind::Binary,
                            base: stage(be),
                            ours: stage(oe),
                            theirs: stage(te),
                        });
                        result_entries.push(clone_owned_entry(o_e));
                    }
                }
            }
            _ => {}
        }
    }

    if result_entries.is_empty() && depth > 0 {
        return Ok(None);
    }
    let dual = write_owned_tree_planted(store, &result_entries, None, NoPlant)?;
    Ok(Some(dual))
}

fn clone_owned_entry<'a>(e: &OwnedB3Entry<'a>) -> OwnedB3Entry<'a> using alloc: Alloc<'a> {
    OwnedB3Entry {
        mode: e.mode,
        name: scratch_name(&e.name),
        child_b3: e.child_b3,
        child_sha1: e.child_sha1,
        subtree_files: e.subtree_files,
        subtree_bytes: e.subtree_bytes,
    }
}

// ---------------------------------------------------------------------------
// Pure sans-IO POSIX `ustar` tar encoder
// ---------------------------------------------------------------------------

fn export_tar_rec<'a>(
    store: &impl DualObjectStore<'a>,
    tree_b3: B3Id,
    prefix: &str,
    depth: u16,
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
    count: &mut u32,
) -> Result<(), VfsError> {
    if depth > MAX_VFS_DEPTH {
        return Err(VfsError::Io(GitError {
            file: GitFile::MerkleTree,
            at: 0,
            kind: ErrorKind::DepthExceeded { most: MAX_VFS_DEPTH },
        }));
    }
    if tree_b3 == empty_tree_b3() {
        return Ok(());
    }
    let mut tree_buf = with alloc = alloc { Scratch::new() };
    let Some(view) = (with alloc = alloc { store.read_tree_b3_into(&tree_b3, &mut tree_buf) })? else {
        return Err(VfsError::NoEnt);
    };
    let mut blob_buf = with alloc = alloc { Scratch::new() };

    for i in 0..view.len() {
        let e = view.entry(i)?;
        let rel = with alloc = alloc { join_rel_path(prefix, e.name) }?;
        if e.is_dir() {
            write_ustar_directory(rel.0.as_str(), alloc, out)?;
            *count = count.saturating_add(1);
            export_tar_rec(store, e.child_b3, rel.0.as_str(), depth + 1, alloc, out, count)?;
        } else if e.mode == 0o120000 {
            let Some((ObjectKind::Blob, payload)) = (with alloc = alloc { store.read_b3_cap(&e.child_b3, &mut blob_buf) })? else {
                return Err(VfsError::NoEnt);
            };
            let target: &[u8] = match payload {
                SlabPayload::Borrowed(s) => s,
                SlabPayload::InOut => blob_buf.as_slice(),
            };
            write_ustar_header(rel.0.as_bytes(), 0o777, 0, b'2', target, out)?;
            *count = count.saturating_add(1);
        } else if e.mode == 0o160000 {
            // Submodule gitlink: emit an empty directory placeholder in tar export.
            write_ustar_directory(rel.0.as_str(), alloc, out)?;
            *count = count.saturating_add(1);
        } else {
            let Some((ObjectKind::Blob, payload)) = (with alloc = alloc { store.read_b3_cap(&e.child_b3, &mut blob_buf) })? else {
                return Err(VfsError::NoEnt);
            };
            let data: &[u8] = match payload {
                SlabPayload::Borrowed(s) => s,
                SlabPayload::InOut => blob_buf.as_slice(),
            };
            let perm = if e.mode == 0o100755 { 0o755 } else { 0o644 };
            write_ustar_header(rel.0.as_bytes(), perm, data.len() as u64, b'0', b"", out)?;
            out.extend_from_slice(data);
            let rem = data.len() % 512;
            if rem != 0 {
                for _ in rem..512 {
                    out.push(0);
                }
            }
            *count = count.saturating_add(1);
        }
    }
    Ok(())
}

fn write_ustar_directory(path: &str, alloc: Alloc<'_>, out: &mut AVec<'_, u8>) -> Result<(), VfsError> {
    with alloc = alloc {
        let mut name = guard(CapString::with_capacity(path.len() + 1), alloc);
        name.0.push_str(path);
        name.0.push('/');
        write_ustar_header(name.0.as_bytes(), 0o755, 0, b'5', b"", out)
    }
}

/// Writes one 512-byte POSIX `ustar` header block into `out`.
fn write_ustar_header<'a>(
    path: &[u8],
    mode: u32,
    size: u64,
    typeflag: u8,
    linkname: &[u8],
    out: &mut AVec<'a, u8>,
) -> Result<(), VfsError> {
    let mut hdr = [0u8; 512];

    // Split into `(prefix[..=155], name[..=100])` per POSIX.1-1988 ustar when path > 100 bytes.
    if path.len() <= 100 {
        hdr[0..path.len()].copy_from_slice(path);
    } else {
        let mut split_at: Option<usize> = None;
        for idx in (0..path.len()).rev() {
            if path[idx] == b'/' && idx <= 155 && path.len() - idx - 1 <= 100 {
                split_at = Some(idx);
                break;
            }
        }
        let Some(pos) = split_at else {
            return Err(VfsError::NameTooLong);
        };
        let (prefix, name) = (&path[..pos], &path[pos + 1..]);
        hdr[0..name.len()].copy_from_slice(name);
        hdr[345..345 + prefix.len()].copy_from_slice(prefix);
    }

    write_tar_octal(&mut hdr[100..108], u64::from(mode));
    write_tar_octal(&mut hdr[108..116], 0); // uid
    write_tar_octal(&mut hdr[116..124], 0); // gid
    write_tar_octal(&mut hdr[124..136], size);
    write_tar_octal(&mut hdr[136..148], 0); // deterministic mtime = 0 (rule 25)
    hdr[148..156].fill(b' '); // checksum field filled with spaces during sum
    hdr[156] = typeflag;
    if linkname.len() > 100 {
        return Err(VfsError::NameTooLong);
    }
    hdr[157..157 + linkname.len()].copy_from_slice(linkname);
    hdr[257..263].copy_from_slice(b"ustar\0");
    hdr[263..265].copy_from_slice(b"00");

    let chksum: u64 = hdr.iter().map(|&b| u64::from(b)).sum();
    write_tar_octal(&mut hdr[148..155], chksum);
    hdr[155] = b' ';

    out.extend_from_slice(&hdr);
    Ok(())
}

fn write_tar_octal(field: &mut [u8], mut val: u64) {
    let last = field.len() - 1;
    field[last] = 0;
    let mut i = last;
    while i > 0 {
        i -= 1;
        field[i] = b'0' + (val & 7) as u8;
        val >>= 3;
    }
}
