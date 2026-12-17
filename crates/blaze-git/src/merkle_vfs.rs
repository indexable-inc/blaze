//! Pure sans-IO BLAKE3 Merkle Virtual Filesystem ([`MerkleVfs`]), linear transaction typestate
//! ([`VfsTx`]), O(K * depth) Merkle tree diff, O(dirty) 3-way Merkle merge, and pure POSIX
//! `ustar` tar exporter over any [`DualObjectStore`].
//!
//! Zero OS filesystem calls, zero FUSE/FSKit/NFS dependency, zero `std`, `#![blaze::sans_io]`.

#![blaze::sans_io]

use core::{cmp::Ordering, fmt};

use blaze_git_fetch::{Kind as ObjectKind, Oid};
use blaze_own::{
    Alloc,
    cap::{String as CapString, Vec as CapVec},
    planted::{NoPlant, Planted},
};

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Guarded, Scratch, Text, guard},
    merge::{BlobMerge, ConflictKind, MergeOpts, copy_bytes, merge_blobs},
    merkle::{
        B3CommitInput, B3Id, B3TreeBuildEntry, B3TreeEntry, DualId, DualObjectStore, MAX_TREE_ENTRIES,
        already_stored, empty_tree_b3, read_verified_b3,
        empty_tree_dual, encode_b3_tree_into_planted, tree_name_valid,
    },
    plant::GitEnginePlant,
    slab::{MAX_OBJECT_BYTES, SlabPayload},
    ssh_sign::{Ed25519SigningKey, SshKeyError, sign_git_commit_ssh},
    storage::{Signature, encode_commit_into, git_tree_name_cmp},
    vfs::VfsError,
};

/// Maximum directory nesting depth enforced on all Merkle VFS walks (rule `bounded-progress`).
pub const MAX_VFS_DEPTH: u16 = {
    let [lo, hi, ..] = crate::MAX_PATH_DEPTH.to_le_bytes();
    if crate::MAX_PATH_DEPTH > 0xffff { u16::MAX } else { u16::from_le_bytes([lo, hi]) }
};

/// One file, symlink, submodule, or directory entry returned by [`MerkleVfs::lookup`] / `list_dir`.
#[derive(PartialEq, Eq, Debug)]
pub struct MerkleVfsEntry<'a> {
    pub name: Text<'a>,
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
    pub path: Text<'a>,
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
    let mut parts = Scratch::new();
    if path.is_empty() {
        return Ok(parts);
    }
    if path.len() > crate::MAX_PATH_BYTES {
        return Err(VfsError::NameTooLong);
    }
    let mut components = path.split('/').peekable();
    while let Some(comp) = components.next() {
        if !tree_name_valid(comp.as_bytes())
            || !crate::git_name_allows_kind(comp.as_bytes(), components.peek().is_none())
        {
            return Err(VfsError::Inval);
        }
        if parts.len() >= usize::from(MAX_VFS_DEPTH) {
            return Err(VfsError::NameTooLong);
        }
        parts.push(comp);
    }
    Ok(parts)
}

fn missing_object() -> VfsError {
    VfsError::Io(GitError { file: GitFile::MerkleTree, at: 0, kind: ErrorKind::Missing })
}

fn tree_sha1<'a>(store: &impl DualObjectStore<'a>, id: B3Id) -> Result<Oid, VfsError> {
    if id == empty_tree_b3() {
        return Ok(empty_tree_dual().sha1);
    }
    store.b3_to_sha1(&id).ok_or_else(missing_object)
}

/// Tree records contain two identifiers per edge. Check their association before
/// copying an edge into a new tree or exposing it as file metadata.
fn verify_child<'a>(store: &impl DualObjectStore<'a>, entry: B3TreeEntry<'_>) -> Result<(), VfsError> {
    // Gitlinks refer to a separate repository. The tree decoder checks their derived B3.
    if entry.mode == 0o160000 {
        return Ok(());
    }
    let id = DualId { b3: entry.child_b3, sha1: entry.child_sha1 };
    if (entry.is_dir() && id == empty_tree_dual()) || already_stored(store, id)? {
        return Ok(());
    }
    Err(missing_object())
}

fn check_link<'a>(
    store: &impl DualObjectStore<'a>,
    id: B3Id,
    parent_depth: usize,
) -> Result<(), VfsError> using alloc: Alloc<'a> {
    if store.blob_len_b3(&id).ok_or_else(missing_object)? > crate::offset(crate::MAX_PATH_BYTES) {
        return Err(VfsError::NameTooLong);
    }
    let mut target = Scratch::new();
    read_blob_into(store, &id, &mut target)?;
    if !crate::valid_symlink_target(&target, parent_depth) {
        return Err(VfsError::Inval);
    }
    Ok(())
}

// A move can change both the available path length and how far a link may climb.
fn check_destination<'a>(
    store: &impl DualObjectStore<'a>,
    tree: B3Id,
    depth: usize,
    prefix_len: usize,
    remaining: &mut usize,
) -> Result<(), VfsError> using alloc: Alloc<'a> {
    if tree == empty_tree_b3() {
        return Ok(());
    }
    let mut buf = Scratch::new();
    let view = store.read_tree_b3_into(&tree, &mut buf)?.ok_or_else(missing_object)?;
    *remaining = remaining.checked_sub(crate::index32(view.len())).ok_or(VfsError::NoSpc)?;
    for i in 0..view.len() {
        let e = view.entry(i)?;
        let len = prefix_len + usize::from(prefix_len != 0) + e.name.len();
        if depth >= crate::MAX_PATH_DEPTH || len > crate::MAX_PATH_BYTES {
            return Err(VfsError::NameTooLong);
        }
        verify_child(store, e)?;
        if e.is_dir() {
            check_destination(store, e.child_b3, depth + 1, len, remaining)?;
        } else if e.mode == 0o120000 {
            check_link(store, e.child_b3, depth)?;
        }
    }
    Ok(())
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
    out.reserve(crate::index32(view.len()).min(65_536));
    let mut child_buf = Scratch::new();
    let mut totals = (0u32, 0u64);
    for i in 0..view.len() {
        let e = view.entry(i)?;
        verify_child(store, e)?;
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
            (1, store.blob_len_b3(&e.child_b3).ok_or_else(missing_object)?)
        };
        totals.0 = totals.0.checked_add(sub_files).ok_or(VfsError::NoSpc)?;
        totals.1 = totals.1.checked_add(sub_bytes).ok_or(VfsError::NoSpc)?;
        let name = copy_bytes(e.name);
        out.push(OwnedB3Entry {
            mode: e.mode,
            name,
            child_b3: e.child_b3,
            child_sha1: e.child_sha1,
            subtree_files: sub_files,
            subtree_bytes: sub_bytes,
        });
    }
    // Native and Git tree hashes cover edges, not the cached subtree counters.
    if totals != (view.subtree_files(), view.subtree_bytes()) {
        return Err(VfsError::Io(GitError {
            file: GitFile::MerkleTree, at: 0, kind: ErrorKind::ChecksumMismatch,
        }));
    }
    Ok(out)
}

fn write_owned_tree_planted<'a, P: Planted<GitEnginePlant>>(
    store: &mut impl DualObjectStore<'a>,
    entries: &[OwnedB3Entry<'a>],
    old_root_sha1: Option<Oid>,
    plant: P,
) -> Result<DualId, VfsError> using alloc: Alloc<'a> {
    if entries.len() > MAX_TREE_ENTRIES {
        return Err(VfsError::NoSpc);
    }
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
    if plant.has(GitEnginePlant::SkipSha1RecomputeOnTreeEdit) {
        if let Some(stale) = old_root_sha1 {
            dual.sha1 = stale;
        }
    }
    if !already_stored(store, dual)? {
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
                    return Err(missing_object());
                };
                let sha1 = tree_sha1(store, root)?;
                (view.subtree_files(), view.subtree_bytes(), sha1)
            };
            return Ok(Some(MerkleVfsEntry {
                name: Text::from_str_in("", alloc),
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
                    return Err(missing_object());
                };
                let Some(entry) = view.lookup(comp.as_bytes())? else {
                    return Ok(None);
                };
                verify_child(store, entry)?;
                if entry.mode == 0o120000 {
                    (with alloc = alloc { check_link(store, entry.child_b3, i) })?;
                }
                (entry.mode, entry.child_b3, entry.child_sha1, entry.is_dir())
            };
            let (mode, b3, sha1, is_dir) = found;
            let is_last = i + 1 == parts.len();
            if is_last {
                let name = Text::from_str_in(comp, alloc);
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
                        store.blob_len_b3(&b3).ok_or_else(missing_object)?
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
        out: &mut CapVec<u8>,
    ) -> Result<Option<MerkleVfsEntry<'a>>, VfsError> using alloc: Alloc<'a> {
        out.clear();
        let Some(entry) = MerkleVfs::lookup(store, root, path, alloc)? else {
            return Ok(None);
        };
        if entry.is_dir {
            return Err(VfsError::IsDir);
        }
        read_blob_into(store, &entry.b3, out)?;
        Ok(Some(entry))
    }

    /// Lists direct children of directory `dir` (`""` for root) into `out`.
    pub fn list_dir<'a>(
        store: &impl DualObjectStore<'a>,
        root: B3Id,
        dir: &str,
        out: &mut CapVec<MerkleVfsEntry<'a>>,
    ) -> Result<(), VfsError> using alloc: Alloc<'a> {
        out.clear();
        let dir_b3 = if dir.is_empty() {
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
        let mut buf = Scratch::new();
        let Some(view) = store.read_tree_b3_into(&dir_b3, &mut buf)? else {
            return Err(VfsError::NoEnt);
        };
        out.reserve(crate::index32(view.len()).min(65_536));
        let mut sub_buf = Scratch::new();
        let depth = if dir.is_empty() { 0 } else { dir.split('/').count() };
        for i in 0..view.len() {
            let e = view.entry(i)?;
            if depth >= crate::MAX_PATH_DEPTH || dir.len() + usize::from(depth != 0) + e.name.len() > crate::MAX_PATH_BYTES {
                return Err(VfsError::NameTooLong);
            }
            verify_child(store, e)?;
            if e.mode == 0o120000 {
                check_link(store, e.child_b3, depth)?;
            }
            let name_str = crate::vfs::component_str(e.name)?;
            let (size, sub_files, sub_bytes) = if e.is_dir() {
                if e.child_b3 == empty_tree_b3() {
                    (0, 0, 0)
                } else if let Some(sv) = store.read_tree_b3_into(&e.child_b3, &mut sub_buf)? {
                    (sv.subtree_bytes(), sv.subtree_files(), sv.subtree_bytes())
                } else {
                    return Err(missing_object());
                }
            } else {
                let sz = if e.mode == 0o160000 { 0 } else { store.blob_len_b3(&e.child_b3).ok_or_else(missing_object)? };
                (sz, 1, sz)
            };
            out.push(MerkleVfsEntry {
                name: Text::new(name_str),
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
        let (name, parents) = parts.split_last().ok_or(VfsError::IsDir)?;
        if !matches!(mode, 0o100644 | 0o100755 | 0o120000)
            || !crate::git_name_allows_kind(name.as_bytes(), mode != 0o120000)
            || (mode == 0o120000 && !crate::valid_symlink_target(bytes, parents.len()))
        {
            return Err(VfsError::Inval);
        }
        let blob_id = store.write_blob(bytes)?;
        let leaf = LeafInsert {
            mode,
            child_b3: blob_id.b3,
            child_sha1: blob_id.sha1,
            subtree_files: 1,
            subtree_bytes: crate::offset(bytes.len()),
        };
        insert_rec_planted(store, root, &parts, leaf, false, alloc, plant)
    }

    /// Creates a virtual directory at `path` (idempotent if already a directory).
    pub fn mkdir<'a>(
        store: &mut impl DualObjectStore<'a>,
        root: B3Id,
        path: &str,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let parts = (with alloc = alloc { split_path(path) })?;
        let Some(name) = parts.last() else {
            let sha1 = tree_sha1(store, root)?;
            return Ok(DualId { b3: root, sha1 });
        };
        if !crate::git_name_allows_kind(name.as_bytes(), false) {
            return Err(VfsError::Inval);
        }
        let empty = empty_tree_dual();
        if !store.has_b3(&empty.b3) {
            store.write_tree(&[], alloc)?;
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
                    store.write_tree(&[], alloc)?;
                }
                Ok(empty)
            }
        }
    }

    /// Moves `src` to `dst`, validating nested paths and link targets before editing.
    pub fn rename_path<'a>(
        store: &mut impl DualObjectStore<'a>,
        root: B3Id,
        src: &str,
        dst: &str,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let src_parts = (with alloc = alloc { split_path(src) })?;
        let dst_parts = (with alloc = alloc { split_path(dst) })?;
        let dst_name = dst_parts.last().ok_or(VfsError::Inval)?.as_bytes();
        if src_parts.is_empty() {
            return Err(VfsError::Inval);
        }

        // Prevent moving a directory inside itself.
        if dst_parts.len() > src_parts.len() && dst_parts.starts_with(src_parts.as_slice()) {
            return Err(VfsError::Inval);
        }
        let Some(found) = MerkleVfs::lookup(store, root, src, alloc)? else {
            return Err(VfsError::NoEnt);
        };
        if !crate::git_name_allows_kind(dst_name, matches!(found.mode, 0o100644 | 0o100755)) {
            return Err(VfsError::Inval);
        }
        if src_parts == dst_parts {
            return Ok(DualId { b3: root, sha1: tree_sha1(store, root)? });
        }
        if let Some(target) = MerkleVfs::lookup(store, root, dst, alloc)? {
            if target.is_dir && !found.is_dir {
                return Err(VfsError::IsDir);
            }
            if !target.is_dir && found.is_dir {
                return Err(VfsError::NotDir);
            }
            if target.is_dir && target.b3 != empty_tree_b3() {
                return Err(VfsError::NotEmpty);
            }
        }
        let leaf = LeafInsert {
            mode: found.mode,
            child_b3: found.b3,
            child_sha1: found.sha1,
            subtree_files: found.subtree_files,
            subtree_bytes: found.subtree_bytes,
        };
        if found.is_dir {
            let mut remaining = MAX_TREE_ENTRIES;
            (with alloc = alloc {
                check_destination(store, found.b3, dst_parts.len(), dst.len(), &mut remaining)
            })?;
        } else if found.mode == 0o120000 {
            (with alloc = alloc { check_link(store, found.b3, dst_parts.len() - 1) })?;
        }
        let after_rm = MerkleVfs::remove_path(store, root, src, true, alloc)?;
        insert_rec_planted(store, after_rm.b3, &dst_parts, leaf, true, alloc, NoPlant)
    }

    /// Copies a file or validated subtree, or removes it when absent from the source.
    pub fn sync_path_between_trees<'a>(
        store: &mut impl DualObjectStore<'a>,
        src_root: B3Id,
        dst_root: B3Id,
        path: &str,
        alloc: Alloc<'a>,
    ) -> Result<DualId, VfsError> {
        let parts = (with alloc = alloc { split_path(path) })?;
        if parts.is_empty() {
            let mut remaining = MAX_TREE_ENTRIES;
            (with alloc = alloc { check_destination(store, src_root, 0, 0, &mut remaining) })?;
            let sha1 = tree_sha1(store, src_root)?;
            return Ok(DualId { b3: src_root, sha1 });
        }
        match MerkleVfs::lookup(store, src_root, path, alloc)? {
            Some(found) => {
                if found.is_dir {
                    let mut remaining = MAX_TREE_ENTRIES;
                    (with alloc = alloc {
                        check_destination(store, found.b3, parts.len(), path.len(), &mut remaining)
                    })?;
                }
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
                    let sha1 = tree_sha1(store, dst_root)?;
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
        let mut remaining = MAX_TREE_ENTRIES;
        match prune_empty_rec(store, root, 0, 0, &mut remaining, alloc)? {
            Some(dual) => Ok(dual),
            None => {
                let empty = empty_tree_dual();
                if !store.has_b3(&empty.b3) {
                    store.write_tree(&[], alloc)?;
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
        out: &mut CapVec<MerkleDiffEntry<'a>>,
    ) -> Result<(), VfsError> using alloc: Alloc<'a> {
        Self::diff_trees_planted(store, old_root, new_root, out, NoPlant)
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
        let mut remaining = MAX_TREE_ENTRIES;
        diff_trees_rec(store, Some(old_root), Some(new_root), "", 0, out, &mut remaining, plant)?;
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
        let mut remaining = MAX_TREE_ENTRIES;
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
                &mut remaining,
            )
        }?;
        let tree = match merged {
            Some(d) => d,
            None => {
                let empty = empty_tree_dual();
                if !store.has_b3(&empty.b3) {
                    store.write_tree(&[], alloc)?;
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
        out: &mut CapVec<u8>,
    ) -> Result<u32, VfsError> using alloc: Alloc<'a> {
        out.clear();
        let mut count = 0u32;
        export_tar_rec(store, root, "", 0, out, &mut count)?;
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
            Some(_) | None => &[],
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
    pub head_ref: Text<'a>,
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
    head_ref: Text<'a>,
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
            head_ref: Text::from_str_in(head_ref, alloc),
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
            head_ref: Text::from_str_in(head_ref, alloc),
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
        self.head_ref.as_str()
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
        out: &mut CapVec<MerkleDiffEntry<'a>>,
    ) -> Result<(), VfsError> using alloc: Alloc<'a> {
        MerkleVfs::diff_trees(store, self.base_tree.b3, self.staged_tree.b3, out)
    }

    /// Suspends this open transaction so a CLI driver can persist its staged root in a
    /// transaction superblock (`tx.bgws`) between separate CLI invocations.
    #[blaze::consumes]
    pub fn suspend(self) -> (DualId, DualId, DualId, Text<'a>, u32) {
        (self.base_commit, self.base_tree, self.staged_tree, self.head_ref, self.edits)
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
        if !self.head_ref.is_empty() && !crate::refs::valid_ref_name(self.head_ref.as_bytes()) {
            return Err(VfsError::Inval);
        }
        if self.staged_tree.sha1 != tree_sha1(store, self.staged_tree.b3)? {
            return Err(VfsError::Io(GitError {
                file: GitFile::MerkleTree, at: 0, kind: ErrorKind::ChecksumMismatch,
            }));
        }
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
            head_ref: self.head_ref,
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
    if tree != empty_tree_dual() && !already_stored(store, tree)? {
        return Err(missing_object());
    }
    crate::merkle::check_commit_size(parents.len(), author, committer, message)?;
    let mut parent_sha1s = Scratch::with_capacity(parents.len());
    let mut parent_b3s = Scratch::with_capacity(parents.len());
    for p in parents {
        if !already_stored(store, *p)? {
            return Err(VfsError::Io(GitError {
                file: GitFile::CommitObject(p.sha1), at: 0, kind: ErrorKind::ObjectMissing(p.sha1),
            }));
        }
        parent_sha1s.push(p.sha1);
        parent_b3s.push(p.b3);
    }
    let mut raw_commit = Scratch::new();
    encode_commit_into(tree.sha1, &parent_sha1s, author, committer, message, &mut raw_commit);

    let mut signed_commit = Scratch::new();
    let final_body: &[u8] = if let Some(key) = signing_key {
        sign_git_commit_ssh(&raw_commit, key, &mut signed_commit).map_err(|error| match error {
            SshKeyError::Allocation(why) => VfsError::Io(GitError::allocation(
                GitFile::CommitObject(tree.sha1), 0, why,
            )),
            SshKeyError::Encoding(_) | SshKeyError::Malformed => VfsError::Io(GitError {
                file: GitFile::CommitObject(tree.sha1),
                at: 0,
                kind: ErrorKind::Malformed,
            }),
            SshKeyError::EncryptedPassphraseRequired
            | SshKeyError::HardwareKeyRequiresTouch
            | SshKeyError::UnsupportedAlgorithm
            | SshKeyError::CheckFailed => VfsError::Inval,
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
    replace_subtree: bool,
    alloc: Alloc<'a>,
    plant: P,
) -> Result<DualId, VfsError> {
    let old_sha1 = store.b3_to_sha1(&cur_tree);
    let mut entries = (with alloc = alloc { load_tree_entries(store, cur_tree) })?;
    let (name, tail) = parts.split_first().ok_or(VfsError::Inval)?;
    let comp = name.as_bytes();

    if tail.is_empty() {
        let mut replaced = false;
        for e in entries.iter_mut() {
            if e.name.as_slice() == comp {
                if !replace_subtree && leaf.mode == 0o040000 {
                    if e.is_dir() {
                        // `mkdir` on an existing directory is a no-op.
                        let sha1 = tree_sha1(store, cur_tree)?;
                        return Ok(DualId { b3: cur_tree, sha1 });
                    }
                    return Err(VfsError::Exist);
                }
                if !replace_subtree && e.is_dir() {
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
            let name = copy_bytes(comp);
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
    let existing = entries.iter_mut().find(|e| e.name.as_slice() == comp);
    let child_root = match existing.as_deref() {
        Some(e) if e.is_dir() => e.child_b3,
        Some(_) => return Err(VfsError::NotDir),
        None => empty_tree_b3(),
    };
    let new_child = insert_rec_planted(
        store,
        child_root,
        tail,
        leaf,
        replace_subtree,
        alloc,
        plant,
    )?;
    let mut sub_buf = with alloc = alloc { Scratch::new() };
    let (sub_files, sub_bytes) = if let Some(sv) = (with alloc = alloc { store.read_tree_b3_into(&new_child.b3, &mut sub_buf) })? {
        (sv.subtree_files(), sv.subtree_bytes())
    } else {
        return Err(missing_object());
    };
    match existing {
        Some(entry) => {
            entry.child_b3 = new_child.b3;
            entry.child_sha1 = new_child.sha1;
            entry.subtree_files = sub_files;
            entry.subtree_bytes = sub_bytes;
        }
        None => {
            with alloc = alloc {
            let name = copy_bytes(comp);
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
    let (name, tail) = parts.split_first().ok_or(VfsError::Inval)?;
    let (idx, entry) = entries.iter_mut().enumerate()
        .find(|(_, e)| e.name.as_slice() == name.as_bytes())
        .ok_or(VfsError::NoEnt)?;

    if tail.is_empty() {
        if entry.is_dir() && entry.subtree_files > 0 && !recursive {
            return Err(VfsError::NotEmpty);
        }
        entries.remove_swap(idx);
    } else {
        if !entry.is_dir() {
            return Err(VfsError::NotDir);
        }
        match remove_rec(store, entry.child_b3, tail, recursive, alloc)? {
            Some(new_child) => {
                let mut sub_buf = with alloc = alloc { Scratch::new() };
                let (sf, sb) = if let Some(sv) = (with alloc = alloc { store.read_tree_b3_into(&new_child.b3, &mut sub_buf) })? {
                    (sv.subtree_files(), sv.subtree_bytes())
                } else {
                    return Err(missing_object());
                };
                entry.child_b3 = new_child.b3;
                entry.child_sha1 = new_child.sha1;
                entry.subtree_files = sf;
                entry.subtree_bytes = sb;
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
    prefix_len: usize,
    remaining: &mut usize,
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
    *remaining = remaining.checked_sub(entries.len()).ok_or(VfsError::NoSpc)?;
    let mut changed = false;
    let mut sub_buf = with alloc = alloc { Scratch::new() };
    let mut index = 0;
    while let Some(e) = entries.get_mut(index) {
        let len = prefix_len + usize::from(depth != 0) + e.name.len();
        if depth >= MAX_VFS_DEPTH || len > crate::MAX_PATH_BYTES {
            return Err(VfsError::NameTooLong);
        }
        if e.mode == 0o120000 {
            (with alloc = alloc { check_link(store, e.child_b3, usize::from(depth)) })?;
        }
        if e.is_dir() {
            match prune_empty_rec(store, e.child_b3, depth + 1, len, remaining, alloc)? {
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
                        } else {
                            return Err(missing_object());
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
        let sha1 = tree_sha1(store, tree_b3)?;
        return Ok(Some(DualId { b3: tree_b3, sha1 }));
    }
    let dual = with alloc = alloc { write_owned_tree_planted(store, &entries, None, NoPlant) }?;
    Ok(Some(dual))
}

fn join_rel_path<'a>(prefix: &str, name: &[u8]) -> Result<Guarded<'a, CapString>, VfsError>
    using alloc: Alloc<'a>
{
    let name_str = crate::vfs::component_str(name)?;
    let len = prefix.len() + usize::from(!prefix.is_empty()) + name_str.len();
    if len > crate::MAX_PATH_BYTES {
        return Err(VfsError::NameTooLong);
    }
    let mut s = guard(CapString::with_capacity(len), alloc);
    if !prefix.is_empty() {
        s.0.push_str(prefix);
        s.0.push('/');
    }
    s.0.push_str(name_str);
    Ok(s)
}

fn diff_trees_rec<'a, P: Planted<GitEnginePlant>>(
    store: &impl DualObjectStore<'a>,
    old_opt: Option<B3Id>,
    new_opt: Option<B3Id>,
    prefix: &str,
    depth: u16,
    out: &mut CapVec<MerkleDiffEntry<'a>>,
    remaining: &mut usize,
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
        Some(id) => Some(store.read_tree_b3_into(&id, &mut old_buf)?.ok_or_else(missing_object)?),
        None => None,
    };
    let new_view = match new_b3 {
        Some(id) => Some(store.read_tree_b3_into(&id, &mut new_buf)?.ok_or_else(missing_object)?),
        None => None,
    };

    let old_len = old_view.map_or(0, |v| v.len());
    let new_len = new_view.map_or(0, |v| v.len());
    let mut i = 0u32;
    let mut j = 0u32;

    while i < old_len || j < new_len {
        *remaining = remaining.checked_sub(1).ok_or(VfsError::NoSpc)?;
        if depth >= MAX_VFS_DEPTH {
            return Err(VfsError::NameTooLong);
        }
        let old = old_view.filter(|v| i < v.len()).map(|v| v.entry(i)).transpose()?;
        let new = new_view.filter(|v| j < v.len()).map(|v| v.entry(j)).transpose()?;
        // Only consume the smaller name, or both when the two cursors agree.
        let (old, new) = match (old, new) {
            (Some(a), Some(b)) => match git_tree_name_cmp(a.name, a.is_dir(), b.name, b.is_dir()) {
                Ordering::Less => (old, None),
                Ordering::Greater => (None, new),
                Ordering::Equal => (old, new),
            },
            pair => pair,
        };
        if let Some(entry) = old {
            verify_child(store, entry)?;
        }
        if let Some(entry) = new {
            verify_child(store, entry)?;
        }
        i += u32::from(old.is_some());
        j += u32::from(new.is_some());
        let (name, recurse, kind) = match (old, new) {
            (Some(a), None) => (a.name, a.is_dir(), MerkleDiffKind::Removed),
            (None, Some(b)) => (b.name, b.is_dir(), MerkleDiffKind::Added),
            (Some(a), Some(b)) => {
                let same = a.child_b3 == b.child_b3;
                if same && (a.mode == b.mode || plant.has(GitEnginePlant::SkipDiffWhenModeChanged)) {
                    continue;
                }
                let kind = if (a.mode & 0o170000) != (b.mode & 0o170000) {
                    MerkleDiffKind::TypeChanged
                } else if same {
                    MerkleDiffKind::ModeChanged
                } else {
                    MerkleDiffKind::Modified
                };
                (b.name, !same && a.is_dir() && b.is_dir(), kind)
            }
            (None, None) => break,
        };
        let path = join_rel_path(prefix, name)?;
        let old_b3 = old.map(|e| e.child_b3);
        let new_b3 = new.map(|e| e.child_b3);
        if recurse {
            diff_trees_rec(store, old_b3, new_b3, path.0.as_str(), depth + 1, out, remaining, plant)?;
        } else {
            out.push(MerkleDiffEntry {
                path: Text::from_guard(path),
                kind,
                old_mode: old.map_or(0, |e| e.mode),
                new_mode: new.map_or(0, |e| e.mode),
                old_b3,
                new_b3,
                old_sha1: old.map(|e| e.child_sha1),
                new_sha1: new.map(|e| e.child_sha1),
            });
        }
    }
    Ok(())
}

fn read_blob_into<'a>(
    store: &impl DualObjectStore<'a>,
    id: &B3Id,
    out: &mut CapVec<u8>,
) -> Result<(), VfsError> using alloc: Alloc<'a> {
    // A missing object may leave the previous file's bytes in the scratch buffer.
    out.clear();
    let kind = match store.read_canonical_into(id, out)? {
        Some(ObjectKind::Blob) => return Ok(()),
        Some(got) => ErrorKind::WrongObjectKind { want: ObjectKind::Blob, got },
        None => ErrorKind::Missing,
    };
    out.clear();
    Err(VfsError::Io(GitError { file: GitFile::Slab, at: 0, kind }))
}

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
    remaining: &mut usize,
) -> Result<Option<DualId>, VfsError> using alloc: Alloc<'a> {
    let most_depth = opts.limits.most_tree_depth.min(MAX_VFS_DEPTH);
    if depth > most_depth {
        return Err(VfsError::Io(GitError {
            file: GitFile::MerkleTree,
            at: 0,
            kind: ErrorKind::DepthExceeded { most: most_depth },
        }));
    }
    let empty = empty_tree_b3();
    let b = base_opt.filter(|&id| id != empty);
    let o = ours_opt.filter(|&id| id != empty);
    let t = theirs_opt.filter(|&id| id != empty);

    // O(1) Merkle subtree pruning!
    if o == t || b == o || b == t {
        *subtrees_skipped = subtrees_skipped.saturating_add(1);
        let keep = if b == o { t } else { o };
        return match keep {
            Some(b3) => Ok(Some(DualId { b3, sha1: tree_sha1(store, b3)? })),
            None => Ok(None),
        };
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

    // Group by raw name across sides. Git's directory ordering includes a
    // virtual slash, so a mode change can move a name past its siblings.
    let mut entries = Scratch::new();
    for (side, slice) in [&b_entries, &o_entries, &t_entries].into_iter().enumerate() {
        *remaining = remaining.checked_sub(slice.len()).ok_or(VfsError::NoSpc)?;
        entries.extend_from_iter(slice.iter().map(|e| (side, e)));
    }
    entries.sort_unstable_by(|a, b| a.1.name.as_slice().cmp(b.1.name.as_slice()));

    let mut result_entries = Scratch::new();
    let mut b_blob = Scratch::new();
    let mut o_blob = Scratch::new();
    let mut t_blob = Scratch::new();
    let mut sub_buf = Scratch::new();

    let mut pending = entries.iter().copied().peekable();
    while let Some(&(_, first)) = pending.peek() {
        let name_sl = first.name.as_slice();
        if depth >= MAX_VFS_DEPTH || prefix.len() + usize::from(depth != 0) + name_sl.len() > crate::MAX_PATH_BYTES {
            return Err(VfsError::NameTooLong);
        }
        let mut sides = [None; 3];
        while let Some((side, entry)) = pending.next_if(|(_, e)| e.name.as_slice() == name_sl) {
            if entry.mode == 0o120000 {
                check_link(store, entry.child_b3, usize::from(depth))?;
            }
            *sides.get_mut(side).ok_or(VfsError::Inval)? = Some(entry);
        }
        let [be, oe, te] = sides;

        let key = |entry: &OwnedB3Entry<'_>| (entry.mode, entry.child_b3);
        let (base, ours, theirs) = (be.map(key), oe.map(key), te.map(key));
        if ours == theirs || base == ours || base == theirs {
            // Prefer ours on ties, including when the SHA-1 metadata differs.
            let keep = if ours != theirs && base == ours { te } else { oe };
            if let Some(entry) = keep {
                result_entries.push(clone_owned_entry(entry));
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
                depth.checked_add(1).ok_or(VfsError::Io(GitError {
                    file: GitFile::MerkleTree,
                    at: 0,
                    kind: ErrorKind::DepthExceeded { most: opts.limits.most_tree_depth },
                }))?,
                opts,
                conflicts,
                subtrees_skipped,
                blobs_merged,
                remaining,
            )? {
                let (sf, sb) = if let Some(sv) = store.read_tree_b3_into(&sub.b3, &mut sub_buf)? {
                    (sv.subtree_files(), sv.subtree_bytes())
                } else {
                    return Err(missing_object());
                };
                let ncopy = copy_bytes(name_sl);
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

        let conflict = |kind| MerkleMergeConflict {
            path,
            kind,
            base: stage(be),
            ours: stage(oe),
            theirs: stage(te),
        };
        if any_dir && any_non_dir {
            conflicts.push(conflict(ConflictKind::DirectoryFile));
            if let Some(keep) = oe.or(te) {
                result_entries.push(clone_owned_entry(keep));
            }
            continue;
        }

        match (be, oe, te) {
            (Some(_), None, Some(keep)) | (Some(_), Some(keep), None) => {
                conflicts.push(conflict(ConflictKind::ModifyDelete));
                result_entries.push(clone_owned_entry(keep));
            }
            (b_e, Some(o_e), Some(t_e)) => {
                let mode = if o_e.mode == t_e.mode {
                    o_e.mode
                } else if b_e.is_some_and(|x| x.mode == o_e.mode) {
                    t_e.mode
                } else if b_e.is_some_and(|x| x.mode == t_e.mode) {
                    o_e.mode
                } else {
                    conflicts.push(conflict(ConflictKind::Mode));
                    result_entries.push(clone_owned_entry(o_e));
                    continue;
                };

                let content = if b_e.is_none() { ConflictKind::AddAdd } else { ConflictKind::Content };
                if (mode & 0o170000) != 0o100000 {
                    conflicts.push(conflict(content));
                    result_entries.push(clone_owned_entry(o_e));
                    continue;
                }

                b_blob.clear();
                if let Some(bx) = b_e {
                    read_blob_into(store, &bx.child_b3, &mut b_blob)?;
                }
                read_blob_into(store, &o_e.child_b3, &mut o_blob)?;
                read_blob_into(store, &t_e.child_b3, &mut t_blob)?;

                *blobs_merged = blobs_merged.saturating_add(1);
                let (merged, conflicted) = match merge_blobs(&b_blob, &o_blob, &t_blob, opts, alloc) {
                    BlobMerge::Clean(bytes) => (bytes, false),
                    BlobMerge::Conflicted(bytes) => (bytes, true),
                    BlobMerge::BinaryConflict => {
                        conflicts.push(conflict(ConflictKind::Binary));
                        result_entries.push(clone_owned_entry(o_e));
                        continue;
                    }
                };
                let dual = store.write_blob(&merged)?;
                if conflicted {
                    conflicts.push(conflict(content));
                }
                result_entries.push(OwnedB3Entry {
                    mode,
                    name: copy_bytes(name_sl),
                    child_b3: dual.b3,
                    child_sha1: dual.sha1,
                    subtree_files: 1,
                    subtree_bytes: crate::offset(merged.len()),
                });
            }
            (None, None, Some(_)) | (None, Some(_), None)
            | (Some(_), None, None) | (None, None, None) => {}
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
        name: copy_bytes(&e.name),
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
    out: &mut CapVec<u8>,
    count: &mut u32,
) -> Result<(), VfsError> using alloc: Alloc<'a> {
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
    let mut tree_buf = Scratch::new();
    let Some(view) = store.read_tree_b3_into(&tree_b3, &mut tree_buf)? else {
        return Err(VfsError::NoEnt);
    };
    let mut blob_buf = Scratch::new();

    for i in 0..view.len() {
        let e = view.entry(i)?;
        verify_child(store, e)?;
        if depth >= MAX_VFS_DEPTH || !crate::valid_git_entry(e.name, e.mode) {
            return Err(VfsError::Inval);
        }
        let rel = join_rel_path(prefix, e.name)?;
        if e.is_dir() {
            write_ustar_directory(rel.0.as_str(), out)?;
            *count = count.saturating_add(1);
            export_tar_rec(store, e.child_b3, rel.0.as_str(), depth + 1, out, count)?;
        } else if e.mode == 0o120000 {
            let Some((ObjectKind::Blob, payload)) = read_verified_b3(store, &e.child_b3, &mut blob_buf)? else {
                return Err(VfsError::NoEnt);
            };
            let target: &[u8] = match payload {
                SlabPayload::Borrowed(s) => s,
                SlabPayload::InOut => blob_buf.as_slice(),
            };
            if !crate::valid_symlink_target(target, usize::from(depth)) {
                return Err(VfsError::Inval);
            }
            write_ustar_header(rel.0.as_bytes(), 0o777, 0, b'2', target, out)?;
            *count = count.saturating_add(1);
        } else if e.mode == 0o160000 {
            // Submodule gitlink: emit an empty directory placeholder in tar export.
            write_ustar_directory(rel.0.as_str(), out)?;
            *count = count.saturating_add(1);
        } else {
            let Some((ObjectKind::Blob, payload)) = read_verified_b3(store, &e.child_b3, &mut blob_buf)? else {
                return Err(VfsError::NoEnt);
            };
            let data: &[u8] = match payload {
                SlabPayload::Borrowed(s) => s,
                SlabPayload::InOut => blob_buf.as_slice(),
            };
            let perm = if e.mode == 0o100755 { 0o755 } else { 0o644 };
            write_ustar_header(rel.0.as_bytes(), perm, crate::offset(data.len()), b'0', b"", out)?;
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

fn write_ustar_directory(path: &str, out: &mut CapVec<u8>) -> Result<(), VfsError> using alloc: Alloc<'_> {
    let mut name = guard(CapString::with_capacity(path.len() + 1), alloc);
    name.0.push_str(path);
    name.0.push('/');
    write_ustar_header(name.0.as_bytes(), 0o755, 0, b'5', b"", out)
}

/// Writes one 512-byte POSIX `ustar` header block into `out`.
fn write_ustar_header(
    path: &[u8],
    mode: u32,
    size: u64,
    typeflag: u8,
    linkname: &[u8],
    out: &mut CapVec<u8>,
) -> Result<(), VfsError> using alloc: Alloc<'_> {
    // Include the header, block padding and final two EOF blocks in the archive budget.
    if size >= 1u64 << 33 || crate::offset(out.len()) + 1536 + ((size + 511) & !511) > crate::offset(MAX_OBJECT_BYTES) {
        return Err(VfsError::NoSpc);
    }
    let mut hdr = [0u8; 512];

    // A ustar prefix may occupy 155 bytes and the final name 100 bytes.
    let (prefix, name) = if path.len() <= 100 {
        (b"".as_slice(), path)
    } else {
        let (_, before_last) = path.split_last().ok_or(VfsError::NameTooLong)?;
        let pos = before_last.iter().take(156).rposition(|&b| b == b'/')
            .ok_or(VfsError::NameTooLong)?;
        (path.get(..pos).ok_or(VfsError::NameTooLong)?, path.get(pos + 1..).ok_or(VfsError::NameTooLong)?)
    };
    if name.len() > 100 || linkname.len() > 100 {
        return Err(VfsError::NameTooLong);
    }
    hdr.get_mut(..name.len()).ok_or(VfsError::Inval)?.copy_from_slice(name);
    hdr.get_mut(345..345 + prefix.len()).ok_or(VfsError::Inval)?.copy_from_slice(prefix);
    write_tar_octal(hdr.get_mut(100..108).ok_or(VfsError::Inval)?, u64::from(mode))?;
    write_tar_octal(hdr.get_mut(108..116).ok_or(VfsError::Inval)?, 0)?; // uid
    write_tar_octal(hdr.get_mut(116..124).ok_or(VfsError::Inval)?, 0)?; // gid
    write_tar_octal(hdr.get_mut(124..136).ok_or(VfsError::Inval)?, size)?;
    write_tar_octal(hdr.get_mut(136..148).ok_or(VfsError::Inval)?, 0)?; // deterministic mtime
    hdr.get_mut(148..156).ok_or(VfsError::Inval)?.fill(b' ');
    *hdr.get_mut(156).ok_or(VfsError::Inval)? = typeflag;
    hdr.get_mut(157..157 + linkname.len()).ok_or(VfsError::Inval)?.copy_from_slice(linkname);
    hdr.get_mut(257..265).ok_or(VfsError::Inval)?.copy_from_slice(b"ustar\0\x30\x30");

    let chksum: u64 = hdr.iter().map(|&b| u64::from(b)).sum();
    write_tar_octal(hdr.get_mut(148..155).ok_or(VfsError::Inval)?, chksum)?;

    out.extend_from_slice(&hdr);
    Ok(())
}

fn write_tar_octal(field: &mut [u8], mut val: u64) -> Result<(), VfsError> {
    let (nul, digits) = field.split_last_mut().ok_or(VfsError::Inval)?;
    *nul = 0;
    for slot in digits.iter_mut().rev() {
        let [digit, ..] = val.to_le_bytes();
        *slot = b'0' + (digit & 7);
        val >>= 3;
    }
    if val != 0 {
        return Err(VfsError::NoSpc);
    }
    Ok(())
}
