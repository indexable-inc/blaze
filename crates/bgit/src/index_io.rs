//! Native Git index (`DIRC` v2) I/O, tree construction/flattening, safe working-tree checkout,
//! `.gitignore`-aware directory walk, INI `.git/config` + `.bgit/config` handling, and Myers/LCS
//! unified diff engine for `bgit`'s porcelain commands.

use std::{
    alloc::Global,
    collections::{BTreeMap, BTreeSet},
    fs,
    io,
    os::unix::fs::{MetadataExt, PermissionsExt, symlink},
    path::{Path, PathBuf},
    time::{SystemTime, UNIX_EPOCH},
};

use blaze_git::{
    Limits,
    ignore::IgnoreStack,
    index::parse_index,
    merge::is_binary,
    objects::TreeIter,
    storage::{ObjectStore, Signature, TreeBuildEntry, encode_tree_into, git_tree_name_cmp},
};
use blaze_git_fetch::{Kind as ObjectKind, Oid, oid_of, store::Commit};
use blaze_git::guarded::Scratch;
use blaze_own::{Alloc, Erased, cap::Vec as CapVec, planted::NoPlant};
use bstd::safety::{IntNarrowExt, WireSlice};

use crate::{
    disk::{
        BgitDiskStore, ensure_directory, locate_git_dir, sync_directory, tree_entry_name,
        validate_worktree_path, worktree_target, write_file_atomic, write_file_atomic_mode,
    },
    error::{BgitError, FsOp, fs_err, remove_file_if_present},
};

/// One entry in a Git v2 `DIRC` index file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WritableIndexEntry {
    pub ctime_sec: u32,
    pub ctime_nsec: u32,
    pub mtime_sec: u32,
    pub mtime_nsec: u32,
    pub dev: u32,
    pub ino: u32,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub file_size: u32,
    pub oid: Oid,
    pub path: String,
}

impl WritableIndexEntry {
    /// A mixed reset can leave unrelated worktree bytes at this path. Only staging a
    /// file from disk can associate its stat data with the indexed object.
    pub(crate) fn from_tree(path: &str, mode: u32, oid: Oid) -> Self {
        Self {
            ctime_sec: 0,
            ctime_nsec: 0,
            mtime_sec: 0,
            mtime_nsec: 0,
            dev: 0,
            ino: 0,
            mode,
            uid: 0,
            gid: 0,
            file_size: 0,
            oid,
            path: path.to_owned(),
        }
    }
}

// Bound the complete file, including extensions, as well as the entry count.
pub(crate) const MAX_INDEX_BYTES: usize = 512 << 20;
const MAX_CONFIG_BYTES: u64 = 8 << 20;

/// Validate the complete DIRC envelope before either status or porcelain parses it.
pub(crate) fn verify_index(raw: &[u8], idx_path: &Path) -> io::Result<()> {
    if raw.len() > MAX_INDEX_BYTES {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!(
            "invalid index length {} at {}", raw.len(), idx_path.display()
        )));
    }
    let truncated = || {
        io::Error::new(io::ErrorKind::InvalidData, format!("truncated index header at {}", idx_path.display()))
    };
    let checksum_at = raw.len().checked_sub(20).ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidData, format!("missing index checksum at {}", idx_path.display()))
    })?;
    let body = raw.get(..checksum_at).ok_or_else(truncated)?;
    let trailer = raw.get(checksum_at..).ok_or_else(truncated)?;
    let mut entries = WireSlice::new(body);
    entries.take_bytes(8).ok_or_else(truncated)?;
    let count = entries.take_u32_be().ok_or_else(truncated)?;
    if &blaze_sha1::digest(body) != trailer {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!(
            "index SHA-1 mismatch at {}", idx_path.display()
        )));
    }
    // Every supported DIRC version needs at least 64 bytes per entry. Reject
    // impossible counts before the parser reserves its entry table.
    if count > Limits::SHIPPED.most_index_entries {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "too many index entries"));
    }
    let count = usize::try_from(count).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    if entries.checked_reserve_count(count, 64).is_none() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "truncated index entries"));
    }
    Ok(())
}

/// Resolves the canonical index file path (`.git/index` when `.git` exists, else `.bgit/index`).
pub(crate) fn index_path_for(repo_root: &Path) -> io::Result<PathBuf> {
    let path = match locate_git_dir(repo_root) {
        Ok(git_dir) => git_dir.join("index"),
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            match fs::symlink_metadata(repo_root.join(".git")) {
                Err(missing) if missing.kind() == io::ErrorKind::NotFound => repo_root.join(".bgit/index"),
                Err(source) => return Err(source),
                Ok(_) => return Err(e),
            }
        }
        Err(e) => return Err(e),
    };
    crate::check_file(&path).map_err(io::Error::other)?;
    Ok(path)
}

/// Loads the repository index into a path-sorted map (`BTreeMap<repo_rel_path, entry>`).
/// Returns an empty map if no index file exists yet (e.g. freshly initialized repo).
pub(crate) fn load_index<'a>(
    repo_root: &Path,
    alloc: Alloc<'a>,
) -> io::Result<BTreeMap<String, WritableIndexEntry>> {
    let idx_path = index_path_for(repo_root)?;
    let limit = u64::try_from(MAX_INDEX_BYTES).map_err(io::Error::other)?;
    let raw = match crate::read_bounded(&idx_path, limit) {
        Ok(raw) => raw,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(BTreeMap::new()),
        Err(e) => return Err(fs_err(FsOp::ReadStateFile, &idx_path)(e)),
    };
    verify_index(&raw, &idx_path)?;
    let parsed = parse_index(&raw, Limits::SHIPPED, alloc, NoPlant)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("index parse: {e}")))?;
    if parsed.conflicted_count != 0 {
        return Err(io::Error::new(io::ErrorKind::Unsupported, "cannot flatten unmerged index stages"));
    }
    let mut map = BTreeMap::<String, WritableIndexEntry>::new();
    for entry in parsed.entries.iter() {
        let path = core::str::from_utf8(parsed.path_bytes(entry))
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        validate_worktree_path(path)?;
        if entry.assume_valid || entry.skip_worktree || entry.intent_to_add || entry.is_sparse_dir() {
            return Err(io::Error::new(io::ErrorKind::Unsupported, format!(
                "cannot preserve index flags or sparse directory at {path:?}"
            )));
        }
        if map.last_key_value().is_some_and(|(last, _)| last.as_str() >= path) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!(
                "duplicate or out-of-order index entry at {path:?}"
            )));
        }
        map.insert(
            path.to_owned(),
            WritableIndexEntry {
                ctime_sec: entry.ctime_sec,
                ctime_nsec: entry.ctime_nsec,
                mtime_sec: entry.mtime_sec,
                mtime_nsec: entry.mtime_nsec,
                dev: entry.dev,
                ino: entry.ino,
                mode: entry.mode,
                uid: entry.uid,
                gid: entry.gid,
                file_size: entry.size,
                oid: entry.oid,
                path: path.to_owned(),
            },
        );
    }
    Ok(map)
}

/// Encodes `entries` into a valid, SHA-1-checksummed Git `DIRC` v2 index and writes it atomically.
pub(crate) fn write_index(
    repo_root: &Path,
    entries: &BTreeMap<String, WritableIndexEntry>,
) -> io::Result<()> {
    let count = u32::try_from(entries.len())
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
    if count > Limits::SHIPPED.most_index_entries {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "too many index entries"));
    }
    let erased = Erased::new(Global);
    let mut out = Scratch::new_in(erased.handle());
    with alloc = erased.handle() {
        out.extend_from_slice(b"DIRC");
        out.extend_from_slice(&2u32.to_be_bytes());
        out.extend_from_slice(&count.to_be_bytes());

        // BTreeMap already iterates in Git byte order when the key matches the path.
        for (path, e) in entries {
            if !blaze_git::valid_entry_path(path.as_bytes(), e.mode) {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid index path {path:?}")));
            }
            if path != &e.path {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "index key and path disagree"));
            }
            let entry_len = path.len().checked_add(70).map(|n| n & !7)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "index path too long"))?;
            if out.len().checked_add(entry_len).map_or(true, |n| n > MAX_INDEX_BYTES - 20) {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "index too large"));
            }
            let entry_start = out.len();
            out.extend_from_slice(&e.ctime_sec.to_be_bytes());
            out.extend_from_slice(&e.ctime_nsec.to_be_bytes());
            out.extend_from_slice(&e.mtime_sec.to_be_bytes());
            out.extend_from_slice(&e.mtime_nsec.to_be_bytes());
            out.extend_from_slice(&e.dev.to_be_bytes());
            out.extend_from_slice(&e.ino.to_be_bytes());
            out.extend_from_slice(&e.mode.to_be_bytes());
            out.extend_from_slice(&e.uid.to_be_bytes());
            out.extend_from_slice(&e.gid.to_be_bytes());
            out.extend_from_slice(&e.file_size.to_be_bytes());
            out.extend_from_slice(&e.oid.0);
            let name_bytes = e.path.as_bytes();
            let flags = u16::try_from(name_bytes.len()).unwrap_or(u16::MAX).min(0x0fff);
            out.extend_from_slice(&flags.to_be_bytes());
            out.extend_from_slice(name_bytes);
            out.push(0);
            // Git DIRC v2 pads each entry to a multiple of 8 bytes from `entry_start` (at least 1 NUL).
            while (out.len() - entry_start) % 8 != 0 {
                out.push(0);
            }
        }

        let digest = blaze_sha1::digest(&out);
        out.extend_from_slice(&digest);
    }

    let idx_path = index_path_for(repo_root)?;
    write_file_atomic(&idx_path, &out)
}

#[cfg(test)]
#[test]
fn index_round_trip_rejects_corruption_and_unmerged_stages() {
    use blaze_own::{Erased, Inline};

    let storage = Inline::<16384>::new();
    let erased = Erased::new(&storage);
    let alloc = erased.handle();
    let root = std::env::temp_dir().join(format!("bgit-dirc-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    defer {
        fs::remove_dir_all(&root).unwrap();
    }
    fs::create_dir(root.join(".git")).unwrap();
    assert!(load_index(&root, alloc).unwrap().is_empty());
    fs::write(root.join("a"), b"unstaged").unwrap();
    let mut flat = BTreeMap::new();
    flat.insert("a".to_owned(), (0o100755, oid_of(ObjectKind::Blob, b"staged")));
    flat.insert(".gitmodules".to_owned(), (0o100644, oid_of(ObjectKind::Blob, b"")));
    flat.insert("sub/.GitModules".to_owned(), (0o100755, oid_of(ObjectKind::Blob, b"config")));
    let entries = index_from_flat_tree(&root, &flat);
    assert_eq!(entries["a"].mode, 0o100755);
    assert_eq!(entries["a"].file_size, 0);
    assert!(!index_entry_stat_clean(&root, &entries["a"]));
    write_index(&root, &entries).unwrap();
    assert_eq!(load_index(&root, alloc).unwrap(), entries);
    let path = index_path_for(&root).unwrap();
    let mut raw = fs::read(&path).unwrap();
    for mode in [0o120000, 0o040000, 0o160000] {
        let mut invalid = entries.clone();
        invalid.get_mut("sub/.GitModules").unwrap().mode = mode;
        assert_eq!(write_index(&root, &invalid).unwrap_err().kind(), io::ErrorKind::InvalidInput);
        assert_eq!(fs::read(&path).unwrap(), raw);
    }
    for name in ["a".repeat(4097), format!("{}a", "a/".repeat(128)), "a/.GiTmOdUlEs/b".to_owned()] {
        let mut entry = entries["a"].clone();
        entry.path = name.clone();
        let invalid = BTreeMap::from([(name, entry)]);
        assert_eq!(write_index(&root, &invalid).unwrap_err().kind(), io::ErrorKind::InvalidInput);
        assert_eq!(fs::read(&path).unwrap(), raw);
    }
    raw[12 + 60] |= 0x10;
    fs::write(&path, &raw).unwrap();
    assert_eq!(load_index(&root, alloc).unwrap_err().kind(), io::ErrorKind::InvalidData);
    let end = raw.len() - 20;
    let digest = blaze_sha1::digest(&raw[..end]);
    raw[end..].copy_from_slice(&digest);
    fs::write(&path, &raw).unwrap();
    assert_eq!(load_index(&root, alloc).unwrap_err().kind(), io::ErrorKind::Unsupported);
    fs::write(&path, b"").unwrap();
    assert_eq!(load_index(&root, alloc).unwrap_err().kind(), io::ErrorKind::InvalidData);
    let store = blaze_git::storage::MemStore::new(alloc);
    let mut replacement = BTreeMap::new();
    replacement.insert("missing".to_owned(), (0o100644, Oid([9; 20])));
    assert!(checkout_tree_to_worktree(&root, &store, &flat, &replacement, true, alloc).is_err());
    assert_eq!(fs::read(root.join("a")).unwrap(), b"unstaged");
}

/// Builds a `WritableIndexEntry` from on-disk `symlink_metadata` + blob `oid`.
pub(crate) fn stat_to_index_entry(
    repo_root: &Path,
    rel_path: &str,
    oid: Oid,
) -> io::Result<WritableIndexEntry> {
    let full = worktree_target(repo_root, rel_path)?;
    let meta = fs::symlink_metadata(&full)?;
    if !meta.is_file() && !meta.file_type().is_symlink() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("expected file or symlink at {rel_path:?}")));
    }
    let mode = if meta.file_type().is_symlink() {
        validate_entry_name(&full, 0o120000)?;
        0o120000
    } else if meta.permissions().mode() & 0o111 != 0 {
        0o100755
    } else {
        0o100644
    };
    // DIRC keeps the low 32 bits of stat words, including signed timestamps.
    Ok(WritableIndexEntry {
        ctime_sec: u64::from_le_bytes(meta.ctime().to_le_bytes()).trunc_u32(),
        ctime_nsec: u64::from_le_bytes(meta.ctime_nsec().to_le_bytes()).trunc_u32(),
        mtime_sec: u64::from_le_bytes(meta.mtime().to_le_bytes()).trunc_u32(),
        mtime_nsec: u64::from_le_bytes(meta.mtime_nsec().to_le_bytes()).trunc_u32(),
        dev: meta.dev().trunc_u32(),
        ino: meta.ino().trunc_u32(),
        mode,
        uid: meta.uid(),
        gid: meta.gid(),
        file_size: u32::try_from(meta.len()).map_err(|source| {
            crate::error::with_cause(
                io::Error::new(io::ErrorKind::InvalidData, format!("index size overflow at {rel_path:?}")),
                source,
            )
        })?,
        oid,
        path: rel_path.to_owned(),
    })
}

/// Reads the blob bytes for a working-tree file or symlink (symlinks store their target path).
pub(crate) fn read_worktree_blob(path: &Path) -> io::Result<(u32, Vec<u8>)> {
    let meta = fs::symlink_metadata(path)?;
    if meta.file_type().is_symlink() {
        validate_entry_name(path, 0o120000)?;
        let target = fs::read_link(path)?;
        let bytes = target.as_os_str().as_encoded_bytes().to_vec();
        Ok((0o120000, bytes))
    } else {
        if !meta.is_file() {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, format!(
                "expected file or symlink at {}", path.display()
            )));
        }
        let bytes = crate::read_bounded(path, Limits::SHIPPED.most_object_bytes)?;
        let mode = if meta.permissions().mode() & 0o111 != 0 { 0o100755 } else { 0o100644 };
        Ok((mode, bytes))
    }
}

/// Reads a commit's root tree OID from `store`.
pub(crate) fn read_commit_tree<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    commit_oid: Oid,
    alloc: Alloc<'a>,
) -> io::Result<Oid> {
    let mut buf = Scratch::new_in(alloc);
    let kind = with alloc = alloc { store.read_object_into(&commit_oid, &mut buf) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    if kind != Some(ObjectKind::Commit) || oid_of(ObjectKind::Commit, buf.as_slice()) != commit_oid {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("missing, wrong-kind or corrupt commit {commit_oid}"),
        ));
    }
    let commit = Commit::parse(&buf)
        .map_err(|(at, why)| io::Error::from(BgitError::CommitParse { oid: commit_oid, at, why }))?;
    Ok(commit.tree)
}

fn check_directory_depth(depth: usize) -> io::Result<()> {
    if depth > usize::from(Limits::SHIPPED.most_dir_depth) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "directory depth limit exceeded"));
    }
    Ok(())
}

fn count_entry(remaining: &mut u32) -> io::Result<()> {
    *remaining = remaining.checked_sub(1).ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidData, "worktree entry limit exceeded")
    })?;
    Ok(())
}

/// Recursively flattens a Git tree into `BTreeMap<repo_rel_path, (mode, blob_oid)>`.
pub(crate) fn flatten_tree<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    tree_oid: Oid,
    alloc: Alloc<'a>,
) -> io::Result<BTreeMap<String, (u32, Oid)>> {
    let mut out = BTreeMap::new();
    let mut remaining = Limits::SHIPPED.most_worktree_entries;
    flatten_tree_rec(store, tree_oid, "", alloc, &mut out, &mut remaining)?;
    Ok(out)
}

fn flatten_tree_rec<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    tree_oid: Oid,
    prefix: &str,
    alloc: Alloc<'a>,
    out: &mut BTreeMap<String, (u32, Oid)>,
    remaining: &mut u32,
) -> io::Result<()> {
    check_directory_depth(prefix.split_terminator('/').count())?;
    for (name, (mode, oid)) in read_tree_children(store, Some(tree_oid), alloc, remaining)? {
        let path = if prefix.is_empty() {
            name
        } else {
            format!("{prefix}/{name}")
        };
        if mode == 0o040000 {
            flatten_tree_rec(store, oid, &path, alloc, out, remaining)?;
        } else {
            out.insert(path, (mode, oid));
        }
    }
    Ok(())
}

/// Builds a Git tree hierarchy in `store` from flat `(path -> (mode, oid))` entries.
pub(crate) fn build_tree_from_map<'a>(
    store: &mut BgitDiskStore<'a>,
    files: &BTreeMap<String, (u32, Oid)>,
    alloc: Alloc<'a>,
) -> io::Result<Oid> {
    let mut items = Scratch::with_capacity_in(files.len(), alloc);
    for (path, &(mode, oid)) in files {
        items.push_in((path.as_str(), mode, oid));
    }
    build_tree_rec(store, &items, alloc, 0)
}

/// Builds a Git tree hierarchy in `store` directly from the current index.
pub(crate) fn build_tree_from_index<'a>(
    store: &mut BgitDiskStore<'a>,
    entries: &BTreeMap<String, WritableIndexEntry>,
    alloc: Alloc<'a>,
) -> io::Result<Oid> {
    let mut items = Scratch::with_capacity_in(entries.len(), alloc);
    for e in entries.values() {
        items.push_in((e.path.as_str(), e.mode, e.oid));
    }
    build_tree_rec(store, &items, alloc, 0)
}

fn build_tree_rec<'a>(
    store: &mut BgitDiskStore<'a>,
    items: &[(&str, u32, Oid)],
    alloc: Alloc<'a>,
    depth: usize,
) -> io::Result<Oid> {
    check_directory_depth(depth)?;
    let mut direct = Scratch::new_in(alloc);
    let mut subdirs = BTreeMap::new();

    for &(rel, mode, oid) in items {
        if depth == 0 && !blaze_git::valid_entry_path(rel.as_bytes(), mode) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid tree path {rel:?}")));
        }
        if let Some((dir, rest)) = rel.split_once('/') {
            subdirs.entry(dir).or_insert_with(|| Scratch::new_in(alloc)).push_in((rest, mode, oid));
        } else {
            direct.push_in((rel, mode, oid));
        }
    }

    for (name, _, _) in &direct {
        if subdirs.contains_key(*name) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!(
                "{name:?} is both a file and a directory"
            )));
        }
    }
    for (dir_name, children) in subdirs {
        let sub_oid = build_tree_rec(store, &children, alloc, depth + 1)?;
        direct.push_in((dir_name, 0o040000, sub_oid));
    }

    direct.sort_by(|a, b| {
        git_tree_name_cmp(a.0.as_bytes(), a.1 == 0o040000, b.0.as_bytes(), b.1 == 0o040000)
    });

    let mut build_entries = Scratch::with_capacity_in(direct.len(), alloc);
    for &(name, mode, oid) in &direct {
        build_entries.push_in(TreeBuildEntry { mode, name: name.as_bytes(), oid });
    }
    let mut encoded = Scratch::new_in(alloc);
    (with alloc = alloc { encode_tree_into(&build_entries, &mut encoded) })
        .map_err(|e| io::Error::other(format!("encode_tree: {e}")))?;
    store
        .write_object(ObjectKind::Tree, &encoded)
        .map_err(|e| io::Error::other(format!("write tree: {e}")))
}

/// Populates an index map from a flattened tree without assuming the working tree matches.
pub(crate) fn index_from_flat_tree(
    _repo_root: &Path,
    flat: &BTreeMap<String, (u32, Oid)>,
) -> BTreeMap<String, WritableIndexEntry> {
    let mut map = BTreeMap::new();
    for (path, &(mode, oid)) in flat {
        let entry = WritableIndexEntry::from_tree(path, mode, oid);
        map.insert(path.clone(), entry);
    }
    map
}

/// Safely transitions the working tree from `old_flat` to `new_flat`:
/// - Unless `force` is true, refuses if any file being modified/removed differs from `old_flat`
///   on disk or if an untracked file would be overwritten.
/// - Writes added/changed blobs with executable/symlink modes and deletes removed files + empty dirs.
pub(crate) fn checkout_tree_to_worktree<'a, S: ObjectStore<'a> + ?Sized>(
    repo_root: &Path,
    store: &S,
    old_flat: &BTreeMap<String, (u32, Oid)>,
    new_flat: &BTreeMap<String, (u32, Oid)>,
    force: bool,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let mut removals = BTreeMap::new();
    let mut dirty = Scratch::new_in(alloc);
    for (path, &(old_mode, old_oid)) in old_flat {
        let new_entry = new_flat.get(path);
        if new_entry == Some(&(old_mode, old_oid)) && !(force && old_mode == 0o160000) {
            continue;
        }
        let full = worktree_target(repo_root, path)?;
        let meta = match fs::symlink_metadata(&full) {
            Ok(meta) => meta,
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(fs_err(FsOp::ReadWorktreeFile, &full)(e)),
        };
        let remove = match new_entry {
            None => true,
            Some(&(mode, _)) => (mode == 0o160000) != meta.is_dir(),
        };
        if meta.is_dir() {
            if old_mode != 0o160000 && !force {
                dirty.push_in(path.as_str());
            }
            if remove && fs::read_dir(&full)?.next().transpose()?.is_some() {
                return Err(checkout_obstruction(&full));
            }
        } else if !force {
            let (mode, bytes) = read_worktree_blob(&full)
                .map_err(fs_err(FsOp::ReadWorktreeFile, &full))?;
            if mode != old_mode || oid_of(ObjectKind::Blob, &bytes) != old_oid {
                dirty.push_in(path.as_str());
            }
        }
        if remove {
            removals.insert(full, path.as_str());
        }
    }
    if !dirty.is_empty() {
        return Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            format!(
                "local changes would be overwritten by checkout:\n  {}\n\
                 Commit or stash your changes (or pass -f/--force).",
                dirty.join("\n  ")
            ),
        ));
    }

    // Validate the complete replacement before deleting the first tracked file.
    // Reuse one scratch buffer so the worktree size does not determine live memory.
    let mut buf = Scratch::new_in(alloc);
    let mut untracked = Scratch::new_in(alloc);
    for (path, &(mode, oid)) in new_flat {
        if !blaze_git::valid_entry_path(path.as_bytes(), mode) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid checkout path {path:?}")));
        }
        if !force && old_flat.get(path) == Some(&(mode, oid)) {
            continue;
        }
        let dst = repo_root.join(path);
        if mode != 0o160000 {
            with alloc = alloc { read_checkout_blob(store, &dst, mode, oid, &mut buf) }?;
        }
        // Never probe through a tracked file or symlink that will become a directory.
        if dst.ancestors().any(|p| removals.contains_key(p)) {
            continue;
        }
        let dst = worktree_target(repo_root, path)?;
        let meta = match fs::symlink_metadata(&dst) {
            Ok(meta) => meta,
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(fs_err(FsOp::ReadWorktreeFile, &dst)(e)),
        };
        if meta.is_dir() {
            if mode != 0o160000 {
                check_directory_replacement(&dst, &removals, 0)?;
                removals.insert(dst, path.as_str());
            }
        } else if mode == 0o160000 {
            return Err(checkout_obstruction(&dst));
        } else if !force && !old_flat.contains_key(path) {
            let (actual_mode, bytes) = read_worktree_blob(&dst)
                .map_err(fs_err(FsOp::ReadWorktreeFile, &dst))?;
            if actual_mode != mode || oid_of(ObjectKind::Blob, &bytes) != oid {
                untracked.push_in(path.as_str());
            }
        }
    }
    if !untracked.is_empty() {
        return Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            format!(
                "untracked working tree files would be overwritten by checkout:\n  {}\n\
                 Move or remove them (or pass -f/--force).",
                untracked.join("\n  ")
            ),
        ));
    }
    // Remove children before their parents. Pruning may already have removed a parent.
    for &path in removals.values().rev() {
        let full = worktree_target(repo_root, path)?;
        match fs::symlink_metadata(&full) {
            Ok(meta) if meta.is_dir() => fs::remove_dir(&full)?,
            Ok(_) => remove_file_if_present(&full, FsOp::RemoveFile)?,
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(e),
        }
        prune_empty_parents(repo_root, full.parent())?;
    }

    // Write files added or changed in `new_flat` (or missing on disk when `force`).
    for (path, &(mode, oid)) in new_flat {
        let unchanged = !force && old_flat.get(path) == Some(&(mode, oid));
        if unchanged {
            continue;
        }
        let full = worktree_target(repo_root, path)?;
        with alloc = alloc { write_blob_to_worktree(store, &full, mode, oid, &mut buf) }?;
    }

    Ok(())
}

#[cfg(test)]
#[test]
fn checkout_preflights_replacements_and_gitlinks() {
    use blaze_git::storage::MemStore;
    use blaze_own::{Erased, Inline};

    let storage = Inline::<16384>::new();
    let erased = Erased::new(&storage);
    let alloc = erased.handle();
    let mut store = MemStore::new(alloc);
    let oid = store.write_object(ObjectKind::Blob, b"tracked").unwrap();
    let root = std::env::temp_dir().join(format!("bgit-checkout-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    defer {
        fs::remove_dir_all(&root).unwrap();
    }
    let mut file = BTreeMap::new();
    file.insert("a".to_owned(), (0o100644, oid));
    let mut nested = BTreeMap::new();
    nested.insert("a/b/c".to_owned(), (0o100644, oid));
    nested.insert("other".to_owned(), (0o100644, oid));
    let mut link = BTreeMap::new();
    link.insert("a".to_owned(), (0o160000, Oid([9; 20])));

    checkout_tree_to_worktree(&root, &store, &BTreeMap::new(), &file, false, alloc).unwrap();
    checkout_tree_to_worktree(&root, &store, &file, &nested, false, alloc).unwrap();
    fs::write(root.join("a/b/extra"), b"local").unwrap();
    assert!(checkout_tree_to_worktree(&root, &store, &nested, &file, true, alloc).is_err());
    assert_eq!(fs::read(root.join("other")).unwrap(), b"tracked");
    assert_eq!(fs::read(root.join("a/b/c")).unwrap(), b"tracked");
    fs::remove_file(root.join("a/b/extra")).unwrap();
    checkout_tree_to_worktree(&root, &store, &nested, &file, false, alloc).unwrap();
    checkout_tree_to_worktree(&root, &store, &file, &link, false, alloc).unwrap();
    assert!(root.join("a").is_dir());
    checkout_tree_to_worktree(&root, &store, &link, &file, false, alloc).unwrap();
    assert_eq!(fs::read(root.join("a")).unwrap(), b"tracked");
    let modules = BTreeMap::from([(".GitModules".to_owned(), (0o100644, oid))]);
    checkout_tree_to_worktree(&root, &store, &file, &modules, false, alloc).unwrap();
    for mode in [0o120000, 0o040000, 0o160000] {
        let invalid = BTreeMap::from([(".GitModules".to_owned(), (mode, oid))]);
        assert!(checkout_tree_to_worktree(&root, &store, &modules, &invalid, true, alloc).is_err());
        assert_eq!(fs::read(root.join(".GitModules")).unwrap(), b"tracked");
    }
}

fn checkout_obstruction(path: &Path) -> io::Error {
    io::Error::new(io::ErrorKind::AlreadyExists, format!(
        "working tree path obstructs checkout: {}", path.display()
    ))
}

/// Every remaining directory must be an ancestor of a planned removal so pruning
/// will empty it. Do not follow symlinks or remove unrelated directories recursively.
fn check_directory_replacement(
    dir: &Path,
    removals: &BTreeMap<PathBuf, &str>,
    depth: usize,
) -> io::Result<()> {
    check_directory_depth(depth)?;
    let mut empty = true;
    for entry in fs::read_dir(dir)? {
        empty = false;
        let entry = entry?;
        let path = entry.path();
        if !removals.contains_key(&path) {
            if !entry.file_type()?.is_dir() {
                return Err(checkout_obstruction(&path));
            }
            check_directory_replacement(&path, removals, depth + 1)?;
        }
    }
    if empty && depth != 0 {
        return Err(checkout_obstruction(dir));
    }
    Ok(())
}

fn read_checkout_blob<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    dst: &Path,
    mode: u32,
    oid: Oid,
    buf: &mut CapVec<u8>,
) -> io::Result<()> using alloc: Alloc<'a> {
    let kind = store.read_object_into(&oid, buf)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    if kind != Some(ObjectKind::Blob) || oid_of(ObjectKind::Blob, buf.as_slice()) != oid {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("missing, wrong-kind or corrupt blob {oid}"),
        ));
    }
    if mode == 0o120000 {
        symlink_target(dst, buf.as_slice())?;
    } else if !matches!(mode, 0o100644 | 0o100755) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("invalid blob mode {mode:o}")));
    }
    Ok(())
}

/// Materializes a blob or ensures a gitlink directory without reading its foreign commit.
pub(crate) fn write_blob_to_worktree<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    dst: &Path,
    mode: u32,
    oid: Oid,
    buf: &mut CapVec<u8>,
) -> io::Result<()> using alloc: Alloc<'a> {
    if mode == 0o160000 {
        validate_entry_name(dst, mode)?;
        match fs::symlink_metadata(dst) {
            Ok(meta) if meta.is_dir() => return Ok(()),
            Ok(_) => return Err(checkout_obstruction(dst)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => return ensure_directory(dst),
            Err(e) => return Err(e),
        }
    }
    read_checkout_blob(store, dst, mode, oid, buf)?;
    if mode == 0o120000 {
        write_symlink_atomic(dst, buf.as_slice())
    } else {
        write_file_atomic_mode(dst, buf.as_slice(), mode & 0o777)
    }
}

fn validate_entry_name(path: &Path, mode: u32) -> io::Result<()> {
    if !path.file_name().is_some_and(|name| blaze_git::valid_entry_path(name.as_encoded_bytes(), mode)) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid entry {} for mode {mode:o}", path.display())));
    }
    Ok(())
}

fn symlink_target<'a>(path: &Path, bytes: &'a [u8]) -> io::Result<&'a str> {
    validate_entry_name(path, 0o120000)?;
    if bytes.is_empty() || bytes.contains(&0) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid symlink target"));
    }
    core::str::from_utf8(bytes).map_err(|source| {
        BgitError::NonUtf8SymlinkTarget { path: path.to_path_buf() }.with_utf8_source(source)
    })
}

/// Stage the symlink in the destination directory. A bad target or failed
/// creation must leave the previous file in place.
pub(crate) fn write_symlink_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);

    let target = symlink_target(path, bytes)?;
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    ensure_directory(parent)?;
    for _ in 0..32 {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let tmp = parent.join(format!(".bgit-link-{}-{id}", std::process::id()));
        if tmp.file_name() == path.file_name() {
            continue;
        }
        match symlink(target, &tmp) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(fs_err(FsOp::CreateSymlink, &tmp)(e)),
        }
        if let Err(e) = fs::rename(&tmp, path) {
            let rename = fs_err(FsOp::RenameIntoPlace, path)(e);
            if let Err(cleanup) = remove_file_if_present(&tmp, FsOp::RemoveFile) {
                return Err(io::Error::new(rename.kind(), format!("{rename}, cleanup failed: {cleanup}")));
            }
            return Err(rename);
        }
        return sync_directory(parent);
    }
    Err(io::Error::new(io::ErrorKind::AlreadyExists, format!(
        "cannot stage symlink at {}", path.display()
    )))
}

#[cfg(test)]
#[test]
fn utf8_failure_keeps_context_and_decoder_offset() {
    use std::error::Error;

    use blaze_git::storage::MemStore;
    use blaze_own::{Erased, Inline};

    use crate::error::bgit_error;

    let storage = Inline::<16384>::new();
    let erased = Erased::new(&storage);
    let alloc = erased.handle();
    let mut store = MemStore::new(alloc);
    let oid = store.write_object(ObjectKind::Blob, b"a\xff").unwrap();
    let dst = std::env::temp_dir().join(format!("bgit-invalid-link-{}", std::process::id()));
    let mut file = fs::File::create_new(&dst).unwrap();
    defer {
        remove_file_if_present(&dst, FsOp::RemoveFile).unwrap();
    }
    std::io::Write::write_all(&mut file, b"original").unwrap();
    let mut buf = Scratch::new_in(alloc);
    let err = with alloc = alloc {
        write_blob_to_worktree(&store, &dst, 0o120000, oid, &mut buf)
    }.unwrap_err();
    assert_eq!(fs::read(&dst).unwrap().as_slice(), b"original");
    assert_eq!(err.kind(), io::ErrorKind::InvalidData);
    assert!(matches!(
        bgit_error(&err),
        Some(BgitError::NonUtf8SymlinkTarget { path }) if path == &dst
    ));
    let source = err.source().unwrap().downcast_ref::<core::str::Utf8Error>().unwrap();
    assert_eq!(source.valid_up_to(), 1);
    assert!(write_symlink_atomic(&dst, b"bad\0target").is_err());
    assert_eq!(fs::read(&dst).unwrap().as_slice(), b"original");
    write_symlink_atomic(&dst, b"replacement").unwrap();
    assert_eq!(fs::read_link(&dst).unwrap(), PathBuf::from("replacement"));
}

/// Removes empty directories walking upward from `dir` until `repo_root` (exclusive).
pub(crate) fn prune_empty_parents(repo_root: &Path, mut dir: Option<&Path>) -> io::Result<()> {
    while let Some(cur) = dir {
        if !cur.starts_with(repo_root) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "directory outside worktree"));
        }
        crate::check_dir(cur).map_err(io::Error::other)?;
        if !cur.try_exists()? {
            dir = cur.parent();
            continue;
        }
        sync_directory(cur)?;
        if cur == repo_root {
            break;
        }
        match fs::remove_dir(cur) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::DirectoryNotEmpty => break,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        dir = cur.parent();
    }
    Ok(())
}

/// Walks the working tree returning repo-relative paths of all non-ignored files (skipping `.git`/`.bgit`).
pub(crate) fn walk_working_tree<'a>(
    repo_root: &Path,
    include_ignored: bool,
    alloc: Alloc<'a>,
) -> io::Result<Scratch<'a, String>> {
    let mut stack = IgnoreStack::new(Limits::SHIPPED, alloc);
    if !include_ignored {
        match locate_git_dir(repo_root) {
            Ok(git_dir) => {
                let exclude = git_dir.join("info/exclude");
                match crate::read_bounded(&exclude, MAX_CONFIG_BYTES) {
                    Ok(bytes) => stack.set_info_exclude(&bytes, NoPlant),
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(fs_err(FsOp::ReadConfig, &exclude)(e)),
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
    }
    let mut files = Scratch::new_in(alloc);
    let mut remaining = Limits::SHIPPED.most_worktree_entries;
    walk_dir_rec(repo_root, "", include_ignored, &mut stack, &mut files, &mut remaining, alloc)?;
    files.sort();
    Ok(files)
}

fn walk_dir_rec(
    repo_root: &Path,
    rel_dir: &str,
    include_ignored: bool,
    stack: &mut IgnoreStack<'_>,
    out: &mut Scratch<'_, String>,
    remaining: &mut u32,
    alloc: Alloc<'_>,
) -> io::Result<()> {
    check_directory_depth(rel_dir.split_terminator('/').count())?;
    let abs_dir = if rel_dir.is_empty() {
        repo_root.to_path_buf()
    } else {
        repo_root.join(rel_dir)
    };
    crate::check_dir(&abs_dir).map_err(io::Error::other)?;
    if !include_ignored {
        let gi = abs_dir.join(".gitignore");
        match fs::symlink_metadata(&gi) {
            Ok(meta) if meta.is_file() => {
                let bytes = crate::read_bounded(&gi, MAX_CONFIG_BYTES)
                    .map_err(fs_err(FsOp::ReadConfig, &gi))?;
                stack.add_folder_gitignore(rel_dir, &bytes, NoPlant);
            }
            Ok(_) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(fs_err(FsOp::ReadConfig, &gi)(e)),
        }
        if stack.rules_capped {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "ignore rule limit exceeded"));
        }
    }

    let mut entries = Scratch::new_in(alloc);
    for ent in fs::read_dir(&abs_dir)? {
        let ent = ent?;
        count_entry(remaining)?;
        let name = ent.file_name().into_string().map_err(|name| {
            io::Error::new(io::ErrorKind::InvalidData, format!(
                "non-UTF-8 filename {name:?} under {}", abs_dir.display()
            ))
        })?;
        if name.eq_ignore_ascii_case(".git") || name.eq_ignore_ascii_case(".bgit") {
            continue;
        }
        let ft = ent.file_type()?;
        entries.push_in((name, ft));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    entries.reverse();
    while let Some((name, ft)) = entries.pop() {
        if !blaze_git::git_name_allows_kind(name.as_bytes(), ft.is_file()) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid entry {name:?} under {rel_dir:?}")));
        }
        let rel = if rel_dir.is_empty() {
            name
        } else {
            format!("{rel_dir}/{name}")
        };
        let is_dir = ft.is_dir();
        if !include_ignored && stack.is_ignored(&rel, is_dir) {
            continue;
        }
        validate_worktree_path(&rel)?;
        if is_dir {
            walk_dir_rec(repo_root, &rel, include_ignored, stack, out, remaining, alloc)?;
        } else if ft.is_file() || ft.is_symlink() {
            out.push_in(rel);
        }
    }
    Ok(())
}

/// Resolve the two trusted roots, leaving the pathspec itself unexpanded.
pub(crate) fn to_repo_relative(repo_root: &Path, cwd: &Path, raw: &str) -> io::Result<String> {
    use std::path::Component;
    let canon_root = fs::canonicalize(repo_root)?;
    let canon_cwd = fs::canonicalize(cwd)?;
    let mut rel = canon_cwd.strip_prefix(&canon_root).map_err(|source| {
        io::Error::from(BgitError::OutsideRepository {
            path: raw.to_owned(),
            root: repo_root.to_path_buf(),
            source,
        })
    })?.to_path_buf();
    for component in Path::new(raw).components() {
        match component {
            Component::CurDir => {}
            Component::Normal(part) => rel.push(part),
            Component::Prefix(_) | Component::RootDir | Component::ParentDir => {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, format!(
                    "expected relative path without parent components: {raw:?}"
                )));
            }
        }
    }
    let s = rel.to_str().ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidInput, "repository path is not UTF-8")
    })?;
    if !s.is_empty() {
        validate_worktree_path(s)?;
    }
    Ok(s.to_owned())
}

#[cfg(test)]
#[test]
fn pathspec_preserves_root_and_rejects_ambiguous_components() {
    let root = std::env::temp_dir();
    assert_eq!(to_repo_relative(&root, &root, ".").unwrap(), "");
    assert_eq!(to_repo_relative(&root, &root, "./dir/file").unwrap(), "dir/file");
    for path in ["dir/../file", "/file", "C:/file", "dir\\file", ".git/HEAD", ".BGIT/index", "a\0b"] {
        assert!(to_repo_relative(&root, &root, path).is_err(), "{path:?}");
    }
}

/// Minimal, lossless-preserving INI reader/writer for `.git/config`, `.bgit/config`, `~/.gitconfig`.
pub(crate) struct GitConfig<'a> {
    /// Ordered entries `(section, subsection, key, value)` with lowercase section & key.
    entries: Scratch<'a, (String, Option<String>, String, String)>,
}

impl<'a> GitConfig<'a> {
    fn parse_into(&mut self, text: &str, alloc: Alloc<'a>) -> io::Result<()> {
        // Section and subsection are cloned per key, even on very short lines.
        let mut remaining = 64usize << 20;
        let mut cur_sec = String::new();
        let mut cur_sub: Option<String> = None;
        for raw_line in text.lines() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') || line.starts_with(';') {
                continue;
            }
            if let Some(inner) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                let inner = inner.trim();
                if let Some((sec, rest)) = inner.split_once(char::is_whitespace) {
                    cur_sec = sec.trim().to_ascii_lowercase();
                    let sub = rest.trim().trim_matches('"').to_owned();
                    cur_sub = if sub.is_empty() { None } else { Some(sub) };
                } else {
                    cur_sec = inner.to_ascii_lowercase();
                    cur_sub = None;
                }
                continue;
            }
            if let Some((k, v)) = line.split_once('=') {
                let cost = std::mem::size_of::<(String, Option<String>, String, String)>()
                    + cur_sec.len() + cur_sub.as_ref().map_or(0, String::len) + line.len();
                remaining = remaining.checked_sub(cost).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "expanded Git config too large")
                })?;
                let key = k.trim().to_ascii_lowercase();
                let val = strip_inline_comment(v.trim());
                with alloc = alloc {
                    self.entries.try_push((cur_sec.clone(), cur_sub.clone(), key, val))
                }.map_err(|failure| io::Error::other(failure.why))?;
            }
        }
        Ok(())
    }

    /// Reads and parses the config at `path`. An absent file is an empty config (git's own
    /// answer); a file that exists but cannot be read, or is not UTF-8, is an error naming it.
    pub(crate) fn load_file(path: &Path, alloc: Alloc<'a>) -> io::Result<Self> {
        let mut cfg = Self { entries: Scratch::new_in(alloc) };
        cfg.append_file(path, alloc)?;
        Ok(cfg)
    }

    fn append_file(&mut self, path: &Path, alloc: Alloc<'a>) -> io::Result<()> {
        match crate::read_bounded_text(path, MAX_CONFIG_BYTES) {
            Ok(s) => self.parse_into(&s, alloc).map_err(fs_err(FsOp::ReadConfig, path)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(fs_err(FsOp::ReadConfig, path)(e)),
        }
    }

    /// `.git/config` when the repository has a git dir, `.bgit/config` when it has none; a git
    /// dir that exists but cannot be resolved (an unreadable `.git` file) is an error.
    pub(crate) fn config_path_for(repo_root: &Path) -> io::Result<PathBuf> {
        match locate_git_dir(repo_root) {
            Ok(git_dir) => Ok(git_dir.join("config")),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(repo_root.join(".bgit/config")),
            Err(e) => Err(e),
        }
    }

    pub(crate) fn global_config_path() -> Option<PathBuf> {
        std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".gitconfig"))
    }

    /// Loads merged config (global `~/.gitconfig` overridden by repo-local config).
    pub(crate) fn load_merged(repo_root: &Path, alloc: Alloc<'a>) -> io::Result<Self> {
        // No `HOME` means no global config to merge (there is no file to read), not an error.
        let mut merged = match Self::global_config_path() {
            Some(p) => Self::load_file(&p, alloc)?,
            None => Self { entries: Scratch::new_in(alloc) },
        };
        merged.append_file(&Self::config_path_for(repo_root)?, alloc)?;
        Ok(merged)
    }

    /// Looks up a dotted key like `user.name` or `remote.origin.url` (last match wins).
    pub(crate) fn get(&self, dotted: &str) -> Option<&str> {
        let (sec, sub, key) = split_config_key(dotted)?;
        self.entries
            .iter()
            .rev()
            .find(|(s, sb, k, _)| {
                s == &sec && sb.as_deref() == sub.as_deref() && k == &key
            })
            .map(|(_, _, _, v)| v.as_str())
    }

    /// Sets (or replaces) a dotted key and persists to `path`.
    pub(crate) fn set(&mut self, dotted: &str, value: &str) -> io::Result<()> {
        let (sec, sub, key) = split_config_key(dotted).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("invalid config key `{dotted}` (expected section.key or section.sub.key)"),
            )
        })?;
        if let Some(entry) = self
            .entries
            .iter_mut()
            .rev()
            .find(|(s, sb, k, _)| s == &sec && sb.as_deref() == sub.as_deref() && k == &key)
        {
            entry.3 = value.to_owned();
        } else {
            self.entries.push_in((sec, sub, key, value.to_owned()));
        }
        Ok(())
    }

    /// Removes all entries matching a dotted key. Returns true if any entry was removed.
    pub(crate) fn unset(&mut self, dotted: &str) -> io::Result<bool> {
        let (sec, sub, key) = split_config_key(dotted).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, format!("invalid config key `{dotted}`"))
        })?;
        let before = self.entries.len();
        self.entries
            .retain_mut(|(s, sb, k, _)| !(s == &sec && sb.as_deref() == sub.as_deref() && k == &key));
        Ok(self.entries.len() != before)
    }

    /// Removes an entire `[section "subsection"]` block (e.g. `remote "origin"`).
    pub(crate) fn remove_section(&mut self, sec: &str, sub: Option<&str>) -> bool {
        let sec_l = sec.to_ascii_lowercase();
        let before = self.entries.len();
        self.entries.retain_mut(|(s, sb, _, _)| !(s == &sec_l && sb.as_deref() == sub));
        self.entries.len() != before
    }

    /// Renames a subsection (e.g. `remote "old"` -> `remote "new"`).
    pub(crate) fn rename_subsection(&mut self, sec: &str, old: &str, new: &str) -> bool {
        let sec_l = sec.to_ascii_lowercase();
        let mut changed = false;
        for (s, sb, _, _) in self.entries.iter_mut() {
            if s == &sec_l && sb.as_deref() == Some(old) {
                *sb = Some(new.to_owned());
                changed = true;
            }
        }
        changed
    }

    /// Lists all named remotes `(name, url)`.
    pub(crate) fn remotes(&self) -> impl Iterator<Item = (&str, &str)> {
        let mut by_name = BTreeMap::new();
        for (s, sb, k, v) in &self.entries {
            if s == "remote" && k == "url" {
                let Some(name) = sb else { continue };
                by_name.insert(name.as_str(), v.as_str());
            }
        }
        by_name.into_iter()
    }

    /// Serializes cleanly back to Git INI format grouped by section header.
    pub(crate) fn save_file(&self, path: &Path) -> io::Result<()> {
        crate::check_file(path).map_err(io::Error::other)?;
        let text = self.to_ini();
        if u64::try_from(text.len()).map_err(io::Error::other)? > MAX_CONFIG_BYTES {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "Git config too large"));
        }
        write_file_atomic(path, text.as_bytes())
    }

    fn to_ini(&self) -> String {
        let mut out = String::new();
        // Index sections by name but emit them in first-seen order, including repeated keys.
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut grouped = BTreeMap::new();
        let mut headers = Scratch::new_in(alloc);
        for (s, sb, k, v) in &self.entries {
            let header = (s.as_str(), sb.as_deref());
            let kvs = grouped.entry(header).or_insert_with(|| {
                headers.push_in(header);
                Scratch::new_in(alloc)
            });
            kvs.push_in((k.as_str(), v.as_str()));
        }
        for &(s, sb) in &headers {
            if let Some(sub) = sb {
                out.push_str(&format!("[{s} \"{sub}\"]\n"));
            } else {
                out.push_str(&format!("[{s}]\n"));
            }
            for (k, v) in grouped.get(&(s, sb)).into_iter().flatten() {
                out.push_str(&format!("\t{k} = {v}\n"));
            }
        }
        out
    }

    /// Formats all key=value pairs in `git config --list` format.
    pub(crate) fn format_list(&self) -> impl Iterator<Item = (String, &str)> {
        self.entries
            .iter()
            .map(|(s, sb, k, v)| {
                let full = match sb {
                    Some(sub) => format!("{s}.{sub}.{k}"),
                    None => format!("{s}.{k}"),
                };
                (full, v.as_str())
            })
    }
}

#[cfg(test)]
#[test]
fn config_preserves_first_seen_sections_and_repeated_keys() -> io::Result<()> {
    let erased = Erased::new(Global);
    let alloc = erased.handle();
    let mut config = GitConfig { entries: Scratch::new_in(alloc) };
    config.parse_into(
        "[remote \"z\"]\nurl = first\n[core]\nbare = false\n[remote \"a\"]\nurl = a\n[remote \"z\"]\nurl = last\n",
        alloc,
    )?;
    assert_eq!(
        config.to_ini(),
        "[remote \"z\"]\n\turl = first\n\turl = last\n[core]\n\tbare = false\n[remote \"a\"]\n\turl = a\n"
    );
    Ok(())
}

fn split_config_key(dotted: &str) -> Option<(String, Option<String>, String)> {
    let (sec, rest) = dotted.split_once('.')?;
    let (sub, key) = match rest.rsplit_once('.') {
        Some((sub, key)) => (Some(sub.to_owned()), key),
        None => (None, rest),
    };
    let sec = sec.to_ascii_lowercase();
    let key = key.to_ascii_lowercase();
    if sec.is_empty() || key.is_empty() {
        return None;
    }
    Some((sec, sub, key))
}

fn strip_inline_comment(v: &str) -> String {
    let mut out = String::with_capacity(v.len());
    let mut in_quotes = false;
    let mut chars = v.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '"' {
            in_quotes = !in_quotes;
            continue;
        }
        if !in_quotes && (c == '#' || c == ';') {
            break;
        }
        out.push(c);
    }
    out.trim_end().to_owned()
}

/// Resolves author/committer name, email, and current Unix timestamp from env / config.
pub(crate) fn resolve_identity(repo_root: &Path) -> io::Result<(String, String, i64)> {
    let erased = Erased::new(Global);
    let cfg = GitConfig::load_merged(repo_root, erased.handle())?;
    let name = std::env::var("GIT_AUTHOR_NAME")
        .ok()
        .filter(|s| !s.is_empty())
        .or_else(|| cfg.get("user.name").map(str::to_owned))
        .or_else(|| std::env::var("USER").ok().filter(|s| !s.is_empty()))
        .unwrap_or_else(|| "bgit".to_owned());
    let email = std::env::var("GIT_AUTHOR_EMAIL")
        .ok()
        .filter(|s| !s.is_empty())
        .or_else(|| cfg.get("user.email").map(str::to_owned))
        .unwrap_or_else(|| format!("{name}@localhost"));
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| i64::try_from(d.as_secs()).unwrap_or(i64::MAX))
        .unwrap_or(0);
    Ok((name, email, ts))
}

/// Helper building a borrowed `Signature` from resolved identity fields.
pub(crate) fn make_signature<'b>(name: &'b str, email: &'b str, timestamp: i64) -> Signature<'b> {
    Signature { name, email, timestamp, tz: "+0000" }
}

/// Computes `(insertions, deletions)` between two byte slices using line-level LCS diff.
pub(crate) fn diff_line_stats(old: &[u8], new: &[u8]) -> (usize, usize) {
    if is_binary(old) || is_binary(new) {
        return (0, 0);
    }
    let erased = Erased::new(Global);
    let alloc = erased.handle();
    let a = split_lines(old, alloc);
    let b = split_lines(new, alloc);
    let ops = compute_line_diff(&a, &b, alloc);
    let mut ins = 0usize;
    let mut del = 0usize;
    for op in &ops {
        match op {
            DiffOp::Insert(_) => ins += 1,
            DiffOp::Delete(_) => del += 1,
            DiffOp::Equal(_) => {}
        }
    }
    (ins, del)
}

/// Formats a Git-compatible unified diff for one file pair (with optional ANSI color).
pub(crate) fn format_unified_diff(
    path: &str,
    old: Option<&[u8]>,
    new: Option<&[u8]>,
    use_color: bool,
) -> String {
    let old_b = old.unwrap_or(b"");
    let new_b = new.unwrap_or(b"");
    if old == new {
        return String::new();
    }

    let (bold, red, green, cyan, reset) = if use_color {
        ("\x1b[1m", "\x1b[31m", "\x1b[32m", "\x1b[36m", "\x1b[0m")
    } else {
        ("", "", "", "", "")
    };

    let mut out = String::new();
    out.push_str(&format!("{bold}diff --git a/{path} b/{path}{reset}\n"));
    if old.is_none() {
        out.push_str(&format!("{bold}new file mode 100644{reset}\n"));
    } else if new.is_none() {
        out.push_str(&format!("{bold}deleted file mode 100644{reset}\n"));
    }

    if is_binary(old_b) || is_binary(new_b) {
        out.push_str(&format!("Binary files a/{path} and b/{path} differ\n"));
        return out;
    }

    let old_hdr = if old.is_some() { format!("a/{path}") } else { "/dev/null".to_owned() };
    let new_hdr = if new.is_some() { format!("b/{path}") } else { "/dev/null".to_owned() };
    out.push_str(&format!("{bold}--- {old_hdr}{reset}\n"));
    out.push_str(&format!("{bold}+++ {new_hdr}{reset}\n"));

    let erased = Erased::new(Global);
    let alloc = erased.handle();
    let a = split_lines(old_b, alloc);
    let b = split_lines(new_b, alloc);
    let ops = compute_line_diff(&a, &b, alloc);

    // Group changes into unified hunks with 3 lines of context.
    const CONTEXT: usize = 3;
    let mut hunks: Scratch<'_, (usize, usize)> = Scratch::new_in(alloc);
    for (idx, op) in ops.iter().enumerate() {
        if matches!(op, DiffOp::Equal(_)) {
            continue;
        }
        let start = idx.saturating_sub(CONTEXT);
        let end = (idx + CONTEXT + 1).min(ops.len());
        if let Some(last) = hunks.last_mut().filter(|last| start <= last.1) {
            last.1 = end;
            continue;
        }
        hunks.push_in((start, end));
    }
    if hunks.is_empty() {
        return String::new();
    }

    // Gaps between hunks contain only unchanged lines.
    let (mut cursor, mut la, mut lb) = (0usize, 1usize, 1usize);
    for &(h_start, h_end) in &hunks {
        la += h_start - cursor;
        lb += h_start - cursor;
        let hunk = ops.iter().skip(h_start).take(h_end - h_start);
        let old_count = hunk.clone().filter(|op| !matches!(op, DiffOp::Insert(_))).count();
        let new_count = hunk.clone().filter(|op| !matches!(op, DiffOp::Delete(_))).count();
        let old_start = if old_count == 0 { la - 1 } else { la };
        let new_start = if new_count == 0 { lb - 1 } else { lb };
        la += old_count;
        lb += new_count;
        cursor = h_end;
        out.push_str(&format!(
            "{cyan}@@ -{old_start},{old_count} +{new_start},{new_count} @@{reset}\n"
        ));
        for op in hunk {
            match *op {
                DiffOp::Equal(line) => {
                    out.push(' ');
                    out.push_str(&String::from_utf8_lossy(line));
                    out.push('\n');
                }
                DiffOp::Delete(line) => {
                    out.push_str(red);
                    out.push('-');
                    out.push_str(&String::from_utf8_lossy(line));
                    out.push_str(reset);
                    out.push('\n');
                }
                DiffOp::Insert(line) => {
                    out.push_str(green);
                    out.push('+');
                    out.push_str(&String::from_utf8_lossy(line));
                    out.push_str(reset);
                    out.push('\n');
                }
            }
        }
    }

    out
}

#[derive(Clone, Copy)]
enum DiffOp<'a> {
    Equal(&'a [u8]),
    Delete(&'a [u8]),
    Insert(&'a [u8]),
}

fn split_lines<'a, 's>(bytes: &'a [u8], alloc: Alloc<'s>) -> Scratch<'s, &'a [u8]> {
    let mut lines = Scratch::new_in(alloc);
    if bytes.is_empty() {
        return lines;
    }
    for line in bytes.split(|&b| b == b'\n') {
        lines.push_in(line);
    }
    if lines.last() == Some(&b"".as_slice()) {
        lines.pop();
    }
    lines
}

/// Myers O((N+M)D) line diff (with common prefix/suffix trimming and bounded fallback for huge files).
fn compute_line_diff<'a, 's>(
    a: &[&'a [u8]],
    b: &[&'a [u8]],
    alloc: Alloc<'s>,
) -> Scratch<'s, DiffOp<'a>> {
    let (mut left, mut right) = (a, b);
    let mut ops = Scratch::new_in(alloc);
    while let (Some((&x, xs)), Some((&y, ys))) = (left.split_first(), right.split_first()) {
        if x != y {
            break;
        }
        ops.push_in(DiffOp::Equal(x));
        left = xs;
        right = ys;
    }
    let tail = left;
    while let (Some((x, xs)), Some((y, ys))) = (left.split_last(), right.split_last()) {
        if x != y {
            break;
        }
        left = xs;
        right = ys;
    }

    let middle = if left.is_empty() || right.is_empty() {
        None
    } else {
        bounded_diff(left, right, alloc)
    };
    with alloc = alloc {
        if let Some(mid) = middle {
            ops.extend_from_slice(mid.as_slice());
        } else {
            // Replace the entire middle when the edit distance exceeds the budget.
            ops.extend_from_iter(left.iter().copied().map(DiffOp::Delete));
            ops.extend_from_iter(right.iter().copied().map(DiffOp::Insert));
        }
        ops.extend_from_iter(tail.iter().skip(left.len()).copied().map(DiffOp::Equal));
    }
    ops
}

// Row d stores the furthest x at each deletion count j, i.e. diagonal k = 2*j - d.
// Use the same tie break when walking the trace backwards.
fn bounded_diff<'a, 's>(
    a: &[&'a [u8]],
    b: &[&'a [u8]],
    alloc: Alloc<'s>,
) -> Option<Scratch<'s, DiffOp<'a>>> {
    fn predecessor(row: &[usize], j: usize) -> Option<(usize, usize)> {
        let insert = row.get(j).copied();
        let delete = j.checked_sub(1).and_then(|i| row.get(i)).copied();
        if insert > delete {
            Some((j, insert?))
        } else {
            Some((j.checked_sub(1)?, delete?))
        }
    }

    // The common prefix has already been consumed, so row zero ends at (0, 0).
    let mut trace = Scratch::new_in(alloc);
    trace.push_in(Scratch::from_slice_in(&[0usize], alloc));
    let mut end = None;
    'search: for d in 1..=(a.len() + b.len()).min(4096) {
        let prev = trace.last()?;
        let mut row = Scratch::with_capacity_in(d + 1, alloc);
        for j in 0..=d {
            let (prev_j, prev_x) = predecessor(prev, j)?;
            let mut x = prev_x + (j - prev_j);
            let mut y = (x + d).checked_sub(2 * j)?;
            while let (Some(lhs), Some(rhs)) = (a.get(x), b.get(y)) {
                if lhs != rhs {
                    break;
                }
                x += 1;
                y += 1;
            }
            if x == a.len() && y == b.len() {
                end = Some(j);
                break 'search;
            }
            row.push_in(x);
        }
        trace.push_in(row);
    }

    let mut j = end?;
    let (mut x, mut y) = (a.len(), b.len());
    let mut ops = Scratch::new_in(alloc);
    for (depth, row) in trace.iter().enumerate().rev() {
        let (prev_j, prev_x) = predecessor(row, j)?;
        let prev_y = (prev_x + depth).checked_sub(2 * prev_j)?;
        while x > prev_x && y > prev_y {
            x -= 1;
            y -= 1;
            ops.push_in(DiffOp::Equal(*a.get(x)?));
        }
        if j == prev_j {
            y = y.checked_sub(1)?;
            ops.push_in(DiffOp::Insert(*b.get(y)?));
        } else {
            x = x.checked_sub(1)?;
            ops.push_in(DiffOp::Delete(*a.get(x)?));
        }
        j = prev_j;
    }
    ops.reverse();
    Some(ops)
}

/// Checks whether a candidate repo-relative path matches any user pathspec filter.
pub(crate) fn path_matches_filters(rel: &str, filters: &[String]) -> bool {
    if filters.is_empty() {
        return true;
    }
    filters.iter().any(|f| {
        f.is_empty()
            || f == "."
            || rel == f
            || rel.starts_with(&format!("{f}/"))
    })
}

/// Collects all unique paths across two sorted path maps.
pub(crate) fn union_paths<'a>(
    a: &'a BTreeMap<String, (u32, Oid)>,
    b: &'a BTreeMap<String, (u32, Oid)>,
) -> BTreeSet<&'a str> {
    let mut set = BTreeSet::new();
    for k in a.keys() {
        set.insert(k.as_str());
    }
    for k in b.keys() {
        set.insert(k.as_str());
    }
    set
}

/// Checks whether a working-tree file matches its Git index stat-cache entry without reading disk bytes.
pub(crate) fn index_entry_stat_clean(repo_root: &Path, e: &WritableIndexEntry) -> bool {
    if e.mtime_sec == 0 && e.file_size == 0 {
        return false;
    }
    let Ok(path) = worktree_target(repo_root, &e.path) else {
        return false;
    };
    let Ok(meta) = fs::symlink_metadata(path) else {
        return false;
    };
    let is_link = meta.file_type().is_symlink();
    let mode_ok = if is_link {
        e.mode == 0o120000
    } else if meta.is_file() {
        let exec = meta.permissions().mode() & 0o111 != 0;
        (exec && e.mode == 0o100755) || (!exec && e.mode == 0o100644)
    } else {
        false
    };
    if !mode_ok {
        return false;
    }
    meta.mtime() == i64::from(e.mtime_sec)
        && meta.mtime_nsec() == i64::from(e.mtime_nsec)
        && meta.ctime() == i64::from(e.ctime_sec)
        && meta.ctime_nsec() == i64::from(e.ctime_nsec)
        && meta.len() == u64::from(e.file_size)
        && (e.ino == 0 || meta.ino().trunc_u32() == e.ino)
}

/// O(changed) recursive tree diff: skips any subtree whose OID is identical on both sides!
/// Returns sorted `(repo_rel_path, old_entry, new_entry)` only for files that actually changed.
pub(crate) fn diff_trees_changed<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    old_tree: Option<Oid>,
    new_tree: Option<Oid>,
    alloc: Alloc<'a>,
) -> io::Result<Scratch<'a, (String, Option<(u32, Oid)>, Option<(u32, Oid)>)>> {
    let mut out = Scratch::new_in(alloc);
    let mut remaining = Limits::SHIPPED.most_worktree_entries * 2;
    diff_trees_rec(store, old_tree, new_tree, "", alloc, &mut out, &mut remaining)?;
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(out)
}

fn read_tree_children<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    tree_oid: Option<Oid>,
    alloc: Alloc<'a>,
    remaining: &mut u32,
) -> io::Result<BTreeMap<String, (u32, Oid)>> {
    let Some(oid) = tree_oid else {
        return Ok(BTreeMap::new());
    };
    let mut buf = Scratch::new_in(alloc);
    let kind = with alloc = alloc { store.read_object_into(&oid, &mut buf) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    if kind != Some(ObjectKind::Tree) || oid_of(ObjectKind::Tree, buf.as_slice()) != oid {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("missing, wrong-kind or corrupt tree {oid}"),
        ));
    }
    let mut iter = TreeIter::new(oid, buf.as_slice());
    let mut map = BTreeMap::new();
    while let Some(entry) = iter
        .next_entry()
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?
    {
        count_entry(remaining)?;
        let name = tree_entry_name(oid, entry.name)?;
        if map.insert(name.to_owned(), (entry.mode, entry.oid)).is_some() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!(
                "duplicate tree entry {name:?} in {oid}"
            )));
        }
    }
    Ok(map)
}

fn diff_trees_rec<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    old_tree: Option<Oid>,
    new_tree: Option<Oid>,
    prefix: &str,
    alloc: Alloc<'a>,
    out: &mut Scratch<'a, (String, Option<(u32, Oid)>, Option<(u32, Oid)>)>,
    remaining: &mut u32,
) -> io::Result<()> {
    if old_tree == new_tree {
        return Ok(());
    }
    check_directory_depth(prefix.split_terminator('/').count())?;
    let old_map = read_tree_children(store, old_tree, alloc, remaining)?;
    let new_map = read_tree_children(store, new_tree, alloc, remaining)?;

    for name in union_paths(&old_map, &new_map) {
        let a = old_map.get(name).copied();
        let b = new_map.get(name).copied();
        if a == b {
            continue;
        }
        let path = if prefix.is_empty() { name.to_owned() } else { format!("{prefix}/{name}") };
        let a_dir = a.is_some_and(|(m, _)| m == 0o040000);
        let b_dir = b.is_some_and(|(m, _)| m == 0o040000);
        match (a_dir, b_dir) {
            (true, true) => {
                diff_trees_rec(store, a.map(|(_, o)| o), b.map(|(_, o)| o), &path, alloc, out, remaining)?;
            }
            (true, false) => {
                diff_trees_rec(store, a.map(|(_, o)| o), None, &path, alloc, out, remaining)?;
                if b.is_some() {
                    out.push_in((path, None, b));
                }
            }
            (false, true) => {
                if a.is_some() {
                    out.push_in((path.clone(), a, None));
                }
                diff_trees_rec(store, None, b.map(|(_, o)| o), &path, alloc, out, remaining)?;
            }
            (false, false) => {
                out.push_in((path, a, b));
            }
        }
    }
    Ok(())
}
