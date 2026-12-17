//! Native disk driver for `.bgit` (`BGOB` slabs, `BGIX` fanout index, `BGRF` single-file binary
//! reftable, `CGPH` commit-graph) using **read-only `mmap`** (`blaze_core::Mapping::map_file`)
//! and **multi-core parallel Zstd / PACK v2 encoding** across Apple Silicon cores.

use std::{
    alloc::Global,
    fs,
    io::{self, Write as _},
    path::{Path, PathBuf},
    thread,
};

use blaze_core::Mapping;
use blaze_git::guarded::{Scratch, Text};
use blaze_git::{
    ErrorKind, GitError, GitFile,
    commit_graph::CommitGraph,
    infect::{InfectBuilder, InfectStats},
    merkle::{B3Id, DualId, DualObjectStore, encode_b3_tree},
    pack_write::{
        DualUnpackStats, PackWriteOpts, WrittenPackEntry, assemble_pack_from_chunks,
        encode_pack_chunk, unpack_pack_into_dual_store,
        write_pack_from_store_planted, write_pack_index_v2,
    },
    refs::parse_gitdir_file,
    slab::{
        SlabCompression, SlabIndex, SlabIndexEntry, SlabPayload,
        SlabReader, SlabWriter, build_commit_graph_from_store, decode_reftable,
        encode_reftable, encode_slab_index, encode_slab_record_with_oid, write_slab_header,
    },
    storage::{
        MemStore, ObjectStore, RefEntry, RefStore, RefTarget, RefUpdate, RefUpdateStatus,
    },
    wal::{
        DualIndex, DualIndexRow, SlabV2Reader, WAL_COMPACT_MAX_BYTES,
        WAL_COMPACT_MAX_RECORDS, WAL_HEADER_LEN, WalEntry, WalReader, WorkspaceSuperblock,
        append_wal_record, compact_wal_to_slab_v2, write_wal_header,
    },
};
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_git_fetch::{Kind as ObjectKind, Oid, PackLimits, store as git_store};
use blaze_own::cap::{BrandedVec, Vec as CapVec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, LinearGuard, Vec as OwnVec};
use bstd::{int::{Cast, Int}, safety::ScopeGuard};

use crate::{check_dir, check_file, read_bounded, read_bounded_text, valid_path};
use crate::error::{BgitError, FsOp, GitOp, fs_err, git_err, remove_file_if_present};

// Keep the driver aligned with the private blaze_git::slab::{MAX_ROWS,
// MAX_OBJECT_BYTES} and blaze_git::wal::MAX_WAL_BYTES format limits.
const MAX_ROWS: u32 = blaze_git::Limits::SHIPPED.most_index_entries;
const MAX_OBJECT_BYTES: usize = 512 << 20;
const MAX_WAL_BYTES: usize = 1 << 30;
const MAX_WORKSPACE_BYTES: u64 = Cast::<usize, u64>::widen(blaze_git::wal::BGWS_FIXED_LEN)
    + Cast::<u16, u64>::widen(u16::MAX) + 4;

pub(crate) fn sync_directory(dir: &Path) -> io::Result<()> {
    #[cfg(unix)]
    {
        let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
        fs::File::open(dir)?.sync_all()?;
    }
    #[cfg(not(unix))]
    let _dir = dir;
    Ok(())
}

pub(crate) fn ensure_directory(dir: &Path) -> io::Result<()> {
    check_dir(dir).map_err(io::Error::other)?;
    BrandedAlloc::scope(Global, |cx| {
        let mut missing = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        for path in dir.ancestors() {
            if path.as_os_str().is_empty() || path.is_dir() {
                break;
            }
            if let Some(parent) = path.parent() {
                missing.push(cx, (path, parent));
            }
        }
        while let Some((dir, parent)) = missing.pop() {
            match fs::create_dir(dir) {
                Ok(()) => {}
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
                    check_dir(dir).map_err(io::Error::other)?;
                }
                Err(e) => return Err(fs_err(FsOp::CreateDir, dir)(e)),
            }
            sync_directory(parent)?;
        }
        Ok(())
    })
}

pub(crate) type FileLock = ScopeGuard<PathBuf, fn(PathBuf)>;

pub(crate) fn acquire_lock(path: &Path) -> io::Result<FileLock> {
    check_file(path).map_err(io::Error::other)?;
    fs::OpenOptions::new().write(true).create_new(true).open(path)
        .map_err(|e| io::Error::new(e.kind(), format!("cannot lock {}: {e}", path.display())))?;
    Ok(FileLock::new(path.to_path_buf(), release_lock))
}

fn release_lock(path: PathBuf) {
    if let Err(e) = remove_file_if_present(&path, FsOp::RemoveFile) {
        // Cleanup has no caller to receive a second failure if stderr is closed.
        if writeln!(io::stderr(), "bgit: cannot remove lock {}: {e}", path.display()).is_err() {
            return;
        }
    }
}

enum Publication {
    Replace(Option<u32>),
    ImmutableSlab,
}

pub(crate) fn write_file_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    publish_file(path, bytes, Publication::Replace(None))
}

pub(crate) fn write_file_atomic_mode(path: &Path, bytes: &[u8], mode: u32) -> io::Result<()> {
    publish_file(path, bytes, Publication::Replace(Some(mode & 0o777)))
}

fn publish_file(path: &Path, bytes: &[u8], publication: Publication) -> io::Result<()> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static SERIAL: AtomicUsize = AtomicUsize::new(0);
    let parent = path.parent().ok_or_else(|| io::Error::new(
        io::ErrorKind::InvalidInput, format!("missing parent for {}", path.display()),
    ))?;
    ensure_directory(parent)?;
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    if let Publication::Replace(Some(bits)) = publication {
        use std::os::unix::fs::OpenOptionsExt as _;
        options.mode(bits);
    }
    let mut attempts = 0;
    let (tmp, mut f) = loop {
        if attempts == 64 {
            return Err(io::Error::new(io::ErrorKind::AlreadyExists, format!("cannot stage {}", path.display())));
        }
        attempts += 1;
        let seq = SERIAL.fetch_add(1, Ordering::Relaxed);
        let tmp = parent.join(format!(".bgit-{}-{seq}.tmp", std::process::id()));
        if tmp.file_name() == path.file_name() {
            continue;
        }
        match options.open(&tmp) {
            Ok(file) => break (tmp, file),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(fs_err(FsOp::WriteTemp, &tmp)(e)),
        }
    };
    let result = (|| -> io::Result<()> {
        f.write_all(bytes).map_err(fs_err(FsOp::WriteTemp, &tmp))?;
        f.sync_all().map_err(fs_err(FsOp::SyncTemp, &tmp))?;
        drop(f);
        match publication {
            Publication::Replace(_) => fs::rename(&tmp, path).map_err(fs_err(FsOp::RenameIntoPlace, path)),
            // Link the complete, synced inode only if no other writer won this ID.
            // A stale writer must fail before publishing its index or refs.
            Publication::ImmutableSlab => {
                fs::hard_link(&tmp, path).map_err(|e| {
                    io::Error::new(e.kind(), format!("cannot publish slab {}: {e}", path.display()))
                })?;
                fs::remove_file(&tmp).map_err(fs_err(FsOp::RemoveFile, &tmp))
            }
        }
    })();
    if let Err(cause) = result {
        if let Err(cleanup) = remove_file_if_present(&tmp, FsOp::RemoveFile) {
            return Err(io::Error::new(cause.kind(), format!("{cause}, cleanup failed: {cleanup}")));
        }
        return Err(cause);
    }
    sync_directory(parent)
}

fn next_slab_id(slabs: &[(u16, Mapping)]) -> io::Result<u16> {
    match slabs.last() {
        Some((id, _)) => id.checked_add(1).ok_or_else(|| io::Error::other("slab IDs exhausted")),
        None => Ok(0),
    }
}

/// Build all files in a private sibling. Only the final rename exposes the database.
struct NewStore {
    path: ScopeGuard<PathBuf, fn(PathBuf)>,
    target: PathBuf,
}

impl NewStore {
    fn stage(target: PathBuf) -> io::Result<Self> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static SERIAL: AtomicUsize = AtomicUsize::new(0);
        check_dir(&target).map_err(io::Error::other)?;
        if target.try_exists()? && fs::read_dir(&target)?.next().transpose()?.is_some() {
            return Err(io::Error::new(io::ErrorKind::AlreadyExists, format!("nonempty store {}", target.display())));
        }
        let parent = target.parent().ok_or_else(|| io::Error::new(
            io::ErrorKind::InvalidInput, format!("missing parent for {}", target.display()),
        ))?;
        ensure_directory(parent)?;
        for _ in 0..64 {
            let seq = SERIAL.fetch_add(1, Ordering::Relaxed);
            let path = parent.join(format!(".bgit-init-{}-{seq}.tmp", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self { path: ScopeGuard::new(path, remove_staging), target }),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(fs_err(FsOp::CreateDir, &path)(e)),
            }
        }
        Err(io::Error::new(io::ErrorKind::AlreadyExists, format!("cannot stage {}", target.display())))
    }

    fn publish(self, version: &[u8]) -> io::Result<PathBuf> {
        write_file_atomic(&self.path.join("VERSION"), version)?;
        let target = self.target;
        check_dir(&target).map_err(io::Error::other)?;
        fs::rename(self.path.as_path(), &target).map_err(fs_err(FsOp::RenameIntoPlace, &target))?;
        drop(self.path.defuse());
        let parent = target.parent().ok_or_else(|| io::Error::new(
            io::ErrorKind::InvalidInput, format!("missing parent for {}", target.display()),
        ))?;
        sync_directory(parent)?;
        Ok(target)
    }
}

fn remove_staging(path: PathBuf) {
    let cleanup = check_dir(&path).map_err(io::Error::other)
        .and_then(|()| fs::remove_dir_all(&path));
    if let Err(e) = cleanup {
        if writeln!(io::stderr(), "bgit: cannot remove staged store {}: {e}", path.display()).is_err() {
            return;
        }
    }
}

/// Resolves the `.git` directory of a normal repo, linked worktree, or bare repository.
pub(crate) fn locate_git_dir(repo_root: &Path) -> io::Result<PathBuf> {
    let dot_git = repo_root.join(".git");
    if dot_git.is_dir() {
        check_dir(&dot_git).map_err(io::Error::other)?;
        return Ok(dot_git);
    }
    if dot_git.is_file() {
        let raw = read_bounded(&dot_git, 64 << 10)?;
        let target = parse_gitdir_file(&raw)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
        let p = Path::new(target);
        let dir = if p.is_absolute() { p.to_path_buf() } else { repo_root.join(p) };
        check_dir(&dir).map_err(io::Error::other)?;
        return Ok(dir);
    }
    if !repo_root.join(".bgit/VERSION").try_exists()?
        && repo_root.join("HEAD").is_file() && repo_root.join("objects").is_dir()
    {
        return Ok(repo_root.to_path_buf());
    }
    Err(io::Error::new(
        io::ErrorKind::NotFound,
        format!("no .git or bare git repository found at {}", repo_root.display()),
    ))
}

/// Returns the `.bgit` storage directory path for `repo_root` (works for both worktree and bare).
pub(crate) fn bgit_dir_for(repo_root: &Path) -> PathBuf {
    let nested = repo_root.join(".bgit");
    if nested.join("VERSION").is_file() {
        return nested;
    }
    let version = repo_root.join("VERSION");
    if repo_root.file_name().is_some_and(|n| n == ".bgit")
        || (repo_root.join("refs.bgref").is_file()
            && fs::metadata(&version).is_ok_and(|m| m.is_file() && m.len() == 9)
            && read_bounded(&version, 9).is_ok_and(|v| v == b"BGIT0001\n" || v == b"BGIT0002\n"))
    {
        repo_root.to_path_buf()
    } else {
        nested
    }
}

fn check_pack_size(bytes: u64) -> io::Result<()> {
    if bytes > PackLimits::SHIPPED.most_total {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "pack exceeds input budget"));
    }
    Ok(())
}

/// Maps a non-empty file read-only via `blaze_core::Mapping::map_file` (zero heap copy, page-cache
/// backed, shared across processes without charging `phys_footprint`).
fn map_readonly(path: &Path) -> io::Result<Mapping> {
    check_file(path).map_err(io::Error::other)?;
    let meta = fs::metadata(path)?;
    if path.extension().is_some_and(|ext| ext == "pack") {
        check_pack_size(meta.len())?;
    }
    if meta.len() == 0 {
        return Ok(Mapping::copy(&[]));
    }
    Mapping::map_file(path)
}

// Both stores sort by ID on open and append in order. Use the lower bound
// so equal IDs retain the first-match behavior of the original scan.
#[inline]
fn find_slab<T>(slabs: &[(u16, T)], id: u16) -> Option<&T> {
    let pos = slabs.partition_point(|(key, _)| *key < id);
    let (key, slab) = slabs.get(pos)?;
    (*key == id).then_some(slab)
}

/// Keep the verified rows together. Rebinding a detached proof would hash
/// the entire mapping on every lookup, including each parallel pack entry.
struct ObjectIndex<'a> {
    rows: Scratch<'a, SlabIndexEntry>,
}

impl<'a> ObjectIndex<'a> {
    fn parse(bytes: &[u8], alloc: Alloc<'a>) -> io::Result<Self> {
        let idx = SlabIndex::parse(bytes, MAX_ROWS)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("index.bgix: {e}")))?;
        let mut rows = Scratch::new_in(alloc);
        let count = usize::try_from(idx.len()).map_err(io::Error::other)?;
        with alloc = alloc { rows.try_reserve_exact(count) }.map_err(io::Error::other)?;
        for i in 0..idx.len() {
            let loc = idx.loc_at(i);
            rows.push_in(SlabIndexEntry {
                oid: Oid(idx.oid_at(i).try_into().map_err(|e| {
                    io::Error::new(io::ErrorKind::InvalidData, format!("index.bgix OID {i}: {e}"))
                })?),
                slab_id: loc.slab_id,
                offset: loc.offset,
                raw_len: loc.raw_len,
            });
        }
        Ok(Self { rows })
    }
}

struct MappedSlabView<'m> {
    slabs: &'m [(u16, Mapping)],
    index: Option<&'m [SlabIndexEntry]>,
}

impl MappedSlabView<'_> {
    fn lookup(&self, oid: &Oid) -> Option<&SlabIndexEntry> {
        let rows = self.index?;
        match rows.binary_search_by_key(oid, |row| row.oid) {
            Ok(i) => rows.get(i),
            Err(_) => None,
        }
    }
}

impl<'a> ObjectStore<'a> for MappedSlabView<'_> {
    fn has_object(&self, oid: &Oid) -> bool {
        self.lookup(oid).is_some()
    }

    fn read_object_into(&self, oid: &Oid, out: &mut CapVec<u8>) -> Result<Option<ObjectKind>, GitError>
        using alloc: Alloc<'a>
    {
        out.clear();
        let Some(loc) = self.lookup(oid) else {
            return Ok(None);
        };
        let Some(slab_b) = find_slab(self.slabs, loc.slab_id).map(|m| m.bytes()) else {
            return Err(GitError { file: GitFile::Slab, at: loc.offset, kind: ErrorKind::Missing });
        };
        let reader = SlabReader::parse(slab_b)?;
        let (record, kind) = reader.read_into(loc.offset, MAX_OBJECT_BYTES, alloc, out)?;
        // SlabReader verifies header + body against the record ID. Bind that
        // verified ID to the requested index key as well.
        if record != *oid || usize::try_from(loc.raw_len) != Ok(out.len()) {
            out.clear();
            return Err(GitError { file: GitFile::Slab, at: loc.offset, kind: ErrorKind::ChecksumMismatch });
        }
        Ok(Some(kind))
    }

    fn object_size(&self, oid: &Oid, _alloc: Alloc<'a>) -> Result<Option<u64>, GitError> {
        Ok(self.lookup(oid).map(|loc| u64::from(loc.raw_len)))
    }

    fn write_object(&mut self, _kind: ObjectKind, _body: &[u8]) -> Result<Oid, GitError> {
        Err(GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::UnexpectedReply })
    }

    fn list_oids_into(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a> {
        if let Some(idx) = self.index {
            for row in idx {
                out.push(row.oid);
            }
        }
        Ok(())
    }
}

/// Native on-disk `.bgit` repository store implementing [`ObjectStore`] and [`RefStore`].
///
/// Immutable slabs (`objects/slab-NNNN.bgob`), index (`objects/index.bgix`), and commit-graph
/// (`graph.bggp`) are mapped **read-only** via `blaze_core::Mapping::map_file`:
/// - Open verifies the index and reftable. Slab payloads are checked on demand.
/// - Untouched objects are never paged into memory; accessed pages live in the OS page cache
///   (shared across processes, zero `phys_footprint` overhead).
/// - Newly written objects stage in `overlay` and flush atomically via temp + fsync + rename.
pub(crate) struct BgitDiskStore<'a> {
    pub(crate) bgit_dir: PathBuf,
    alloc: Alloc<'a>,
    slabs: Scratch<'a, (u16, Mapping)>,
    index: Option<ObjectIndex<'a>>,
    graph: Option<Mapping>,

    overlay: MemStore<'a>,
    dirty_objects: bool,
    dirty_refs: bool,
    compression: SlabCompression,
}

impl<'a> BgitDiskStore<'a> {
    fn mapped(&self) -> MappedSlabView<'_> {
        MappedSlabView {
            slabs: self.slabs.as_slice(),
            index: self.index.as_ref().map(|idx| idx.rows.as_slice()),
        }
    }

    /// Initializes a brand-new empty `.bgit` repository at `repo_root`.
    pub(crate) fn init(repo_root: &Path, alloc: Alloc<'a>) -> io::Result<BgitDiskStore<'a>> {
        let staging = NewStore::stage(bgit_dir_for(repo_root))?;
        let bgit_dir = staging.path.clone();
        ensure_directory(&bgit_dir.join("objects"))?;

        let mut overlay = MemStore::new(alloc);
        overlay
            .write_head(&RefTarget::Symbolic(Text::from_str_in("refs/heads/main", alloc)))
            .map_err(|e| io::Error::other(format!("{e}")))?;

        let mut store = BgitDiskStore {
            bgit_dir,
            alloc,
            slabs: Scratch::new_in(alloc),
            index: None,
            graph: None,
            overlay,
            dirty_objects: true,
            dirty_refs: true,
            compression: SlabCompression::AutoZstd,
        };
        store.flush()?;
        store.bgit_dir = staging.publish(b"BGIT0001\n")?;
        Ok(store)
    }

    /// Opens an existing `.bgit` repository with verified read-only mappings.
    pub(crate) fn open(repo_root: &Path, alloc: Alloc<'a>) -> io::Result<BgitDiskStore<'a>> {
        let bgit_dir = bgit_dir_for(repo_root);
        let ver_path = bgit_dir.join("VERSION");
        if read_bounded(&ver_path, 9)? != b"BGIT0001\n" {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unsupported store version at {}", ver_path.display()),
            ));
        }

        let mut slabs = Scratch::new_in(alloc);
        let obj_dir = bgit_dir.join("objects");
        check_dir(&obj_dir).map_err(io::Error::other)?;
        if obj_dir.is_dir() {
            let mut slab_files = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
            for entry in fs::read_dir(&obj_dir)? {
                let entry = entry?;
                let name = entry.file_name();
                let name_str = name.to_string_lossy();
                if let Some(stem) = name_str.strip_prefix("slab-").and_then(|s| s.strip_suffix(".bgob")) {
                    if let Ok(id) = stem.parse::<u16>() {
                        with alloc = alloc { slab_files.push((id, entry.path())); }
                    }
                }
            }
            slab_files.as_mut_slice().sort_by_key(|(id, _)| *id);
            for (id, path) in slab_files.as_slice() {
                let mapped = map_readonly(path)?;
                SlabReader::parse(mapped.bytes())
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
                slabs.push_in((*id, mapped));
            }
        }

        let idx_path = obj_dir.join("index.bgix");
        let mapped = map_readonly(&idx_path)?;
        let index = Some(ObjectIndex::parse(mapped.bytes(), alloc)?);

        let cg_path = bgit_dir.join("graph.bggp");
        let graph = if cg_path.try_exists()? {
            let mapped = map_readonly(&cg_path)?;
            if mapped.bytes().is_empty() { None } else { Some(mapped) }
        } else {
            None
        };

        let overlay = load_refs(&bgit_dir, alloc)?;
        Ok(BgitDiskStore {
            bgit_dir,
            alloc,
            slabs,
            index,
            graph,
            overlay,
            dirty_objects: false,
            dirty_refs: false,
            compression: SlabCompression::AutoZstd,
        })
    }



    /// Appends OIDs of all objects written into the in-memory overlay since the last `flush()`.
    pub(crate) fn overlay_oids(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a> {
        self.overlay.list_oids_into(out)
    }

    /// Verifies the full CRC-32 checksum of `index.bgix` and every record across all slabs.
    pub(crate) fn verify_full(&self) -> io::Result<u32> {
        load_refs(&self.bgit_dir, self.alloc)?;
        if self.index.is_some() {
            let mapped = map_readonly(&self.bgit_dir.join("objects/index.bgix"))?;
            SlabIndex::parse(mapped.bytes(), MAX_ROWS)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("index.bgix: {e}")))?;
        }
        let mut checked = 0u32;
        let mut scratch = Scratch::new_in(self.alloc);
        for (id, mapped) in &self.slabs {
            let reader = SlabReader::parse(mapped.bytes())
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("slab-{id:04}: {e}")))?;
            let mut entries = Scratch::new_in(self.alloc);
            reader
                .scan_headers(*id, &mut entries)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("slab-{id:04}: {e}")))?;
            for e in entries.iter() {
                let rec = reader
                    .read_at(e.offset, MAX_OBJECT_BYTES, self.alloc, &mut scratch)
                    .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, format!("slab-{id:04} @{}: {err}", e.offset)))?;
                let bytes: &[u8] = match rec.payload {
                    SlabPayload::Borrowed(s) => s,
                    SlabPayload::InOut => &scratch,
                };
                if blaze_git_fetch::oid_of(rec.kind, bytes) != rec.oid {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("SHA-1 mismatch for {} in slab-{id:04}", rec.oid),
                    ));
                }
                checked = checked.checked_add(1).ok_or_else(|| io::Error::other("slab count overflow"))?;
            }
        }
        Ok(checked)
    }

    /// Borrows the mapped `CGPH` commit-graph if present (zero-copy over mmap).
    pub(crate) fn commit_graph(&self) -> io::Result<Option<CommitGraph<'_, 'a>>> {
        self.graph.as_ref().map(|mapped| {
            CommitGraph::from_layers(&[mapped.bytes()], self.alloc)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("graph.bggp: {e}")))
        }).transpose()
    }

    /// Clones the read-only `Mapping` handle to `graph.bggp` in O(1) (Arc refcount bump, zero copy).
    pub(crate) fn graph_mapping(&self) -> Option<Mapping> {
        self.graph.clone()
    }

    /// Number of indexed objects across slabs plus overlay.
    pub(crate) fn object_count(&self) -> usize {
        let slab_n = self.index.as_ref().map_or(0, |i| i.rows.len());
        slab_n + self.overlay.object_count()
    }

    /// Encodes `oids` into a valid Git PACK v2 stream using all available CPU cores when
    /// `oids.len() >= 64` and objects live in read-only mapped slabs (lock-free concurrent reads!).
    pub(crate) fn write_pack_parallel(
        &self,
        oids: &[Oid],
        opts: PackWriteOpts,
        out: &mut CapVec<u8>,
    ) -> io::Result<Scratch<'a, WrittenPackEntry>> {
        let workers = thread::available_parallelism().map_or(1, |n| n.get()).min(16);
        if oids.len() < 64 || workers <= 1 || self.overlay.object_count() > 0 {
            return write_pack_from_store_planted(self, oids, opts, self.alloc, out, blaze_own::planted::NoPlant)
                .map_err(|e| io::Error::other(format!("write pack: {e}")));
        }

        let chunk_size = blaze_core::chunks_for(oids.len(), workers);
        let slices = oids.chunks(chunk_size);
        let MappedSlabView { slabs, index } = self.mapped();

        let alloc = self.alloc;
        let mut results = LinearGuard::new(
            with alloc = alloc { CapVec::with_capacity(slices.len()) },
            move |v| v.drop_with(alloc),
        );

        thread::scope(|s| -> io::Result<()> {
            let mut handles = LinearGuard::new(
                with alloc = alloc { CapVec::with_capacity(slices.len()) },
                move |v| v.drop_with(alloc),
            );
            for slice in slices {
                let handle = thread::Builder::new().spawn_scoped(s, move || {
                    let erased = Erased::new(Global);
                    let w_alloc = erased.handle();
                    let view = MappedSlabView { slabs, index };
                    let chunk = encode_pack_chunk(&view, slice, opts, w_alloc)
                        .map_err(|e| io::Error::other(format!("encode pack chunk: {e}")))?;
                    Ok::<_, io::Error>((chunk.bytes.as_slice().to_vec(), chunk.entries.as_slice().to_vec()))
                });
                with alloc = alloc { handles.push(handle); }
            }
            // Drain all handles even when spawning or joining a worker failed.
            let mut first_error = None;
            handles.as_mut_slice().reverse();
            while let Some(handle) = handles.pop() {
                let result = handle.and_then(|h| {
                    h.join().map_err(|payload| crate::worker_panic("pack worker panicked", payload))?
                });
                match result {
                    Ok(chunk) => { with alloc = alloc { results.push(chunk); } }
                    Err(error) => { first_error.get_or_insert(error); }
                }
            }
            match first_error {
                Some(error) => Err(error),
                None => Ok(()),
            }
        })?;

        let mut borrowed = LinearGuard::new(
            with alloc = alloc { CapVec::with_capacity(results.len()) },
            move |v| v.drop_with(alloc),
        );
        for (bytes, entries) in results.as_slice() {
            with alloc = alloc { borrowed.push((bytes.as_slice(), entries.as_slice())); }
        }

        assemble_pack_from_chunks(borrowed.as_slice(), opts.most_objects, alloc, out)
            .map_err(|e| io::Error::other(format!("assemble pack: {e}")))
    }

    /// Flushes any staged objects, ref updates, and rebuilt index/commit-graph atomically to disk.
    pub(crate) fn flush(&mut self) -> io::Result<()> {
        if self.dirty_objects {
            let mut new_oids = Scratch::new_in(self.alloc);
            with alloc = self.alloc { self.overlay.list_oids_into(&mut new_oids) }
                .map_err(|e| io::Error::other(format!("{e}")))?;

            let mut new_entries = Scratch::new_in(self.alloc);
            let mut new_commits = Scratch::new_in(self.alloc);
            if !new_oids.is_empty() {
                let next_id = next_slab_id(&self.slabs)?;
                let mut writer = SlabWriter::new(next_id, self.compression, self.alloc)
                    .map_err(|e| io::Error::other(format!("start slab {next_id}: {e}")))?;
                let mut buf = Scratch::new_in(self.alloc);
                for oid in &new_oids {
                    let kind = with alloc = self.alloc { self.read_object_into(oid, &mut buf) }
                        .map_err(git_err(GitOp::ReadObject(*oid)))?
                        .ok_or_else(|| io::Error::from(BgitError::OverlayObjectMissing { oid: *oid }))?;
                    if kind == ObjectKind::Commit {
                        let parsed = git_store::Commit::parse(&buf)
                            .map_err(|(at, why)| BgitError::CommitParse { oid: *oid, at, why })?;
                        let mut parents = Scratch::new_in(self.alloc);
                        for p in parsed.parents() {
                            parents.push_in(p);
                        }
                        new_commits.push_in(blaze_git::slab::GraphCommitInput {
                            oid: *oid,
                            tree: parsed.tree,
                            commit_time: u64::try_from(parsed.committed).unwrap_or(0),
                            parents,
                        });
                    }
                    writer.append_with_oid(*oid, kind, &buf)
                        .map_err(|e| io::Error::other(format!("{e}")))?;
                }
                let (slab_bytes, entries) = writer.into_parts();
                new_entries = entries;
                let slab_path = self
                    .bgit_dir
                    .join("objects")
                    .join(format!("slab-{next_id:04}.bgob"));
                publish_file(&slab_path, &slab_bytes, Publication::ImmutableSlab)?;
                let mapped = map_readonly(&slab_path)?;
                self.slabs.push_in((next_id, mapped));
            }

            // Incremental BGIX index merge: reuse existing verified index entries in O(N_index)
            // instead of re-scanning gigabytes of historical slabs from disk!
            let mut all_entries = Scratch::new_in(self.alloc);
            if let Some(old_idx) = self.index.as_ref() {
                with alloc = self.alloc {
                    let count = old_idx.rows.len().checked_add(new_entries.len())
                        .filter(|&n| n.widen_to::<u64>() <= u64::from(MAX_ROWS))
                        .ok_or_else(|| io::Error::other("merged slab index exceeds row limit"))?;
                    all_entries.reserve(count);
                    all_entries.extend_from_slice(&old_idx.rows);
                    all_entries.extend_from_slice(&new_entries);
                }
            } else {
                for (id, mapped) in &self.slabs {
                    let reader = SlabReader::parse(mapped.bytes())
                        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
                    reader
                        .scan_headers(*id, &mut all_entries)
                        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
                }
            }
            let mut idx_out = Scratch::new_in(self.alloc);
            encode_slab_index(&all_entries, &mut idx_out)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let idx_path = self.bgit_dir.join("objects").join("index.bgix");
            let index = ObjectIndex::parse(&idx_out, self.alloc)?;
            write_file_atomic(&idx_path, &idx_out)?;
            self.index = Some(index);

            // Incremental CGPH commit-graph update: reuse existing mmap'd `graph.bggp` in ~3 ms
            // (zero historical object decompression!) and skip completely if no new commits arrived!
            if !new_commits.is_empty() || self.graph.is_none() {
                let mut cg_out = Scratch::new_in(self.alloc);
                if let Some(cg_mapped) = self.graph.as_ref() {
                    let layer = blaze_git::commit_graph::CommitGraphLayer::parse(cg_mapped.bytes(), 0)
                        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("graph.bggp: {e}")))?;
                    let old_n = layer.len();
                    let count = usize::try_from(old_n).map_err(io::Error::other)?
                        .checked_add(new_commits.len())
                        .filter(|&n| n.widen_to::<u64>() <= u64::from(MAX_ROWS))
                        .ok_or_else(|| io::Error::other("commit graph exceeds index limit"))?;
                    let mut all_commits = Scratch::with_capacity_in(count, self.alloc);
                    for i in 0..old_n {
                        let oid = layer.oid_at_local(i);
                        let gc = layer.commit_at_local(i);
                        let mut parents = Scratch::new_in(self.alloc);
                        layer.visit_parents(&gc, |p| {
                            if p < old_n {
                                parents.push_in(layer.oid_at_local(p));
                            }
                        });
                        all_commits.push_in(blaze_git::slab::GraphCommitInput {
                            oid,
                            tree: gc.tree,
                            commit_time: gc.commit_time,
                            parents,
                        });
                    }
                    new_commits.reverse();
                    while let Some(commit) = new_commits.pop() {
                        all_commits.push_in(commit);
                    }
                    blaze_git::slab::encode_commit_graph(&all_commits, &mut cg_out)
                        .map_err(|e| io::Error::other(format!("{e}")))?;
                } else {
                    build_commit_graph_from_store(self, &mut cg_out)
                        .map_err(|e| io::Error::other(format!("{e}")))?;
                }
                let cg_path = self.bgit_dir.join("graph.bggp");
                write_file_atomic(&cg_path, &cg_out)?;
                self.graph = if cg_out.is_empty() { None } else { Some(map_readonly(&cg_path)?) };
            }

            // Clear overlay objects now persisted in slabs (preserve refs in overlay!).
            let head = self
                .overlay
                .read_head(self.alloc)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut refs = Scratch::new_in(self.alloc);
            with alloc = self.alloc { self.overlay.list_refs_into("", &mut refs) }
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut fresh = MemStore::new(self.alloc);
            if let Some(h) = head {
                fresh
                    .write_head(&h)
                    .map_err(|e| io::Error::other(format!("{e}")))?;
            }
            while let Some(r) = refs.pop() {
                fresh
                    .set_ref(r.name.as_str(), r.target)
                    .map_err(|e| io::Error::other(format!("{e}")))?;
            }
            self.overlay = fresh;
            self.dirty_objects = false;
        }

        if self.dirty_refs {
            let head = self
                .overlay
                .read_head(self.alloc)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut refs = Scratch::new_in(self.alloc);
            with alloc = self.alloc { self.overlay.list_refs_into("", &mut refs) }
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut rt_out = Scratch::new_in(self.alloc);
            encode_reftable(head.as_ref(), &refs, &mut rt_out)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let rt_path = self.bgit_dir.join("refs.bgref");
            write_file_atomic(&rt_path, &rt_out)?;
            self.dirty_refs = false;
        }
        Ok(())
    }

    /// Resolves a Git revision expression:
    /// - 40-hex OID or unambiguous short hex prefix (`>= 4` hex chars)
    /// - `"HEAD"` or `"@"`
    /// - full refname, `refs/heads/<r>`, `refs/tags/<r>`, `refs/remotes/origin/<r>`, `refs/remotes/<r>`
    /// - suffix chain: `~`, `~N`, `^`, `^N` (`^0` peels to commit, `^1`..`^N` selects Nth parent),
    ///   `^{commit}`, `^{tree}`, `^{}` (peel annotated tags)
    pub(crate) fn resolve_rev(&self, rev: &str) -> Result<Option<Oid>, GitError> {
        let rev = rev.trim();
        if rev.is_empty() {
            return Ok(None);
        }
        // Split base revision from trailing `~` / `^` suffix chain.
        let mid = rev.find(['~', '^']).unwrap_or(rev.len());
        let (Some(base_raw), Some(suffix)) = (rev.get(..mid), rev.get(mid..)) else {
            return Ok(None);
        };
        let base_str = if base_raw == "@" { "HEAD" } else { base_raw };
        let Some(mut oid) = self.resolve_base_rev(base_str)? else {
            return Ok(None);
        };
        if suffix.is_empty() {
            return Ok(Some(oid));
        }

        let mut rest = suffix;
        let mut buf = Scratch::new_in(self.alloc);
        while !rest.is_empty() {
            if let Some(after) = rest.strip_prefix('~') {
                let Some((count, tail)) = revision_number(after) else {
                    return Ok(None);
                };
                rest = tail;
                if let Some(peeled) = blaze_git::storage::peel_tag(self, oid, 8, self.alloc)? {
                    oid = peeled;
                }
                for _ in 0..count {
                    let kind = (with alloc = self.alloc { self.read_object_into(&oid, &mut buf) })?;
                    if kind != Some(ObjectKind::Commit) {
                        return Ok(None);
                    }
                    let Ok(commit) = git_store::Commit::parse(&buf) else {
                        return Ok(None);
                    };
                    let Some(parent) = commit.parents().next() else {
                        return Ok(None);
                    };
                    oid = parent;
                }
            } else if let Some(after) = rest.strip_prefix("^{") {
                let Some((target_kind, tail)) = after.split_once('}') else {
                    return Ok(None);
                };
                rest = tail;
                if let Some(peeled) = blaze_git::storage::peel_tag(self, oid, 8, self.alloc)? {
                    oid = peeled;
                }
                match target_kind {
                    "" | "commit" => {
                        let kind = (with alloc = self.alloc { self.read_object_into(&oid, &mut buf) })?;
                        if kind != Some(ObjectKind::Commit) {
                            return Ok(None);
                        }
                    }
                    "tree" => {
                        let kind = (with alloc = self.alloc { self.read_object_into(&oid, &mut buf) })?;
                        match kind {
                            Some(ObjectKind::Tree) => {}
                            Some(ObjectKind::Commit) => {
                                let Ok(commit) = git_store::Commit::parse(&buf) else {
                                    return Ok(None);
                                };
                                oid = commit.tree;
                            }
                            Some(ObjectKind::Blob | ObjectKind::Tag) | None => return Ok(None),
                        }
                    }
                    _ => return Ok(None),
                }
            } else if let Some(after) = rest.strip_prefix('^') {
                let Some((parent_idx, tail)) = revision_number(after) else {
                    return Ok(None);
                };
                rest = tail;
                if let Some(peeled) = blaze_git::storage::peel_tag(self, oid, 8, self.alloc)? {
                    oid = peeled;
                }
                let kind = (with alloc = self.alloc { self.read_object_into(&oid, &mut buf) })?;
                if kind != Some(ObjectKind::Commit) {
                    return Ok(None);
                }
                if parent_idx != 0 {
                    let Ok(commit) = git_store::Commit::parse(&buf) else {
                        return Ok(None);
                    };
                    let Some(parent) = commit.parents().nth(parent_idx - 1) else {
                        return Ok(None);
                    };
                    oid = parent;
                }
            } else {
                return Ok(None);
            }
        }
        Ok(Some(oid))
    }

    fn resolve_base_rev(&self, rev: &str) -> Result<Option<Oid>, GitError> {
        if let Some(oid) = Oid::parse_hex(rev.as_bytes()) {
            return Ok(Some(oid));
        }
        if let Some(oid) = self.resolve_ref(rev)? {
            return Ok(Some(oid));
        }
        let branch = format!("refs/heads/{rev}");
        if let Some(oid) = self.resolve_ref(&branch)? {
            return Ok(Some(oid));
        }
        let tag = format!("refs/tags/{rev}");
        if let Some(oid) = self.resolve_ref(&tag)? {
            return Ok(Some(oid));
        }
        let remote = format!("refs/remotes/origin/{rev}");
        if let Some(oid) = self.resolve_ref(&remote)? {
            return Ok(Some(oid));
        }
        let remote_full = format!("refs/remotes/{rev}");
        if let Some(oid) = self.resolve_ref(&remote_full)? {
            return Ok(Some(oid));
        }
        // Short hex OID prefix (`>= 4` ASCII hex chars, unambiguous match across store).
        if rev.len() >= 4
            && rev.len() < 40
            && rev.bytes().all(|b| b.is_ascii_hexdigit())
        {
            let lower = rev.to_ascii_lowercase();
            let mut all = Scratch::new_in(self.alloc);
            with alloc = self.alloc { self.list_oids_into(&mut all) }?;
            let mut found: Option<Oid> = None;
            for &oid in &all {
                if oid.hex().starts_with(lower.as_bytes()) {
                    if found.is_some() {
                        // Ambiguous prefix.
                        return Ok(None);
                    }
                    found = Some(oid);
                }
            }
            return Ok(found);
        }
        Ok(None)
    }

    /// Peels `rev` (including annotated tags) to a commit OID, returning `None` if not a commit.
    pub(crate) fn resolve_commit(&self, rev: &str) -> Result<Option<Oid>, GitError> {
        let Some(oid) = self.resolve_rev(rev)? else {
            return Ok(None);
        };
        let oid = blaze_git::storage::peel_tag(self, oid, 8, self.alloc)?.unwrap_or(oid);
        let mut buf = Scratch::new_in(self.alloc);
        let kind = (with alloc = self.alloc { self.read_object_into(&oid, &mut buf) })?;
        if kind == Some(ObjectKind::Commit) {
            Ok(Some(oid))
        } else {
            Ok(None)
        }
    }
}

/// Resolves the common `.git` directory for a normal repo or linked worktree. `Ok(None)` means
/// there is no `.git` at `repo_root` (a bare or `.bgit`-only repository); a `.git` file or
/// `commondir` that cannot be read or parsed is an error, never "no `.git`".
pub(crate) fn resolve_common_git_dir(repo_root: &Path) -> io::Result<Option<PathBuf>> {
    let dot_git = repo_root.join(".git");
    let meta = match fs::symlink_metadata(&dot_git) {
        Ok(meta) => meta,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(fs_err(FsOp::ReadGitdirFile, &dot_git)(e)),
    };
    if meta.is_dir() {
        return Ok(Some(dot_git));
    }
    if meta.is_file() {
        let raw = read_bounded(&dot_git, 64 << 10).map_err(fs_err(FsOp::ReadGitdirFile, &dot_git))?;
        let target = parse_gitdir_file(&raw).map_err(|source| {
            io::Error::from(BgitError::Fs {
                op: FsOp::ReadGitdirFile,
                path: dot_git.clone(),
                source: io::Error::new(io::ErrorKind::InvalidData, format!("{source}")),
            })
        })?;
        let gd = {
            let p = Path::new(target);
            if p.is_absolute() { p.to_path_buf() } else { repo_root.join(p) }
        };
        let common = gd.join("commondir");
        if common.try_exists()? {
            let c = read_bounded_text(&common, 64 << 10).map_err(fs_err(FsOp::ReadCommondirFile, &common))?;
            let c = c.trim();
            if c.is_empty() || c.contains(['\r', '\n', '\0']) {
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!("invalid {}", common.display())));
            }
            let p = Path::new(c);
            return Ok(Some(if p.is_absolute() { p.to_path_buf() } else { gd.join(p) }));
        }
        return Ok(Some(gd));
    }
    Err(io::Error::new(io::ErrorKind::InvalidData, format!("invalid {}", dot_git.display())))
}

/// Mirror newly written overlay objects into `.git/objects` as loose zlib objects so plain `git`
/// commands immediately see objects written by `bgit`. A repository with no `.git` (or a `.git`
/// without `objects/`) has nothing to mirror into; every other failure is an error naming the
/// object and path, since `git` would otherwise miss an object bgit reported as written.
pub(crate) fn mirror_overlay_objects_to_git<'a>(
    store: &BgitDiskStore<'a>,
    repo_root: &Path,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let Some(git_dir) = resolve_common_git_dir(repo_root)? else {
        return Ok(());
    };
    let obj_root = git_dir.join("objects");
    check_dir(&obj_root).map_err(io::Error::other)?;
    let mut oids = Scratch::new_in(alloc);
    with alloc = alloc { store.overlay_oids(&mut oids) }.map_err(git_err(GitOp::ListOverlayObjects))?;
    let mut body = Scratch::new_in(alloc);
    let mut loose = Scratch::new_in(alloc);
    for &oid in &oids {
        let hex = oid.hex();
        let hex_str = core::str::from_utf8(&hex).map_err(io::Error::other)?;
        // Oid::hex always produces 40 ASCII digits.
        let (Some(fanout), Some(name)) = (hex_str.get(..2), hex_str.get(2..)) else {
            return Err(io::Error::other("invalid loose object hex path"));
        };
        let dir = obj_root.join(fanout);
        let dst = dir.join(name);
        check_dir(&dir).map_err(io::Error::other)?;
        let kind = with alloc = alloc { store.read_object_into(&oid, &mut body) }
            .map_err(git_err(GitOp::ReadObject(oid)))?
            .ok_or_else(|| io::Error::from(BgitError::OverlayObjectMissing { oid }))?;
        blaze_git::pack_write::encode_loose_object(kind, &body, alloc, &mut loose)
            .map_err(git_err(GitOp::EncodeLooseObject(oid)))?;
        write_file_atomic_mode(&dst, loose.as_slice(), 0o444)
            .map_err(fs_err(FsOp::WriteLooseObject, &dst))?;
    }
    Ok(())
}

/// Mirror a branch/tag ref update into `.git/<ref>` when `.git` exists so `git` and `bgit` stay in
/// sync. A name outside `refs/` (or with `..`) is not a file under `.git` and is not mirrored.
pub(crate) fn mirror_ref_to_git(repo_root: &Path, full_ref: &str, oid: Oid) -> io::Result<()> {
    let Some(git_dir) = resolve_common_git_dir(repo_root)? else {
        return Ok(());
    };
    if !valid_ref_name(full_ref) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid ref {full_ref:?}")));
    }
    let ref_path = git_dir.join(full_ref);
    write_file_atomic(&ref_path, format!("{oid}\n").as_bytes())
        .map_err(|e| ref_write_error(FsOp::WriteRef, &ref_path, e))
}

/// Names the ref file in a failed [`write_file_atomic`] (whose own error names the temp file).
fn ref_write_error(op: FsOp, ref_path: &Path, e: io::Error) -> io::Error {
    BgitError::Fs { op, path: ref_path.to_path_buf(), source: e }.into()
}

/// Remove a loose/packed ref in `.git` when deleted through `bgit` so `git` sees the deletion.
/// An absent loose ref or `packed-refs` is the normal case; every other failure is an error.
pub(crate) fn delete_ref_in_git(repo_root: &Path, full_ref: &str) -> io::Result<()> {
    let Some(git_dir) = resolve_common_git_dir(repo_root)? else {
        return Ok(());
    };
    if !valid_ref_name(full_ref) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid ref {full_ref:?}")));
    }
    let ref_path = git_dir.join(full_ref);
    check_file(&ref_path).map_err(|e| ref_write_error(FsOp::RemoveRef, &ref_path, io::Error::other(e)))?;
    // Also strip from `.git/packed-refs` if present.
    let packed = git_dir.join("packed-refs");
    let raw = match read_bounded_text(&packed, 128 << 20) {
        Ok(raw) => Some(raw),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(fs_err(FsOp::ReadPackedRefs, &packed)(e)),
    };
    if let Some(raw) = raw {
        let mut changed = false;
        let mut out = String::with_capacity(raw.len());
        let mut skip_peel = false;
        for line in raw.lines() {
            if skip_peel {
                if line.starts_with('^') {
                    continue;
                }
                skip_peel = false;
            }
            if line.split_once(' ').is_some_and(|(_, name)| name == full_ref) {
                changed = true;
                skip_peel = true;
                continue;
            }
            out.push_str(line);
            out.push('\n');
        }
        if changed {
            write_file_atomic(&packed, out.as_bytes())
                .map_err(|e| ref_write_error(FsOp::WritePackedRefs, &packed, e))?;
        }
    }
    // Keep the loose override until its packed predecessor is durably gone.
    let parent = ref_path.parent().ok_or_else(|| io::Error::new(
        io::ErrorKind::InvalidInput, format!("missing parent for {}", ref_path.display()),
    ))?;
    match fs::remove_file(&ref_path) {
        Ok(()) => sync_directory(parent),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(fs_err(FsOp::RemoveRef, &ref_path)(e)),
    }
}

/// Mirror a `HEAD` update into `.git/HEAD` (worktree-local git dir) when `.git` exists.
pub(crate) fn mirror_head_to_git(repo_root: &Path, target: &RefTarget<'_>) -> io::Result<()> {
    let git_dir = match locate_git_dir(repo_root) {
        Ok(git_dir) => git_dir,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    let line = match target {
        RefTarget::Symbolic(sym) => {
            if !valid_ref_name(sym.as_str()) {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid symbolic HEAD"));
            }
            format!("ref: {}\n", sym.as_str())
        }
        RefTarget::Direct(oid) => format!("{oid}\n"),
    };
    let head = git_dir.join("HEAD");
    write_file_atomic(&head, line.as_bytes()).map_err(|e| ref_write_error(FsOp::WriteHead, &head, e))
}

// An omitted parent number means one. Overflow invalidates the revision.
fn revision_number(after: &str) -> Option<(usize, &str)> {
    let len = after.bytes().take_while(u8::is_ascii_digit).count();
    let (digits, rest) = (after.get(..len)?, after.get(len..)?);
    if digits.is_empty() {
        return Some((1, rest));
    }
    match digits.parse() {
        Ok(n) => Some((n, rest)),
        Err(_) => None,
    }
}

// Both disk stores append IDs from two sources. Keep the caller's prefix intact,
// even if it contains duplicates or ends with the first ID we append.
fn sort_appended_ids<T: Copy + Ord>(out: &mut CapVec<T>, start: usize) -> Result<(), GitError> {
    let invalid = || GitError { file: GitFile::SlabIndex, at: start.widen_to::<u64>(), kind: ErrorKind::UnexpectedReply };
    let ids = out.get_mut(start..).ok_or_else(invalid)?;
    ids.sort_unstable();
    let mut kept = 0;
    let mut previous = None;
    for read in 0..ids.len() {
        let id = *ids.get(read).ok_or_else(invalid)?;
        if previous != Some(id) {
            *ids.get_mut(kept).ok_or_else(invalid)? = id;
            previous = Some(id);
            kept += 1;
        }
    }
    out.truncate(start + kept);
    Ok(())
}

impl<'a> ObjectStore<'a> for BgitDiskStore<'a> {
    fn has_object(&self, oid: &Oid) -> bool {
        if self.overlay.has_object(oid) {
            return true;
        }
        self.mapped().lookup(oid).is_some()
    }

    fn read_object_into(&self, oid: &Oid, out: &mut CapVec<u8>) -> Result<Option<ObjectKind>, GitError>
        using alloc: Alloc<'a>
    {
        out.clear();
        if let Some(kind) = self.overlay.read_object_into(oid, out)? {
            if blaze_git_fetch::oid_of(kind, out.as_slice()) != *oid {
                out.clear();
                return Err(GitError { file: GitFile::LooseObject(*oid), at: 0, kind: ErrorKind::ChecksumMismatch });
            }
            return Ok(Some(kind));
        }
        self.mapped().read_object_into(oid, out)
    }

    fn object_size(&self, oid: &Oid, alloc: Alloc<'a>) -> Result<Option<u64>, GitError> {
        if self.overlay.has_object(oid) {
            return self.overlay.object_size(oid, alloc);
        }
        Ok(self.mapped().lookup(oid).map(|loc| u64::from(loc.raw_len)))
    }

    fn write_object(&mut self, kind: ObjectKind, body: &[u8]) -> Result<Oid, GitError> {
        if body.len() > MAX_OBJECT_BYTES {
            return Err(GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::BudgetExceeded });
        }
        let oid = blaze_git_fetch::oid_of(kind, body);
        if self.has_object(&oid) {
            let mut prior = Scratch::new_in(self.alloc);
            let existing = with alloc = self.alloc { self.read_object_into(&oid, &mut prior) }?;
            if existing != Some(kind) || prior.as_slice() != body {
                return Err(GitError { file: GitFile::LooseObject(oid), at: 0, kind: ErrorKind::ChecksumMismatch });
            }
            return Ok(oid);
        }
        if self.object_count().widen_to::<u64>() >= u64::from(MAX_ROWS) {
            return Err(GitError { file: GitFile::SlabIndex, at: 0, kind: ErrorKind::BudgetExceeded });
        }
        self.dirty_objects = true;
        self.overlay.write_object(kind, body)
    }

    fn list_oids_into(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a> {
        let start = out.len();
        if let Some(idx) = self.index.as_ref() {
            for row in &idx.rows {
                out.push(row.oid);
            }
        }
        self.overlay.list_oids_into(out)?;
        sort_appended_ids(out, start)
    }
}

fn load_refs<'a>(dir: &Path, alloc: Alloc<'a>) -> io::Result<MemStore<'a>> {
    let mapped = map_readonly(&dir.join("refs.bgref"))?;
    let mut decoded = decode_reftable(mapped.bytes(), MAX_ROWS, alloc)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("refs.bgref: {e}")))?;
    let mut store = MemStore::new(alloc);
    if let Some(head) = decoded.head {
        store.write_head(&head).map_err(git_err(GitOp::MaterializeRefs))?;
    }
    while let Some(entry) = decoded.refs.pop() {
        store.set_ref(entry.name.as_str(), entry.target).map_err(git_err(GitOp::MaterializeRefs))?;
    }
    Ok(store)
}

impl<'a> RefStore<'a> for BgitDiskStore<'a> {
    fn read_head(&self, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError> {
        self.overlay.read_head(alloc)
    }

    fn write_head(&mut self, target: &RefTarget<'_>) -> Result<(), GitError> {
        if let RefTarget::Symbolic(sym) = target {
            if !valid_ref_name(sym.as_str()) {
                return Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::Malformed });
            }
        }
        self.dirty_refs = true;
        self.overlay.write_head(target)
    }

    fn read_ref(&self, name: &str, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError> {
        self.overlay.read_ref(name, alloc)
    }

    fn resolve_ref(&self, name: &str) -> Result<Option<Oid>, GitError> {
        self.overlay.resolve_ref(name)
    }

    fn list_refs_into(
        &self,
        prefix: &str,
        out: &mut CapVec<RefEntry<'a>>,
    ) -> Result<(), GitError> using alloc: Alloc<'a> {
        self.overlay.list_refs_into(prefix, out)?;
        for entry in out.iter_mut() {
            // Only tag refs can point to annotated tag objects; avoid decompressing thousands of
            // branch commits during `bgit branch` on large monorepos!
            if entry.peeled.is_none() && entry.name.as_str().starts_with("refs/tags/") {
                let target = match &entry.target {
                    RefTarget::Direct(o) => Some(*o),
                    RefTarget::Symbolic(_) => self.resolve_ref(entry.name.as_str())?,
                };
                if let Some(oid) = target {
                    entry.peeled = blaze_git::storage::peel_tag(self, oid, 8, alloc)?;
                }
            }
        }
        Ok(())
    }

    fn apply_ref_updates(
        &mut self,
        updates: &[RefUpdate<'_>],
        atomic: bool,
        alloc: Alloc<'a>,
    ) -> Result<Scratch<'a, RefUpdateStatus>, GitError> {
        if updates.iter().any(|u| !valid_ref_name(u.name.as_str())) {
            return Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::Malformed });
        }
        let res = self.overlay.apply_ref_updates(updates, atomic, alloc)?;
        if res.iter().any(|s| *s == RefUpdateStatus::Ok) {
            self.dirty_refs = true;
        }
        Ok(res)
    }
}

/// Applies `updates` atomically in the overlay and requires every one to land: a refused update (an
/// invalid name, a compare-and-swap mismatch) is an error naming the ref, never a ref silently
/// left at its old value while the command reports success.
pub(crate) fn apply_ref_updates_all<'a>(
    store: &mut BgitDiskStore<'a>,
    updates: &[RefUpdate<'_>],
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let statuses = store
        .apply_ref_updates(updates, true, alloc)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    for (u, status) in updates.iter().zip(statuses.iter()) {
        if *status != RefUpdateStatus::Ok {
            return Err(BgitError::RefUpdateRefused {
                name: u.name.as_str().to_owned(),
                status: *status,
            }
            .into());
        }
    }
    Ok(())
}

fn validate_imported_refs<'a, S: ObjectStore<'a> + ?Sized>(
    source: &MemStore<'a>,
    objects: &S,
    refs: &mut [RefEntry<'a>],
    alloc: Alloc<'a>,
) -> io::Result<()> {
    // An unborn HEAD has no tip. Every concrete target must be present in
    // the newly built index before publishing refs to readers.
    if let Some(oid) = source.resolve_ref("HEAD").map_err(git_err(GitOp::MaterializeRefs))? {
        if !objects.has_object(&oid) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!("missing HEAD object {oid}")));
        }
    }
    for entry in refs {
        let name = entry.name.as_str();
        let oid = match &entry.target {
            RefTarget::Direct(oid) => *oid,
            RefTarget::Symbolic(_) => source.resolve_ref(name)
                .map_err(git_err(GitOp::MaterializeRefs))?
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, format!("unresolved ref {name}")))?,
        };
        if !objects.has_object(&oid) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!("missing object {oid} for {name}")));
        }
        if name.starts_with("refs/tags/") {
            entry.peeled = blaze_git::storage::peel_tag(objects, oid, 8, alloc)
                .map_err(git_err(GitOp::ReadObject(oid)))?;
        }
    }
    Ok(())
}

/// Converts an existing `.git` repository at `repo_root` into a native `.bgit` store on disk,
/// inflating loose objects and Zstd-compressing `BGOB` slab records **in parallel across all
/// available CPU cores** with byte-for-byte deterministic output!
pub(crate) fn infect_repo_on_disk<'a>(
    repo_root: &Path,
    compression: SlabCompression,
    alloc: Alloc<'a>,
) -> io::Result<InfectStats> {
    let git_dir = locate_git_dir(repo_root)?;
    // No `.git` at `repo_root` means a bare repository: its git dir is its common dir.
    let common_dir = resolve_common_git_dir(repo_root)?.unwrap_or_else(|| git_dir.clone());
    let workers = thread::available_parallelism().map_or(1, |n| n.get()).min(16);

    let mut builder = InfectBuilder::new(PackLimits::SHIPPED, alloc);
    let mut loose_count = 0u32;
    let mut packfiles_in = 0u32;
    let mut packed_objects_in = 0u32;

    // 1. Collect packfiles and unpack via `InfectBuilder` (objects live in `common_dir` for linked worktrees).
    let pack_dir = common_dir.join("objects").join("pack");
    check_dir(&pack_dir).map_err(io::Error::other)?;
    if pack_dir.try_exists()? {
        let mut packs = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        for entry in fs::read_dir(&pack_dir)? {
            let entry = entry?;
            let p = entry.path();
            if p.extension().is_some_and(|e| e == "pack") {
                with alloc = alloc { packs.push(p); }
            }
        }
        packs.as_mut_slice().sort();
        for pack_path in packs.as_slice() {
            let mapped = map_readonly(pack_path)?;
            let n = builder
                .feed_packfile(mapped.bytes())
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", pack_path.display())))?;
            if builder.store().object_count().widen_to::<u64>() > u64::from(MAX_ROWS) {
                return Err(io::Error::other("packed object count exceeds index limit"));
            }
            packfiles_in = packfiles_in.checked_add(1).ok_or_else(|| io::Error::other("pack count overflow"))?;
            packed_objects_in = packed_objects_in.checked_add(n).ok_or_else(|| io::Error::other("packed object count overflow"))?;
        }
    }

    // 2. Collect loose object paths and inflate + SHA-1 verify them IN PARALLEL across cores!
    let mut loose_paths = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let objects_dir = common_dir.join("objects");
    check_dir(&objects_dir).map_err(io::Error::other)?;
    if objects_dir.try_exists()? {
        for fan in fs::read_dir(&objects_dir)? {
            let fan = fan?;
            let fan_name = fan.file_name();
            let fan_str = fan_name.to_string_lossy();
            if fan_str.len() != 2 || !fan_str.bytes().all(|b| b.is_ascii_hexdigit()) {
                continue;
            }
            if !fan.file_type()?.is_dir() {
                continue;
            }
            for obj in fs::read_dir(fan.path())? {
                let obj = obj?;
                let rest = obj.file_name();
                let rest_str = rest.to_string_lossy();
                if rest_str.len() != 38 {
                    continue;
                }
                let full_hex = format!("{fan_str}{rest_str}");
                if let Some(oid) = Oid::parse_hex(full_hex.as_bytes()) {
                    if loose_paths.len().widen_to::<u64>() + builder.store().object_count().widen_to::<u64>() >= u64::from(MAX_ROWS) {
                        return Err(io::Error::other("loose object count exceeds index limit"));
                    }
                    with alloc = alloc { loose_paths.push((oid, obj.path())); }
                }
            }
        }
    }

    // Reserve against one aggregate budget before retaining worker output.
    let loose_budget = std::sync::atomic::AtomicU64::new(PackLimits::SHIPPED.most_total);
    let extra_objects = if loose_paths.is_empty() {
        Vec::new()
    } else {
        loose_count = u32::try_from(loose_paths.len()).map_err(io::Error::other)?;
        let chunk_sz = blaze_core::chunks_for(loose_paths.len(), workers);
        let chunks = loose_paths.as_slice().chunks(chunk_sz);
        thread::scope(|s| {
            let mut handles = Scratch::with_capacity_in(chunks.len(), alloc);
            for chunk in chunks {
                let budget = &loose_budget;
                handles.push_in(thread::Builder::new().spawn_scoped(s, move || -> io::Result<Vec<(Oid, ObjectKind, Vec<u8>)>> {
                    let erased = Erased::new(Global);
                    let w_alloc = erased.handle();
                    let mut whole = OwnVec::new_in(w_alloc);
                    let mut out = Vec::with_capacity(chunk.len());
                    for (oid, path) in chunk {
                        let compressed = read_bounded(path, 513 << 20)?;
                        let (kind, body_start) = git_store::loose(
                            &compressed,
                            oid,
                            PackLimits::SHIPPED.most_object,
                            w_alloc,
                            &mut whole,
                        )
                        .map_err(|(at, why)| {
                            io::Error::from(BgitError::LooseParse { oid: *oid, at, why })
                        })?;
                        let body = whole.as_slice().get(body_start..).ok_or_else(|| {
                            io::Error::new(io::ErrorKind::InvalidData, format!("invalid body offset for {oid}"))
                        })?;
                        use std::sync::atomic::Ordering::Relaxed;
                        budget.fetch_update(Relaxed, Relaxed, |left| left.checked_sub(body.len().widen_to::<u64>()))
                            .map_err(|left| crate::error::with_detail(
                                io::Error::other("loose objects exceed import budget"), left,
                            ))?;
                        out.push((*oid, kind, body.to_vec()));
                    }
                    Ok(out)
                }));
            }
            crate::join_workers(handles, "loose inflate worker panicked")
        })?
    };

    // 3. Ingest HEAD (worktree-local `git_dir`), packed-refs, and loose refs (`common_dir`).
    let head_path = git_dir.join("HEAD");
    {
        let head_bytes = read_bounded(&head_path, 64 << 10)?;
        builder
            .feed_head(&head_bytes)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("HEAD: {e}")))?;
    }
    let packed_refs_path = common_dir.join("packed-refs");
    if packed_refs_path.try_exists()? {
        let pr_bytes = read_bounded(&packed_refs_path, 128 << 20)?;
        builder
            .feed_packed_refs(&pr_bytes)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("packed-refs: {e}")))?;
    }
    let refs_dir = common_dir.join("refs");
    if refs_dir.try_exists()? {
        walk_loose_refs(&refs_dir, "refs", &mut builder, alloc)?;
    }
    if git_dir != common_dir {
        let wt_refs_dir = git_dir.join("refs");
        if wt_refs_dir.try_exists()? {
            walk_loose_refs(&wt_refs_dir, "refs", &mut builder, alloc)?;
        }
    }

    // Merge packed objects (in builder.store()) and parallel-inflated loose objects into one
    // deterministically sorted unique object table, AND populate a MemStore for commit-graph +
    // tag peeling.
    let mut packed_oids = Scratch::new_in(alloc);
    with alloc = alloc { builder.store().list_oids_into(&mut packed_oids) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    let mut obj_buf = Scratch::new_in(alloc);
    let count = packed_oids.len().checked_add(extra_objects.len())
        .filter(|&n| n.widen_to::<u64>() <= u64::from(MAX_ROWS))
        .ok_or_else(|| io::Error::other("combined object count exceeds index limit"))?;
    let mut all_objects = LinearGuard::new(
        with alloc = alloc { CapVec::with_capacity(count) },
        move |v| v.drop_with(alloc),
    );
    for oid in &packed_oids {
        if let Some(kind) = (with alloc = alloc { builder.store().read_object_into(oid, &mut obj_buf) })
            .map_err(|e| io::Error::other(format!("{e}")))?
        {
            with alloc = alloc { all_objects.push((*oid, kind, obj_buf.as_slice().to_vec())); }
        }
    }
    with alloc = alloc { all_objects.extend_from_iter(extra_objects); }
    all_objects.as_mut_slice().sort_by_key(|row| row.0);
    // Stable order keeps the packed object first when a loose copy also exists.
    let mut previous = None;
    all_objects.retain_mut(|row| previous.replace(row.0) != Some(row.0));

    // 4. Parallel Zstd compression + BGOB record encoding across all cores (byte-for-byte
    // deterministic because chunks are concatenated in sorted OID order!).
    let mut slab_bytes = Scratch::new_in(alloc);
    write_slab_header(&mut slab_bytes)
        .map_err(|e| io::Error::other(format!("write slab header: {e}")))?;
    let mut index_entries = Scratch::with_capacity_in(all_objects.len(), alloc);
    let mut raw_object_bytes = 0u64;
    let mut stored_slab_bytes = 0u64;

    if !all_objects.is_empty() {
        let chunk_sz = blaze_core::chunks_for(all_objects.len(), workers);
        let chunks = all_objects.as_slice().chunks(chunk_sz);

        struct ChunkOut {
            bytes: Vec<u8>,
            entries: Vec<(Oid, u64, u32)>,
            raw_sum: u64,
            stored_sum: u64,
        }

        let mut chunk_results = LinearGuard::new(
            with alloc = alloc { CapVec::with_capacity(chunks.len()) },
            move |v| v.drop_with(alloc),
        );
        thread::scope(|s| {
            let mut handles = LinearGuard::new(
                with alloc = alloc { CapVec::with_capacity(chunks.len()) },
                move |v| v.drop_with(alloc),
            );
            for chunk in chunks {
                let handle = thread::Builder::new().spawn_scoped(s, move || -> Result<ChunkOut, GitError> {
                    let erased = Erased::new(Global);
                    let w_alloc = erased.handle();
                    let mut buf = Scratch::new_in(w_alloc);
                    let mut entries = Vec::with_capacity(chunk.len());
                    let mut raw_sum = 0u64;
                    let mut stored_sum = 0u64;
                    for (oid, kind, body) in chunk {
                        let rel_off = buf.len().widen_to::<u64>();
                        let rec = encode_slab_record_with_oid(
                            *oid,
                            *kind,
                            body,
                            compression,
                            &mut buf,
                        )?;
                        raw_sum = raw_sum.saturating_add(u64::from(rec.raw_len));
                        stored_sum = stored_sum.saturating_add(u64::from(rec.stored_len));
                        entries.push((*oid, rel_off, rec.raw_len));
                    }
                    Ok(ChunkOut { bytes: buf.as_slice().to_vec(), entries, raw_sum, stored_sum })
                });
                with alloc = alloc { handles.push(handle); }
            }
            handles.as_mut_slice().reverse();
            while let Some(handle) = handles.pop() {
                let result = handle.and_then(|h| {
                    h.join().map_err(|payload| crate::worker_panic("zstd slab worker panicked", payload))?
                        .map_err(|e| io::Error::other(format!("slab encode: {e}")))
                });
                with alloc = alloc { chunk_results.push(result); }
            }
        });

        chunk_results.as_mut_slice().reverse();
        while let Some(res) = chunk_results.pop() {
            let c = res?;
            let base_off = slab_bytes.len().widen_to::<u64>();
            with alloc = alloc { slab_bytes.extend_from_slice(&c.bytes); }
            raw_object_bytes = raw_object_bytes.saturating_add(c.raw_sum);
            stored_slab_bytes = stored_slab_bytes.saturating_add(c.stored_sum);
            for (oid, rel_off, raw_len) in c.entries {
                index_entries.push_in(SlabIndexEntry {
                    oid,
                    slab_id: 0,
                    offset: base_off + rel_off,
                    raw_len,
                });
            }
        }
    }

    let mut index_bytes = Scratch::new_in(alloc);
    let unique_objects_out = encode_slab_index(&index_entries, &mut index_bytes)
        .map_err(|e| io::Error::other(format!("{e}")))?;

    // Build CGPH commit-graph directly from commits in `all_objects` (no extra store copy!).
    let mut cg_commits = Scratch::new_in(alloc);
    for (oid, kind, body) in all_objects.as_slice() {
        if *kind != ObjectKind::Commit {
            continue;
        }
        let parsed = git_store::Commit::parse(body)
            .map_err(|(at, why)| BgitError::CommitParse { oid: *oid, at, why })?;
        let mut parents = Scratch::new_in(alloc);
        for p in parsed.parents() {
            parents.push_in(p);
        }
        cg_commits.push_in(blaze_git::slab::GraphCommitInput {
            oid: *oid,
            tree: parsed.tree,
            commit_time: u64::try_from(parsed.committed).unwrap_or(0),
            parents,
        });
    }
    let mut commit_graph_bytes = Scratch::new_in(alloc);
    let commits_in_graph =
        blaze_git::slab::encode_commit_graph(&cg_commits, &mut commit_graph_bytes)
            .map_err(|e| io::Error::other(format!("{e}")))?;

    // Write slab + index + graph first, then open read-only view to peel any annotated tags into BGRF!
    let staging = NewStore::stage(repo_root.join(".bgit"))?;
    let bgit_dir = &staging.path;
    let index = ObjectIndex::parse(&index_bytes, alloc)?;
    ensure_directory(&bgit_dir.join("objects"))?;
    let slab_path = bgit_dir.join("objects").join("slab-0000.bgob");
    let idx_path = bgit_dir.join("objects").join("index.bgix");
    publish_file(&slab_path, &slab_bytes, Publication::ImmutableSlab)?;
    write_file_atomic(&idx_path, &index_bytes)?;
    write_file_atomic(&bgit_dir.join("graph.bggp"), &commit_graph_bytes)?;

    let mapped_slab = map_readonly(&slab_path)?;
    let slabs_slice = [(0u16, mapped_slab)];
    let view = MappedSlabView { slabs: &slabs_slice, index: Some(index.rows.as_slice()) };

    let head = builder
        .store()
        .read_head(alloc)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    let mut refs = Scratch::new_in(alloc);
    with alloc = alloc { builder.store().list_refs_into("", &mut refs) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    validate_imported_refs(builder.store(), &view, &mut refs, alloc)?;
    let refs_out = u32::try_from(refs.len()).map_err(io::Error::other)?;
    let mut reftable_bytes = Scratch::new_in(alloc);
    encode_reftable(head.as_ref(), &refs, &mut reftable_bytes)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    write_file_atomic(&bgit_dir.join("refs.bgref"), &reftable_bytes)?;
    staging.publish(b"BGIT0001\n")?;

    // Ensure `.bgit/` is excluded in `.git/info/exclude` (local-only, never touches `.gitignore`)
    // so `git status` and shell prompts stay clean after infecting a `.git` repository.
    ensure_bgit_excluded_in_git(&git_dir)?;
    // Install lightweight `.git/hooks/reference-transaction` hook so plain `git merge`/`git pull`
    // automatically updates tracking worktrees and deletes merged worktrees (no-op if no worktrees).
    crate::worktree_driver::install_git_worktree_hooks(repo_root)?;

    Ok(InfectStats {
        loose_objects_in: loose_count,
        packfiles_in,
        packed_objects_in,
        unique_objects_out,
        commits_in_graph,
        refs_out,
        raw_object_bytes,
        stored_slab_bytes,
    })
}

/// Fast O(delta) incremental refresh of an existing `.bgit` store from `.git` when `.git` refs or
/// objects have advanced (e.g. after running plain `git commit`, `git fetch`, or `git branch`).
///
/// Unlike [`infect_repo_on_disk`], this skips all historical packfiles and loose-object fanout
/// directories older than `.bgit/refs.bgref` (with a 2s mtime safety window), appends only newly
/// created objects as a tiny delta slab, and rewrites `.bgit/refs.bgref` in `BGRF` v2 format in
/// milliseconds even on 11+ GiB monorepos!
pub(crate) fn refresh_bgit_incremental_on_disk<'a>(
    repo_root: &Path,
    all_packs: bool,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let git_dir = locate_git_dir(repo_root)?;
    // No `.git` at `repo_root` means a bare repository: its git dir is its common dir.
    let common_dir = resolve_common_git_dir(repo_root)?.unwrap_or_else(|| git_dir.clone());
    let bgit_dir = repo_root.join(".bgit");
    let bgref_path = bgit_dir.join("refs.bgref");
    let cutoff = if all_packs {
        None
    } else {
        fs::metadata(&bgref_path)?.modified()?.checked_sub(std::time::Duration::from_secs(2))
    };

    let mut store = BgitDiskStore::open(repo_root, alloc)?;
    let mut added_objects = false;

    // 1. Ingest only newly written packfiles (`mtime >= cutoff`).
    let pack_dir = common_dir.join("objects").join("pack");
    check_dir(&pack_dir).map_err(io::Error::other)?;
    if pack_dir.try_exists()? {
        for entry in fs::read_dir(&pack_dir)? {
            let entry = entry?;
            let p = entry.path();
            if p.extension().map_or(true, |e| e != "pack") {
                continue;
            }
            if let Some(cut) = cutoff {
                if entry.metadata()?.modified()? < cut {
                    continue;
                }
            }
            let mapped = map_readonly(&p)?;
            let mut tmp = InfectBuilder::new(PackLimits::SHIPPED, alloc);
            tmp.feed_packfile(mapped.bytes())
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", p.display())))?;
            let mut oids = Scratch::new_in(alloc);
            with alloc = alloc { tmp.store().list_oids_into(&mut oids) }
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut buf = Scratch::new_in(alloc);
            for oid in &oids {
                if store.has_object(oid) {
                    continue;
                }
                if let Some(kind) = (with alloc = alloc { tmp.store().read_object_into(oid, &mut buf) })
                    .map_err(|e| io::Error::other(format!("{e}")))?
                {
                    store
                        .write_object(kind, &buf)
                        .map_err(|e| io::Error::other(format!("{e}")))?;
                    added_objects = true;
                }
            }
        }
    }

    // 2. Content-addressed exact delta over loose objects: `readdir` all 256 fanout dirs and
    //    only inflate objects missing from `index.bgix` (`!store.has_object(&oid)`). Never relies
    //    on parent-dir mtimes (which `git` does not bump when freshening an existing loose object!).
    let objects_dir = common_dir.join("objects");
    check_dir(&objects_dir).map_err(io::Error::other)?;
    if objects_dir.try_exists()? {
        let mut whole = OwnVec::new_in(alloc);
        for fan in fs::read_dir(&objects_dir)? {
            let fan = fan?;
            let fan_name = fan.file_name();
            let fan_str = fan_name.to_string_lossy();
            if fan_str.len() != 2 || !fan_str.bytes().all(|b| b.is_ascii_hexdigit()) {
                continue;
            }
            if !fan.file_type()?.is_dir() {
                continue;
            }
            for obj in fs::read_dir(fan.path())? {
                let obj = obj?;
                let rest = obj.file_name();
                let rest_str = rest.to_string_lossy();
                if rest_str.len() != 38 {
                    continue;
                }
                let full_hex = format!("{fan_str}{rest_str}");
                let Some(oid) = Oid::parse_hex(full_hex.as_bytes()) else {
                    continue;
                };
                if store.has_object(&oid) {
                    continue;
                }
                let compressed = read_bounded(&obj.path(), 513 << 20)?;
                whole.clear();
                let (kind, body_start) = git_store::loose(
                    &compressed,
                    &oid,
                    PackLimits::SHIPPED.most_object,
                    alloc,
                    &mut whole,
                )
                .map_err(|(at, why)| io::Error::from(BgitError::LooseParse { oid, at, why }))?;
                let body = whole.as_slice().get(body_start..).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, format!("invalid body offset for {oid}"))
                })?;
                store
                    .write_object(kind, body)
                    .map_err(|e| io::Error::other(format!("{e}")))?;
                added_objects = true;
            }
        }
    }

    if added_objects {
        store.flush()?;
    }

    // 3. Re-read HEAD, packed-refs, and loose refs -> write fresh `BGRF` v2 `refs.bgref`!
    let mut ref_builder = InfectBuilder::new(PackLimits::SHIPPED, alloc);
    let head_path = git_dir.join("HEAD");
    {
        let head_bytes = read_bounded(&head_path, 64 << 10)?;
        ref_builder
            .feed_head(&head_bytes)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("HEAD: {e}")))?;
    }
    let packed_refs_path = common_dir.join("packed-refs");
    if packed_refs_path.try_exists()? {
        let pr_bytes = read_bounded(&packed_refs_path, 128 << 20)?;
        ref_builder
            .feed_packed_refs(&pr_bytes)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("packed-refs: {e}")))?;
    }
    let refs_dir = common_dir.join("refs");
    if refs_dir.try_exists()? {
        walk_loose_refs(&refs_dir, "refs", &mut ref_builder, alloc)?;
    }
    if git_dir != common_dir {
        let wt_refs_dir = git_dir.join("refs");
        if wt_refs_dir.try_exists()? {
            walk_loose_refs(&wt_refs_dir, "refs", &mut ref_builder, alloc)?;
        }
    }

    let head = ref_builder
        .store()
        .read_head(alloc)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    let mut refs = Scratch::new_in(alloc);
    with alloc = alloc { ref_builder.store().list_refs_into("", &mut refs) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    validate_imported_refs(ref_builder.store(), &store, &mut refs, alloc)?;

    let mut reftable_bytes = Scratch::new_in(alloc);
    encode_reftable(head.as_ref(), &refs, &mut reftable_bytes)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    write_file_atomic(&bgref_path, &reftable_bytes)?;
    Ok(())
}

fn ensure_bgit_excluded_in_git(git_dir: &Path) -> io::Result<()> {
    let info_dir = git_dir.join("info");
    let exclude_path = info_dir.join("exclude");
    let existing = match read_bounded_text(&exclude_path, 16 << 20) {
        Ok(text) => text,
        Err(e) if e.kind() == io::ErrorKind::NotFound => String::new(),
        Err(e) => return Err(e),
    };
    let already = existing
        .lines()
        .map(str::trim)
        .any(|l| l == ".bgit" || l == ".bgit/" || l == "/.bgit" || l == "/.bgit/");
    if already {
        return Ok(());
    }
    let mut updated = existing;
    if !updated.is_empty() && !updated.ends_with('\n') {
        updated.push('\n');
    }
    updated.push_str(".bgit/\n");
    write_file_atomic(&exclude_path, updated.as_bytes())
}

fn walk_loose_refs<'a>(dir: &Path, prefix: &str, builder: &mut InfectBuilder<'a>, alloc: Alloc<'a>) -> io::Result<()> {
    check_dir(dir).map_err(io::Error::other)?;
    let mut stack = Scratch::new_in(alloc);
    stack.push_in((dir.to_path_buf(), prefix.to_owned(), fs::read_dir(dir)?));
    while let Some((dir, prefix, entries)) = stack.last_mut() {
        let Some(entry) = entries.next() else {
            stack.pop();
            continue;
        };
        let entry = entry?;
        let name = entry.file_name();
        let name_str = name.to_str().ok_or_else(|| io::Error::new(
            io::ErrorKind::InvalidData, format!("non-UTF-8 ref under {}", dir.display()),
        ))?;
        if name_str.ends_with(".lock") || name_str.starts_with(".bgit-") {
            continue;
        }
        let full_ref = format!("{prefix}/{name_str}");
        let ft = entry.file_type()?;
        if ft.is_dir() {
            let path = entry.path();
            let children = fs::read_dir(&path)?;
            stack.push_in((path, full_ref, children));
        } else if ft.is_file() {
            if !valid_ref_name(&full_ref) {
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!("invalid ref {full_ref:?}")));
            }
            let bytes = read_bounded(&entry.path(), 64 << 10)?;
            builder
                .feed_loose_ref(&full_ref, &bytes)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{full_ref}: {e}")))?;
        }
    }
    Ok(())
}

/// Exports a `.bgit` store cleanly back into a standard Git directory (`pack` + `idx` + `HEAD` +
/// `packed-refs` + `commit-graph`), encoding the PACK v2 stream **in parallel across all cores**!
pub(crate) fn disinfect_repo_on_disk<'a>(
    repo_root: &Path,
    out_git_dir: &Path,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let store = BgitDiskStore::open(repo_root, alloc)?;
    let mut oids = Scratch::new_in(alloc);
    with alloc = alloc { store.list_oids_into(&mut oids) }
        .map_err(|e| io::Error::other(format!("{e}")))?;

    let mut pack_bytes = Scratch::new_in(alloc);
    let written = store.write_pack_parallel(&oids, PackWriteOpts::FAST, &mut pack_bytes)?;
    let mut idx_bytes = Scratch::new_in(alloc);
    write_pack_index_v2(&pack_bytes, &written, &mut idx_bytes)
        .map_err(|e| io::Error::other(format!("pack idx: {e}")))?;

    let mut head_bytes = String::new();
    match store.read_head(alloc).map_err(|e| io::Error::other(format!("{e}")))? {
        Some(RefTarget::Symbolic(sym)) => {
            head_bytes.push_str("ref: ");
            head_bytes.push_str(sym.as_str());
            head_bytes.push('\n');
        }
        Some(RefTarget::Direct(oid)) => {
            let hex = oid.hex();
            head_bytes.push_str(core::str::from_utf8(&hex).map_err(io::Error::other)?);
            head_bytes.push('\n');
        }
        None => head_bytes.push_str("ref: refs/heads/main\n"),
    }

    let mut refs = Scratch::new_in(alloc);
    with alloc = alloc { store.list_refs_into("", &mut refs) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    let mut packed_refs_bytes = String::from("# pack-refs with: peeled fully-peeled sorted \n");
    for r in &refs {
        let oid = match &r.target {
            RefTarget::Direct(o) => Some(*o),
            RefTarget::Symbolic(_) => store.resolve_ref(r.name.as_str()).map_err(|e| io::Error::other(format!("{e}")))?,
        };
        if let Some(oid) = oid {
            let hex = oid.hex();
            packed_refs_bytes.push_str(core::str::from_utf8(&hex).map_err(io::Error::other)?);
            packed_refs_bytes.push(' ');
            packed_refs_bytes.push_str(r.name.as_str());
            packed_refs_bytes.push('\n');
            if let Some(peeled) = r.peeled {
                let phex = peeled.hex();
                packed_refs_bytes.push('^');
                packed_refs_bytes.push_str(core::str::from_utf8(&phex).map_err(io::Error::other)?);
                packed_refs_bytes.push('\n');
            }
        }
    }

    ensure_directory(&out_git_dir.join("objects/pack"))?;
    ensure_directory(&out_git_dir.join("objects/info"))?;
    ensure_directory(&out_git_dir.join("refs/heads"))?;
    ensure_directory(&out_git_dir.join("refs/tags"))?;

    let trailer = pack_bytes.len().checked_sub(20)
        .and_then(|start| pack_bytes.as_slice().get(start..))
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing pack checksum"))?;
    let pack_sha = Oid(trailer.try_into().map_err(io::Error::other)?);
    let pack_hex = pack_sha.hex();
    let hex_str = core::str::from_utf8(&pack_hex).map_err(io::Error::other)?;

    write_file_atomic(
        &out_git_dir.join("objects").join("pack").join(format!("pack-{hex_str}.pack")),
        &pack_bytes,
    )?;
    write_file_atomic(
        &out_git_dir.join("objects").join("pack").join(format!("pack-{hex_str}.idx")),
        &idx_bytes,
    )?;
    write_file_atomic(&out_git_dir.join("packed-refs"), packed_refs_bytes.as_bytes())?;
    write_file_atomic(&out_git_dir.join("HEAD"), head_bytes.as_bytes())?;
    if let Some(cg) = store.graph.as_ref().filter(|cg| !cg.bytes().is_empty()) {
        write_file_atomic(&out_git_dir.join("objects").join("info").join("commit-graph"), cg.bytes())?;
    }
    let config = b"[core]\n\trepositoryformatversion = 0\n\tfilemode = true\n\tbare = true\n";
    write_file_atomic(&out_git_dir.join("config"), config)?;
    Ok(())
}

fn valid_component(name: &str) -> bool {
    !name.contains('/') && valid_path(name.as_bytes())
}

pub(crate) fn validate_worktree_path(rel: &str) -> io::Result<()> {
    if !crate::valid_stored_path(rel.as_bytes()) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid worktree path {rel:?}")));
    }
    Ok(())
}

pub(crate) fn worktree_target(root: &Path, rel: &str) -> io::Result<PathBuf> {
    validate_worktree_path(rel)?;
    let path = root.join(rel);
    let parent = path.parent().ok_or_else(|| io::Error::other("missing worktree parent"))?;
    check_dir(parent).map_err(io::Error::other)?;
    Ok(path)
}

pub(crate) fn valid_ref_name(name: &str) -> bool {
    name.starts_with("refs/") && valid_path(name.as_bytes()) && blaze_git::refs::ref_name_safe(name)
}

/// All checkout and diff paths must agree on which tree names can be represented.
pub(crate) fn tree_entry_name(tree: Oid, bytes: &[u8]) -> io::Result<&str> {
    let name = core::str::from_utf8(bytes).map_err(|source| {
        BgitError::NonUtf8TreeEntry { tree, name: Box::from(bytes) }.with_utf8_source(source)
    })?;
    if !valid_component(name) {
        return Err(BgitError::UnsafeTreeEntry { tree, name: name.to_owned() }.into());
    }
    Ok(name)
}

/// Open a published store or import a Git repository.
pub(crate) fn open_or_infect<'a>(repo_root: &Path, alloc: Alloc<'a>) -> io::Result<BgitDiskStore<'a>> {
    if !bgit_dir_for(repo_root).join("VERSION").try_exists()? {
        infect_repo_on_disk(repo_root, SlabCompression::AutoZstd, alloc)?;
    }
    BgitDiskStore::open(repo_root, alloc)
}

// ---------------------------------------------------------------------------
// Virtual-First `BGIT0002` Dual-Hash VFS Store (`BGOB` v2 + `BGIX` v2 + `BGWL` v1 + `BGWS` v1)
// ---------------------------------------------------------------------------

/// Resolves the Virtual-First `.bgit` database directory containing `vfs.bgws`, walking upward
/// from `start` if needed (recognizes both standalone `<repo>.bgit/` and co-located `<dir>/.bgit/`).
pub(crate) fn locate_vfs_bgit_dir(start: &Path) -> io::Result<Option<PathBuf>> {
    check_dir(start).map_err(io::Error::other)?;
    let mut cur = fs::canonicalize(start)?;
    for _ in 0..64 {
        let nested = cur.join(".bgit");
        for dir in [cur.as_path(), nested.as_path()] {
            let state = dir.join("vfs.bgws");
            check_file(&state).map_err(io::Error::other)?;
            if state.try_exists()? {
                return Ok(Some(dir.to_path_buf()));
            }
        }
        if !cur.pop() {
            return Ok(None);
        }
    }
    Err(io::Error::other("VFS database search exceeds 64 directories"))
}

/// Decode once per mapping. Reattaching a detached proof hashes the entire mapping,
/// so keep the verified dense rows and a SHA-1 permutation for point lookups.
struct VfsIndex<'a> {
    mapping: Mapping,
    rows: Scratch<'a, DualIndexRow>,
    by_sha1: Scratch<'a, usize>,
}

impl<'a> VfsIndex<'a> {
    fn open(path: &Path, alloc: Alloc<'a>) -> io::Result<Self> {
        let mapping = map_readonly(path)?;
        let index = DualIndex::parse(mapping.bytes(), MAX_ROWS)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", path.display())))?;
        let count = usize::try_from(index.len()).map_err(io::Error::other)?;
        // DualIndex::parse requires the B3 keys to be strictly sorted in dense row order.
        let mut rows = Scratch::new_in(alloc);
        with alloc = alloc { rows.try_reserve_exact(count) }.map_err(io::Error::other)?;
        for i in 0..index.len() {
            rows.push_in(index.row(i));
        }
        let mut by_sha1 = Scratch::new_in(alloc);
        with alloc = alloc { by_sha1.try_reserve_exact(count) }.map_err(io::Error::other)?;
        with alloc = alloc { by_sha1.extend_from_iter(0..count); }
        by_sha1.sort_unstable_by_key(|&i| rows.get(i).map(|row| row.id.sha1));
        Ok(Self { mapping, rows, by_sha1 })
    }

    fn lookup_b3(&self, id: &B3Id) -> Option<DualIndexRow> {
        match self.rows.binary_search_by_key(id, |row| row.id.b3) {
            Ok(i) => self.rows.get(i).copied(),
            Err(_) => None,
        }
    }

    fn lookup_sha1(&self, oid: &Oid) -> Option<DualIndexRow> {
        match self.by_sha1.binary_search_by_key(&Some(*oid), |&i| self.rows.get(i).map(|row| row.id.sha1)) {
            Ok(i) => self.rows.get(*self.by_sha1.get(i)?).copied(),
            Err(_) => None,
        }
    }
}

/// Persistent Virtual-First `.bgit` (`BGIT0002`) dual-hash CAS + atomic `BGWS` v1 workspace store.
///
/// - Reads mmap'd `BGOB` v2 slabs via an owned `BGIX` v2 lookup table and reads the
///   committed `BGWL` v1 WAL prefix (`..wal_valid_len`).
/// - Appends new objects in O(1) directly to `objects/wal.bgwl` (zero `index.bgix` rewrite per
///   edit), syncs WAL before atomically flipping `vfs.bgws`, and auto-compacts when WAL exceeds
///   16 MiB or 4,096 records.
pub(crate) struct BgitVfsDiskStore<'a> {
    pub(crate) bgit_dir: PathBuf,
    alloc: Alloc<'a>,
    slabs: Scratch<'a, (u16, Mapping)>,
    index: Option<VfsIndex<'a>>,
    wal_buf: Scratch<'a, u8>,
    wal_by_b3: Map<B3Id, WalEntry, BuildKeyHasher, Alloc<'a>>,
    wal_by_sha1: Map<Oid, B3Id, BuildKeyHasher, Alloc<'a>>,
    wal_record_count: u32,
    wal_dirty: bool,
    pub(crate) superblock: WorkspaceSuperblock<'a>,
    refs_store: MemStore<'a>,
    refs_dirty: bool,
    compression: SlabCompression,
}

impl<'a> BgitVfsDiskStore<'a> {
    /// Initializes a brand-new Virtual-First `BGIT0002` VFS database at `target` (either a
    /// standalone `<name>.bgit` directory or `<target>/.bgit`).
    pub(crate) fn init(target: &Path, alloc: Alloc<'a>) -> io::Result<BgitVfsDiskStore<'a>> {
        Self::init_with(target, alloc, |_| Ok(()))
    }

    pub(crate) fn init_with(
        target: &Path,
        alloc: Alloc<'a>,
        populate: impl FnOnce(&mut Self) -> io::Result<()>,
    ) -> io::Result<Self> {
        let bgit_dir = if target
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n == ".bgit" || n.ends_with(".bgit"))
        {
            target.to_path_buf()
        } else {
            target.join(".bgit")
        };
        let staging = NewStore::stage(bgit_dir)?;
        let bgit_dir = staging.path.clone();
        ensure_directory(&bgit_dir.join("objects"))?;
        ensure_directory(&bgit_dir.join("workspaces"))?;

        let mut wal_buf = Scratch::new_in(alloc);
        write_wal_header(0, &mut wal_buf)
            .map_err(|e| io::Error::other(format!("write WAL header: {e}")))?;

        let mut refs_store = MemStore::new(alloc);
        refs_store
            .write_head(&RefTarget::Symbolic(Text::from_str_in("refs/heads/main", alloc)))
            .map_err(|e| io::Error::other(format!("{e}")))?;

        let superblock = WorkspaceSuperblock::empty("refs/heads/main", WAL_HEADER_LEN.widen_to::<u64>(), alloc);
        let mut store = BgitVfsDiskStore {
            bgit_dir,
            alloc,
            slabs: Scratch::new_in(alloc),
            index: None,
            wal_buf,
            wal_by_b3: Map::new(MapOpts {
                hasher: BuildKeyHasher::default(),
                alloc,
                capacity: Some(64),
            }),
            wal_by_sha1: Map::new(MapOpts {
                hasher: BuildKeyHasher::default(),
                alloc,
                capacity: Some(64),
            }),
            wal_record_count: 0,
            wal_dirty: true,
            superblock,
            refs_store,
            refs_dirty: true,
            compression: SlabCompression::AutoZstd,
        };

        // Seed canonical empty B3Tree into WAL so empty roots always resolve.
        let mut empty_tree_bytes = Scratch::new_in(alloc);
        let empty_id = with alloc = alloc { encode_b3_tree(&[], &mut empty_tree_bytes) }
            .map_err(|e| io::Error::other(format!("{e}")))?;
        store
            .write_raw_dual(empty_id, ObjectKind::Tree, &empty_tree_bytes)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        store.sync_and_commit_superblock()?;
        populate(&mut store)?;
        store.bgit_dir = staging.publish(b"BGIT0002\n")?;
        Ok(store)
    }

    /// Opens an existing Virtual-First `BGIT0002` VFS database, verifying `vfs.bgws` CRC-32 and
    /// recovering the exact committed `wal.bgwl[..wal_valid_len]` prefix (ignoring any torn tail!).
    pub(crate) fn open(start: &Path, alloc: Alloc<'a>) -> io::Result<BgitVfsDiskStore<'a>> {
        let bgit_dir = locate_vfs_bgit_dir(start)?.ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::NotFound,
                format!(
                    "no Virtual-First .bgit VFS database found at {} (run `bgit vfs init` or `bgit vfs import`)",
                    start.display()
                ),
            )
        })?;

        if read_bounded(&bgit_dir.join("VERSION"), 9)? != b"BGIT0002\n" {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "unsupported VFS store version"));
        }
        let ws_path = bgit_dir.join("vfs.bgws");
        let ws_bytes = read_bounded(&ws_path, MAX_WORKSPACE_BYTES).map_err(fs_err(FsOp::ReadStateFile, &ws_path))?;
        let superblock = WorkspaceSuperblock::decode(&ws_bytes, alloc).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidData, format!("vfs.bgws corrupt: {e}"))
        })?;

        let obj_dir = bgit_dir.join("objects");
        let mut slabs = Scratch::new_in(alloc);
        check_dir(&obj_dir).map_err(io::Error::other)?;
        if obj_dir.is_dir() {
            let mut slab_files = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
            for entry in fs::read_dir(&obj_dir)? {
                let entry = entry?;
                let name = entry.file_name();
                let name_str = name.to_string_lossy();
                if let Some(stem) = name_str.strip_prefix("slab-").and_then(|s| s.strip_suffix(".bgob")) {
                    if let Ok(id) = stem.parse::<u16>() {
                        with alloc = alloc { slab_files.push((id, entry.path())); }
                    }
                }
            }
            slab_files.as_mut_slice().sort_by_key(|(id, _)| *id);
            for (id, path) in slab_files.as_slice() {
                let mapped = map_readonly(path)?;
                SlabV2Reader::parse(mapped.bytes())
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", path.display())))?;
                slabs.push_in((*id, mapped));
            }
        }

        let idx_path = obj_dir.join("index.bgix");
        let index = if idx_path.try_exists()? {
            Some(VfsIndex::open(&idx_path, alloc)?)
        } else {
            None
        };

        let wal_path = obj_dir.join("wal.bgwl");
        if superblock.wal_valid_len > MAX_WAL_BYTES.widen_to::<u64>() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "WAL exceeds byte limit"));
        }
        // Map the file so uncommitted bytes after the watermark never enter the heap.
        let raw_wal = map_readonly(&wal_path).map_err(fs_err(FsOp::ReadStateFile, &wal_path))?;
        let wal_reader = WalReader::parse(raw_wal.bytes(), superblock.wal_valid_len).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidData, format!("wal.bgwl recovery failed: {e}"))
        })?;
        let mut wal_entries = Scratch::new_in(alloc);
        wal_reader.scan_records(&mut wal_entries).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidData, format!("wal.bgwl CRC/record error: {e}"))
        })?;

        if wal_entries.len().widen_to::<u64>() > u64::from(MAX_ROWS) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "WAL exceeds index limit"));
        }
        let wal_buf = Scratch::from_slice_in(wal_reader.committed_bytes(), alloc);
        let mut wal_by_b3 = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc,
            capacity: Some(wal_entries.len().max(16)),
        });
        let mut wal_by_sha1 = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc,
            capacity: Some(wal_entries.len().max(16)),
        });
        let wal_record_count = u32::try_from(wal_entries.len())
            .map_err(|cause| crate::error::with_cause(
                io::Error::new(io::ErrorKind::InvalidData, "too many WAL records"), cause,
            ))?;
        for &e in wal_entries.iter() {
            wal_by_b3.insert(e.id.b3, e);
            wal_by_sha1.insert(e.id.sha1, e.id.b3);
        }

        let refs_store = load_refs(&bgit_dir, alloc)?;

        Ok(BgitVfsDiskStore {
            bgit_dir,
            alloc,
            slabs,
            index,
            wal_buf,
            wal_by_b3,
            wal_by_sha1,
            wal_record_count,
            wal_dirty: raw_wal.bytes().len().widen_to::<u64>() != superblock.wal_valid_len,
            superblock,
            refs_store,
            refs_dirty: false,
            compression: SlabCompression::AutoZstd,
        })
    }

    fn persist_wal(&mut self) -> io::Result<()> {
        if self.wal_dirty {
            if self.wal_buf.len() > MAX_WAL_BYTES {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "WAL exceeds byte limit"));
            }
            // A crash before the superblock flip must preserve its entire previous prefix.
            let wal_path = self.bgit_dir.join("objects").join("wal.bgwl");
            write_file_atomic(&wal_path, self.wal_buf.as_slice())?;
            self.wal_dirty = false;
        }
        Ok(())
    }

    /// Strict crash-safe durability protocol:
    /// 1. Write & `sync_all` `objects/wal.bgwl` BEFORE flipping `vfs.bgws`.
    /// 2. Atomically persist `vfs.bgws` (`temp + sync_all + rename`).
    /// 3. Atomically persist `refs.bgref` if refs changed.
    /// 4. Auto-compact WAL into `BGOB` v2 + `BGIX` v2 if WAL exceeds its bounded cap.
    pub(crate) fn sync_and_commit_superblock(&mut self) -> io::Result<()> {
        self.persist_wal()?;

        self.superblock.generation = self.superblock.generation.saturating_add(1);
        self.superblock.wal_valid_len = self.wal_buf.len().widen_to::<u64>();
        let mut ws_enc = Scratch::new_in(self.alloc);
        self.superblock
            .encode(&mut ws_enc)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        write_file_atomic(&self.bgit_dir.join("vfs.bgws"), ws_enc.as_slice())?;

        if self.refs_dirty {
            let head = self
                .refs_store
                .read_head(self.alloc)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut refs = Scratch::new_in(self.alloc);
            with alloc = self.alloc { self.refs_store.list_refs_into("", &mut refs) }
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut rt_out = Scratch::new_in(self.alloc);
            encode_reftable(head.as_ref(), &refs, &mut rt_out)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            write_file_atomic(&self.bgit_dir.join("refs.bgref"), rt_out.as_slice())?;
            self.refs_dirty = false;
        }

        if self.wal_buf.len().widen_to::<u64>() >= WAL_COMPACT_MAX_BYTES
            || self.wal_record_count >= WAL_COMPACT_MAX_RECORDS
        {
            self.compact()?;
        }
        Ok(())
    }

    /// Compacts committed `objects/wal.bgwl` records into a new immutable `BGOB` v2 slab +
    /// merged `BGIX` v2 dual-key index + fresh empty `wal.bgwl`, updating `vfs.bgws` atomically.
    pub(crate) fn compact(&mut self) -> io::Result<(u32, u32)> {
        if self.wal_record_count == 0 && !self.wal_dirty {
            let total = u32::try_from(self.index.as_ref().map_or(0, |i| i.rows.len()))
                .map_err(io::Error::other)?;
            return Ok((0, total));
        }
        let next_slab_id = next_slab_id(&self.slabs)?;
        let existing_idx = self.index.as_ref()
            .map(|idx| DualIndex::parse(idx.mapping.bytes(), MAX_ROWS))
            .transpose()
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("index.bgix: {e}")))?;
        let wal_reader = WalReader::parse(self.wal_buf.as_slice(), self.wal_buf.len().widen_to::<u64>())
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
        let compacted = compact_wal_to_slab_v2(existing_idx, wal_reader, next_slab_id, self.alloc)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        DualIndex::parse(compacted.index_bytes.as_slice(), MAX_ROWS)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("compacted index: {e}")))?;

        let obj_dir = self.bgit_dir.join("objects");
        if compacted.objects_compacted > 0 {
            let slab_path = obj_dir.join(format!("slab-{next_slab_id:04}.bgob"));
            publish_file(&slab_path, compacted.slab_bytes.as_slice(), Publication::ImmutableSlab)?;
            let mapped_slab = map_readonly(&slab_path)?;
            self.slabs.push_in((next_slab_id, mapped_slab));
        }

        let idx_path = obj_dir.join("index.bgix");
        write_file_atomic(&idx_path, compacted.index_bytes.as_slice())?;
        self.index = Some(VfsIndex::open(&idx_path, self.alloc)?);

        // A header-only prefix is readable from either WAL. Publish that length
        // after the index is durable, before discarding the old WAL records.
        let mut next = self.superblock.clone_in(self.alloc);
        next.wal_valid_len = WAL_HEADER_LEN.widen_to::<u64>();
        next.generation = next.generation.saturating_add(1);
        let mut ws_enc = Scratch::new_in(self.alloc);
        next
            .encode(&mut ws_enc)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        write_file_atomic(&self.bgit_dir.join("vfs.bgws"), ws_enc.as_slice())?;
        self.superblock = next;
        self.wal_buf = compacted.fresh_wal_bytes;
        self.wal_by_b3.clear();
        self.wal_by_sha1.clear();
        self.wal_record_count = 0;
        self.wal_dirty = true;
        self.persist_wal()?;

        Ok((compacted.objects_compacted, compacted.total_indexed))
    }

    /// Updates a direct ref (e.g. `refs/heads/main`) and optionally `HEAD` in the VFS reftable.
    pub(crate) fn set_branch_ref(&mut self, full_ref: &str, commit_sha1: Oid, set_head: bool) -> io::Result<()> {
        if !valid_ref_name(full_ref) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid ref {full_ref:?}")));
        }
        self.refs_store
            .set_ref(full_ref, RefTarget::Direct(commit_sha1))
            .map_err(|e| io::Error::other(format!("{e}")))?;
        if set_head {
            self.refs_store
                .write_head(&RefTarget::Symbolic(Text::from_str_in(full_ref, self.alloc)))
                .map_err(|e| io::Error::other(format!("{e}")))?;
        }
        self.refs_dirty = true;
        Ok(())
    }

    pub(crate) fn resolve_ref_sha1(&self, name: &str) -> io::Result<Option<Oid>> {
        self.refs_store
            .resolve_ref(name)
            .map_err(|e| io::Error::other(format!("{e}")))
    }

    pub(crate) fn tx_superblock_path(&self) -> PathBuf {
        self.bgit_dir.join("workspaces").join("tx.bgws")
    }

    pub(crate) fn read_tx_superblock(&self) -> io::Result<Option<WorkspaceSuperblock<'a>>> {
        let p = self.tx_superblock_path();
        let bytes = match read_bounded(&p, MAX_WORKSPACE_BYTES) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(fs_err(FsOp::ReadStateFile, &p)(e)),
        };
        let ws = WorkspaceSuperblock::decode(&bytes, self.alloc).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidData, format!("tx.bgws corrupt: {e}"))
        })?;
        Ok(Some(ws))
    }

    /// Syncs the WAL, publishes its committed length in the main workspace, then saves the transaction.
    pub(crate) fn save_tx_superblock(&mut self, tx_ws: &mut WorkspaceSuperblock<'a>) -> io::Result<()> {
        self.persist_wal()?;
        // Keep main superblock's wal_valid_len in sync so WAL objects written by the tx remain durable.
        self.superblock.wal_valid_len = self.wal_buf.len().widen_to::<u64>();
        let mut main_enc = Scratch::new_in(self.alloc);
        self.superblock
            .encode(&mut main_enc)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        write_file_atomic(&self.bgit_dir.join("vfs.bgws"), main_enc.as_slice())?;

        tx_ws.wal_valid_len = self.wal_buf.len().widen_to::<u64>();
        let mut tx_enc = Scratch::new_in(self.alloc);
        tx_ws
            .encode(&mut tx_enc)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        write_file_atomic(&self.tx_superblock_path(), tx_enc.as_slice())?;
        Ok(())
    }

    pub(crate) fn clear_tx_superblock(&self) -> io::Result<()> {
        remove_file_if_present(&self.tx_superblock_path(), FsOp::RemoveFile)?;
        sync_directory(&self.bgit_dir.join("workspaces"))
    }

    /// 2-pass streaming Git PACK v2/v3 ingest directly into this dual-hash VFS store.
    pub(crate) fn import_pack_bytes(&mut self, pack: &[u8]) -> io::Result<DualUnpackStats> {
        check_pack_size(pack.len().widen_to::<u64>())?;
        unpack_pack_into_dual_store(pack, self, PackLimits::SHIPPED, self.alloc)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))
    }

}

impl<'a> DualObjectStore<'a> for BgitVfsDiskStore<'a> {
    fn has_b3(&self, id: &B3Id) -> bool {
        self.b3_to_sha1(id).is_some()
    }

    fn has_sha1(&self, oid: &Oid) -> bool {
        self.sha1_to_b3(oid).is_some()
    }

    fn b3_to_sha1(&self, id: &B3Id) -> Option<Oid> {
        if let Some(e) = self.wal_by_b3.get(id) {
            return Some(e.id.sha1);
        }
        self.index.as_ref()
            .and_then(|idx| idx.lookup_b3(id))
            .map(|r| r.id.sha1)
    }

    fn sha1_to_b3(&self, oid: &Oid) -> Option<B3Id> {
        if let Some(&b3) = self.wal_by_sha1.get(oid) {
            return Some(b3);
        }
        self.index.as_ref()
            .and_then(|idx| idx.lookup_sha1(oid))
            .map(|r| r.id.b3)
    }

    fn read_b3_cap<'s>(
        &'s self,
        id: &B3Id,
        out: &mut CapVec<u8>,
    ) -> Result<Option<(ObjectKind, SlabPayload<'s>)>, GitError> using alloc: Alloc<'a> {
        let (rec, expected, raw_len, file, at) = if let Some(e) = self.wal_by_b3.get(id) {
            let wal = WalReader::parse(self.wal_buf.as_slice(), self.wal_buf.len().widen_to::<u64>())?;
            let rec = wal.read_at(e.offset, MAX_OBJECT_BYTES, alloc, out)?;
            (rec, e.id, e.raw_len, GitFile::Wal, e.offset)
        } else if let Some(row) = self.index.as_ref().and_then(|idx| idx.lookup_b3(id)) {
            let Some(slab_bytes) = find_slab(&self.slabs, row.slab_id).map(|m| m.bytes()) else {
                return Err(GitError {
                    file: GitFile::Slab,
                    at: row.offset,
                    kind: ErrorKind::Missing,
                });
            };
            let reader = SlabV2Reader::parse(slab_bytes)?;
            let rec = reader.read_at(row.offset, MAX_OBJECT_BYTES, alloc, out)?;
            (rec, row.id, row.raw_len, GitFile::Slab, row.offset)
        } else {
            return Ok(None);
        };
        // Both readers verify canonical B3 and Git SHA-1 before returning.
        if expected.b3 != *id || expected != rec.id || raw_len != rec.raw_len {
            return Err(GitError { file, at, kind: ErrorKind::ChecksumMismatch });
        }
        Ok(Some((rec.kind, rec.payload)))
    }

    fn blob_len_b3(&self, id: &B3Id) -> Option<u64> {
        if let Some(e) = self.wal_by_b3.get(id) {
            return Some(u64::from(e.raw_len));
        }
        self.index.as_ref()
            .and_then(|idx| idx.lookup_b3(id))
            .map(|r| u64::from(r.raw_len))
    }

    fn write_raw_dual(
        &mut self,
        id: DualId,
        kind: ObjectKind,
        canonical_body: &[u8],
    ) -> Result<(), GitError> {
        if canonical_body.len() > MAX_OBJECT_BYTES {
            return Err(GitError { file: GitFile::Wal, at: self.wal_buf.len().widen_to::<u64>(), kind: ErrorKind::BudgetExceeded });
        }
        if self.has_b3(&id.b3) {
            let mut prior = Scratch::new_in(self.alloc);
            let existing = with alloc = self.alloc { self.read_canonical_into(&id.b3, &mut prior) }?;
            if existing != Some(kind) || self.b3_to_sha1(&id.b3) != Some(id.sha1)
                || prior.as_slice() != canonical_body
            {
                return Err(GitError { file: GitFile::Wal, at: self.wal_buf.len().widen_to::<u64>(), kind: ErrorKind::ChecksumMismatch });
            }
            return Ok(());
        }
        if self.has_sha1(&id.sha1) {
            return Err(GitError { file: GitFile::Wal, at: self.wal_buf.len().widen_to::<u64>(), kind: ErrorKind::ChecksumMismatch });
        }
        let indexed = self.index.as_ref().map_or(0, |index| index.rows.len());
        if indexed.widen_to::<u64>() + u64::from(self.wal_record_count) >= u64::from(MAX_ROWS) {
            return Err(GitError { file: GitFile::Wal, at: self.wal_buf.len().widen_to::<u64>(), kind: ErrorKind::BudgetExceeded });
        }
        // append_wal_record verifies both IDs and checks the exact compressed,
        // padded record against MAX_WAL_BYTES before reserving or appending.
        let rec = append_wal_record(
            id,
            kind,
            canonical_body,
            self.compression,
            &mut self.wal_buf,
        )?;
        let entry = WalEntry {
            id,
            kind,
            offset: rec.offset,
            raw_len: rec.raw_len,
            record_len: rec.padded_len,
        };
        self.wal_by_b3.insert(id.b3, entry);
        self.wal_by_sha1.insert(id.sha1, id.b3);
        self.wal_record_count += 1;
        self.wal_dirty = true;
        Ok(())
    }

    fn list_dual_ids(&self, out: &mut CapVec<DualId>) -> Result<(), GitError> using alloc: Alloc<'a> {
        let start = out.len();
        if let Some(idx) = self.index.as_ref() {
            for row in &idx.rows {
                out.push(row.id);
            }
        }
        for e in self.wal_by_b3.values() {
            out.push(e.id);
        }
        sort_appended_ids(out, start)
    }
}

#[cfg(test)]
mod tests {
    use super::{Oid, delete_ref_in_git, fs, mirror_ref_to_git, tree_entry_name};
    use crate::error::{BgitError, FsOp, bgit_error};

    #[cfg(unix)]
    #[test]
    fn publication_replaces_only_the_named_file() {
        use std::os::unix::fs::{PermissionsExt, symlink};
        let root = std::env::temp_dir().join(format!("bgit-publish-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        defer { fs::remove_dir_all(&root).unwrap(); }
        let path = root.join("script.sh");
        let sibling = root.join("script.tmp.bgit");
        fs::write(&sibling, b"untouched").unwrap();
        fs::write(&path, b"old").unwrap();
        super::write_file_atomic_mode(&path, b"new", 0o755).unwrap();
        assert_eq!(fs::read(&path).unwrap(), b"new");
        assert_ne!(fs::metadata(&path).unwrap().permissions().mode() & 0o100, 0);
        assert_eq!(fs::read(&sibling).unwrap(), b"untouched");
        symlink(&root, root.join("link")).unwrap();
        assert!(super::worktree_target(&root, "link/child").is_err());
        for invalid in ["/abs", "C:/p", "a\\b", "a//b", ".GIT/x", "a/.bgit/y", "a/../x", "a\0b"] {
            assert!(super::worktree_target(&root, invalid).is_err());
        }
        for invalid in ["HEAD", "refs/heads/.x", "refs/x.lock", "refs/a..b", "refs/x\n"] {
            assert!(!super::valid_ref_name(invalid));
        }
    }

    #[test]
    fn compacted_workspace_reopens_with_either_wal() {
        use super::{BgitVfsDiskStore, DualObjectStore, Erased, Global, ObjectKind, Scratch};

        let root = std::env::temp_dir().join(format!("bgit-wal-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        defer { fs::remove_dir_all(&root).unwrap(); }
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut store = BgitVfsDiskStore::init(&root, alloc).unwrap();
        let id = blaze_git::merkle::blob_dual_id(b"committed");
        assert!(store.write_raw_dual(id, ObjectKind::Blob, b"different").is_err());
        assert_eq!(store.write_blob(b"committed").unwrap(), id);
        store.sync_and_commit_superblock().unwrap();
        let path = store.bgit_dir.join("objects").join("wal.bgwl");
        let before = fs::read(&path).unwrap();
        store.compact().unwrap();
        drop(store);
        let after = fs::read(&path).unwrap();
        assert!(after.len() < before.len());
        // The first case models interruption after the workspace flip and before WAL reset.
        for bytes in [before, after] {
            super::write_file_atomic(&path, &bytes).unwrap();
            assert!(BgitVfsDiskStore::init(&root, alloc).is_err());
            let reopened = BgitVfsDiskStore::open(&root, alloc).unwrap();
            assert_eq!(reopened.sha1_to_b3(&id.sha1), Some(id.b3));
            assert_eq!(reopened.b3_to_sha1(&id.b3), Some(id.sha1));
            let mut out = Scratch::new_in(alloc);
            let kind = with alloc = alloc { reopened.read_git_body_by_b3(&id.b3, &mut out) };
            assert_eq!(kind.unwrap(), Some(ObjectKind::Blob));
            assert_eq!(out.as_slice(), b"committed");
        }
    }

    #[test]
    fn slab_lookup_preserves_first_match_across_sparse_ids() {
        let slabs = [(2, 10), (9, 20), (9, 30), (u16::MAX, 40)];
        for id in [0, 2, 8, 9, 10, u16::MAX] {
            let expected = slabs.iter().find(|(key, _)| *key == id).map(|(_, value)| value);
            assert_eq!(super::find_slab(&slabs, id), expected);
        }
        assert_eq!(super::find_slab(&slabs[..0], 2), None);
        assert_eq!(super::find_slab(&slabs[..3], u16::MAX), None);
    }

    #[test]
    fn pkt_stream_requires_flush() {
        use crate::remote_transport::read_pkt_request;
        let erased = super::Erased::new(super::Global);
        let alloc = erased.handle();
        assert!(read_pkt_request(&mut &b""[..], alloc).unwrap().is_none());
        for mut bytes in [&b"00"[..], &b"0005x"[..], &b"0006x"[..]] {
            assert_eq!(read_pkt_request(&mut bytes, alloc).unwrap_err().kind(), std::io::ErrorKind::UnexpectedEof);
        }
        assert_eq!(read_pkt_request(&mut &b"0005x0000"[..], alloc).unwrap().unwrap().as_slice(), b"0005x0000");
    }

    #[test]
    fn chunked_transfer_requires_delimiters_and_consumes_trailers() {
        use crate::remote_transport::read_chunked_body;
        let mut body = &b"1\r\na\r\n0\r\nName: value\r\n\r\nnext"[..];
        let erased = super::Erased::new(super::Global);
        let alloc = erased.handle();
        assert_eq!(read_chunked_body(&mut body, alloc).unwrap().as_slice(), b"a");
        assert_eq!(body, b"next");
        for mut bad in [&b"1\r\naXX0\r\n\r\n"[..], &b"2\r\na"[..], &b"ffffffffffffffff\r\n"[..]] {
            assert!(read_chunked_body(&mut bad, alloc).is_err());
        }
    }

    #[test]
    fn stale_writer_cannot_replace_a_published_slab() {
        use super::{BgitDiskStore, Erased, Global, ObjectKind, ObjectStore};

        let root = std::env::temp_dir().join(format!("bgit-slab-race-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        defer { fs::remove_dir_all(&root).unwrap(); }
        fs::write(root.join("VERSION"), b"something else").unwrap();
        fs::write(root.join("refs.bgref"), b"tracked").unwrap();
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut first = BgitDiskStore::init(&root, alloc).unwrap();
        fs::write(root.join("VERSION"), b"BGIT0001\n").unwrap();
        fs::write(root.join("HEAD"), b"tracked").unwrap();
        fs::create_dir(root.join("objects")).unwrap();
        assert!(super::locate_git_dir(&root).is_err());
        let mut stale = BgitDiskStore::open(&root, alloc).unwrap();
        let oid = first.write_object(ObjectKind::Blob, b"first").unwrap();
        stale.write_object(ObjectKind::Blob, b"second").unwrap();
        first.flush().unwrap();
        assert_eq!(stale.flush().unwrap_err().kind(), std::io::ErrorKind::AlreadyExists);
        let reopened = BgitDiskStore::open(&root, alloc).unwrap();
        assert!(reopened.has_object(&oid));
        reopened.verify_full().unwrap();
    }

    #[test]
    fn listing_objects_preserves_the_callers_prefix_across_flushes() {
        use super::{BgitDiskStore, Erased, Global, ObjectKind, ObjectStore, Scratch};

        let root = std::env::temp_dir().join(format!("bgit-list-objects-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        defer { fs::remove_dir_all(&root).unwrap(); }
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut store = BgitDiskStore::init(&root, alloc).unwrap();
        let a = store.write_object(ObjectKind::Blob, b"a").unwrap();
        assert!(crate::collect_log_entries(&store, &a.to_string(), 1, alloc).is_err());
        store.flush().unwrap();
        let b = store.write_object(ObjectKind::Blob, b"b").unwrap();
        let mut ids = Scratch::from_slice_in(&[a, b, b], alloc);
        with alloc = alloc { store.list_oids_into(&mut ids) }.unwrap();
        assert_eq!(ids.as_slice(), &[a, b, b, a.min(b), a.max(b)]);
        let path = store.bgit_dir.join("objects/index.bgix");
        let mut bytes = fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        super::write_file_atomic(&path, &bytes).unwrap();
        assert!(BgitDiskStore::open(&root, alloc).is_err());
    }

    #[test]
    fn tree_names_keep_the_tree_and_the_invalid_bytes() {
        let oid = Oid([1; 20]);
        assert_eq!(tree_entry_name(oid, b".gitignore").unwrap(), ".gitignore");
        let err = tree_entry_name(oid, b"a\xff").unwrap_err();
        assert!(matches!(
            bgit_error(&err),
            Some(BgitError::NonUtf8TreeEntry { tree, name })
                if *tree == oid && name.as_ref() == b"a\xff"
        ));
        for invalid in ["", ".", "..", ".git", ".bgit", "a/b"] {
            let err = tree_entry_name(oid, invalid.as_bytes()).unwrap_err();
            assert!(matches!(
                bgit_error(&err),
                Some(BgitError::UnsafeTreeEntry { tree, name })
                    if *tree == oid && name.as_str() == invalid
            ));
        }
    }

    #[test]
    fn rm_preserves_staged_and_unstaged_versions_without_force() {
        use super::{BgitDiskStore, Erased, Global};

        let root = std::env::temp_dir().join(format!("bgit-rm-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        defer { fs::remove_dir_all(&root).unwrap(); }
        let root = fs::canonicalize(&root).unwrap();
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        drop(BgitDiskStore::init(&root, alloc).unwrap());
        let file = root.join("file");
        fs::write(&file, b"staged").unwrap();
        let added = crate::run_bgit_in_process(&["add", "file"], &root, false, alloc);
        assert_eq!(added.exit_code, 0);
        let index = root.join(".bgit/index");
        let staged = fs::read(&index).unwrap();
        fs::write(&file, b"edited").unwrap();
        for args in [&["rm", "file"][..], &["rm", "--cached", "file"][..]] {
            let refused = crate::run_bgit_in_process(args, &root, false, alloc);
            assert_ne!(refused.exit_code, 0);
            assert!(String::from_utf8_lossy(&refused.stderr).contains("discard changes"));
            assert_eq!(fs::read(&file).unwrap().as_slice(), b"edited");
            assert_eq!(fs::read(&index).unwrap(), staged);
        }
    }

    #[test]
    fn stash_list_distinguishes_missing_and_damaged_logs() {
        use super::{BgitDiskStore, Erased, Global};

        let root = std::env::temp_dir().join(format!("bgit-stash-log-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        defer { fs::remove_dir_all(&root).unwrap(); }
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        drop(BgitDiskStore::init(&root, alloc).unwrap());
        let args = ["stash", "list"];
        let absent = crate::run_bgit_in_process(&args, &root, false, alloc);
        assert_eq!(absent.exit_code, 0);
        assert!(absent.stdout.is_empty());

        let log = root.join(".bgit/stash.log");
        let entry = format!("{} first\n", Oid([3; 20]));
        fs::write(&log, entry.as_bytes()).unwrap();
        let intact = crate::run_bgit_in_process(&args, &root, false, alloc);
        assert_eq!(intact.exit_code, 0);
        assert_eq!(intact.stdout.as_slice(), b"stash@{0}: first\n");
        fs::write(&log, format!("{entry}torn\n")).unwrap();
        let damaged = crate::run_bgit_in_process(&args, &root, false, alloc);
        assert_ne!(damaged.exit_code, 0);
        assert!(damaged.stdout.is_empty());
        assert!(String::from_utf8_lossy(&damaged.stderr).contains("stash.log"));
    }

    /// Class: a write into `.git` that fails surfaces as a typed error naming the ref file.
    /// Plant: `.git/refs/heads` is a file, so `refs/heads/main` can be neither written nor removed.
    /// Ignoring the write error in `mirror_ref_to_git` breaks the first assertion.
    /// Treating every removal error as `NotFound` breaks the last one.
    #[test]
    fn failed_git_ref_writes_are_typed_errors() {
        let root = std::env::temp_dir().join(format!("bgit-mirror-ref-{}", std::process::id()));
        if root.exists() {
            fs::remove_dir_all(&root).unwrap();
        }
        defer {
            if root.exists() {
                fs::remove_dir_all(&root).unwrap();
            }
        }
        fs::create_dir_all(root.join(".git/refs")).unwrap();
        fs::write(root.join(".git/refs/heads"), b"planted").unwrap();
        let ref_path = root.join(".git/refs/heads/main");

        let err = mirror_ref_to_git(&root, "refs/heads/main", Oid([7; 20])).unwrap_err();
        match bgit_error(&err) {
            Some(BgitError::Fs { op: FsOp::WriteRef, path, .. }) => assert_eq!(path, &ref_path),
            other => panic!("expected Fs {{ WriteRef }} for {}, got {other:?}", ref_path.display()),
        }

        let err = delete_ref_in_git(&root, "refs/heads/main").unwrap_err();
        match bgit_error(&err) {
            Some(BgitError::Fs { op: FsOp::RemoveRef, path, .. }) => assert_eq!(path, &ref_path),
            other => panic!("expected Fs {{ RemoveRef }} for {}, got {other:?}", ref_path.display()),
        }

        // An absent ref (and absent packed-refs) is the normal case for a delete, not an error.
        delete_ref_in_git(&root, "refs/tags/never-existed").unwrap();
    }

    #[test]
    fn vfs_import_reports_invalid_head_instead_of_creating_unborn_history() {
        use super::{Erased, Global};

        let root = std::env::temp_dir().join(format!("bgit-import-head-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        defer { fs::remove_dir_all(&root).unwrap(); }
        fs::create_dir_all(root.join("src/.git/objects")).unwrap();
        fs::write(root.join("src/.git/HEAD"), b"truncated\n").unwrap();
        let erased = Erased::new(Global);
        let result = crate::run_bgit_in_process(
            &["vfs", "import", "src", "out.bgit"], &root, false, erased.handle(),
        );
        assert_ne!(result.exit_code, 0);
        let message = String::from_utf8_lossy(&result.stderr);
        assert!(message.contains("HEAD"), "{message}");
        assert!(!root.join("out.bgit").exists());
    }

    #[test]
    fn vfs_commit_preserves_working_tree_changed_since_begin() {
        use super::{Erased, Global};

        let root = std::env::temp_dir().join(format!("bgit-stale-tx-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        defer { fs::remove_dir_all(&root).unwrap(); }
        let erased = Erased::new(Global);
        let run = |args: &[&str]| crate::run_bgit_in_process(args, &root, false, erased.handle());
        fs::write(root.join("input"), b"outside edit").unwrap();
        assert_eq!(run(&["vfs", "init"]).exit_code, 0);
        assert_eq!(run(&["tx", "begin"]).exit_code, 0);
        assert_eq!(run(&["vfs", "write", "file", "--from", "input"]).exit_code, 0);
        let result = run(&["tx", "commit", "--no-sign"]);
        assert_ne!(result.exit_code, 0);
        assert!(String::from_utf8_lossy(&result.stderr).contains("working tree changed"));
        assert_eq!(run(&["vfs", "cat", "file"]).stdout.as_slice(), b"outside edit");
    }
}
