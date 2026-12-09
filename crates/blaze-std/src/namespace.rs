//! Per-actor Plan-9 namespaces (`MountTable`), live virtual filesystems (`SyntheticFs`), and
//! transactional speculative sandboxes (`WorldFork`) over [`crate::vfs`].
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`:
//! - [`SyntheticFs`]: live virtual read-only [`ReadOnlyFileSystem`] backed by static byte buffers
//!   or dynamic generator closures (e.g. exposing `/proc/stats`, `/db/tables.tab`, or actor
//!   metrics as ordinary files readable by any [`ReadOnlyFileSystem`] consumer or [`MountTable`]).
//! - [`MountTable`]: per-actor Plan-9 union namespace implementing [`ReadOnlyFileSystem`] and
//!   [`FileSystem`] directly, composing arbitrary `&mut dyn FileSystem` and `&dyn ReadOnlyFileSystem`
//!   mounts at validated [`VfsPath`] prefixes with longest-prefix resolution, synthetic mountpoint
//!   directories, strict read-only refusal, cross-mount `rename` refusal, and fan-out `sync()`.
//! - [`WorldFork`]: transactional speculative sandbox composing [`OverlayFs`], [`MemFs`], and
//!   [`ReadOnlyFs`] (plus optional [`TimeTravelVolume`] [`SnapId`] checkpoint anchoring): untrusted
//!   or agentic code mutates freely against the overlay while `base` stays untouched until
//!   [`WorldFork::commit`], or rolls back in O(1) via [`WorldFork::abort`] returning the exact
//!   [`WorldDiff`] audit trail.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use blaze_int::Int as _;

use crate::block_fs::BlockFs;
use crate::digest::Blake3;
use crate::storage::{BlockDriver, SnapId, StorageError, TimeTravelError, TimeTravelVolume};
use crate::vfs::{
    DirEntry, FileKind, FileMeta, FileSystem, FsError, MemFs, OverlayFs, ReadOnlyFileSystem,
    ReadOnlyFs, VfsPath, VfsPathBuf,
};

// ============================================================================
// Shared Deterministic Path / Inode Helpers
// ============================================================================

const SYNTHETIC_DIR_DOMAIN: &[u8] = b"bstd.namespace.synthetic_dir.v1";

/// Deterministic non-zero synthetic inode for virtual directories in `MountTable` / `SyntheticFs`.
fn synthetic_ino(domain: &[u8], path: VfsPath<'_>) -> u64 {
    if path.is_root() {
        return 1;
    }
    let mut h = Blake3::new();
    h.update(domain);
    h.update(path.as_str().as_bytes());
    let digest = h.finalize();
    let mut raw = [0u8; 8];
    if let Some(head) = digest.get(..8) {
        raw.copy_from_slice(head);
    }
    let ino = u64::from_le_bytes(raw);
    if ino <= 1 { 2 } else { ino }
}

/// Strips a validated mount `prefix` from `path`, returning the relative [`VfsPath`] inside that
/// mount if `path == prefix` (yields [`VfsPath::ROOT`]) or `path` is a strict descendant of
/// `prefix`.
fn strip_mount_prefix<'a>(path: VfsPath<'a>, prefix: VfsPath<'_>) -> Result<Option<VfsPath<'a>>, FsError> {
    if prefix.is_root() {
        return Ok(Some(path));
    }
    if path == prefix {
        return Ok(Some(VfsPath::ROOT));
    }
    if !path.is_descendant_of(prefix) {
        return Ok(None);
    }
    let Some(rest) = path.as_str().strip_prefix(prefix.as_str()) else {
        return Ok(None);
    };
    let Some(rel) = rest.strip_prefix('/') else {
        return Ok(None);
    };
    VfsPath::parse(rel).map(Some).map_err(FsError::InvalidPath)
}

/// Returns the immediate child segment of `descendant` directly beneath `dir`, if `descendant` is a
/// strict descendant of `dir`.
fn immediate_child_segment<'a>(dir: VfsPath<'_>, descendant: VfsPath<'a>) -> Option<&'a str> {
    if !descendant.is_descendant_of(dir) {
        return None;
    }
    let suffix = if dir.is_root() {
        descendant.as_str()
    } else {
        descendant.as_str().strip_prefix(dir.as_str())?.strip_prefix('/')?
    };
    suffix.split('/').next().filter(|seg| !seg.is_empty())
}

/// Counts path segments (`0` for root, `1` for `"a"`, `2` for `"a/b"`, ...).
fn path_depth(path: VfsPath<'_>) -> usize {
    path.segments().count()
}

/// Lossless mapping from [`StorageError`] to [`FsError`] (zero `Debug` dependency in `no_std`).
fn map_storage_err(err: StorageError) -> FsError {
    match err {
        StorageError::OutOfSpace | StorageError::TableFull => FsError::OutOfSpace,
        StorageError::OutOfBounds => FsError::Corrupt("block address out of volume bounds"),
        StorageError::BatchFull => FsError::Io(String::from("block driver volatile batch full")),
        StorageError::CorruptPage { .. } => FsError::Corrupt("storage corrupt page"),
        StorageError::TornWrite { .. } => FsError::Corrupt("storage torn write"),
        StorageError::NoValidSuperblock => FsError::Corrupt("no valid superblock"),
        StorageError::KeyNotFound => FsError::NotFound,
        StorageError::PayloadTooLarge { .. } => FsError::FileTooLarge,
        StorageError::InvalidKeyLen { .. } => FsError::Corrupt("invalid storage key length"),
        StorageError::InvalidSlot { slot, .. } => {
            FsError::Io(alloc::format!("invalid storage DMA slot {slot}"))
        }
        StorageError::UnexpectedPageKind { .. } => FsError::Corrupt("unexpected storage page kind"),
        StorageError::ReadOnly => FsError::ReadOnly,
        StorageError::IoError { lba, op: _, errno } => FsError::Io(alloc::format!(
            "block driver I/O failed at LBA {} (errno={errno})",
            lba.as_u64()
        )),
    }
}

/// Lossless mapping from [`TimeTravelError`] to [`FsError`].
fn map_time_travel_err(err: TimeTravelError) -> FsError {
    match err {
        TimeTravelError::Storage(storage_err) => map_storage_err(storage_err),
        TimeTravelError::OutOfSpace
        | TimeTravelError::SnapshotTableFull { .. }
        | TimeTravelError::DeltaBufferFull => FsError::OutOfSpace,
        TimeTravelError::OutOfBounds { .. }
        | TimeTravelError::NoValidSuperblock
        | TimeTravelError::TornSuperblock { .. }
        | TimeTravelError::CorruptBlock { .. }
        | TimeTravelError::CorruptDelta { .. } => {
            FsError::Corrupt("time-travel volume metadata or block integrity error")
        }
        TimeTravelError::SnapshotNotFound { .. }
        | TimeTravelError::SnapshotAtTimeNotFound { .. } => FsError::NotFound,
        TimeTravelError::LabelTooLong { .. } => {
            FsError::InvalidOperation("time-travel snapshot label exceeds maximum length")
        }
        TimeTravelError::ReadOnly | TimeTravelError::RetentionLocked { .. } => FsError::ReadOnly,
        TimeTravelError::InvalidArg { .. } => {
            FsError::InvalidOperation("invalid time-travel volume argument")
        }
        TimeTravelError::SimulatedCrash => {
            FsError::Io(String::from("simulated power-loss crash during checkpoint"))
        }
    }
}

// ============================================================================
// SyntheticFs: Live Virtual Read-Only Filesystem Over Callback Providers
// ============================================================================

type SyntheticCallback<'a> = Box<dyn Fn(&VfsPath<'_>) -> Result<Vec<u8>, FsError> + 'a>;

enum SyntheticProvider<'a> {
    Static(Vec<u8>),
    Dynamic(SyntheticCallback<'a>),
}

struct SyntheticEntry<'a> {
    ino: u64,
    provider: SyntheticProvider<'a>,
}

/// Live virtual read-only [`ReadOnlyFileSystem`] backed by registered static byte buffers or
/// dynamic callback providers (`Fn(&VfsPath<'_>) -> Result<Vec<u8>, FsError>`).
///
/// Parent directories for every registered file path are synthesized automatically, allowing
/// metrics, database catalogs, or actor telemetry (e.g. `stats`, `db/tables.tab`) to be mounted
/// straight into a [`MountTable`] and read by any [`ReadOnlyFileSystem`] consumer.
pub struct SyntheticFs<'a> {
    entries: BTreeMap<VfsPathBuf, SyntheticEntry<'a>>,
    next_ino: u64,
}

impl Default for SyntheticFs<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for SyntheticFs<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        for path in self.entries.keys() {
            list.entry(&path.as_str());
        }
        list.finish()
    }
}

impl<'a> SyntheticFs<'a> {
    const ROOT_INO: u64 = 1;

    /// Creates an empty virtual filesystem containing only the root directory.
    #[must_use]
    pub const fn new() -> Self {
        Self { entries: BTreeMap::new(), next_ino: 2 }
    }

    /// Number of registered virtual files.
    #[inline]
    #[must_use]
    pub fn file_count(&self) -> usize {
        self.entries.len()
    }

    fn alloc_ino(&mut self) -> u64 {
        let ino = self.next_ino;
        self.next_ino = self.next_ino.saturating_add(1);
        ino
    }

    fn validate_registration_path(&self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        let owned = path.to_owned_buf();
        if self.entries.contains_key(&owned) {
            return Err(FsError::AlreadyExists);
        }
        if self.has_descendant_file(path) {
            return Err(FsError::IsADirectory);
        }
        if self.has_file_ancestor(path) {
            return Err(FsError::NotADirectory);
        }
        Ok(())
    }

    fn has_descendant_file(&self, dir: VfsPath<'_>) -> bool {
        self.entries.keys().any(|p| p.is_descendant_of(dir))
    }

    fn has_file_ancestor(&self, path: VfsPath<'_>) -> bool {
        let mut cur = path.parent();
        while let Some(anc) = cur {
            if !anc.is_root() && self.entries.contains_key(&anc.to_owned_buf()) {
                return true;
            }
            cur = anc.parent();
        }
        false
    }

    /// Registers a live dynamic virtual file at `path` backed by `provider`.
    pub fn register_file(
        &mut self,
        path: VfsPath<'_>,
        provider: impl Fn(&VfsPath<'_>) -> Result<Vec<u8>, FsError> + 'a,
    ) -> Result<(), FsError> {
        self.validate_registration_path(path)?;
        let ino = self.alloc_ino();
        self.entries.insert(
            path.to_owned_buf(),
            SyntheticEntry { ino, provider: SyntheticProvider::Dynamic(Box::new(provider)) },
        );
        Ok(())
    }

    /// Registers a live dynamic virtual file at `path` whose generator takes no path argument.
    pub fn register_generator(
        &mut self,
        path: VfsPath<'_>,
        generator: impl Fn() -> Result<Vec<u8>, FsError> + 'a,
    ) -> Result<(), FsError> {
        self.register_file(path, move |_| generator())
    }

    /// Registers a static virtual file at `path` with owned `bytes`.
    pub fn register_bytes(&mut self, path: VfsPath<'_>, bytes: Vec<u8>) -> Result<(), FsError> {
        self.validate_registration_path(path)?;
        let ino = self.alloc_ino();
        self.entries.insert(
            path.to_owned_buf(),
            SyntheticEntry { ino, provider: SyntheticProvider::Static(bytes) },
        );
        Ok(())
    }

    /// Registers a static UTF-8 virtual file at `path`.
    pub fn register_str(&mut self, path: VfsPath<'_>, text: &str) -> Result<(), FsError> {
        self.register_bytes(path, text.as_bytes().to_vec())
    }

    /// Removes a previously registered virtual file, returning `true` if it existed.
    pub fn unregister(&mut self, path: VfsPath<'_>) -> bool {
        self.entries.remove(&path.to_owned_buf()).is_some()
    }

    fn materialize_entry(path: VfsPath<'_>, entry: &SyntheticEntry<'a>) -> Result<Vec<u8>, FsError> {
        match &entry.provider {
            SyntheticProvider::Static(bytes) => Ok(bytes.clone()),
            SyntheticProvider::Dynamic(cb) => cb(&path),
        }
    }

    fn entry_size(path: VfsPath<'_>, entry: &SyntheticEntry<'a>) -> Result<u64, FsError> {
        match &entry.provider {
            SyntheticProvider::Static(bytes) => Ok(bytes.len().widen_to::<u64>()),
            SyntheticProvider::Dynamic(cb) => Ok(cb(&path)?.len().widen_to::<u64>()),
        }
    }
}

impl ReadOnlyFileSystem for SyntheticFs<'_> {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        if path.is_root() {
            return Ok(FileMeta {
                kind: FileKind::Dir,
                size: 0,
                created_ns: 0,
                modified_ns: 0,
                ino: Self::ROOT_INO,
            });
        }
        if let Some(entry) = self.entries.get(&path.to_owned_buf()) {
            let size = Self::entry_size(path, entry)?;
            return Ok(FileMeta {
                kind: FileKind::File,
                size,
                created_ns: 0,
                modified_ns: 0,
                ino: entry.ino,
            });
        }
        if self.has_file_ancestor(path) {
            return Err(FsError::NotADirectory);
        }
        if self.has_descendant_file(path) {
            return Ok(FileMeta {
                kind: FileKind::Dir,
                size: 0,
                created_ns: 0,
                modified_ns: 0,
                ino: synthetic_ino(SYNTHETIC_DIR_DOMAIN, path),
            });
        }
        Err(FsError::NotFound)
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        if let Some(entry) = self.entries.get(&path.to_owned_buf()) {
            let bytes = match &entry.provider {
                SyntheticProvider::Static(static_bytes) => {
                    return copy_slice_at(static_bytes, offset, buf);
                }
                SyntheticProvider::Dynamic(cb) => cb(&path)?,
            };
            return copy_slice_at(&bytes, offset, buf);
        }
        if self.has_file_ancestor(path) {
            return Err(FsError::NotADirectory);
        }
        if self.has_descendant_file(path) {
            return Err(FsError::IsADirectory);
        }
        Err(FsError::NotFound)
    }

    fn read_all(&self, path: VfsPath<'_>) -> Result<Vec<u8>, FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        if let Some(entry) = self.entries.get(&path.to_owned_buf()) {
            return Self::materialize_entry(path, entry);
        }
        if self.has_file_ancestor(path) {
            return Err(FsError::NotADirectory);
        }
        if self.has_descendant_file(path) {
            return Err(FsError::IsADirectory);
        }
        Err(FsError::NotFound)
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        if !path.is_root() {
            if self.entries.contains_key(&path.to_owned_buf()) || self.has_file_ancestor(path) {
                return Err(FsError::NotADirectory);
            }
            if !self.has_descendant_file(path) {
                return Err(FsError::NotFound);
            }
        }

        let base = path.to_owned_buf();
        let mut children: BTreeMap<String, DirEntry> = BTreeMap::new();
        for (entry_path, entry) in &self.entries {
            let Some(seg) = immediate_child_segment(path, entry_path.as_path()) else {
                continue;
            };
            let child_path = base.join_segment(seg)?;
            if child_path == *entry_path {
                let size = Self::entry_size(entry_path.as_path(), entry)?;
                children.insert(
                    String::from(seg),
                    DirEntry { name: String::from(seg), kind: FileKind::File, size, ino: entry.ino },
                );
            } else if !children.contains_key(seg) {
                children.insert(
                    String::from(seg),
                    DirEntry {
                        name: String::from(seg),
                        kind: FileKind::Dir,
                        size: 0,
                        ino: synthetic_ino(SYNTHETIC_DIR_DOMAIN, child_path.as_path()),
                    },
                );
            }
        }
        Ok(children.into_values().collect())
    }
}

fn copy_slice_at(bytes: &[u8], offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
    let Ok(start) = usize::try_from(offset) else {
        return Ok(0);
    };
    if start >= bytes.len() || buf.is_empty() {
        return Ok(0);
    }
    let avail = bytes.len() - start;
    let to_read = avail.min(buf.len());
    if let (Some(dst), Some(src)) = (buf.get_mut(..to_read), bytes.get(start..start + to_read)) {
        dst.copy_from_slice(src);
    }
    Ok(to_read)
}

// ============================================================================
// MountTable<'a>: Per-Actor Plan-9 Union Namespace
// ============================================================================

/// Access mode of one mounted backend inside a [`MountTable`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MountMode {
    /// Mounted read-write (`&mut dyn FileSystem`).
    ReadWrite,
    /// Mounted read-only (`&dyn ReadOnlyFileSystem`); all mutations fail with [`FsError::ReadOnly`].
    ReadOnly,
}

/// Introspection record describing one active mount point in a [`MountTable`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MountInfo {
    pub prefix: VfsPathBuf,
    pub mode: MountMode,
}

enum MountBackend<'a> {
    ReadWrite(&'a mut dyn FileSystem),
    ReadOnly(&'a dyn ReadOnlyFileSystem),
}

impl<'a> MountBackend<'a> {
    #[inline]
    const fn mode(&self) -> MountMode {
        match self {
            MountBackend::ReadWrite(_) => MountMode::ReadWrite,
            MountBackend::ReadOnly(_) => MountMode::ReadOnly,
        }
    }

    #[inline]
    fn as_ro(&self) -> &(dyn ReadOnlyFileSystem + 'a) {
        match self {
            MountBackend::ReadWrite(fs) => &**fs,
            MountBackend::ReadOnly(fs) => *fs,
        }
    }
}

/// Per-actor Plan-9 union namespace implementing [`ReadOnlyFileSystem`] and [`FileSystem`].
///
/// Mounts arbitrary mutable (`&mut dyn FileSystem`) and read-only (`&dyn ReadOnlyFileSystem`)
/// backends at validated [`VfsPath`] prefixes (e.g. `work`, `db`, `proc`, `readonly`, or
/// [`VfsPath::ROOT`]). Lookups select the longest matching prefix and strip it cleanly before
/// delegating into the target backend. Directory listings merge synthetic mountpoint directories
/// alongside entries from any underlying mount.
pub struct MountTable<'a> {
    mounts: BTreeMap<VfsPathBuf, MountBackend<'a>>,
}

impl Default for MountTable<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for MountTable<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut map = f.debug_map();
        for (prefix, backend) in &self.mounts {
            map.entry(&prefix.as_str(), &backend.mode());
        }
        map.finish()
    }
}

impl<'a> MountTable<'a> {
    /// Creates an empty Plan-9 namespace with no active mounts.
    #[must_use]
    pub const fn new() -> Self {
        Self { mounts: BTreeMap::new() }
    }

    /// Number of mounted backends.
    #[inline]
    #[must_use]
    pub fn mount_count(&self) -> usize {
        self.mounts.len()
    }

    /// Mounts a read-write filesystem backend at validated `prefix`.
    ///
    /// Fails with [`FsError::AlreadyExists`] if a backend is already mounted at `prefix`.
    pub fn mount_rw(
        &mut self,
        prefix: VfsPath<'_>,
        fs: &'a mut dyn FileSystem,
    ) -> Result<(), FsError> {
        let key = prefix.to_owned_buf();
        if self.mounts.contains_key(&key) {
            return Err(FsError::AlreadyExists);
        }
        self.mounts.insert(key, MountBackend::ReadWrite(fs));
        Ok(())
    }

    /// Mounts a read-only filesystem backend at validated `prefix`.
    ///
    /// Fails with [`FsError::AlreadyExists`] if a backend is already mounted at `prefix`.
    pub fn mount_ro(
        &mut self,
        prefix: VfsPath<'_>,
        fs: &'a dyn ReadOnlyFileSystem,
    ) -> Result<(), FsError> {
        let key = prefix.to_owned_buf();
        if self.mounts.contains_key(&key) {
            return Err(FsError::AlreadyExists);
        }
        self.mounts.insert(key, MountBackend::ReadOnly(fs));
        Ok(())
    }

    /// Unmounts the backend registered at exact `prefix`.
    pub fn unmount(&mut self, prefix: VfsPath<'_>) -> Result<(), FsError> {
        if self.mounts.remove(&prefix.to_owned_buf()).is_some() {
            Ok(())
        } else {
            Err(FsError::NotFound)
        }
    }

    /// Lists all active mounts in deterministic lexicographical prefix order.
    #[must_use]
    pub fn mounts(&self) -> Vec<MountInfo> {
        self.mounts
            .iter()
            .map(|(prefix, backend)| MountInfo { prefix: prefix.clone(), mode: backend.mode() })
            .collect()
    }

    /// Resolves `path` to `(mount_prefix, relative_path, mode)` using longest-prefix matching.
    pub fn resolve_mount(
        &self,
        path: VfsPath<'_>,
    ) -> Result<Option<(VfsPath<'_>, VfsPathBuf, MountMode)>, FsError> {
        let Some((prefix, rel, backend)) = self.find_longest_mount(path)? else {
            return Ok(None);
        };
        Ok(Some((prefix, rel.to_owned_buf(), backend.mode())))
    }

    fn has_descendant_mount(&self, dir: VfsPath<'_>) -> bool {
        self.mounts.keys().any(|prefix| prefix.is_descendant_of(dir))
    }

    fn find_longest_mount<'p>(
        &self,
        path: VfsPath<'p>,
    ) -> Result<Option<(VfsPath<'_>, VfsPath<'p>, &MountBackend<'a>)>, FsError> {
        let mut best: Option<(VfsPath<'_>, VfsPath<'p>, &MountBackend<'a>)> = None;
        for (prefix, backend) in &self.mounts {
            let Some(rel) = strip_mount_prefix(path, prefix.as_path())? else {
                continue;
            };
            let is_longer = match best {
                None => true,
                Some((best_prefix, _, _)) => prefix.as_str().len() > best_prefix.as_str().len(),
            };
            if is_longer {
                best = Some((prefix.as_path(), rel, backend));
            }
        }
        Ok(best)
    }

    fn find_longest_mount_key<'p>(
        &self,
        path: VfsPath<'p>,
    ) -> Result<Option<(VfsPathBuf, VfsPath<'p>, MountMode)>, FsError> {
        let Some((prefix, rel, backend)) = self.find_longest_mount(path)? else {
            return Ok(None);
        };
        Ok(Some((prefix.to_owned_buf(), rel, backend.mode())))
    }

    fn resolve_rw_target<'p>(
        &mut self,
        path: VfsPath<'p>,
    ) -> Result<(VfsPathBuf, VfsPath<'p>, &mut (dyn FileSystem + 'a)), FsError> {
        let Some((prefix, rel, mode)) = self.find_longest_mount_key(path)? else {
            return Err(FsError::ReadOnly);
        };
        match mode {
            MountMode::ReadOnly => return Err(FsError::ReadOnly),
            MountMode::ReadWrite => {}
        }
        match self.mounts.get_mut(&prefix) {
            Some(MountBackend::ReadWrite(fs)) => Ok((prefix, rel, *fs)),
            Some(MountBackend::ReadOnly(_)) => Err(FsError::ReadOnly),
            None => Err(FsError::NotFound),
        }
    }

    fn collect_synthetic_child_mounts(&self, dir: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        let base = dir.to_owned_buf();
        let mut entries: BTreeMap<String, DirEntry> = BTreeMap::new();
        for (prefix, backend) in &self.mounts {
            let Some(seg) = immediate_child_segment(dir, prefix.as_path()) else {
                continue;
            };
            let child_path = base.join_segment(seg)?;
            if child_path == *prefix {
                let (kind, size, ino) = match backend.as_ro().stat(VfsPath::ROOT) {
                    Ok(meta) => (meta.kind, meta.size, meta.ino),
                    Err(_) => (
                        FileKind::Dir,
                        0,
                        synthetic_ino(SYNTHETIC_DIR_DOMAIN, child_path.as_path()),
                    ),
                };
                entries.insert(String::from(seg), DirEntry { name: String::from(seg), kind, size, ino });
            } else if !entries.contains_key(seg) {
                entries.insert(
                    String::from(seg),
                    DirEntry {
                        name: String::from(seg),
                        kind: FileKind::Dir,
                        size: 0,
                        ino: synthetic_ino(SYNTHETIC_DIR_DOMAIN, child_path.as_path()),
                    },
                );
            }
        }
        Ok(entries.into_values().collect())
    }
}

impl ReadOnlyFileSystem for MountTable<'_> {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        let has_child_mounts = self.has_descendant_mount(path);
        match self.find_longest_mount(path)? {
            Some((prefix, rel, backend)) => match backend.as_ro().stat(rel) {
                Ok(meta) => {
                    // An exact mountpoint returns its backend's root metadata; an intermediate
                    // ancestor of a deeper mount is always observable as a directory.
                    if prefix != path && has_child_mounts && meta.kind != FileKind::Dir {
                        Ok(FileMeta {
                            kind: FileKind::Dir,
                            size: 0,
                            created_ns: 0,
                            modified_ns: 0,
                            ino: synthetic_ino(SYNTHETIC_DIR_DOMAIN, path),
                        })
                    } else {
                        Ok(meta)
                    }
                }
                Err(FsError::NotFound | FsError::NotADirectory) if has_child_mounts => {
                    Ok(FileMeta {
                        kind: FileKind::Dir,
                        size: 0,
                        created_ns: 0,
                        modified_ns: 0,
                        ino: synthetic_ino(SYNTHETIC_DIR_DOMAIN, path),
                    })
                }
                Err(err) => Err(err),
            },
            None => {
                if path.is_root() || has_child_mounts {
                    Ok(FileMeta {
                        kind: FileKind::Dir,
                        size: 0,
                        created_ns: 0,
                        modified_ns: 0,
                        ino: synthetic_ino(SYNTHETIC_DIR_DOMAIN, path),
                    })
                } else {
                    Err(FsError::NotFound)
                }
            }
        }
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        if path.is_root() || self.has_descendant_mount(path) {
            return Err(FsError::IsADirectory);
        }
        match self.find_longest_mount(path)? {
            Some((_, rel, backend)) => backend.as_ro().read_file(rel, offset, buf),
            None => Err(FsError::NotFound),
        }
    }

    fn read_all(&self, path: VfsPath<'_>) -> Result<Vec<u8>, FsError> {
        if path.is_root() || self.has_descendant_mount(path) {
            return Err(FsError::IsADirectory);
        }
        match self.find_longest_mount(path)? {
            Some((_, rel, backend)) => backend.as_ro().read_all(rel),
            None => Err(FsError::NotFound),
        }
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        let has_child_mounts = self.has_descendant_mount(path);
        let mut merged: BTreeMap<String, DirEntry> = BTreeMap::new();

        match self.find_longest_mount(path)? {
            Some((_, rel, backend)) => match backend.as_ro().read_dir(rel) {
                Ok(entries) => {
                    for entry in entries {
                        merged.insert(entry.name.clone(), entry);
                    }
                }
                Err(FsError::NotFound | FsError::NotADirectory) if has_child_mounts => {}
                Err(err) => return Err(err),
            },
            None => {
                if !path.is_root() && !has_child_mounts {
                    return Err(FsError::NotFound);
                }
            }
        }

        // Plan-9 union overlay: synthetic mountpoint directories appear alongside (and take
        // precedence over same-named entries from) the underlying mount.
        for mount_entry in self.collect_synthetic_child_mounts(path)? {
            merged.insert(mount_entry.name.clone(), mount_entry);
        }

        Ok(merged.into_values().collect())
    }
}

impl FileSystem for MountTable<'_> {
    fn write_file(
        &mut self,
        path: VfsPath<'_>,
        offset: u64,
        data: &[u8],
    ) -> Result<usize, FsError> {
        if path.is_root() || self.has_descendant_mount(path) {
            return Err(FsError::IsADirectory);
        }
        let (_, rel, backend) = self.resolve_rw_target(path)?;
        if rel.is_root() {
            return Err(FsError::IsADirectory);
        }
        backend.write_file(rel, offset, data)
    }

    fn write_all(&mut self, path: VfsPath<'_>, data: &[u8]) -> Result<(), FsError> {
        if path.is_root() || self.has_descendant_mount(path) {
            return Err(FsError::IsADirectory);
        }
        let (_, rel, backend) = self.resolve_rw_target(path)?;
        if rel.is_root() {
            return Err(FsError::IsADirectory);
        }
        backend.write_all(rel, data)
    }

    fn truncate(&mut self, path: VfsPath<'_>, len: u64) -> Result<(), FsError> {
        if path.is_root() || self.has_descendant_mount(path) {
            return Err(FsError::IsADirectory);
        }
        let (_, rel, backend) = self.resolve_rw_target(path)?;
        if rel.is_root() {
            return Err(FsError::IsADirectory);
        }
        backend.truncate(rel, len)
    }

    fn create_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::AlreadyExists);
        }
        let has_children = self.has_descendant_mount(path);
        match self.find_longest_mount_key(path)? {
            Some((_, _, MountMode::ReadOnly)) => Err(FsError::ReadOnly),
            Some((prefix, rel, MountMode::ReadWrite)) => {
                if rel.is_root() || has_children {
                    return Err(FsError::AlreadyExists);
                }
                match self.mounts.get_mut(&prefix) {
                    Some(MountBackend::ReadWrite(fs)) => fs.create_dir(rel),
                    Some(MountBackend::ReadOnly(_)) => Err(FsError::ReadOnly),
                    None => Err(FsError::NotFound),
                }
            }
            None => {
                if has_children {
                    Err(FsError::AlreadyExists)
                } else {
                    Err(FsError::ReadOnly)
                }
            }
        }
    }

    fn create_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Ok(());
        }
        let has_children = self.has_descendant_mount(path);
        match self.find_longest_mount_key(path)? {
            Some((_, _, MountMode::ReadOnly)) => Err(FsError::ReadOnly),
            Some((prefix, rel, MountMode::ReadWrite)) => {
                if rel.is_root() {
                    return Ok(());
                }
                match self.mounts.get_mut(&prefix) {
                    Some(MountBackend::ReadWrite(fs)) => fs.create_dir_all(rel),
                    Some(MountBackend::ReadOnly(_)) => Err(FsError::ReadOnly),
                    None => Err(FsError::NotFound),
                }
            }
            None => {
                if has_children {
                    Ok(())
                } else {
                    Err(FsError::ReadOnly)
                }
            }
        }
    }

    fn remove_file(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() || self.has_descendant_mount(path) {
            return Err(FsError::IsADirectory);
        }
        let (_, rel, backend) = self.resolve_rw_target(path)?;
        if rel.is_root() {
            return Err(FsError::IsADirectory);
        }
        backend.remove_file(rel)
    }

    fn remove_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::InvalidOperation("cannot remove namespace root directory"));
        }
        if self.has_descendant_mount(path) {
            return Err(FsError::InvalidOperation(
                "cannot remove directory containing active mounts",
            ));
        }
        let (_, rel, backend) = self.resolve_rw_target(path)?;
        if rel.is_root() {
            return Err(FsError::InvalidOperation("cannot remove active mountpoint"));
        }
        backend.remove_dir(rel)
    }

    fn remove_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::InvalidOperation("cannot remove namespace root directory"));
        }
        if self.has_descendant_mount(path) {
            return Err(FsError::InvalidOperation(
                "cannot remove directory tree containing active mounts",
            ));
        }
        let (_, rel, backend) = self.resolve_rw_target(path)?;
        if rel.is_root() {
            return Err(FsError::InvalidOperation("cannot remove active mountpoint"));
        }
        backend.remove_dir_all(rel)
    }

    fn rename(&mut self, from: VfsPath<'_>, to: VfsPath<'_>) -> Result<(), FsError> {
        if from.is_root() || to.is_root() {
            return Err(FsError::InvalidOperation("cannot rename namespace root directory"));
        }
        if self.has_descendant_mount(from) || self.has_descendant_mount(to) {
            return Err(FsError::InvalidOperation(
                "cannot rename directory containing active mounts",
            ));
        }

        let Some((from_prefix, from_rel, from_mode)) = self.find_longest_mount_key(from)? else {
            return Err(FsError::NotFound);
        };
        let Some((to_prefix, to_rel, to_mode)) = self.find_longest_mount_key(to)? else {
            return Err(FsError::ReadOnly);
        };

        if matches!(from_mode, MountMode::ReadOnly) || matches!(to_mode, MountMode::ReadOnly) {
            return Err(FsError::ReadOnly);
        }
        if from_prefix != to_prefix {
            return Err(FsError::InvalidOperation("cross-mount rename is not supported"));
        }
        if from_rel.is_root() || to_rel.is_root() {
            return Err(FsError::InvalidOperation("cannot rename active mountpoint"));
        }

        match self.mounts.get_mut(&from_prefix) {
            Some(MountBackend::ReadWrite(fs)) => fs.rename(from_rel, to_rel),
            Some(MountBackend::ReadOnly(_)) => Err(FsError::ReadOnly),
            None => Err(FsError::NotFound),
        }
    }

    fn sync(&mut self) -> Result<(), FsError> {
        for backend in self.mounts.values_mut() {
            match backend {
                MountBackend::ReadWrite(fs) => fs.sync()?,
                MountBackend::ReadOnly(_) => {}
            }
        }
        Ok(())
    }
}

// ============================================================================
// WorldFork<B>: Transactional Speculative Sandbox Over OverlayFs + MemFs
// ============================================================================

/// One deterministic filesystem change computed between a [`WorldFork`] sandbox and its base.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum WorldChange {
    /// New regular file created at `0` with contents `1`.
    Created(VfsPathBuf, Vec<u8>),
    /// Existing regular file at `0` overwritten with new contents `1`.
    Modified(VfsPathBuf, Vec<u8>),
    /// Existing regular file at `0` deleted.
    Deleted(VfsPathBuf),
    /// New directory created at `0`.
    DirCreated(VfsPathBuf),
    /// Existing directory deleted at `0`.
    DirDeleted(VfsPathBuf),
}

impl WorldChange {
    /// Path affected by this change.
    #[inline]
    #[must_use]
    pub fn path(&self) -> VfsPath<'_> {
        match self {
            WorldChange::Created(p, _)
            | WorldChange::Modified(p, _)
            | WorldChange::Deleted(p)
            | WorldChange::DirCreated(p)
            | WorldChange::DirDeleted(p) => p.as_path(),
        }
    }

    /// Stable machine-readable variant tag.
    #[inline]
    #[must_use]
    pub const fn kind_name(&self) -> &'static str {
        match self {
            WorldChange::Created(_, _) => "created",
            WorldChange::Modified(_, _) => "modified",
            WorldChange::Deleted(_) => "deleted",
            WorldChange::DirCreated(_) => "dir_created",
            WorldChange::DirDeleted(_) => "dir_deleted",
        }
    }

    /// Payload byte length for file creations/modifications, or `None` for deletions/directories.
    #[inline]
    #[must_use]
    pub fn byte_len(&self) -> Option<usize> {
        match self {
            WorldChange::Created(_, bytes) | WorldChange::Modified(_, bytes) => Some(bytes.len()),
            WorldChange::Deleted(_)
            | WorldChange::DirCreated(_)
            | WorldChange::DirDeleted(_) => None,
        }
    }

    #[inline]
    const fn sort_rank(&self) -> u8 {
        match self {
            WorldChange::Deleted(_) => 0,
            WorldChange::DirDeleted(_) => 1,
            WorldChange::DirCreated(_) => 2,
            WorldChange::Created(_, _) => 3,
            WorldChange::Modified(_, _) => 4,
        }
    }
}

/// Exact sorted diff produced by [`WorldFork::diff`], [`WorldFork::commit`], or
/// [`WorldFork::abort`].
#[derive(Clone, PartialEq, Eq)]
pub struct WorldDiff {
    /// Canonical sorted list of net filesystem changes relative to `base`.
    pub changes: Vec<WorldChange>,
    /// Optional [`TimeTravelVolume`] snapshot anchor captured before forking.
    pub checkpoint_anchor: Option<SnapId>,
    /// If non-fallible [`WorldFork::diff`] or [`WorldFork::abort`] encountered an underlying read
    /// failure while computing the audit diff, the exact [`FsError`] is preserved here instead of
    /// being silently discarded.
    pub error: Option<FsError>,
}

impl fmt::Debug for WorldDiff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorldDiff")
            .field("changes", &self.changes)
            .field("checkpoint_anchor", &self.checkpoint_anchor.map(SnapId::as_u64))
            .field("error", &self.error)
            .finish()
    }
}

impl WorldDiff {
    /// Returns `true` if no net filesystem changes occurred.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.changes.is_empty()
    }

    /// Number of recorded changes.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.changes.len()
    }

    /// Returns `true` if the diff was computed with zero underlying read errors.
    #[inline]
    #[must_use]
    pub fn is_complete(&self) -> bool {
        self.error.is_none()
    }

    /// Slice of recorded changes in canonical sorted order.
    #[inline]
    #[must_use]
    pub fn changes(&self) -> &[WorldChange] {
        &self.changes
    }

    /// Iterator over recorded changes.
    #[inline]
    pub fn iter(&self) -> core::slice::Iter<'_, WorldChange> {
        self.changes.iter()
    }
}

/// Private zero-cost wrapper keeping `base: B` strictly read-only while inside [`OverlayFs`] so
/// `OverlayFs<MemFs, FrozenBase<B>>` can never mutate `base`, yet [`WorldFork::commit`] can
/// recover `B` safely via [`OverlayFs::into_parts`] with zero `unsafe` code.
#[derive(Clone, Debug)]
struct FrozenBase<B>(B);

impl<B: ReadOnlyFileSystem> ReadOnlyFileSystem for FrozenBase<B> {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        ReadOnlyFs::new(&self.0).stat(path)
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        ReadOnlyFs::new(&self.0).read_file(path, offset, buf)
    }

    fn read_all(&self, path: VfsPath<'_>) -> Result<Vec<u8>, FsError> {
        ReadOnlyFs::new(&self.0).read_all(path)
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        ReadOnlyFs::new(&self.0).read_dir(path)
    }

    fn exists(&self, path: VfsPath<'_>) -> Result<bool, FsError> {
        ReadOnlyFs::new(&self.0).exists(path)
    }
}

/// Transactional speculative filesystem sandbox composing `OverlayFs<MemFs, ReadOnlyFs<&B>>`
/// semantics (plus optional [`TimeTravelVolume`] [`SnapId`] checkpoint anchoring).
///
/// Pass either `&mut base_fs` (via `impl<T: FileSystem + ?Sized> FileSystem for &mut T`) or an
/// owned `base_fs` to [`WorldFork::begin`]. Untrusted or agentic code mutates freely through
/// [`FileSystem`] without touching `base`:
/// - [`WorldFork::diff`] / [`WorldFork::try_diff`] inspects the exact net changes at any time.
/// - [`WorldFork::commit`] applies the recorded diff cleanly to `base` and calls `base.sync()`.
/// - [`WorldFork::abort`] drops the in-memory overlay in O(1) with zero mutations to `base` and
///   returns the exact [`WorldDiff`] for audit logging.
#[derive(Clone)]
pub struct WorldFork<B> {
    overlay: OverlayFs<MemFs, FrozenBase<B>>,
    checkpoint_anchor: Option<SnapId>,
}

impl<B: fmt::Debug> fmt::Debug for WorldFork<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorldFork")
            .field("overlay", &self.overlay)
            .field("checkpoint_anchor", &self.checkpoint_anchor.map(SnapId::as_u64))
            .finish()
    }
}

impl<B: FileSystem> WorldFork<B> {
    /// Begins a speculative transaction layered over `base` without mutating `base`.
    #[must_use]
    pub fn begin(base: B) -> Self {
        Self {
            overlay: OverlayFs::new(MemFs::new(), FrozenBase(base)),
            checkpoint_anchor: None,
        }
    }

    /// Begins a speculative transaction over `base` anchored to an existing [`SnapId`] checkpoint.
    #[must_use]
    pub fn begin_with_anchor(base: B, anchor: SnapId) -> Self {
        Self {
            overlay: OverlayFs::new(MemFs::new(), FrozenBase(base)),
            checkpoint_anchor: Some(anchor),
        }
    }

    /// Takes an O(1) CoW snapshot on `volume` before opening a speculative fork over `base`.
    pub fn begin_anchored<D: BlockDriver>(
        base: B,
        volume: &mut TimeTravelVolume<D>,
        label: &[u8],
        now_ns: u64,
        extra_lock_ns: u64,
    ) -> Result<Self, TimeTravelError> {
        let anchor = volume.checkpoint(label, now_ns, extra_lock_ns)?;
        Ok(Self::begin_with_anchor(base, anchor))
    }

    /// Optional [`TimeTravelVolume`] checkpoint anchor associated with this fork.
    #[inline]
    #[must_use]
    pub const fn checkpoint_anchor(&self) -> Option<SnapId> {
        self.checkpoint_anchor
    }

    /// Returns a read-only capability view (`ReadOnlyFs<&B>`) of the untouched base filesystem.
    #[inline]
    #[must_use]
    pub fn base(&self) -> ReadOnlyFs<&B> {
        ReadOnlyFs::new(&self.overlay.lower().0)
    }

    /// Computes the exact sorted [`WorldDiff`] between the speculative overlay and `base`,
    /// propagating any underlying read error losslessly.
    pub fn try_diff(&self) -> Result<WorldDiff, FsError> {
        let base_map = collect_tree_kinds(self.overlay.lower())?;
        let merged_map = collect_tree_kinds(&self.overlay)?;

        let mut all_paths: BTreeSet<VfsPathBuf> = BTreeSet::new();
        for p in base_map.keys() {
            all_paths.insert(p.clone());
        }
        for p in merged_map.keys() {
            all_paths.insert(p.clone());
        }

        let mut changes = Vec::new();
        for path in all_paths {
            let p = path.as_path();
            match (base_map.get(&path).copied(), merged_map.get(&path).copied()) {
                (Some(FileKind::File), None) => {
                    changes.push(WorldChange::Deleted(path));
                }
                (Some(FileKind::Dir), None) => {
                    changes.push(WorldChange::DirDeleted(path));
                }
                (None, Some(FileKind::Dir)) => {
                    changes.push(WorldChange::DirCreated(path));
                }
                (None, Some(FileKind::File)) => {
                    let bytes = self.overlay.read_all(p)?;
                    changes.push(WorldChange::Created(path, bytes));
                }
                (Some(FileKind::Dir), Some(FileKind::Dir)) | (None, None) => {}
                (Some(FileKind::File), Some(FileKind::Dir)) => {
                    changes.push(WorldChange::Deleted(path.clone()));
                    changes.push(WorldChange::DirCreated(path));
                }
                (Some(FileKind::Dir), Some(FileKind::File)) => {
                    let bytes = self.overlay.read_all(p)?;
                    changes.push(WorldChange::DirDeleted(path.clone()));
                    changes.push(WorldChange::Created(path, bytes));
                }
                (Some(FileKind::File), Some(FileKind::File)) => {
                    // Fast path: if `upper` never touched this path, `merged` reads straight from
                    // `lower` (`base`), so bytes are guaranteed unchanged with zero disk reads.
                    match self.overlay.upper().stat(p) {
                        Err(FsError::NotFound) => {}
                        Ok(_) => {
                            let merged_bytes = self.overlay.read_all(p)?;
                            let base_bytes = self.overlay.lower().read_all(p)?;
                            if merged_bytes != base_bytes {
                                changes.push(WorldChange::Modified(path, merged_bytes));
                            }
                        }
                        Err(err) => return Err(err),
                    }
                }
            }
        }

        changes.sort_by(|a, b| {
            a.path().cmp(&b.path()).then_with(|| a.sort_rank().cmp(&b.sort_rank()))
        });

        Ok(WorldDiff { changes, checkpoint_anchor: self.checkpoint_anchor, error: None })
    }

    /// Computes the exact sorted [`WorldDiff`] between the speculative overlay and `base`.
    ///
    /// If reading `base` fails, the exact error is preserved in [`WorldDiff::error`].
    #[must_use]
    pub fn diff(&self) -> WorldDiff {
        match self.try_diff() {
            Ok(diff) => diff,
            Err(err) => WorldDiff {
                changes: Vec::new(),
                checkpoint_anchor: self.checkpoint_anchor,
                error: Some(err),
            },
        }
    }

    /// Applies the recorded diff cleanly to `base`, calls `base.sync()`, and returns the committed
    /// [`WorldDiff`].
    pub fn commit(self) -> Result<WorldDiff, FsError> {
        let (_base, diff) = self.commit_into()?;
        Ok(diff)
    }

    /// Applies the recorded diff cleanly to `base`, calls `base.sync()`, and returns `(base, diff)`.
    pub fn commit_into(self) -> Result<(B, WorldDiff), FsError> {
        let diff = self.try_diff()?;
        let (_upper, frozen) = self.overlay.into_parts();
        let mut base = frozen.0;
        apply_world_diff(&mut base, &diff)?;
        base.sync()?;
        Ok((base, diff))
    }

    /// Drops the speculative overlay with zero mutations to `base` and returns the exact
    /// [`WorldDiff`] for audit logging.
    #[must_use]
    pub fn abort(self) -> WorldDiff {
        let (_base, diff) = self.abort_into();
        diff
    }

    /// Drops the speculative overlay with zero mutations to `base` and returns `(base, diff)`.
    #[must_use]
    pub fn abort_into(self) -> (B, WorldDiff) {
        let diff = self.diff();
        let (_upper, frozen) = self.overlay.into_parts();
        (frozen.0, diff)
    }
}

impl<'a, D: BlockDriver> WorldFork<&'a mut BlockFs<TimeTravelVolume<D>>> {
    /// Captures an O(1) CoW [`TimeTravelVolume`] checkpoint directly on a [`BlockFs`] before
    /// opening a transactional [`WorldFork`] over it.
    pub fn begin_with_time_travel(
        fs: &'a mut BlockFs<TimeTravelVolume<D>>,
        label: &[u8],
        now_ns: u64,
        extra_lock_ns: u64,
    ) -> Result<Self, FsError> {
        let anchor = fs
            .driver_mut()?
            .checkpoint(label, now_ns, extra_lock_ns)
            .map_err(map_time_travel_err)?;
        Ok(Self::begin_with_anchor(fs, anchor))
    }
}

impl<B: FileSystem> ReadOnlyFileSystem for WorldFork<B> {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        self.overlay.stat(path)
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        self.overlay.read_file(path, offset, buf)
    }

    fn read_all(&self, path: VfsPath<'_>) -> Result<Vec<u8>, FsError> {
        self.overlay.read_all(path)
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        self.overlay.read_dir(path)
    }

    fn exists(&self, path: VfsPath<'_>) -> Result<bool, FsError> {
        self.overlay.exists(path)
    }
}

impl<B: FileSystem> FileSystem for WorldFork<B> {
    fn write_file(
        &mut self,
        path: VfsPath<'_>,
        offset: u64,
        data: &[u8],
    ) -> Result<usize, FsError> {
        self.overlay.write_file(path, offset, data)
    }

    fn write_all(&mut self, path: VfsPath<'_>, data: &[u8]) -> Result<(), FsError> {
        self.overlay.write_all(path, data)
    }

    fn truncate(&mut self, path: VfsPath<'_>, len: u64) -> Result<(), FsError> {
        self.overlay.truncate(path, len)
    }

    fn create_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        self.overlay.create_dir(path)
    }

    fn create_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        self.overlay.create_dir_all(path)
    }

    fn remove_file(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        self.overlay.remove_file(path)
    }

    fn remove_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        self.overlay.remove_dir(path)
    }

    fn remove_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        self.overlay.remove_dir_all(path)
    }

    fn rename(&mut self, from: VfsPath<'_>, to: VfsPath<'_>) -> Result<(), FsError> {
        self.overlay.rename(from, to)
    }

    fn sync(&mut self) -> Result<(), FsError> {
        self.overlay.sync()
    }
}

/// Iteratively collects every non-root `(path, FileKind)` under `fs` (zero recursion).
fn collect_tree_kinds<F: ReadOnlyFileSystem + ?Sized>(
    fs: &F,
) -> Result<BTreeMap<VfsPathBuf, FileKind>, FsError> {
    let mut out = BTreeMap::new();
    let mut stack = Vec::new();
    stack.push(VfsPathBuf::root());
    while let Some(dir) = stack.pop() {
        let entries = fs.read_dir(dir.as_path())?;
        for entry in entries {
            let child = dir.join_segment(entry.name.as_str())?;
            out.insert(child.clone(), entry.kind);
            match entry.kind {
                FileKind::Dir => stack.push(child),
                FileKind::File => {}
            }
        }
    }
    Ok(out)
}

/// Applies `diff` to `base` in 4 conflict-free phases (file deletes -> deepest-first dir deletes
/// -> shallowest-first dir creates -> file writes).
fn apply_world_diff<B: FileSystem>(base: &mut B, diff: &WorldDiff) -> Result<(), FsError> {
    // Phase 1: delete removed files (and files being replaced by directories).
    for change in &diff.changes {
        if let WorldChange::Deleted(path) = change {
            base.remove_file(path.as_path())?;
        }
    }

    // Phase 2: delete removed directories deepest-first so every `remove_dir` sees an empty dir.
    let mut deleted_dirs: Vec<VfsPath<'_>> = Vec::new();
    for change in &diff.changes {
        if let WorldChange::DirDeleted(path) = change {
            deleted_dirs.push(path.as_path());
        }
    }
    deleted_dirs.sort_by(|a, b| {
        path_depth(*b).cmp(&path_depth(*a)).then_with(|| b.cmp(a))
    });
    for dir in deleted_dirs {
        base.remove_dir(dir)?;
    }

    // Phase 3: create new directories shallowest-first so parents exist before children.
    let mut created_dirs: Vec<VfsPath<'_>> = Vec::new();
    for change in &diff.changes {
        if let WorldChange::DirCreated(path) = change {
            created_dirs.push(path.as_path());
        }
    }
    created_dirs.sort_by(|a, b| {
        path_depth(*a).cmp(&path_depth(*b)).then_with(|| a.cmp(b))
    });
    for dir in created_dirs {
        base.create_dir(dir)?;
    }

    // Phase 4: write all newly created and modified files.
    for change in &diff.changes {
        match change {
            WorldChange::Created(path, bytes) | WorldChange::Modified(path, bytes) => {
                base.write_all(path.as_path(), bytes)?;
            }
            WorldChange::Deleted(_)
            | WorldChange::DirCreated(_)
            | WorldChange::DirDeleted(_) => {}
        }
    }

    Ok(())
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::String;
    use alloc::vec;
    use alloc::vec::Vec;
    use core::sync::atomic::{AtomicU64, Ordering};

    use crate::block_fs::BlockFs;
    use crate::namespace::{
        MountMode, MountTable, SyntheticFs, WorldChange, WorldFork,
    };
    use crate::storage::{SimBlockVol, TimeTravelVolume};
    use crate::vfs::{FileKind, FileSystem, FsError, MemFs, ReadOnlyFileSystem, VfsPath, VfsPathBuf};

    fn p(raw: &str) -> VfsPath<'_> {
        VfsPath::parse(raw).expect("valid test VfsPath")
    }

    #[test]
    fn synthetic_fs_serves_live_dynamic_and_static_virtual_files() {
        let counter = AtomicU64::new(1);
        let mut proc_fs = SyntheticFs::new();
        proc_fs
            .register_file(p("stats"), |path| {
                let tick = counter.fetch_add(1, Ordering::Relaxed);
                Ok(format!("path={} tick={tick}\n", path.as_str()).into_bytes())
            })
            .expect("register stats");
        proc_fs
            .register_str(p("db/tables.tab"), "[[name rows]; [users 42]]")
            .expect("register tables");

        // Duplicate, ancestor-conflict, and root registrations are refused cleanly.
        assert_eq!(proc_fs.register_str(p("stats"), "dup"), Err(FsError::AlreadyExists));
        assert_eq!(proc_fs.register_str(p("stats/child"), "x"), Err(FsError::NotADirectory));
        assert_eq!(proc_fs.register_str(p("db"), "x"), Err(FsError::IsADirectory));
        assert_eq!(proc_fs.register_str(VfsPath::ROOT, "x"), Err(FsError::IsADirectory));

        let first = proc_fs.read_all(p("stats")).expect("first live read");
        let second = proc_fs.read_all(p("stats")).expect("second live read");
        assert_eq!(first, b"path=stats tick=1\n");
        assert_eq!(second, b"path=stats tick=2\n");

        // Synthesized intermediate directory `db` and root listing.
        assert_eq!(proc_fs.stat(p("db")).expect("stat db").kind, FileKind::Dir);
        let root_names: Vec<String> = proc_fs
            .read_dir(VfsPath::ROOT)
            .expect("read_dir root")
            .into_iter()
            .map(|e| e.name)
            .collect();
        assert_eq!(root_names, vec![String::from("db"), String::from("stats")]);

        // Range read via `read_file`.
        let mut slice = [0u8; 6];
        let n = proc_fs.read_file(p("db/tables.tab"), 2, &mut slice).expect("read_file range");
        assert_eq!(n, 6);
        assert_eq!(&slice, b"name r");
    }

    #[test]
    fn mount_table_longest_prefix_union_root_ro_refusal_and_cross_mount_rename() {
        let mut root_fs = MemFs::new();
        root_fs.write_all(p("readme.txt"), b"root-readme").expect("root write");

        let mut work_fs = MemFs::new();
        work_fs.write_all(p("draft.txt"), b"hello").expect("work write");

        let mut nested_ro = MemFs::new();
        nested_ro.write_all(p("pinned.txt"), b"immutable").expect("nested write");

        let mut proc_fs = SyntheticFs::new();
        proc_fs.register_str(p("metrics"), "ops=7").expect("register metrics");

        let mut ns = MountTable::new();
        ns.mount_rw(VfsPath::ROOT, &mut root_fs).expect("mount root");
        ns.mount_rw(p("work"), &mut work_fs).expect("mount work");
        ns.mount_ro(p("work/ro"), &nested_ro).expect("mount nested ro");
        ns.mount_ro(p("proc"), &proc_fs).expect("mount proc");
        assert_eq!(ns.mount_count(), 4);

        // Root `read_dir` merges root mount entries with synthetic mountpoint dirs cleanly.
        let root_entries: Vec<(String, FileKind)> = ns
            .read_dir(VfsPath::ROOT)
            .expect("read root")
            .into_iter()
            .map(|e| (e.name, e.kind))
            .collect();
        assert_eq!(
            root_entries,
            vec![
                (String::from("proc"), FileKind::Dir),
                (String::from("readme.txt"), FileKind::File),
                (String::from("work"), FileKind::Dir),
            ]
        );

        // Longest-prefix resolution routes `work/ro/pinned.txt` to `nested_ro` (ReadOnly).
        let (pref, rel, mode) = ns
            .resolve_mount(p("work/ro/pinned.txt"))
            .expect("resolve")
            .expect("matched mount");
        assert_eq!(pref, p("work/ro"));
        assert_eq!(rel, VfsPathBuf::parse("pinned.txt").expect("rel"));
        assert_eq!(mode, MountMode::ReadOnly);
        assert_eq!(ns.read_all(p("work/ro/pinned.txt")).expect("read ro"), b"immutable");
        assert_eq!(ns.read_all(p("proc/metrics")).expect("read proc"), b"ops=7");

        // Writes to read-only mounts fail cleanly with `FsError::ReadOnly`.
        assert_eq!(ns.write_all(p("work/ro/pinned.txt"), b"nope"), Err(FsError::ReadOnly));
        assert_eq!(ns.write_all(p("proc/metrics"), b"nope"), Err(FsError::ReadOnly));
        assert_eq!(ns.create_dir(p("proc/sub")), Err(FsError::ReadOnly));
        assert_eq!(ns.remove_file(p("work/ro/pinned.txt")), Err(FsError::ReadOnly));

        // Same-mount rename succeeds; cross-mount rename is refused cleanly without data loss.
        ns.rename(p("work/draft.txt"), p("work/final.txt")).expect("same-mount rename");
        assert_eq!(ns.read_all(p("work/final.txt")).expect("read renamed"), b"hello");
        assert!(matches!(
            ns.rename(p("work/final.txt"), p("moved.txt")),
            Err(FsError::InvalidOperation(_))
        ));
        assert_eq!(ns.read_all(p("work/final.txt")).expect("still intact"), b"hello");
        assert_eq!(ns.stat(p("moved.txt")), Err(FsError::NotFound));

        // Removing an active mountpoint or its ancestor is refused.
        assert!(matches!(ns.remove_dir(p("work")), Err(FsError::InvalidOperation(_))));
        assert!(matches!(ns.remove_dir_all(p("work")), Err(FsError::InvalidOperation(_))));

        // `sync()` fans out across all writable mounts while ignoring read-only mounts.
        ns.sync().expect("fan-out sync");
    }

    #[test]
    fn world_fork_commit_and_abort_with_kind_swaps_and_audit_diff() {
        let mut base = MemFs::new();
        base.write_all(p("keep.txt"), b"unchanged").expect("keep");
        base.write_all(p("edit.txt"), b"v1").expect("edit");
        base.write_all(p("gone.txt"), b"bye").expect("gone");
        base.write_all(p("file_to_dir"), b"was-file").expect("file_to_dir");
        base.create_dir(p("dir_to_file")).expect("dir_to_file");
        base.write_all(p("dir_to_file/nested.txt"), b"old").expect("nested");

        // 1. Speculative fork that aborts: base remains 100% untouched, diff captures audit trail.
        {
            let mut fork = WorldFork::begin(&mut base);
            fork.write_all(p("edit.txt"), b"speculative").expect("spec edit");
            fork.remove_file(p("gone.txt")).expect("spec del");
            fork.write_all(p("ephemeral.txt"), b"temp").expect("spec create");
            let aborted_diff = fork.abort();
            assert!(aborted_diff.is_complete());
            assert_eq!(aborted_diff.len(), 3);
        }
        assert_eq!(base.read_all(p("edit.txt")).expect("base untouched"), b"v1");
        assert_eq!(base.read_all(p("gone.txt")).expect("base untouched"), b"bye");
        assert_eq!(base.stat(p("ephemeral.txt")), Err(FsError::NotFound));

        // 2. Speculative fork with edits, deletes, kind swaps (file<->dir), and commit!
        let committed_diff = {
            let mut fork = WorldFork::begin(&mut base);
            // Modifying and restoring original bytes produces zero net diff for `keep.txt`.
            fork.write_all(p("keep.txt"), b"temp").expect("touch keep");
            fork.write_all(p("keep.txt"), b"unchanged").expect("restore keep");

            fork.write_all(p("edit.txt"), b"v2").expect("modify edit");
            fork.remove_file(p("gone.txt")).expect("delete gone");

            // Swap regular file `file_to_dir` -> directory with a child file.
            fork.remove_file(p("file_to_dir")).expect("rm file_to_dir");
            fork.create_dir(p("file_to_dir")).expect("mkdir file_to_dir");
            fork.write_all(p("file_to_dir/child.txt"), b"hello").expect("write child");

            // Swap directory `dir_to_file` -> regular file.
            fork.remove_dir_all(p("dir_to_file")).expect("rmdir dir_to_file");
            fork.write_all(p("dir_to_file"), b"now-file").expect("write dir_to_file");

            fork.commit().expect("commit world fork")
        };

        assert!(committed_diff.is_complete());
        assert_eq!(
            committed_diff.changes(),
            &[
                WorldChange::DirDeleted(VfsPathBuf::parse("dir_to_file").expect("p")),
                WorldChange::Created(
                    VfsPathBuf::parse("dir_to_file").expect("p"),
                    b"now-file".to_vec()
                ),
                WorldChange::Deleted(VfsPathBuf::parse("dir_to_file/nested.txt").expect("p")),
                WorldChange::Modified(
                    VfsPathBuf::parse("edit.txt").expect("p"),
                    b"v2".to_vec()
                ),
                WorldChange::Deleted(VfsPathBuf::parse("file_to_dir").expect("p")),
                WorldChange::DirCreated(VfsPathBuf::parse("file_to_dir").expect("p")),
                WorldChange::Created(
                    VfsPathBuf::parse("file_to_dir/child.txt").expect("p"),
                    b"hello".to_vec()
                ),
                WorldChange::Deleted(VfsPathBuf::parse("gone.txt").expect("p")),
            ]
        );

        assert_eq!(base.read_all(p("keep.txt")).expect("keep"), b"unchanged");
        assert_eq!(base.read_all(p("edit.txt")).expect("edit"), b"v2");
        assert_eq!(base.stat(p("gone.txt")), Err(FsError::NotFound));
        assert_eq!(base.read_all(p("file_to_dir/child.txt")).expect("child"), b"hello");
        assert_eq!(base.read_all(p("dir_to_file")).expect("dir_to_file"), b"now-file");
    }

    #[test]
    fn world_fork_with_time_travel_checkpoint_anchor_preserves_historical_snapshot() {
        let backing = SimBlockVol::<160, 32>::new();
        let ttv = TimeTravelVolume::format(backing, 32).expect("format TimeTravelVolume");
        let mut fs = BlockFs::format(ttv).expect("format BlockFs");
        fs.write_all(p("config.tab"), b"{version: 1}").expect("seed config");

        let diff = {
            let mut fork = WorldFork::begin_with_time_travel(&mut fs, b"pre-upgrade", 10_000, 0)
                .expect("anchored fork");
            assert!(fork.checkpoint_anchor().is_some());
            fork.write_all(p("config.tab"), b"{version: 2}").expect("upgrade config");
            fork.commit().expect("commit anchored fork")
        };

        let anchor = diff.checkpoint_anchor.expect("checkpoint anchor recorded in diff");
        assert_eq!(fs.read_all(p("config.tab")).expect("live v2"), b"{version: 2}");

        // Historical read-only snapshot at `anchor` still holds exact pre-fork state!
        let snap_drv = fs.driver().open_at(anchor).expect("open_at anchor");
        let snap_fs = BlockFs::open_read_only(snap_drv).expect("open_read_only BlockFs");
        assert_eq!(snap_fs.read_all(p("config.tab")).expect("snap v1"), b"{version: 1}");
    }
}
