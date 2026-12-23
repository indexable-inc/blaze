//! Composable `#![no_std]` virtual filesystem capability layer (`bstd::vfs`).
//!
//! Application code written once against [`ReadOnlyFileSystem`] or [`FileSystem`]
//! (`&dyn FileSystem` / `<F: FileSystem>`) runs identically across:
//! - Any raw [`blaze_storage::BlockDriver`] via [`crate::block_fs::BlockFs`],
//! - Time-traveling read-only block snapshots via [`crate::block_fs::BlockFs::open_read_only`],
//! - The host OS filesystem via [`OsFs`] (capability-rooted over [`blaze_runtime::fs::Dir`]),
//! - Composable VFS combinators: [`ReadOnlyFs`], [`SubtreeFs`], [`OverlayFs`], and [`MemFs`].
//!
//! Every path is validated upfront into a proof-carrying [`VfsPath`] (normalized relative path
//! rejecting leading `/`, Windows drive prefixes, `..`, `.`, empty segments, `\`, and NUL bytes),
//! making capability-root escape impossible by construction.

#![forbid(unsafe_code)]

#![cfg_attr(not(test), no_std)]
#![deny(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(
    allocator_ext,
    atomic_internals,
    auto_traits,
    coerce_unsized,
    const_cmp,
    const_trait_impl,
    contracts,
    core_intrinsics,
    custom_inner_attributes,
    default_field_values,
    fn_static,
    freeze,
    generic_atomic,
    intrinsics,
    macro_attr,
    marker_trait_attr,
    negative_impls,
    portable_simd,
    register_tool,
    rustc_attrs,
    specialization,
    thread_local,
    type_info,
    unsize
)]
#![allow(
    internal_features,
    reason = "`core_intrinsics` for the one reflection intrinsic `own::raw` asks directly \
              (`type_id_vtable`, of an unsized type); `atomic_internals` for the bound of \
              `Atomic<T>` (`AtomicPrimitive`), which `own`'s one `Owns` impl for every atomic \
              has to name; `rustc_attrs` for `#[rustc_comptime]` on `own`'s walk, which calls \
              reflection's compile-time-only functions and so is compile-time-only itself"
)]
#![allow(
    incomplete_features,
    reason = "`contracts`: nightly's `#[core::contracts::ensures]`, the one contract form both \
              builders read"
)]
#![register_tool(blaze)]

extern crate alloc;

pub mod block_fs;
pub mod namespace;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use blaze_int::Int as _;

use blaze_runtime::cx::Cx;
use blaze_runtime::fs::{
    Content, Dir, EntryKind, FsError as DirFsError, FsKind, ReadWrite, RemoveAllOpts, Unsynced,
    WalkError, WalkLimits,
};
use blaze_runtime::mem::Bytes;
use blaze_runtime::path::Path as RelPath;

/// Maximum UTF-8 byte length of any validated [`VfsPath`].
pub const MAX_PATH_LEN: usize = 4096;

/// Maximum UTF-8 byte length of a single path segment (POSIX `NAME_MAX`).
pub const MAX_NAME_LEN: usize = 255;

// ============================================================================
// Proof-Carrying Validated Relative Paths (`VfsPath` / `VfsPathBuf`)
// ============================================================================

/// Reason a raw string was rejected by [`VfsPath::parse`] or [`VfsPathBuf::parse`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum VfsPathError {
    /// Leading `/` or drive prefix (e.g. `C:`) attempting to escape the capability root.
    AbsolutePath,
    /// Path contains a `..` parent-traversal segment.
    ParentTraversal,
    /// Path contains a `.` current-directory segment (non-canonical).
    DotSegment,
    /// Path contains a leading/trailing `/` or consecutive `//` empty segment.
    EmptySegment,
    /// Path contains an embedded NUL (`\0`) byte.
    NulByte,
    /// Path contains a backslash (`\`) separator.
    Backslash,
    /// A single segment exceeded [`MAX_NAME_LEN`] bytes.
    SegmentTooLong { len: usize, max: usize },
    /// Total path exceeded [`MAX_PATH_LEN`] bytes.
    PathTooLong { len: usize, max: usize },
}

impl fmt::Display for VfsPathError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            VfsPathError::AbsolutePath => {
                f.write_str("bstd::vfs: absolute or drive-prefixed path escapes capability root")
            }
            VfsPathError::ParentTraversal => {
                f.write_str("bstd::vfs: `..` segment cannot escape capability root")
            }
            VfsPathError::DotSegment => {
                f.write_str("bstd::vfs: non-canonical `.` segment in VfsPath")
            }
            VfsPathError::EmptySegment => {
                f.write_str("bstd::vfs: empty segment (trailing `/` or `//`) in VfsPath")
            }
            VfsPathError::NulByte => f.write_str("bstd::vfs: NUL byte forbidden in VfsPath"),
            VfsPathError::Backslash => f.write_str("bstd::vfs: backslash forbidden in VfsPath"),
            VfsPathError::SegmentTooLong { len, max } => {
                write!(f, "bstd::vfs: path segment length {len} exceeds maximum {max}")
            }
            VfsPathError::PathTooLong { len, max } => {
                write!(f, "bstd::vfs: path length {len} exceeds maximum {max}")
            }
        }
    }
}

impl core::error::Error for VfsPathError {}

/// Validates `raw` at compile time or run time, enforcing canonical relative path invariants.
const fn validate_vfs_path(raw: &str) -> Result<(), VfsPathError> {
    let bytes = raw.as_bytes();
    if bytes.len() > MAX_PATH_LEN {
        return Err(VfsPathError::PathTooLong { len: bytes.len(), max: MAX_PATH_LEN });
    }
    if bytes.is_empty() {
        return Ok(());
    }
    if bytes[0] == b'/' || (bytes.len() >= 2 && bytes[1] == b':') {
        return Err(VfsPathError::AbsolutePath);
    }

    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == 0 {
            return Err(VfsPathError::NulByte);
        }
        if bytes[i] == b'\\' {
            return Err(VfsPathError::Backslash);
        }
        i += 1;
    }

    let mut seg_start = 0usize;
    let mut pos = 0usize;
    while pos <= bytes.len() {
        if pos == bytes.len() || bytes[pos] == b'/' {
            let seg_len = pos - seg_start;
            if seg_len == 0 {
                return Err(VfsPathError::EmptySegment);
            }
            if seg_len > MAX_NAME_LEN {
                return Err(VfsPathError::SegmentTooLong { len: seg_len, max: MAX_NAME_LEN });
            }
            if seg_len == 1 && bytes[seg_start] == b'.' {
                return Err(VfsPathError::DotSegment);
            }
            if seg_len == 2 && bytes[seg_start] == b'.' && bytes[seg_start + 1] == b'.' {
                return Err(VfsPathError::ParentTraversal);
            }
            seg_start = pos + 1;
        }
        pos += 1;
    }

    Ok(())
}

/// Proof-carrying borrowed normalized relative path.
///
/// The empty string (`""`) denotes the capability root ([`VfsPath::ROOT`]). Every non-root path
/// consists of one or more `/`-separated non-empty UTF-8 segments (`<= 255` bytes each) containing
/// no `.`, `..`, `\`, or NUL bytes, with no leading or trailing `/` and no drive prefix.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VfsPath<'a>(&'a str);

impl<'a> VfsPath<'a> {
    /// The capability root directory (`""`).
    pub const ROOT: VfsPath<'static> = VfsPath("");

    /// Parses and validates `raw` into a proof-carrying [`VfsPath`].
    #[inline]
    pub const fn parse(raw: &'a str) -> Result<Self, VfsPathError> {
        match validate_vfs_path(raw) {
            Ok(()) => Ok(Self(raw)),
            Err(err) => Err(err),
        }
    }

    /// Returns `true` if this path denotes the capability root.
    #[inline]
    #[must_use]
    pub const fn is_root(self) -> bool {
        self.0.is_empty()
    }

    /// Underlying normalized relative path string (`""` for root).
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'a str {
        self.0
    }

    /// Iterator over the `/`-separated path segments (empty for [`VfsPath::ROOT`]).
    #[inline]
    pub fn segments(self) -> VfsSegments<'a> {
        VfsSegments { rest: self.0 }
    }

    /// Parent directory path, or `None` if `self` is [`VfsPath::ROOT`].
    #[must_use]
    pub fn parent(self) -> Option<VfsPath<'a>> {
        if self.0.is_empty() {
            return None;
        }
        match rfind_slash(self.0.as_bytes()) {
            Some(slash) => self.0.get(..slash).map(VfsPath),
            None => Some(VfsPath::ROOT),
        }
    }

    /// Final path segment, or `None` if `self` is [`VfsPath::ROOT`].
    #[must_use]
    pub fn file_name(self) -> Option<&'a str> {
        if self.0.is_empty() {
            return None;
        }
        match rfind_slash(self.0.as_bytes()) {
            Some(slash) => self.0.get(slash + 1..),
            None => Some(self.0),
        }
    }

    /// Returns `true` if `self` is strictly beneath `ancestor` (whole-segment prefix check).
    #[must_use]
    pub fn is_descendant_of(self, ancestor: VfsPath<'_>) -> bool {
        if self.0.is_empty() {
            return false;
        }
        if ancestor.0.is_empty() {
            return true;
        }
        let Some(rest) = self.0.strip_prefix(ancestor.0) else {
            return false;
        };
        rest.as_bytes().first() == Some(&b'/')
    }

    /// Converts this borrowed path into an owned [`VfsPathBuf`].
    #[must_use]
    pub fn to_owned_buf(self) -> VfsPathBuf {
        VfsPathBuf(String::from(self.0))
    }
}

impl fmt::Display for VfsPath<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            f.write_str(".")
        } else {
            f.write_str(self.0)
        }
    }
}

impl fmt::Debug for VfsPath<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "VfsPath({:?})", self.0)
    }
}

impl<'a> TryFrom<&'a str> for VfsPath<'a> {
    type Error = VfsPathError;

    #[inline]
    fn try_from(raw: &'a str) -> Result<Self, Self::Error> {
        Self::parse(raw)
    }
}

/// Zero-allocation iterator over the segments of a [`VfsPath`].
#[derive(Clone, Copy, Debug)]
pub struct VfsSegments<'a> {
    rest: &'a str,
}

impl<'a> Iterator for VfsSegments<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<Self::Item> {
        if self.rest.is_empty() {
            return None;
        }
        match find_slash(self.rest.as_bytes()) {
            Some(idx) => {
                let seg = self.rest.get(..idx)?;
                self.rest = self.rest.get(idx + 1..).unwrap_or("");
                Some(seg)
            }
            None => {
                let seg = self.rest;
                self.rest = "";
                Some(seg)
            }
        }
    }
}

/// Owned, proof-carrying validated relative path.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VfsPathBuf(String);

impl VfsPathBuf {
    /// Returns the owned root path (`""`).
    #[inline]
    #[must_use]
    pub const fn root() -> Self {
        Self(String::new())
    }

    /// Parses and validates `raw` into an owned [`VfsPathBuf`].
    pub fn parse(raw: &str) -> Result<Self, VfsPathError> {
        let checked = VfsPath::parse(raw)?;
        Ok(Self(String::from(checked.as_str())))
    }

    /// Borrows this owned path as a [`VfsPath`].
    #[inline]
    #[must_use]
    pub fn as_path(&self) -> VfsPath<'_> {
        VfsPath(self.0.as_str())
    }

    /// Underlying normalized relative string (`""` for root).
    #[inline]
    #[must_use]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    /// Returns `true` if this path denotes the capability root.
    #[inline]
    #[must_use]
    pub fn is_root(&self) -> bool {
        self.0.is_empty()
    }

    /// Joins `rel` beneath `self`, enforcing [`MAX_PATH_LEN`].
    pub fn join(&self, rel: VfsPath<'_>) -> Result<Self, VfsPathError> {
        if self.is_root() {
            return Ok(rel.to_owned_buf());
        }
        if rel.is_root() {
            return Ok(Self(self.0.clone()));
        }
        let total = self.0.len().saturating_add(1).saturating_add(rel.as_str().len());
        if total > MAX_PATH_LEN {
            return Err(VfsPathError::PathTooLong { len: total, max: MAX_PATH_LEN });
        }
        let mut out = String::with_capacity(total);
        out.push_str(self.0.as_str());
        out.push('/');
        out.push_str(rel.as_str());
        Ok(Self(out))
    }

    /// Validates a single path segment; `at_root` also rejects Windows drive prefixes (`C:`).
    const fn validate_segment(segment: &str, at_root: bool) -> Result<(), VfsPathError> {
        let bytes = segment.as_bytes();
        if bytes.is_empty() {
            return Err(VfsPathError::EmptySegment);
        }
        if bytes.len() > MAX_NAME_LEN {
            return Err(VfsPathError::SegmentTooLong { len: bytes.len(), max: MAX_NAME_LEN });
        }
        if at_root && bytes.len() >= 2 && bytes[1] == b':' {
            return Err(VfsPathError::AbsolutePath);
        }
        if bytes.len() == 1 && bytes[0] == b'.' {
            return Err(VfsPathError::DotSegment);
        }
        if bytes.len() == 2 && bytes[0] == b'.' && bytes[1] == b'.' {
            return Err(VfsPathError::ParentTraversal);
        }
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == 0 {
                return Err(VfsPathError::NulByte);
            }
            if bytes[i] == b'\\' {
                return Err(VfsPathError::Backslash);
            }
            if bytes[i] == b'/' {
                return Err(VfsPathError::EmptySegment);
            }
            i += 1;
        }
        Ok(())
    }

    /// Joins a single validated path segment beneath `self`.
    pub fn join_segment(&self, segment: &str) -> Result<Self, VfsPathError> {
        Self::validate_segment(segment, self.is_root())?;
        if self.is_root() {
            return Ok(Self(String::from(segment)));
        }
        let total = self.0.len().saturating_add(1).saturating_add(segment.len());
        if total > MAX_PATH_LEN {
            return Err(VfsPathError::PathTooLong { len: total, max: MAX_PATH_LEN });
        }
        let mut out = String::with_capacity(total);
        out.push_str(self.0.as_str());
        out.push('/');
        out.push_str(segment);
        Ok(Self(out))
    }

    /// Parent directory path, or `None` if `self` is root.
    #[must_use]
    pub fn parent(&self) -> Option<VfsPath<'_>> {
        self.as_path().parent()
    }

    /// Final path segment, or `None` if `self` is root.
    #[must_use]
    pub fn file_name(&self) -> Option<&str> {
        self.as_path().file_name()
    }

    /// Returns `true` if `self` is strictly beneath `ancestor`.
    #[must_use]
    pub fn is_descendant_of(&self, ancestor: VfsPath<'_>) -> bool {
        self.as_path().is_descendant_of(ancestor)
    }
}

impl fmt::Display for VfsPathBuf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.as_path(), f)
    }
}

impl fmt::Debug for VfsPathBuf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "VfsPathBuf({:?})", self.0)
    }
}

impl TryFrom<&str> for VfsPathBuf {
    type Error = VfsPathError;

    fn try_from(raw: &str) -> Result<Self, Self::Error> {
        Self::parse(raw)
    }
}

#[inline]
fn find_slash(bytes: &[u8]) -> Option<usize> {
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes.get(i) == Some(&b'/') {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[inline]
fn rfind_slash(bytes: &[u8]) -> Option<usize> {
    let mut i = bytes.len();
    while let Some(prev) = i.checked_sub(1) {
        i = prev;
        if bytes.get(i) == Some(&b'/') {
            return Some(i);
        }
    }
    None
}

// ============================================================================
// Metadata, Directory Entries & Typed Errors
// ============================================================================

/// Kind of a filesystem entry.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FileKind {
    /// Regular byte-addressed file.
    File,
    /// Directory containing named child entries.
    Dir,
}

/// Metadata returned by [`ReadOnlyFileSystem::stat`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FileMeta {
    pub kind: FileKind,
    pub size: u64,
    pub created_ns: u64,
    pub modified_ns: u64,
    pub ino: u64,
}

/// One child entry returned by [`ReadOnlyFileSystem::read_dir`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DirEntry {
    pub name: String,
    pub kind: FileKind,
    pub size: u64,
    pub ino: u64,
}

/// Typed error surface for [`ReadOnlyFileSystem`] and [`FileSystem`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum FsError {
    /// Path or parent directory does not exist.
    NotFound,
    /// Target path already exists.
    AlreadyExists,
    /// Expected a directory, found a regular file.
    NotADirectory,
    /// Expected a regular file, found a directory.
    IsADirectory,
    /// Attempted `remove_dir` or directory-replacing `rename` on a non-empty directory.
    DirectoryNotEmpty,
    /// Mutation attempted on a read-only filesystem or mount.
    ReadOnly,
    /// Path validation failed.
    InvalidPath(VfsPathError),
    /// Operation violated a filesystem invariant (e.g. removing root or renaming dir into self).
    InvalidOperation(&'static str),
    /// Backing store or volume has no free blocks remaining.
    OutOfSpace,
    /// File size exceeded the filesystem's addressable limit.
    FileTooLarge,
    /// Checksum mismatch, torn block, or structurally invalid on-disk metadata.
    Corrupt(&'static str),
    /// Lossless error message from an underlying OS or device driver.
    Io(String),
}

impl From<VfsPathError> for FsError {
    #[inline]
    fn from(err: VfsPathError) -> Self {
        FsError::InvalidPath(err)
    }
}

impl fmt::Display for FsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FsError::NotFound => f.write_str("bstd::vfs: not found"),
            FsError::AlreadyExists => f.write_str("bstd::vfs: already exists"),
            FsError::NotADirectory => f.write_str("bstd::vfs: not a directory"),
            FsError::IsADirectory => f.write_str("bstd::vfs: is a directory"),
            FsError::DirectoryNotEmpty => f.write_str("bstd::vfs: directory not empty"),
            FsError::ReadOnly => f.write_str("bstd::vfs: read-only filesystem"),
            FsError::InvalidPath(err) => fmt::Display::fmt(err, f),
            FsError::InvalidOperation(msg) => write!(f, "bstd::vfs: invalid operation: {msg}"),
            FsError::OutOfSpace => f.write_str("bstd::vfs: out of space"),
            FsError::FileTooLarge => f.write_str("bstd::vfs: file too large"),
            FsError::Corrupt(msg) => write!(f, "bstd::vfs: corrupt filesystem: {msg}"),
            FsError::Io(msg) => write!(f, "bstd::vfs: I/O error: {msg}"),
        }
    }
}

impl core::error::Error for FsError {}

// ============================================================================
// Core Composable Capability Traits (Dyn-Compatible!)
// ============================================================================

/// Read-only filesystem capability trait (dyn-compatible: `&dyn ReadOnlyFileSystem`).
pub trait ReadOnlyFileSystem {
    /// Returns metadata for the file or directory at `path`.
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError>;

    /// Reads up to `buf.len()` bytes from `path` starting at `offset`; returns bytes read
    /// (`0` at or past EOF).
    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError>;

    /// Reads the entire contents of the regular file at `path`.
    fn read_all(&self, path: VfsPath<'_>) -> Result<Vec<u8>, FsError> {
        let meta = self.stat(path)?;
        if meta.kind == FileKind::Dir {
            return Err(FsError::IsADirectory);
        }
        let total = usize::try_from(meta.size).map_err(|_| FsError::FileTooLarge)?;
        let mut out = Vec::new();
        out.try_reserve_exact(total).map_err(|_| FsError::OutOfSpace)?;
        out.resize(total, 0);
        let mut off = 0usize;
        while off < total {
            let Some(dst) = out.get_mut(off..total) else {
                break;
            };
            let n = self.read_file(path, off.widen_to::<u64>(), dst)?;
            if n == 0 {
                out.truncate(off);
                break;
            }
            if n > dst.len() {
                return Err(FsError::Corrupt("read_file returned more bytes than requested"));
            }
            off += n;
        }
        Ok(out)
    }

    /// Lists direct children of the directory at `path`, sorted lexicographically by name.
    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError>;

    /// Returns `Ok(true)` if `path` exists, `Ok(false)` on [`FsError::NotFound`], and propagates
    /// any underlying corruption or I/O failure.
    fn exists(&self, path: VfsPath<'_>) -> Result<bool, FsError> {
        match self.stat(path) {
            Ok(_) => Ok(true),
            Err(FsError::NotFound) => Ok(false),
            Err(err) => Err(err),
        }
    }
}

/// Read-write filesystem capability trait (dyn-compatible: `&mut dyn FileSystem`).
pub trait FileSystem: ReadOnlyFileSystem {
    /// Writes `data` into `path` at `offset`, creating the file if absent and zero-filling any
    /// gap between previous EOF and `offset` when `!data.is_empty()`. Returns bytes written.
    fn write_file(&mut self, path: VfsPath<'_>, offset: u64, data: &[u8])
    -> Result<usize, FsError>;

    /// Atomically creates or replaces `path` with the exact byte contents `data`.
    fn write_all(&mut self, path: VfsPath<'_>, data: &[u8]) -> Result<(), FsError>;

    /// Resizes an existing regular file at `path` to `len` bytes (zero-filling if grown).
    fn truncate(&mut self, path: VfsPath<'_>, len: u64) -> Result<(), FsError>;

    /// Creates a new empty directory at `path` (parent must exist; fails with
    /// [`FsError::AlreadyExists`] if anything is already at `path`).
    fn create_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError>;

    /// Recursively creates `path` and any missing parent directories.
    fn create_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Ok(());
        }
        let mut current = VfsPathBuf::root();
        for seg in path.segments() {
            current = current.join_segment(seg)?;
            match self.stat(current.as_path()) {
                Ok(meta) => {
                    if meta.kind != FileKind::Dir {
                        return Err(FsError::NotADirectory);
                    }
                }
                Err(FsError::NotFound) => {
                    self.create_dir(current.as_path())?;
                }
                Err(err) => return Err(err),
            }
        }
        Ok(())
    }

    /// Removes the regular file at `path`.
    fn remove_file(&mut self, path: VfsPath<'_>) -> Result<(), FsError>;

    /// Removes the empty directory at `path`.
    fn remove_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError>;

    /// Removes the directory at `path` and all descendants beneath it.
    fn remove_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError>;

    /// Atomically renames `from` to `to` with POSIX replacement semantics.
    fn rename(&mut self, from: VfsPath<'_>, to: VfsPath<'_>) -> Result<(), FsError>;

    /// Flushes all pending filesystem changes durably to backing storage.
    fn sync(&mut self) -> Result<(), FsError>;
}

// Forward even the methods with defaults so wrapped filesystems retain their overrides.
impl<T: ReadOnlyFileSystem + ?Sized> ReadOnlyFileSystem for &T {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        (**self).stat(path)
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        (**self).read_file(path, offset, buf)
    }

    fn read_all(&self, path: VfsPath<'_>) -> Result<Vec<u8>, FsError> {
        (**self).read_all(path)
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        (**self).read_dir(path)
    }

    fn exists(&self, path: VfsPath<'_>) -> Result<bool, FsError> {
        (**self).exists(path)
    }
}

impl<T: ReadOnlyFileSystem + ?Sized> ReadOnlyFileSystem for &mut T {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        (**self).stat(path)
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        (**self).read_file(path, offset, buf)
    }

    fn read_all(&self, path: VfsPath<'_>) -> Result<Vec<u8>, FsError> {
        (**self).read_all(path)
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        (**self).read_dir(path)
    }

    fn exists(&self, path: VfsPath<'_>) -> Result<bool, FsError> {
        (**self).exists(path)
    }
}

impl<F: ReadOnlyFileSystem> ReadOnlyFileSystem for ReadOnlyFs<F> {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        self.inner.stat(path)
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        self.inner.read_file(path, offset, buf)
    }

    fn read_all(&self, path: VfsPath<'_>) -> Result<Vec<u8>, FsError> {
        self.inner.read_all(path)
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        self.inner.read_dir(path)
    }

    fn exists(&self, path: VfsPath<'_>) -> Result<bool, FsError> {
        self.inner.exists(path)
    }
}

impl<F: ReadOnlyFileSystem> ReadOnlyFileSystem for SubtreeFs<F> {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        let full = self.resolve(path)?;
        self.inner.stat(full.as_path())
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        let full = self.resolve(path)?;
        self.inner.read_file(full.as_path(), offset, buf)
    }

    fn read_all(&self, path: VfsPath<'_>) -> Result<Vec<u8>, FsError> {
        let full = self.resolve(path)?;
        self.inner.read_all(full.as_path())
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        let full = self.resolve(path)?;
        self.inner.read_dir(full.as_path())
    }

    fn exists(&self, path: VfsPath<'_>) -> Result<bool, FsError> {
        let full = self.resolve(path)?;
        self.inner.exists(full.as_path())
    }
}

impl<T: FileSystem + ?Sized> FileSystem for &mut T {
    fn write_file(&mut self, path: VfsPath<'_>, offset: u64, data: &[u8]) -> Result<usize, FsError> {
        (**self).write_file(path, offset, data)
    }

    fn write_all(&mut self, path: VfsPath<'_>, data: &[u8]) -> Result<(), FsError> {
        (**self).write_all(path, data)
    }

    fn truncate(&mut self, path: VfsPath<'_>, len: u64) -> Result<(), FsError> {
        (**self).truncate(path, len)
    }

    fn create_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        (**self).create_dir(path)
    }

    fn create_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        (**self).create_dir_all(path)
    }

    fn remove_file(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        (**self).remove_file(path)
    }

    fn remove_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        (**self).remove_dir(path)
    }

    fn remove_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        (**self).remove_dir_all(path)
    }

    fn rename(&mut self, from: VfsPath<'_>, to: VfsPath<'_>) -> Result<(), FsError> {
        (**self).rename(from, to)
    }

    fn sync(&mut self) -> Result<(), FsError> {
        (**self).sync()
    }
}

impl<F: ReadOnlyFileSystem> FileSystem for ReadOnlyFs<F> {
    fn write_file(&mut self, _path: VfsPath<'_>, _offset: u64, _data: &[u8]) -> Result<usize, FsError> {
        Err(FsError::ReadOnly)
    }

    fn write_all(&mut self, _path: VfsPath<'_>, _data: &[u8]) -> Result<(), FsError> {
        Err(FsError::ReadOnly)
    }

    fn truncate(&mut self, _path: VfsPath<'_>, _len: u64) -> Result<(), FsError> {
        Err(FsError::ReadOnly)
    }

    fn create_dir(&mut self, _path: VfsPath<'_>) -> Result<(), FsError> {
        Err(FsError::ReadOnly)
    }

    fn create_dir_all(&mut self, _path: VfsPath<'_>) -> Result<(), FsError> {
        Err(FsError::ReadOnly)
    }

    fn remove_file(&mut self, _path: VfsPath<'_>) -> Result<(), FsError> {
        Err(FsError::ReadOnly)
    }

    fn remove_dir(&mut self, _path: VfsPath<'_>) -> Result<(), FsError> {
        Err(FsError::ReadOnly)
    }

    fn remove_dir_all(&mut self, _path: VfsPath<'_>) -> Result<(), FsError> {
        Err(FsError::ReadOnly)
    }

    fn rename(&mut self, _from: VfsPath<'_>, _to: VfsPath<'_>) -> Result<(), FsError> {
        Err(FsError::ReadOnly)
    }

    fn sync(&mut self) -> Result<(), FsError> {
        Err(FsError::ReadOnly)
    }
}

// ============================================================================
// OsFs: Capability-Rooted Host OS Filesystem Over `bstd::fs::Dir`
// ============================================================================

/// Capability-rooted host OS filesystem backed by [`blaze_runtime::fs::Dir`] and [`blaze_runtime::cx::Cx`].
///
/// Every path is validated via [`VfsPath`] and resolved strictly beneath `dir` through
/// `bstd::fs`'s driver effects (zero ambient `std::fs::` calls, works identically on macOS,
/// Linux, Windows, and `Io::sim`).
pub struct OsFs {
    dir: Dir<ReadWrite>,
    cx: Cx,
    dirty_files: BTreeSet<VfsPathBuf>,
    dirty_dirs: BTreeSet<VfsPathBuf>,
}

impl OsFs {
    /// Wraps a capability-rooted [`Dir<ReadWrite>`] and task [`Cx`] as a [`FileSystem`].
    #[inline]
    #[must_use]
    pub fn new(dir: Dir<ReadWrite>, cx: Cx) -> Self {
        Self { dir, cx, dirty_files: BTreeSet::new(), dirty_dirs: BTreeSet::new() }
    }

    /// Borrows the underlying [`Dir<ReadWrite>`] capability.
    #[inline]
    #[must_use]
    pub fn dir(&self) -> &Dir<ReadWrite> {
        &self.dir
    }

    /// Borrows the underlying task [`Cx`].
    #[inline]
    #[must_use]
    pub fn cx(&self) -> &Cx {
        &self.cx
    }

    fn to_rel(path: VfsPath<'_>) -> Result<RelPath, FsError> {
        if path.is_root() {
            return Err(FsError::InvalidOperation("root path cannot be converted to leaf Path"));
        }
        RelPath::new(path.as_str()).map_err(|_| FsError::InvalidPath(VfsPathError::EmptySegment))
    }

    fn map_dir_err(err: &DirFsError) -> FsError {
        match &err.kind {
            FsKind::NotFound => FsError::NotFound,
            FsKind::IsADirectory => FsError::IsADirectory,
            FsKind::NotADirectory => FsError::NotADirectory,
            FsKind::Exists => FsError::AlreadyExists,
            FsKind::OverQuota(_) => FsError::OutOfSpace,
            FsKind::TooLong { .. } => FsError::FileTooLarge,
            FsKind::Confined(_) => FsError::InvalidOperation("path confined beneath root"),
            FsKind::Stopped(_)
            | FsKind::Stale { .. }
            | FsKind::Moved { .. }
            | FsKind::Driver(_)
            | FsKind::Answered(_)
            | FsKind::Reserve(_)
            | FsKind::Reserving(_)
            | FsKind::NoRootDescriptor
            | FsKind::TwoContents { .. } => FsError::Io(format!("{err}")),
        }
    }

    fn mark_dirty_parent(&mut self, path: VfsPath<'_>) {
        if let Some(parent) = path.parent() {
            self.dirty_dirs.insert(parent.to_owned_buf());
        }
    }

    fn check_no_symlink_components(&self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Ok(());
        }
        let mut cur = VfsPathBuf::root();
        let segs: Vec<&str> = path.segments().collect();
        for (idx, seg) in segs.iter().enumerate() {
            cur = cur.join_segment(seg)?;
            let rel = Self::to_rel(cur.as_path())?;
            let seen = self.dir.look(&self.cx, &rel).map_err(|e| Self::map_dir_err(&e))?;
            match seen.look.kind {
                EntryKind::Link => {
                    return Err(FsError::InvalidOperation(
                        "symbolic links are not traversable in capability-rooted OsFs",
                    ));
                }
                EntryKind::Dir => {}
                EntryKind::File => {
                    if idx + 1 < segs.len() {
                        return Err(FsError::NotADirectory);
                    }
                }
                EntryKind::Gone => {
                    if idx + 1 < segs.len() {
                        return Err(FsError::NotFound);
                    }
                }
                EntryKind::Other | EntryKind::Unknown => {
                    return Err(FsError::InvalidOperation("unsupported filesystem entry kind"));
                }
            }
        }
        Ok(())
    }

    fn ensure_parent_dir(&self, path: VfsPath<'_>) -> Result<(), FsError> {
        let Some(parent) = path.parent() else {
            return Err(FsError::InvalidOperation("path has no parent directory"));
        };
        if parent.is_root() {
            return Ok(());
        }
        self.check_no_symlink_components(parent)?;
        let meta = self.stat(parent)?;
        if meta.kind != FileKind::Dir {
            return Err(FsError::NotADirectory);
        }
        Ok(())
    }

    fn raw_dir_is_empty(&self, path: VfsPath<'_>) -> Result<bool, FsError> {
        let entries = if path.is_root() {
            self.dir.own_entries(&self.cx).map_err(|e| Self::map_dir_err(&e))?
        } else {
            let rel = Self::to_rel(path)?;
            match self.dir.entries_confined(&self.cx, &rel).map_err(|e| Self::map_dir_err(&e))? {
                Some(e) => e,
                None => return Err(FsError::NotFound),
            }
        };
        Ok(entries.is_empty())
    }
}

impl ReadOnlyFileSystem for OsFs {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        if path.is_root() {
            // Root capability always represents the granted anchor directory.
            return Ok(FileMeta {
                kind: FileKind::Dir,
                size: 0,
                created_ns: 0,
                modified_ns: 0,
                ino: 0,
            });
        }
        let rel = Self::to_rel(path)?;
        // `Dir::look` uses `lstat` (never follows symbolic links out of the capability root).
        let seen = self.dir.look(&self.cx, &rel).map_err(|e| Self::map_dir_err(&e))?;
        let look = seen.look;
        let kind = match look.kind {
            EntryKind::File => FileKind::File,
            EntryKind::Dir => FileKind::Dir,
            EntryKind::Gone => return Err(FsError::NotFound),
            EntryKind::Link => {
                return Err(FsError::InvalidOperation(
                    "symbolic links are not traversable in capability-rooted OsFs",
                ));
            }
            EntryKind::Other | EntryKind::Unknown => {
                return Err(FsError::InvalidOperation("unsupported filesystem entry kind"));
            }
        };
        Ok(FileMeta {
            kind,
            size: if kind == FileKind::Dir { 0 } else { look.len },
            created_ns: look.changed_ns,
            modified_ns: look.modified_ns,
            ino: look.ino,
        })
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        let meta = self.stat(path)?;
        if meta.kind == FileKind::Dir {
            return Err(FsError::IsADirectory);
        }
        if buf.is_empty() {
            return Ok(0);
        }
        let rel = Self::to_rel(path)?;
        let reserve = buf.len().saturating_add(4096);
        self.cx
            .scratch(reserve, |scx| {
                let mut into = Bytes::with_capacity_in(scx.frame(), "bstd::vfs::os_read", buf.len())
                    .map_err(|s| FsError::Io(format!("{s}")))?;
                let n = self
                    .dir
                    .read_range_confined(scx, &rel, offset, buf.len(), &mut into)
                    .map_err(|e| Self::map_dir_err(&e))?;
                let slice = into.as_slice();
                let copy_len = n.min(buf.len()).min(slice.len());
                if let (Some(dst), Some(src)) = (buf.get_mut(..copy_len), slice.get(..copy_len)) {
                    dst.copy_from_slice(src);
                }
                Ok(copy_len)
            })
            .map_err(|s| FsError::Io(format!("{s}")))?
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        let entries = if path.is_root() {
            self.dir.own_entries(&self.cx).map_err(|e| Self::map_dir_err(&e))?
        } else {
            let meta = self.stat(path)?;
            if meta.kind != FileKind::Dir {
                return Err(FsError::NotADirectory);
            }
            let rel = Self::to_rel(path)?;
            match self.dir.entries_confined(&self.cx, &rel).map_err(|e| Self::map_dir_err(&e))? {
                Some(e) => e,
                None => return Err(FsError::NotFound),
            }
        };
        let mut out = Vec::with_capacity(entries.len());
        let base = path.to_owned_buf();
        for i in 0..entries.len() {
            let kind = match entries.kind(i) {
                EntryKind::Dir => FileKind::Dir,
                EntryKind::File => FileKind::File,
                EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => {
                    continue;
                }
            };
            let name = entries.name(i);
            if base.join_segment(name).is_err() {
                continue;
            }
            let look = entries.look(i);
            out.push(DirEntry {
                name: String::from(name),
                kind,
                size: if kind == FileKind::Dir { 0 } else { look.len },
                ino: look.ino,
            });
        }
        out.sort_by(|a, b| a.name.as_bytes().cmp(b.name.as_bytes()));
        Ok(out)
    }
}

impl FileSystem for OsFs {
    fn write_file(
        &mut self,
        path: VfsPath<'_>,
        offset: u64,
        data: &[u8],
    ) -> Result<usize, FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        self.check_no_symlink_components(path)?;
        self.ensure_parent_dir(path)?;
        let rel = Self::to_rel(path)?;
        // Open existing file first without truncating; create only when missing.
        let file = match self.dir.open(&self.cx, &rel) {
            Ok(f) => f,
            Err(ref err) if matches!(err.kind, FsKind::NotFound) => {
                self.dir.create(&self.cx, &rel).map_err(|e| Self::map_dir_err(&e))?
            }
            Err(err) => return Err(Self::map_dir_err(&err)),
        };
        let write_res = if data.is_empty() {
            Ok(())
        } else {
            file.write_at_unsynced(&self.cx, offset, data, Unsynced::No)
                .map_err(|e| Self::map_dir_err(&e))
        };
        // Linearly consume `File<ReadWrite>` on every path (both Ok and Err).
        let close_res = file.close_unsynced(Unsynced::No).map_err(|e| Self::map_dir_err(&e));
        write_res?;
        let _written = close_res?;
        self.dirty_files.insert(path.to_owned_buf());
        self.mark_dirty_parent(path);
        Ok(data.len())
    }

    fn write_all(&mut self, path: VfsPath<'_>, data: &[u8]) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        self.check_no_symlink_components(path)?;
        self.ensure_parent_dir(path)?;
        match self.stat(path) {
            Ok(meta) if meta.kind == FileKind::Dir => return Err(FsError::IsADirectory),
            Ok(_) | Err(FsError::NotFound) => {}
            Err(err) => return Err(err),
        }
        let rel = Self::to_rel(path)?;
        let _published = self
            .dir
            .publish_unsynced(&self.cx, &rel, Content::bytes(data), Unsynced::No)
            .map_err(|e| Self::map_dir_err(&e))?;
        self.dirty_files.insert(path.to_owned_buf());
        self.mark_dirty_parent(path);
        Ok(())
    }

    fn truncate(&mut self, path: VfsPath<'_>, len: u64) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        self.check_no_symlink_components(path)?;
        let rel = Self::to_rel(path)?;
        let file = self.dir.open(&self.cx, &rel).map_err(|e| Self::map_dir_err(&e))?;
        let set_res =
            file.set_len_unsynced(&self.cx, len, Unsynced::No).map_err(|e| Self::map_dir_err(&e));
        // Linearly consume `File<ReadWrite>` on every path.
        let close_res = file.close_unsynced(Unsynced::No).map_err(|e| Self::map_dir_err(&e));
        set_res?;
        let _written = close_res?;
        self.dirty_files.insert(path.to_owned_buf());
        Ok(())
    }

    fn create_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::AlreadyExists);
        }
        self.ensure_parent_dir(path)?;
        let rel = Self::to_rel(path)?;
        let _sub = self
            .dir
            .make_dir_unsynced(&self.cx, &rel, Unsynced::No)
            .map_err(|e| Self::map_dir_err(&e))?;
        self.mark_dirty_parent(path);
        Ok(())
    }

    fn remove_file(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        let meta = self.stat(path)?;
        if meta.kind == FileKind::Dir {
            return Err(FsError::IsADirectory);
        }
        let rel = Self::to_rel(path)?;
        self.dir
            .remove_unsynced(&self.cx, &rel, Unsynced::No)
            .map_err(|e| Self::map_dir_err(&e))?;
        self.dirty_files.remove(&path.to_owned_buf());
        self.mark_dirty_parent(path);
        Ok(())
    }

    fn remove_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::InvalidOperation("cannot remove root directory"));
        }
        let meta = self.stat(path)?;
        if meta.kind != FileKind::Dir {
            return Err(FsError::NotADirectory);
        }
        if !self.raw_dir_is_empty(path)? {
            return Err(FsError::DirectoryNotEmpty);
        }
        let rel = Self::to_rel(path)?;
        self.dir
            .remove_dir_unsynced(&self.cx, &rel, Unsynced::No)
            .map_err(|e| Self::map_dir_err(&e))?;
        self.dirty_dirs.remove(&path.to_owned_buf());
        self.mark_dirty_parent(path);
        Ok(())
    }

    fn remove_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::InvalidOperation("cannot remove root directory"));
        }
        let meta = self.stat(path)?;
        if meta.kind != FileKind::Dir {
            return Err(FsError::NotADirectory);
        }
        let rel = Self::to_rel(path)?;
        let limits = WalkLimits { folders: 65_536, entries: 1_048_576, depth: 256 };
        let res = self
            .cx
            .scratch(256 * 1024, |scx| {
                self.dir.remove_dir_all_unsynced(
                    scx,
                    &rel,
                    RemoveAllOpts { limits, frame: scx.frame() },
                    Unsynced::No,
                )
            })
            .map_err(|s| FsError::Io(format!("{s}")))?;
        match res {
            Ok(_) => {
                self.dirty_files.retain(|p| !p.is_descendant_of(path));
                self.dirty_dirs.retain(|p| p.as_path() != path && !p.is_descendant_of(path));
                self.mark_dirty_parent(path);
                Ok(())
            }
            Err(WalkError::Fs(err)) => Err(Self::map_dir_err(&err)),
            Err(WalkError::NotAFolder { .. }) => Err(FsError::NotADirectory),
            Err(WalkError::Limit { .. }) => {
                Err(FsError::InvalidOperation("directory tree exceeded remove_dir_all walk limit"))
            }
            Err(WalkError::NoSuchEntry { .. }) => Err(FsError::NotFound),
            Err(WalkError::Name(_)) => Err(FsError::InvalidPath(VfsPathError::EmptySegment)),
            Err(WalkError::Visit(never)) => match never {},
        }
    }

    fn rename(&mut self, from: VfsPath<'_>, to: VfsPath<'_>) -> Result<(), FsError> {
        if from.is_root() || to.is_root() {
            return Err(FsError::InvalidOperation("cannot rename root directory"));
        }
        if to.is_descendant_of(from) {
            return Err(FsError::InvalidOperation(
                "cannot rename directory into its own descendant",
            ));
        }
        let from_meta = self.stat(from)?;
        if from == to {
            return Ok(());
        }
        self.ensure_parent_dir(to)?;
        match self.stat(to) {
            Ok(to_meta) => match (from_meta.kind, to_meta.kind) {
                (FileKind::File, FileKind::Dir) => return Err(FsError::IsADirectory),
                (FileKind::Dir, FileKind::File) => return Err(FsError::NotADirectory),
                (FileKind::Dir, FileKind::Dir) => {
                    if !self.raw_dir_is_empty(to)? {
                        return Err(FsError::DirectoryNotEmpty);
                    }
                }
                (FileKind::File, FileKind::File) => {}
            },
            Err(FsError::NotFound) => {}
            Err(err) => return Err(err),
        }
        let from_rel = Self::to_rel(from)?;
        let to_rel = Self::to_rel(to)?;
        // Validate all changed paths before committing the rename. A longer destination
        // prefix may put a dirty descendant over MAX_PATH_LEN.
        let remap_set = |set: &BTreeSet<VfsPathBuf>| -> Result<BTreeSet<VfsPathBuf>, FsError> {
            let mut updated = BTreeSet::new();
            for item in set {
                if item.as_path() == from {
                    updated.insert(to.to_owned_buf());
                } else if item.is_descendant_of(from) {
                    let suffix = item
                        .as_str()
                        .strip_prefix(from.as_str())
                        .ok_or(FsError::Corrupt("missing ancestor prefix"))?;
                    let mut joined = String::from(to.as_str());
                    joined.push_str(suffix);
                    VfsPath::parse(&joined)?;
                    updated.insert(VfsPathBuf(joined));
                }
            }
            Ok(updated)
        };
        let dirty_files = remap_set(&self.dirty_files)?;
        let dirty_dirs = remap_set(&self.dirty_dirs)?;
        self.dir
            .rename_replacing_unsynced(&self.cx, &from_rel, &to_rel, Unsynced::No)
            .map_err(|e| Self::map_dir_err(&e))?;
        let unchanged = |p: &VfsPathBuf| p.as_path() != from && !p.is_descendant_of(from);
        self.dirty_files.retain(unchanged);
        self.dirty_dirs.retain(unchanged);
        self.dirty_files.extend(dirty_files);
        self.dirty_dirs.extend(dirty_dirs);
        if from_meta.kind == FileKind::File {
            self.dirty_files.insert(to.to_owned_buf());
        }
        self.mark_dirty_parent(from);
        self.mark_dirty_parent(to);
        Ok(())
    }

    fn sync(&mut self) -> Result<(), FsError> {
        // Flush every modified file first, then sync every modified directory (and root).
        let files: Vec<VfsPathBuf> = self.dirty_files.iter().cloned().collect();
        for file_path in &files {
            if let Ok(rel) = Self::to_rel(file_path.as_path()) {
                match self.dir.open(&self.cx, &rel) {
                    Ok(f) => {
                        let flush_res = f.flush(&self.cx).map_err(|e| Self::map_dir_err(&e));
                        let close_res =
                            f.close_unsynced(Unsynced::No).map_err(|e| Self::map_dir_err(&e));
                        flush_res?;
                        let _written = close_res?;
                    }
                    Err(ref err) if matches!(err.kind, FsKind::NotFound | FsKind::IsADirectory) => {
                    }
                    Err(err) => return Err(Self::map_dir_err(&err)),
                }
            }
        }
        let dirs: Vec<VfsPathBuf> = self.dirty_dirs.iter().cloned().collect();
        for dir_path in &dirs {
            if dir_path.is_root() {
                continue;
            }
            if let Ok(rel) = Self::to_rel(dir_path.as_path()) {
                match self.dir.subdir(&rel).sync_names(&self.cx) {
                    Ok(()) => {}
                    Err(ref err) if matches!(err.kind, FsKind::NotFound) => {}
                    Err(err) => return Err(Self::map_dir_err(&err)),
                }
            }
        }
        self.dir.sync_names(&self.cx).map_err(|e| Self::map_dir_err(&e))?;
        self.dirty_files.clear();
        self.dirty_dirs.clear();
        Ok(())
    }
}

// ============================================================================
// ReadOnlyFs<F>: Static Read-Only Capability Attenuation
// ============================================================================

/// Read-only filesystem wrapper statically refusing every mutation with [`FsError::ReadOnly`].
///
/// Wraps any `F: ReadOnlyFileSystem` and implements both [`ReadOnlyFileSystem`] and
/// [`FileSystem`] so read-only views (including read-only snapshots) compose directly with
/// generic code expecting [`FileSystem`].
#[derive(Clone, Debug)]
pub struct ReadOnlyFs<F> {
    inner: F,
}

impl<F> ReadOnlyFs<F> {
    /// Wraps `inner` in an un-unwrapable read-only capability view.
    #[inline]
    #[must_use]
    pub const fn new(inner: F) -> Self {
        Self { inner }
    }

    /// Immutably borrows the underlying filesystem (never grants write authority).
    #[inline]
    #[must_use]
    pub const fn inner(&self) -> &F {
        &self.inner
    }
}

// ============================================================================
// SubtreeFs<F>: O(1) Capability-Jailed Subdirectory Prefix
// ============================================================================

/// Capability-attenuated filesystem jailed beneath a validated subdirectory prefix.
///
/// Every [`VfsPath`] passed to [`SubtreeFs`] is joined strictly underneath `prefix`. Because
/// [`VfsPath`] rejects `..` and absolute paths by construction, callers cannot observe or
/// mutate anything outside `prefix`.
#[derive(Clone, Debug)]
pub struct SubtreeFs<F> {
    inner: F,
    prefix: VfsPathBuf,
}

impl<F> SubtreeFs<F> {
    /// Jails `inner` beneath `prefix` in O(1) without extra I/O.
    #[inline]
    #[must_use]
    pub fn new(inner: F, prefix: VfsPath<'_>) -> Self {
        Self { inner, prefix: prefix.to_owned_buf() }
    }

    /// Jails `inner` beneath `prefix` after verifying that `prefix` exists and is a directory.
    pub fn open(inner: F, prefix: VfsPath<'_>) -> Result<Self, FsError>
    where
        F: ReadOnlyFileSystem,
    {
        let meta = inner.stat(prefix)?;
        if meta.kind != FileKind::Dir {
            return Err(FsError::NotADirectory);
        }
        Ok(Self { inner, prefix: prefix.to_owned_buf() })
    }

    /// Validated directory prefix this jail is rooted at.
    #[inline]
    #[must_use]
    pub fn prefix(&self) -> VfsPath<'_> {
        self.prefix.as_path()
    }

    fn resolve(&self, path: VfsPath<'_>) -> Result<VfsPathBuf, FsError> {
        self.prefix.join(path).map_err(FsError::InvalidPath)
    }

    fn resolve_leaf(&self, path: VfsPath<'_>, root_error: FsError) -> Result<VfsPathBuf, FsError> {
        if path.is_root() {
            return Err(root_error);
        }
        self.resolve(path)
    }
}

impl<F: FileSystem> FileSystem for SubtreeFs<F> {
    fn write_file(&mut self, path: VfsPath<'_>, offset: u64, data: &[u8]) -> Result<usize, FsError> {
        let full = self.resolve_leaf(path, FsError::IsADirectory)?;
        self.inner.write_file(full.as_path(), offset, data)
    }

    fn write_all(&mut self, path: VfsPath<'_>, data: &[u8]) -> Result<(), FsError> {
        let full = self.resolve_leaf(path, FsError::IsADirectory)?;
        self.inner.write_all(full.as_path(), data)
    }

    fn truncate(&mut self, path: VfsPath<'_>, len: u64) -> Result<(), FsError> {
        let full = self.resolve_leaf(path, FsError::IsADirectory)?;
        self.inner.truncate(full.as_path(), len)
    }

    fn create_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        let full = self.resolve_leaf(path, FsError::AlreadyExists)?;
        self.inner.create_dir(full.as_path())
    }

    fn remove_file(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        let full = self.resolve_leaf(path, FsError::IsADirectory)?;
        self.inner.remove_file(full.as_path())
    }

    fn remove_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        let full = self.resolve_leaf(path, FsError::InvalidOperation("cannot remove subtree root"))?;
        self.inner.remove_dir(full.as_path())
    }

    fn remove_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        let full = self.resolve_leaf(path, FsError::InvalidOperation("cannot remove subtree root"))?;
        self.inner.remove_dir_all(full.as_path())
    }

    fn rename(&mut self, from: VfsPath<'_>, to: VfsPath<'_>) -> Result<(), FsError> {
        if from.is_root() || to.is_root() {
            return Err(FsError::InvalidOperation("cannot rename subtree root"));
        }
        let full_from = self.resolve(from)?;
        let full_to = self.resolve(to)?;
        self.inner.rename(full_from.as_path(), full_to.as_path())
    }

    fn sync(&mut self) -> Result<(), FsError> {
        self.inner.sync()
    }
}

// ============================================================================
// OverlayFs<U, L>: Copy-Up Union Mount With Explicit Whiteouts & Opaque Dirs
// ============================================================================

/// Copy-up union filesystem layering a mutable `upper` [`FileSystem`] over a read-only `lower`
/// [`ReadOnlyFileSystem`] with explicit whiteout and opaque-directory tracking.
///
/// Ideal for ephemeral agent sandboxes over a shared read-only base tree: reads fall through
/// to `lower` untouched, partial writes and truncates copy-up lazily to `upper`, and deletes
/// record explicit whiteouts without ever mutating `lower`.
#[derive(Clone, Debug)]
pub struct OverlayFs<U, L> {
    upper: U,
    lower: L,
    whiteouts: BTreeSet<VfsPathBuf>,
    opaque_dirs: BTreeSet<VfsPathBuf>,
}

impl<U, L> OverlayFs<U, L> {
    /// Creates an overlay mount with `upper` layered over `lower`.
    #[inline]
    #[must_use]
    pub fn new(upper: U, lower: L) -> Self {
        Self { upper, lower, whiteouts: BTreeSet::new(), opaque_dirs: BTreeSet::new() }
    }

    /// Borrows the mutable upper layer.
    #[inline]
    #[must_use]
    pub const fn upper(&self) -> &U {
        &self.upper
    }

    /// Borrows the read-only lower layer.
    #[inline]
    #[must_use]
    pub const fn lower(&self) -> &L {
        &self.lower
    }

    /// Consumes the overlay and returns `(upper, lower)`.
    #[inline]
    #[must_use]
    pub fn into_parts(self) -> (U, L) {
        (self.upper, self.lower)
    }

    /// Number of active whiteout markers masking deleted lower entries.
    #[inline]
    #[must_use]
    pub fn whiteout_count(&self) -> usize {
        self.whiteouts.len()
    }

    /// Returns `true` if `path` in `lower` is masked by a whiteout, an opaque ancestor, a
    /// non-directory entry in `upper` along any strict ancestor, or an upper directory replacing
    /// a lower file along any strict ancestor.
    fn is_lower_masked(&self, path: VfsPath<'_>) -> Result<bool, FsError>
    where
        U: ReadOnlyFileSystem,
        L: ReadOnlyFileSystem,
    {
        if path.is_root() {
            return Ok(false);
        }
        let owned = path.to_owned_buf();
        if self.whiteouts.contains(&owned) {
            return Ok(true);
        }
        let mut cursor = path.parent();
        while let Some(anc) = cursor {
            if !anc.is_root() {
                let anc_buf = anc.to_owned_buf();
                if self.whiteouts.contains(&anc_buf) || self.opaque_dirs.contains(&anc_buf) {
                    return Ok(true);
                }
                match self.upper.stat(anc) {
                    Ok(meta) if meta.kind != FileKind::Dir => return Ok(true),
                    Ok(_) => {
                        // Upper has a directory at `anc`; if `lower` has a regular file there,
                        // lower cannot contain any children beneath `anc`.
                        match self.lower.stat(anc) {
                            Ok(lmeta) if lmeta.kind != FileKind::Dir => return Ok(true),
                            Ok(_) | Err(FsError::NotFound | FsError::NotADirectory) => {}
                            Err(err) => return Err(err),
                        }
                    }
                    Err(FsError::NotFound | FsError::NotADirectory) => {}
                    Err(err) => return Err(err),
                }
            }
            cursor = anc.parent();
        }
        Ok(false)
    }

    fn lower_has(&self, path: VfsPath<'_>) -> Result<bool, FsError>
    where
        L: ReadOnlyFileSystem,
    {
        match self.lower.stat(path) {
            Ok(_) => Ok(true),
            Err(FsError::NotFound | FsError::NotADirectory) => Ok(false),
            Err(err) => Err(err),
        }
    }

    fn remove_under(set: &mut BTreeSet<VfsPathBuf>, dir: VfsPath<'_>) {
        set.retain(|p| !p.is_descendant_of(dir));
    }

    fn ensure_merged_parent_dir(&self, path: VfsPath<'_>) -> Result<(), FsError>
    where
        U: ReadOnlyFileSystem,
        L: ReadOnlyFileSystem,
    {
        let Some(parent) = path.parent() else {
            return Err(FsError::InvalidOperation("path has no parent directory"));
        };
        let meta = self.stat(parent)?;
        if meta.kind != FileKind::Dir {
            return Err(FsError::NotADirectory);
        }
        Ok(())
    }

    fn materialize_upper_parent(&mut self, path: VfsPath<'_>) -> Result<(), FsError>
    where
        U: FileSystem,
    {
        if let Some(parent) = path.parent() {
            if !parent.is_root() {
                self.upper.create_dir_all(parent)?;
            }
        }
        Ok(())
    }

    fn copy_up_file(&mut self, path: VfsPath<'_>) -> Result<(), FsError>
    where
        U: FileSystem,
        L: ReadOnlyFileSystem,
    {
        match self.upper.stat(path) {
            Ok(meta) => {
                if meta.kind == FileKind::Dir {
                    return Err(FsError::IsADirectory);
                }
                return Ok(());
            }
            Err(FsError::NotFound) => {}
            Err(err) => return Err(err),
        }
        if self.is_lower_masked(path)? {
            return Err(FsError::NotFound);
        }
        let lower_meta = self.lower.stat(path)?;
        if lower_meta.kind == FileKind::Dir {
            return Err(FsError::IsADirectory);
        }
        let bytes = self.lower.read_all(path)?;
        self.materialize_upper_parent(path)?;
        self.upper.write_all(path, &bytes)?;
        self.whiteouts.remove(&path.to_owned_buf());
        Ok(())
    }
}

impl<U: ReadOnlyFileSystem, L: ReadOnlyFileSystem> ReadOnlyFileSystem for OverlayFs<U, L> {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        if path.is_root() {
            return self.upper.stat(VfsPath::ROOT);
        }
        match self.upper.stat(path) {
            Ok(meta) => Ok(meta),
            Err(FsError::NotFound) => {
                if self.is_lower_masked(path)? {
                    return Err(FsError::NotFound);
                }
                self.lower.stat(path)
            }
            Err(err) => Err(err),
        }
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        match self.upper.stat(path) {
            Ok(meta) => {
                if meta.kind == FileKind::Dir {
                    return Err(FsError::IsADirectory);
                }
                self.upper.read_file(path, offset, buf)
            }
            Err(FsError::NotFound) => {
                if self.is_lower_masked(path)? {
                    return Err(FsError::NotFound);
                }
                self.lower.read_file(path, offset, buf)
            }
            Err(err) => Err(err),
        }
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        let meta = self.stat(path)?;
        if meta.kind != FileKind::Dir {
            return Err(FsError::NotADirectory);
        }
        let mut merged: BTreeMap<String, DirEntry> = BTreeMap::new();
        match self.upper.read_dir(path) {
            Ok(entries) => {
                for entry in entries {
                    merged.insert(entry.name.clone(), entry);
                }
            }
            Err(FsError::NotFound) => {}
            Err(err) => return Err(err),
        }

        let dir_opaque = !path.is_root() && self.opaque_dirs.contains(&path.to_owned_buf());
        if !dir_opaque && !self.is_lower_masked(path)? {
            let base = path.to_owned_buf();
            match self.lower.read_dir(path) {
                Ok(entries) => {
                    for entry in entries {
                        let Ok(child_path) = base.join_segment(entry.name.as_str()) else {
                            continue;
                        };
                        if self.whiteouts.contains(&child_path) {
                            continue;
                        }
                        if !merged.contains_key(entry.name.as_str()) {
                            merged.insert(entry.name.clone(), entry);
                        }
                    }
                }
                Err(FsError::NotFound | FsError::NotADirectory) => {}
                Err(err) => return Err(err),
            }
        }

        Ok(merged.into_values().collect())
    }
}

impl<U: FileSystem, L: ReadOnlyFileSystem> FileSystem for OverlayFs<U, L> {
    fn write_file(
        &mut self,
        path: VfsPath<'_>,
        offset: u64,
        data: &[u8],
    ) -> Result<usize, FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        self.ensure_merged_parent_dir(path)?;
        match self.stat(path) {
            Ok(meta) => {
                if meta.kind == FileKind::Dir {
                    return Err(FsError::IsADirectory);
                }
                self.copy_up_file(path)?;
            }
            Err(FsError::NotFound) => {
                self.materialize_upper_parent(path)?;
            }
            Err(err) => return Err(err),
        }
        let n = self.upper.write_file(path, offset, data)?;
        let owned = path.to_owned_buf();
        self.whiteouts.remove(&owned);
        self.opaque_dirs.remove(&owned);
        Ok(n)
    }

    fn write_all(&mut self, path: VfsPath<'_>, data: &[u8]) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        self.ensure_merged_parent_dir(path)?;
        match self.stat(path) {
            Ok(meta) if meta.kind == FileKind::Dir => return Err(FsError::IsADirectory),
            Ok(_) | Err(FsError::NotFound) => {}
            Err(err) => return Err(err),
        }
        self.materialize_upper_parent(path)?;
        self.upper.write_all(path, data)?;
        let owned = path.to_owned_buf();
        self.whiteouts.remove(&owned);
        self.opaque_dirs.remove(&owned);
        Ok(())
    }

    fn truncate(&mut self, path: VfsPath<'_>, len: u64) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        self.copy_up_file(path)?;
        self.upper.truncate(path, len)
    }

    fn create_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::AlreadyExists);
        }
        self.ensure_merged_parent_dir(path)?;
        match self.stat(path) {
            Ok(_) => return Err(FsError::AlreadyExists),
            Err(FsError::NotFound) => {}
            Err(err) => return Err(err),
        }
        let lower_present = self.lower_has(path)?;
        self.materialize_upper_parent(path)?;
        self.upper.create_dir(path)?;
        let owned = path.to_owned_buf();
        let was_whited = self.whiteouts.remove(&owned);
        if was_whited || lower_present {
            self.opaque_dirs.insert(owned);
        }
        Ok(())
    }

    fn remove_file(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        let meta = self.stat(path)?;
        if meta.kind == FileKind::Dir {
            return Err(FsError::IsADirectory);
        }
        let lower_present = self.lower_has(path)?;
        match self.upper.remove_file(path) {
            Ok(()) | Err(FsError::NotFound) => {}
            Err(err) => return Err(err),
        }
        if lower_present {
            self.whiteouts.insert(path.to_owned_buf());
        }
        Ok(())
    }

    fn remove_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::InvalidOperation("cannot remove root directory"));
        }
        let meta = self.stat(path)?;
        if meta.kind != FileKind::Dir {
            return Err(FsError::NotADirectory);
        }
        if !self.read_dir(path)?.is_empty() {
            return Err(FsError::DirectoryNotEmpty);
        }
        let lower_present = self.lower_has(path)?;
        match self.upper.remove_dir(path) {
            Ok(()) | Err(FsError::NotFound) => {}
            Err(err) => return Err(err),
        }
        Self::remove_under(&mut self.whiteouts, path);
        Self::remove_under(&mut self.opaque_dirs, path);
        let owned = path.to_owned_buf();
        self.opaque_dirs.remove(&owned);
        if lower_present {
            self.whiteouts.insert(owned);
        }
        Ok(())
    }

    fn remove_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::InvalidOperation("cannot remove root directory"));
        }
        let meta = self.stat(path)?;
        if meta.kind != FileKind::Dir {
            return Err(FsError::NotADirectory);
        }
        let lower_present = self.lower_has(path)?;
        match self.upper.remove_dir_all(path) {
            Ok(()) | Err(FsError::NotFound) => {}
            Err(err) => return Err(err),
        }
        Self::remove_under(&mut self.whiteouts, path);
        Self::remove_under(&mut self.opaque_dirs, path);
        let owned = path.to_owned_buf();
        self.opaque_dirs.remove(&owned);
        if lower_present {
            self.whiteouts.insert(owned);
        }
        Ok(())
    }

    fn rename(&mut self, from: VfsPath<'_>, to: VfsPath<'_>) -> Result<(), FsError> {
        if from.is_root() || to.is_root() {
            return Err(FsError::InvalidOperation("cannot rename root directory"));
        }
        if to.is_descendant_of(from) {
            return Err(FsError::InvalidOperation(
                "cannot rename directory into its own descendant",
            ));
        }
        let from_meta = self.stat(from)?;
        if from == to {
            return Ok(());
        }
        self.ensure_merged_parent_dir(to)?;
        match self.stat(to) {
            Ok(to_meta) => match (from_meta.kind, to_meta.kind) {
                (FileKind::File, FileKind::Dir) => return Err(FsError::IsADirectory),
                (FileKind::Dir, FileKind::File) => return Err(FsError::NotADirectory),
                (FileKind::Dir, FileKind::Dir) => {
                    if !self.read_dir(to)?.is_empty() {
                        return Err(FsError::DirectoryNotEmpty);
                    }
                }
                (FileKind::File, FileKind::File) => {}
            },
            Err(FsError::NotFound) => {}
            Err(err) => return Err(err),
        }

        let from_lower_present = self.lower_has(from)?;
        let to_lower_present = self.lower_has(to)?;

        match from_meta.kind {
            FileKind::File => {
                // Ensure `from` lives in `upper`, then issue an atomic `upper.rename(from, to)`.
                self.copy_up_file(from)?;
                self.materialize_upper_parent(to)?;
                self.upper.rename(from, to)?;
                let to_owned = to.to_owned_buf();
                self.whiteouts.remove(&to_owned);
                self.opaque_dirs.remove(&to_owned);
                if from_lower_present {
                    self.whiteouts.insert(from.to_owned_buf());
                }
                Ok(())
            }
            FileKind::Dir => {
                // Iteratively snapshot the entire merged directory tree under `from` (zero recursion).
                let mut dirs_to_create: Vec<VfsPathBuf> = Vec::new();
                let mut files_to_copy: Vec<(VfsPathBuf, Vec<u8>)> = Vec::new();
                let mut stack: Vec<(VfsPathBuf, VfsPathBuf)> = Vec::new();
                stack.push((from.to_owned_buf(), to.to_owned_buf()));
                while let Some((src_dir, dst_dir)) = stack.pop() {
                    dirs_to_create.push(dst_dir.clone());
                    let entries = self.read_dir(src_dir.as_path())?;
                    for entry in entries {
                        let src_child = src_dir.join_segment(entry.name.as_str())?;
                        let dst_child = dst_dir.join_segment(entry.name.as_str())?;
                        match entry.kind {
                            FileKind::Dir => stack.push((src_child, dst_child)),
                            FileKind::File => {
                                let data = self.read_all(src_child.as_path())?;
                                files_to_copy.push((dst_child, data));
                            }
                        }
                    }
                }

                // Clear any empty destination dir in `upper` before populating the moved tree.
                match self.upper.remove_dir(to) {
                    Ok(()) | Err(FsError::NotFound) => {}
                    Err(err) => return Err(err),
                }
                self.materialize_upper_parent(to)?;
                for dir in &dirs_to_create {
                    match self.upper.create_dir(dir.as_path()) {
                        Ok(()) | Err(FsError::AlreadyExists) => {}
                        Err(err) => return Err(err),
                    }
                }
                for (dst_file, data) in &files_to_copy {
                    self.upper.write_all(dst_file.as_path(), data)?;
                }

                match self.upper.remove_dir_all(from) {
                    Ok(()) | Err(FsError::NotFound) => {}
                    Err(err) => return Err(err),
                }
                let to_owned = to.to_owned_buf();
                Self::remove_under(&mut self.whiteouts, to);
                Self::remove_under(&mut self.opaque_dirs, to);
                self.whiteouts.remove(&to_owned);
                if to_lower_present {
                    self.opaque_dirs.insert(to_owned);
                }

                Self::remove_under(&mut self.whiteouts, from);
                Self::remove_under(&mut self.opaque_dirs, from);
                let from_owned = from.to_owned_buf();
                self.opaque_dirs.remove(&from_owned);
                if from_lower_present {
                    self.whiteouts.insert(from_owned);
                }
                Ok(())
            }
        }
    }

    /// Flushes `upper` durably. Note: whiteout and opaque-directory markers are in-memory overlay
    /// session state and are not persisted onto `upper`.
    fn sync(&mut self) -> Result<(), FsError> {
        self.upper.sync()
    }
}

// ============================================================================
// MemFs: Pure `#![no_std]` Deterministic In-Memory Filesystem
// ============================================================================

#[derive(Clone, Debug)]
enum MemNodeKind {
    File(Vec<u8>),
    Dir(BTreeMap<String, u64>),
}

#[derive(Clone, Debug)]
struct MemNode {
    ino: u64,
    created_ns: u64,
    modified_ns: u64,
    kind: MemNodeKind,
}

/// Pure `#![no_std]` deterministic in-memory [`FileSystem`] with zero OS or block I/O.
#[derive(Clone, Debug)]
pub struct MemFs {
    nodes: BTreeMap<u64, MemNode>,
    next_ino: u64,
    clock_ns: u64,
}

impl Default for MemFs {
    fn default() -> Self {
        Self::new()
    }
}

impl MemFs {
    const ROOT_INO: u64 = 1;

    /// Creates an empty in-memory filesystem with root directory inode `1`.
    #[must_use]
    pub fn new() -> Self {
        let mut nodes = BTreeMap::new();
        nodes.insert(
            Self::ROOT_INO,
            MemNode {
                ino: Self::ROOT_INO,
                created_ns: 1,
                modified_ns: 1,
                kind: MemNodeKind::Dir(BTreeMap::new()),
            },
        );
        Self { nodes, next_ino: 2, clock_ns: 1 }
    }

    fn tick(&mut self) -> u64 {
        self.clock_ns = self.clock_ns.saturating_add(1);
        self.clock_ns
    }

    fn alloc_ino(&mut self) -> Result<u64, FsError> {
        let ino = self.next_ino;
        self.next_ino = ino.checked_add(1).ok_or(FsError::OutOfSpace)?;
        Ok(ino)
    }

    fn resolve_ino(&self, path: VfsPath<'_>) -> Result<u64, FsError> {
        let mut cur = Self::ROOT_INO;
        for seg in path.segments() {
            let Some(node) = self.nodes.get(&cur) else {
                return Err(FsError::Corrupt("dangling inode in MemFs"));
            };
            match &node.kind {
                MemNodeKind::Dir(children) => {
                    cur = *children.get(seg).ok_or(FsError::NotFound)?;
                }
                MemNodeKind::File(_) => return Err(FsError::NotADirectory),
            }
        }
        Ok(cur)
    }

    fn resolve_parent<'a>(&self, path: VfsPath<'a>) -> Result<(u64, &'a str), FsError> {
        let Some(parent) = path.parent() else {
            return Err(FsError::InvalidOperation("root has no parent"));
        };
        let Some(name) = path.file_name() else {
            return Err(FsError::InvalidOperation("root has no file name"));
        };
        let parent_ino = self.resolve_ino(parent)?;
        let Some(node) = self.nodes.get(&parent_ino) else {
            return Err(FsError::Corrupt("dangling parent inode in MemFs"));
        };
        match &node.kind {
            MemNodeKind::Dir(_) => Ok((parent_ino, name)),
            MemNodeKind::File(_) => Err(FsError::NotADirectory),
        }
    }

    fn dir_children(&self, ino: u64) -> Result<&BTreeMap<String, u64>, FsError> {
        match self.nodes.get(&ino) {
            Some(MemNode { kind: MemNodeKind::Dir(children), .. }) => Ok(children),
            Some(MemNode { kind: MemNodeKind::File(_), .. }) => Err(FsError::NotADirectory),
            None => Err(FsError::Corrupt("missing directory inode in MemFs")),
        }
    }

    fn remove_subtree_nodes(&mut self, root_ino: u64) {
        let mut stack = Vec::new();
        stack.push(root_ino);
        while let Some(ino) = stack.pop() {
            if let Some(MemNode { kind: MemNodeKind::Dir(children), .. }) = self.nodes.remove(&ino)
            {
                for &child_ino in children.values() {
                    stack.push(child_ino);
                }
            }
        }
    }
}

impl ReadOnlyFileSystem for MemFs {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        let ino = self.resolve_ino(path)?;
        let Some(node) = self.nodes.get(&ino) else {
            return Err(FsError::Corrupt("missing inode in MemFs"));
        };
        let (kind, size) = match &node.kind {
            MemNodeKind::File(bytes) => (FileKind::File, bytes.len().widen_to::<u64>()),
            MemNodeKind::Dir(_) => (FileKind::Dir, 0),
        };
        Ok(FileMeta {
            kind,
            size,
            created_ns: node.created_ns,
            modified_ns: node.modified_ns,
            ino: node.ino,
        })
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        let ino = self.resolve_ino(path)?;
        let Some(node) = self.nodes.get(&ino) else {
            return Err(FsError::Corrupt("missing inode in MemFs"));
        };
        let MemNodeKind::File(bytes) = &node.kind else {
            return Err(FsError::IsADirectory);
        };
        let Ok(start) = usize::try_from(offset) else {
            return Ok(0);
        };
        if start >= bytes.len() || buf.is_empty() {
            return Ok(0);
        }
        let avail = bytes.len() - start;
        let to_read = avail.min(buf.len());
        if let (Some(dst), Some(src)) = (buf.get_mut(..to_read), bytes.get(start..start + to_read))
        {
            dst.copy_from_slice(src);
        }
        Ok(to_read)
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        let ino = self.resolve_ino(path)?;
        let Some(node) = self.nodes.get(&ino) else {
            return Err(FsError::Corrupt("missing inode in MemFs"));
        };
        let MemNodeKind::Dir(children) = &node.kind else {
            return Err(FsError::NotADirectory);
        };
        let mut out = Vec::with_capacity(children.len());
        for (name, &child_ino) in children {
            let Some(child) = self.nodes.get(&child_ino) else {
                return Err(FsError::Corrupt("dangling child inode in MemFs"));
            };
            let (kind, size) = match &child.kind {
                MemNodeKind::File(bytes) => (FileKind::File, bytes.len().widen_to::<u64>()),
                MemNodeKind::Dir(_) => (FileKind::Dir, 0),
            };
            out.push(DirEntry { name: name.clone(), kind, size, ino: child.ino });
        }
        Ok(out)
    }
}

impl FileSystem for MemFs {
    fn write_file(
        &mut self,
        path: VfsPath<'_>,
        offset: u64,
        data: &[u8],
    ) -> Result<usize, FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        let (parent_ino, name) = self.resolve_parent(path)?;
        let existing_ino = self.dir_children(parent_ino)?.get(name).copied();

        let start = usize::try_from(offset).map_err(|_| FsError::FileTooLarge)?;
        let end = start.checked_add(data.len()).ok_or(FsError::FileTooLarge)?;
        if isize::try_from(end).is_err() {
            return Err(FsError::FileTooLarge);
        }
        let now = self.tick();

        match existing_ino {
            Some(ino) => {
                let Some(node) = self.nodes.get_mut(&ino) else {
                    return Err(FsError::Corrupt("missing inode in MemFs"));
                };
                let MemNodeKind::File(bytes) = &mut node.kind else {
                    return Err(FsError::IsADirectory);
                };
                if !data.is_empty() {
                    if end > bytes.len() {
                        bytes.try_reserve(end - bytes.len()).map_err(|_| FsError::OutOfSpace)?;
                        bytes.resize(end, 0);
                    }
                    if let Some(dst) = bytes.get_mut(start..end) {
                        dst.copy_from_slice(data);
                    }
                }
                node.modified_ns = now;
                Ok(data.len())
            }
            None => {
                let mut bytes = Vec::new();
                if !data.is_empty() {
                    bytes.try_reserve_exact(end).map_err(|_| FsError::OutOfSpace)?;
                    bytes.resize(end, 0);
                    if let Some(dst) = bytes.get_mut(start..end) {
                        dst.copy_from_slice(data);
                    }
                }
                let ino = self.alloc_ino()?;
                self.nodes.insert(
                    ino,
                    MemNode {
                        ino,
                        created_ns: now,
                        modified_ns: now,
                        kind: MemNodeKind::File(bytes),
                    },
                );
                if let Some(MemNode { kind: MemNodeKind::Dir(children), modified_ns, .. }) =
                    self.nodes.get_mut(&parent_ino)
                {
                    children.insert(String::from(name), ino);
                    *modified_ns = now;
                }
                Ok(data.len())
            }
        }
    }

    fn write_all(&mut self, path: VfsPath<'_>, data: &[u8]) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        let (parent_ino, name) = self.resolve_parent(path)?;
        let existing_ino = self.dir_children(parent_ino)?.get(name).copied();
        if matches!(
            existing_ino.and_then(|ino| self.nodes.get(&ino)),
            Some(MemNode { kind: MemNodeKind::Dir(_), .. })
        ) {
            return Err(FsError::IsADirectory);
        }

        let now = self.tick();
        let new_ino = self.alloc_ino()?;
        self.nodes.insert(
            new_ino,
            MemNode {
                ino: new_ino,
                created_ns: now,
                modified_ns: now,
                kind: MemNodeKind::File(data.to_vec()),
            },
        );
        if let Some(MemNode { kind: MemNodeKind::Dir(children), modified_ns, .. }) =
            self.nodes.get_mut(&parent_ino)
        {
            let old = children.insert(String::from(name), new_ino);
            *modified_ns = now;
            if let Some(old_ino) = old {
                self.nodes.remove(&old_ino);
            }
        }
        Ok(())
    }

    fn truncate(&mut self, path: VfsPath<'_>, len: u64) -> Result<(), FsError> {
        let ino = self.resolve_ino(path)?;
        let target = usize::try_from(len).map_err(|_| FsError::FileTooLarge)?;
        if isize::try_from(target).is_err() {
            return Err(FsError::FileTooLarge);
        }
        let now = self.tick();
        let Some(node) = self.nodes.get_mut(&ino) else {
            return Err(FsError::Corrupt("missing inode in MemFs"));
        };
        let MemNodeKind::File(bytes) = &mut node.kind else {
            return Err(FsError::IsADirectory);
        };
        if target > bytes.len() {
            bytes.try_reserve(target - bytes.len()).map_err(|_| FsError::OutOfSpace)?;
        }
        bytes.resize(target, 0);
        node.modified_ns = now;
        Ok(())
    }

    fn create_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::AlreadyExists);
        }
        let (parent_ino, name) = self.resolve_parent(path)?;
        if self.dir_children(parent_ino)?.contains_key(name) {
            return Err(FsError::AlreadyExists);
        }
        let now = self.tick();
        let ino = self.alloc_ino()?;
        self.nodes.insert(
            ino,
            MemNode {
                ino,
                created_ns: now,
                modified_ns: now,
                kind: MemNodeKind::Dir(BTreeMap::new()),
            },
        );
        if let Some(MemNode { kind: MemNodeKind::Dir(children), modified_ns, .. }) =
            self.nodes.get_mut(&parent_ino)
        {
            children.insert(String::from(name), ino);
            *modified_ns = now;
        }
        Ok(())
    }

    fn remove_file(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        let (parent_ino, name) = self.resolve_parent(path)?;
        let target_ino = *self.dir_children(parent_ino)?.get(name).ok_or(FsError::NotFound)?;
        match self.nodes.get(&target_ino) {
            Some(MemNode { kind: MemNodeKind::File(_), .. }) => {}
            Some(MemNode { kind: MemNodeKind::Dir(_), .. }) => return Err(FsError::IsADirectory),
            None => return Err(FsError::Corrupt("missing target inode in MemFs")),
        }
        let now = self.tick();
        if let Some(MemNode { kind: MemNodeKind::Dir(children), modified_ns, .. }) =
            self.nodes.get_mut(&parent_ino)
        {
            children.remove(name);
            *modified_ns = now;
        }
        self.nodes.remove(&target_ino);
        Ok(())
    }

    fn remove_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::InvalidOperation("cannot remove root directory"));
        }
        let (parent_ino, name) = self.resolve_parent(path)?;
        let target_ino = *self.dir_children(parent_ino)?.get(name).ok_or(FsError::NotFound)?;
        match self.nodes.get(&target_ino) {
            Some(MemNode { kind: MemNodeKind::Dir(children), .. }) => {
                if !children.is_empty() {
                    return Err(FsError::DirectoryNotEmpty);
                }
            }
            Some(MemNode { kind: MemNodeKind::File(_), .. }) => {
                return Err(FsError::NotADirectory);
            }
            None => return Err(FsError::Corrupt("missing target inode in MemFs")),
        }
        let now = self.tick();
        if let Some(MemNode { kind: MemNodeKind::Dir(children), modified_ns, .. }) =
            self.nodes.get_mut(&parent_ino)
        {
            children.remove(name);
            *modified_ns = now;
        }
        self.nodes.remove(&target_ino);
        Ok(())
    }

    fn remove_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        if path.is_root() {
            return Err(FsError::InvalidOperation("cannot remove root directory"));
        }
        let (parent_ino, name) = self.resolve_parent(path)?;
        let target_ino = *self.dir_children(parent_ino)?.get(name).ok_or(FsError::NotFound)?;
        match self.nodes.get(&target_ino) {
            Some(MemNode { kind: MemNodeKind::Dir(_), .. }) => {}
            Some(MemNode { kind: MemNodeKind::File(_), .. }) => {
                return Err(FsError::NotADirectory);
            }
            None => return Err(FsError::Corrupt("missing target inode in MemFs")),
        }
        let now = self.tick();
        if let Some(MemNode { kind: MemNodeKind::Dir(children), modified_ns, .. }) =
            self.nodes.get_mut(&parent_ino)
        {
            children.remove(name);
            *modified_ns = now;
        }
        self.remove_subtree_nodes(target_ino);
        Ok(())
    }

    fn rename(&mut self, from: VfsPath<'_>, to: VfsPath<'_>) -> Result<(), FsError> {
        if from.is_root() || to.is_root() {
            return Err(FsError::InvalidOperation("cannot rename root directory"));
        }
        if to.is_descendant_of(from) {
            return Err(FsError::InvalidOperation(
                "cannot rename directory into its own descendant",
            ));
        }
        let (from_parent_ino, from_name) = self.resolve_parent(from)?;
        let from_ino =
            *self.dir_children(from_parent_ino)?.get(from_name).ok_or(FsError::NotFound)?;
        if from == to {
            return Ok(());
        }
        let (to_parent_ino, to_name) = self.resolve_parent(to)?;
        let existing_to = self.dir_children(to_parent_ino)?.get(to_name).copied();

        let from_is_dir = matches!(
            self.nodes.get(&from_ino),
            Some(MemNode { kind: MemNodeKind::Dir(_), .. })
        );
        if let Some(to_ino) = existing_to {
            match self.nodes.get(&to_ino) {
                Some(MemNode { kind: MemNodeKind::Dir(children), .. }) => {
                    if !from_is_dir {
                        return Err(FsError::IsADirectory);
                    }
                    if !children.is_empty() {
                        return Err(FsError::DirectoryNotEmpty);
                    }
                }
                Some(MemNode { kind: MemNodeKind::File(_), .. }) => {
                    if from_is_dir {
                        return Err(FsError::NotADirectory);
                    }
                }
                None => return Err(FsError::Corrupt("missing destination inode in MemFs")),
            }
        }

        let now = self.tick();
        if let Some(MemNode { kind: MemNodeKind::Dir(children), modified_ns, .. }) =
            self.nodes.get_mut(&from_parent_ino)
        {
            children.remove(from_name);
            *modified_ns = now;
        }
        if let Some(MemNode { kind: MemNodeKind::Dir(children), modified_ns, .. }) =
            self.nodes.get_mut(&to_parent_ino)
        {
            children.insert(String::from(to_name), from_ino);
            *modified_ns = now;
        }
        if let Some(old_to) = existing_to {
            self.nodes.remove(&old_to);
        }
        Ok(())
    }

    fn sync(&mut self) -> Result<(), FsError> {
        Ok(())
    }
}

#[cfg(test)]
#[path = "vfs_tests.rs"]
mod tests;
