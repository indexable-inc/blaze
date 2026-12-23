//! Zero-`Effect`/`Done`-bridge native `io_uring` SQE planner ([`UringSqePlan`]) and direct
//! filesystem handler seam ([`DirectFsHandler<'io, 'b, B>`])
//! (`packages/machine/sans-io-machines.md`).
//!
//! This module proves two structural properties without touching the legacy `Effect`/`Done` enum:
//! 1. [`UringSqePlan`] lowers typed linear requests (`ReadInto`, `WriteFrom`, `Flush`,
//!    `Chain<WriteFrom, Flush>`, `Batch<Stat, CAP>`) directly into fixed-file, fixed-buffer,
//!    `IOSQE_IO_LINK`-chained SQE descriptors in pure sans-IO Rust (compiling and testing on both
//!    macOS and Linux).
//! 2. [`DirectFsHandler`] implements `blaze_machine::Handler<R>` directly over any
//!    [`DirectFsBackend`] (such as the crash-simulable [`InMemoryDirectFs`]) with generational
//!    handle tables, zero `Effect`/`Done` translation, and small non-closure-generic execution
//!    frames.

use core::fmt;
use core::ops::{BitAnd, BitOr};

use blaze_machine::{Batch, BatchReady, Chain, Handler, Perform, Request};
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{Alloc, Brand, DropWith, FixedVec, LinearGuard, Share, cap::Vec, replace_linear};

use super::{FileOps, OpenFileEntry, OsError, OsErrorKind, Path, PathBuf, fmt_into, resolve_path};

use crate::handle::{
    Dir, DirKind, ExitKind, File, FileId, FileKind, FixedFileSlot, Flushed, HandleError, HandleTable,
    HandleTableOpts, LeakedHandles, ReadOnly, ReadWrite, TaskId, Unflushed,
};
use crate::request::{
    BufError, ByteLen, Close, DmaBuf, FilledBuf, FixedBufIndex, Flush, FlushedProof, FsError,
    OpenRead, OpenWrite, ReadInto, RenameFlushed, Stat, SyncDir, WriteFrom,
};
use crate::sim::Sim;
use crate::{DirName, FileName, Meta};

// ---------------------------------------------------------------------------
// 1. Pure sans-IO `io_uring` SQE lowering planner (`UringSqePlan`)
// ---------------------------------------------------------------------------

/// `io_uring` submission queue entry opcode targeted by a typed linear request.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SqeOpcode {
    OpenAt,
    Read,
    ReadFixed,
    Write,
    WriteFixed,
    Fsync,
    Close,
    RenameAt,
    Statx,
    Connect,
    Accept,
    Send,
    Recv,
    PollAdd,
}

/// Bitflags carried on a [`PlannedSqe`] (`IOSQE_FIXED_FILE`, `IOSQE_IO_LINK`,
/// `IOSQE_BUFFER_SELECT`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
pub struct SqeFlags(pub u8);

impl SqeFlags {
    pub const NONE: Self = Self(0);
    /// `IOSQE_FIXED_FILE`: target `fd_slot` is a registered fixed-file table index.
    pub const FIXED_FILE: Self = Self(1 << 0);
    /// `IOSQE_IO_LINK`: link this SQE sequentially to the next SQE in the submission ring.
    pub const IO_LINK: Self = Self(1 << 1);
    /// `IOSQE_BUFFER_SELECT`: select a registered buffer group on completion.
    pub const BUFFER_SELECT: Self = Self(1 << 2);

    #[inline]
    pub const fn bits(self) -> u8 {
        self.0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn contains(self, flag: Self) -> bool {
        (self.0 & flag.0) == flag.0
    }

    #[inline]
    pub const fn with(self, flag: Self) -> Self {
        Self(self.0 | flag.0)
    }
}

impl BitOr for SqeFlags {
    type Output = Self;

    #[inline]
    fn bitor(self, rhs: Self) -> Self::Output {
        Self(self.0 | rhs.0)
    }
}

impl BitAnd for SqeFlags {
    type Output = Self;

    #[inline]
    fn bitand(self, rhs: Self) -> Self::Output {
        Self(self.0 & rhs.0)
    }
}

/// Pure, platform-independent `io_uring` SQE plan produced from a typed linear request.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PlannedSqe {
    pub opcode: SqeOpcode,
    pub flags: SqeFlags,
    pub fd_slot: Option<FixedFileSlot>,
    pub buf_index: Option<FixedBufIndex>,
    pub offset: u64,
    pub len: u32,
}

/// Planted-bug switches for `UringSqePlan` oracle controls (rule 43 & 78).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub enum SqePlanPlant {
    #[default]
    None,
    /// Planted bug: omit `IOSQE_IO_LINK` on the first SQE of a chained submission.
    SkipIoLinkOnChain,
    /// Planted bug: lower registered buffers as plain `Read`/`Write` instead of
    /// `ReadFixed`/`WriteFixed`.
    SkipFixedBufOpcode,
    /// Planted bug: omit `IOSQE_FIXED_FILE` on fixed-file handle SQEs.
    SkipFixedFileFlag,
}

impl Plants for SqePlanPlant {}

/// Pure sans-IO `io_uring` SQE planner namespace (also exposed as top-level `plan_*` functions).
#[derive(Clone, Copy, Default, Debug)]
pub struct UringSqePlan;

impl UringSqePlan {
    #[inline]
    pub fn plan_read_into(req: &ReadInto<'_, '_>) -> PlannedSqe {
        plan_read_into(req)
    }

    #[inline]
    pub fn plan_read_into_with<P: Planted<SqePlanPlant>>(
        req: &ReadInto<'_, '_>,
        plant: P,
    ) -> PlannedSqe {
        plan_read_into_with(req, plant)
    }

    #[inline]
    pub fn plan_write_from(req: &WriteFrom<'_, '_>) -> PlannedSqe {
        plan_write_from(req)
    }

    #[inline]
    pub fn plan_write_from_with<P: Planted<SqePlanPlant>>(
        req: &WriteFrom<'_, '_>,
        plant: P,
    ) -> PlannedSqe {
        plan_write_from_with(req, plant)
    }

    #[inline]
    pub fn plan_flush(req: &Flush<'_>) -> PlannedSqe {
        plan_flush(req)
    }

    #[inline]
    pub fn plan_flush_with<P: Planted<SqePlanPlant>>(req: &Flush<'_>, plant: P) -> PlannedSqe {
        plan_flush_with(req, plant)
    }

    #[inline]
    pub fn plan_chain_write_flush(req: &Chain<WriteFrom<'_, '_>, Flush<'_>>) -> [PlannedSqe; 2] {
        plan_chain_write_flush(req)
    }

    #[inline]
    pub fn plan_chain_write_flush_with<P: Planted<SqePlanPlant>>(
        req: &Chain<WriteFrom<'_, '_>, Flush<'_>>,
        plant: P,
    ) -> [PlannedSqe; 2] {
        plan_chain_write_flush_with(req, plant)
    }

    #[inline]
    pub fn plan_sync_dir(req: &SyncDir<'_>) -> PlannedSqe {
        plan_sync_dir(req)
    }

    #[inline]
    pub fn plan_sync_dir_with<P: Planted<SqePlanPlant>>(
        req: &SyncDir<'_>,
        plant: P,
    ) -> PlannedSqe {
        plan_sync_dir_with(req, plant)
    }

    #[inline]
    pub fn plan_rename_flushed(req: &RenameFlushed<'_>) -> PlannedSqe {
        plan_rename_flushed(req)
    }

    #[inline]
    pub fn plan_rename_flushed_with<P: Planted<SqePlanPlant>>(
        req: &RenameFlushed<'_>,
        plant: P,
    ) -> PlannedSqe {
        plan_rename_flushed_with(req, plant)
    }

    #[inline]
    pub fn plan_chain_flush_sync_dir(req: &Chain<Flush<'_>, SyncDir<'_>>) -> [PlannedSqe; 2] {
        plan_chain_flush_sync_dir(req)
    }

    #[inline]
    pub fn plan_chain_flush_sync_dir_with<P: Planted<SqePlanPlant>>(
        req: &Chain<Flush<'_>, SyncDir<'_>>,
        plant: P,
    ) -> [PlannedSqe; 2] {
        plan_chain_flush_sync_dir_with(req, plant)
    }

    #[inline]
    pub fn plan_chain_rename_sync_dir(
        req: &Chain<RenameFlushed<'_>, SyncDir<'_>>,
    ) -> [PlannedSqe; 2] {
        plan_chain_rename_sync_dir(req)
    }

    #[inline]
    pub fn plan_chain_rename_sync_dir_with<P: Planted<SqePlanPlant>>(
        req: &Chain<RenameFlushed<'_>, SyncDir<'_>>,
        plant: P,
    ) -> [PlannedSqe; 2] {
        plan_chain_rename_sync_dir_with(req, plant)
    }

    #[inline]
    pub fn plan_stat(req: &Stat<'_>) -> PlannedSqe {
        plan_stat(req)
    }

    #[inline]
    pub fn plan_stat_with<P: Planted<SqePlanPlant>>(req: &Stat<'_>, plant: P) -> PlannedSqe {
        plan_stat_with(req, plant)
    }

    #[inline]
    pub fn plan_batch_stat<const CAP: usize>(
        batch: &Batch<Stat<'_>, CAP>,
    ) -> FixedVec<PlannedSqe, CAP> {
        plan_batch_stat(batch)
    }

    #[inline]
    pub fn plan_batch_stat_with<const CAP: usize, P: Planted<SqePlanPlant>>(
        batch: &Batch<Stat<'_>, CAP>,
        plant: P,
    ) -> FixedVec<PlannedSqe, CAP> {
        plan_batch_stat_with(batch, plant)
    }
}

/// Lowers [`ReadInto`] into a [`PlannedSqe`], selecting `ReadFixed` when the DMA buffer carries
/// a registered [`FixedBufIndex`] and setting `IOSQE_FIXED_FILE` for the file's slot.
#[inline]
pub fn plan_read_into(req: &ReadInto<'_, '_>) -> PlannedSqe {
    plan_read_into_with(req, NoPlant)
}

/// Plant-parameterized version of [`plan_read_into`].
#[inline]
pub fn plan_read_into_with<P: Planted<SqePlanPlant>>(
    req: &ReadInto<'_, '_>,
    plant: P,
) -> PlannedSqe {
    let want = if !req.buf.is_empty() { req.buf.len() } else { req.buf.capacity() };
    let len = u32::try_from(want).unwrap_or(u32::MAX);
    let (opcode, buf_index) = match req.buf.registered_index() {
        Some(idx) if !plant.has(SqePlanPlant::SkipFixedBufOpcode) => {
            (SqeOpcode::ReadFixed, Some(idx))
        }
        Some(_) | None => (SqeOpcode::Read, None),
    };
    let flags =
        if plant.has(SqePlanPlant::SkipFixedFileFlag) { SqeFlags::NONE } else { SqeFlags::FIXED_FILE };
    PlannedSqe {
        opcode,
        flags,
        fd_slot: Some(req.file.fixed_file_slot()),
        buf_index,
        offset: req.at.0,
        len,
    }
}

/// Lowers [`WriteFrom`] into a [`PlannedSqe`], selecting `WriteFixed` when the DMA buffer carries
/// a registered [`FixedBufIndex`] and setting `IOSQE_FIXED_FILE` for the file's slot.
#[inline]
pub fn plan_write_from(req: &WriteFrom<'_, '_>) -> PlannedSqe {
    plan_write_from_with(req, NoPlant)
}

/// Plant-parameterized version of [`plan_write_from`].
#[inline]
pub fn plan_write_from_with<P: Planted<SqePlanPlant>>(
    req: &WriteFrom<'_, '_>,
    plant: P,
) -> PlannedSqe {
    let len = u32::try_from(req.buf.len()).unwrap_or(u32::MAX);
    let (opcode, buf_index) = match req.buf.registered_index() {
        Some(idx) if !plant.has(SqePlanPlant::SkipFixedBufOpcode) => {
            (SqeOpcode::WriteFixed, Some(idx))
        }
        Some(_) | None => (SqeOpcode::Write, None),
    };
    let flags =
        if plant.has(SqePlanPlant::SkipFixedFileFlag) { SqeFlags::NONE } else { SqeFlags::FIXED_FILE };
    PlannedSqe {
        opcode,
        flags,
        fd_slot: Some(req.file.fixed_file_slot()),
        buf_index,
        offset: req.at.0,
        len,
    }
}

/// Lowers [`Flush`] into an `Fsync` [`PlannedSqe`] targeting the file's registered fixed-file slot.
#[inline]
pub fn plan_flush(req: &Flush<'_>) -> PlannedSqe {
    plan_flush_with(req, NoPlant)
}

/// Plant-parameterized version of [`plan_flush`].
#[inline]
pub fn plan_flush_with<P: Planted<SqePlanPlant>>(req: &Flush<'_>, plant: P) -> PlannedSqe {
    let flags =
        if plant.has(SqePlanPlant::SkipFixedFileFlag) { SqeFlags::NONE } else { SqeFlags::FIXED_FILE };
    PlannedSqe {
        opcode: SqeOpcode::Fsync,
        flags,
        fd_slot: Some(req.file.id().fixed_file_slot()),
        buf_index: None,
        offset: 0,
        len: 0,
    }
}

/// Lowers `Chain<WriteFrom, Flush>` into a linked 2-SQE submission with `IOSQE_IO_LINK` set on
/// the leading write SQE.
#[inline]
pub fn plan_chain_write_flush(req: &Chain<WriteFrom<'_, '_>, Flush<'_>>) -> [PlannedSqe; 2] {
    plan_chain_write_flush_with(req, NoPlant)
}

/// Plant-parameterized version of [`plan_chain_write_flush`].
#[inline]
pub fn plan_chain_write_flush_with<P: Planted<SqePlanPlant>>(
    req: &Chain<WriteFrom<'_, '_>, Flush<'_>>,
    plant: P,
) -> [PlannedSqe; 2] {
    let mut first = plan_write_from_with(&req.first, plant);
    if !plant.has(SqePlanPlant::SkipIoLinkOnChain) {
        first.flags = first.flags.with(SqeFlags::IO_LINK);
    }
    let second = plan_flush_with(&req.second, plant);
    [first, second]
}

/// Lowers [`SyncDir`] into an `Fsync` [`PlannedSqe`] targeting the directory's registered
/// fixed-file slot.
#[inline]
pub fn plan_sync_dir(req: &SyncDir<'_>) -> PlannedSqe {
    plan_sync_dir_with(req, NoPlant)
}

/// Plant-parameterized version of [`plan_sync_dir`].
#[inline]
pub fn plan_sync_dir_with<P: Planted<SqePlanPlant>>(req: &SyncDir<'_>, plant: P) -> PlannedSqe {
    let flags =
        if plant.has(SqePlanPlant::SkipFixedFileFlag) { SqeFlags::NONE } else { SqeFlags::FIXED_FILE };
    PlannedSqe {
        opcode: SqeOpcode::Fsync,
        flags,
        fd_slot: Some(req.dir.id().fixed_file_slot()),
        buf_index: None,
        offset: 0,
        len: 0,
    }
}

/// Lowers [`RenameFlushed`] into a `RenameAt` [`PlannedSqe`] anchored at the directory's
/// registered fixed-file slot.
#[inline]
pub fn plan_rename_flushed(req: &RenameFlushed<'_>) -> PlannedSqe {
    plan_rename_flushed_with(req, NoPlant)
}

/// Plant-parameterized version of [`plan_rename_flushed`].
#[inline]
pub fn plan_rename_flushed_with<P: Planted<SqePlanPlant>>(
    req: &RenameFlushed<'_>,
    plant: P,
) -> PlannedSqe {
    let flags =
        if plant.has(SqePlanPlant::SkipFixedFileFlag) { SqeFlags::NONE } else { SqeFlags::FIXED_FILE };
    PlannedSqe {
        opcode: SqeOpcode::RenameAt,
        flags,
        fd_slot: Some(req.dir.id().fixed_file_slot()),
        buf_index: None,
        offset: 0,
        len: 0,
    }
}

/// Lowers `Chain<Flush, SyncDir>` into a linked 2-SQE submission with `IOSQE_IO_LINK` set on the
/// leading file `Fsync` SQE.
#[inline]
pub fn plan_chain_flush_sync_dir(req: &Chain<Flush<'_>, SyncDir<'_>>) -> [PlannedSqe; 2] {
    plan_chain_flush_sync_dir_with(req, NoPlant)
}

/// Plant-parameterized version of [`plan_chain_flush_sync_dir`].
#[inline]
pub fn plan_chain_flush_sync_dir_with<P: Planted<SqePlanPlant>>(
    req: &Chain<Flush<'_>, SyncDir<'_>>,
    plant: P,
) -> [PlannedSqe; 2] {
    let mut first = plan_flush_with(&req.first, plant);
    if !plant.has(SqePlanPlant::SkipIoLinkOnChain) {
        first.flags = first.flags.with(SqeFlags::IO_LINK);
    }
    let second = plan_sync_dir_with(&req.second, plant);
    [first, second]
}

/// Lowers `Chain<RenameFlushed, SyncDir>` into a linked 2-SQE submission with `IOSQE_IO_LINK` set
/// on the leading `RenameAt` SQE.
#[inline]
pub fn plan_chain_rename_sync_dir(req: &Chain<RenameFlushed<'_>, SyncDir<'_>>) -> [PlannedSqe; 2] {
    plan_chain_rename_sync_dir_with(req, NoPlant)
}

/// Plant-parameterized version of [`plan_chain_rename_sync_dir`].
#[inline]
pub fn plan_chain_rename_sync_dir_with<P: Planted<SqePlanPlant>>(
    req: &Chain<RenameFlushed<'_>, SyncDir<'_>>,
    plant: P,
) -> [PlannedSqe; 2] {
    let mut first = plan_rename_flushed_with(&req.first, plant);
    if !plant.has(SqePlanPlant::SkipIoLinkOnChain) {
        first.flags = first.flags.with(SqeFlags::IO_LINK);
    }
    let second = plan_sync_dir_with(&req.second, plant);
    [first, second]
}

/// Lowers a single [`Stat`] request into a `Statx` [`PlannedSqe`] anchored at its directory slot.
#[inline]
pub fn plan_stat(req: &Stat<'_>) -> PlannedSqe {
    plan_stat_with(req, NoPlant)
}

/// Plant-parameterized version of [`plan_stat`].
#[inline]
pub fn plan_stat_with<P: Planted<SqePlanPlant>>(req: &Stat<'_>, plant: P) -> PlannedSqe {
    let flags =
        if plant.has(SqePlanPlant::SkipFixedFileFlag) { SqeFlags::NONE } else { SqeFlags::FIXED_FILE };
    PlannedSqe {
        opcode: SqeOpcode::Statx,
        flags,
        fd_slot: Some(req.dir.id().fixed_file_slot()),
        buf_index: None,
        offset: 0,
        len: 0,
    }
}

/// Lowers every entry of `Batch<Stat, CAP>` into `Statx` SQEs for a single `io_uring_enter`.
pub fn plan_batch_stat<const CAP: usize>(
    batch: &Batch<Stat<'_>, CAP>,
) -> FixedVec<PlannedSqe, CAP> {
    plan_batch_stat_with(batch, NoPlant)
}

/// Plant-parameterized version of [`plan_batch_stat`].
pub fn plan_batch_stat_with<const CAP: usize, P: Planted<SqePlanPlant>>(
    batch: &Batch<Stat<'_>, CAP>,
    plant: P,
) -> FixedVec<PlannedSqe, CAP> {
    let mut out: FixedVec<PlannedSqe, CAP> = FixedVec::new();
    for stat in batch.iter() {
        let _ = out.push(plan_stat_with(stat, plant));
    }
    out
}

// ---------------------------------------------------------------------------
// 2. Direct zero-`Effect`/`Done` filesystem backend & `DirectFsHandler`
// ---------------------------------------------------------------------------

/// Direct filesystem execution seam consumed by [`DirectFsHandler`] with zero `Effect`/`Done`
/// enum translation.
pub trait DirectFsBackend {
    fn open_write(&mut self, path: &FileName, create: bool, truncate: bool) -> Result<(), FsError>;
    fn open_read(&mut self, path: &FileName) -> Result<(), FsError>;
    fn read_at(&mut self, path: &FileName, at: u64, dst: &mut [u8]) -> Result<usize, FsError>;
    fn write_at(&mut self, path: &FileName, at: u64, src: &[u8]) -> Result<(), FsError>;
    fn flush(&mut self, path: &FileName) -> Result<(), FsError>;
    fn rename(&mut self, from: &FileName, to: &FileName) -> Result<(), FsError>;
    fn sync_dir(&mut self, dir: &DirName) -> Result<(), FsError>;
    fn stat(&mut self, path: &FileName) -> Result<Option<Meta>, FsError>;
}

struct MemFile {
    path: FileName,
    ino: u64,
    live_bytes: Vec<u8>,
    flushed_bytes: Vec<u8>,
    modified_ns: u64,
    changed_ns: u64,
}

struct DurableFile {
    path: FileName,
    ino: u64,
    bytes: Vec<u8>,
    modified_ns: u64,
    changed_ns: u64,
}

/// Deterministic in-memory [`DirectFsBackend`] backed by an explicit caller [`Alloc<'a>`] with
/// power-cut crash simulation:
/// - Writes land in volatile memory until [`DirectFsBackend::flush`] persists the file's bytes.
/// - Creates and renames stay volatile until [`DirectFsBackend::sync_dir`] persists directory
///   entries (snapshotting each file's flushed bytes, never unflushed bytes).
/// - [`InMemoryDirectFs::crash`] drops every unsynced name and every unflushed byte.
pub struct InMemoryDirectFs<'a> {
    alloc: Alloc<'a>,
    live: Vec<MemFile>,
    durable: Vec<DurableFile>,
    next_ino: u64,
    tick: u64,
}

impl DropWith<Alloc<'_>> for MemFile {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.live_bytes.drop_with(alloc);
        self.flushed_bytes.drop_with(alloc);
    }
}

impl DropWith<Alloc<'_>> for DurableFile {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.bytes.drop_with(alloc);
    }
}

impl Drop for InMemoryDirectFs<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.live, Vec::new()).drop_with_alloc_elems(self.alloc);
        replace_linear(&mut self.durable, Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

impl<'a> InMemoryDirectFs<'a> {
    /// Creates an empty crash-simulable in-memory filesystem in `alloc`.
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            live: Vec::new(),
            durable: Vec::new(),
            next_ino: 1,
            tick: 1,
        }
    }

    /// Simulates a sudden power loss: discards all volatile state and restores only flushed bytes
    /// whose names were made durable via [`DirectFsBackend::sync_dir`].
    pub fn crash(&mut self) {
        while let Some(old) = self.live.pop() {
            old.drop_with(self.alloc);
        }
        let teardown = &self.alloc;
        with alloc = self.alloc {
            self.live.reserve(self.durable.len());
            for entry in self.durable.as_slice() {
                // Protect the first copy if allocating the second one unwinds.
                let live = LinearGuard::new(Vec::from_slice(entry.bytes.as_slice()), |v| v.drop_with(*teardown));
                self.live.push(MemFile {
                    path: entry.path.share(),
                    ino: entry.ino,
                    flushed_bytes: Vec::from_slice(entry.bytes.as_slice()),
                    live_bytes: LinearGuard::dismiss(live),
                    modified_ns: entry.modified_ns,
                    changed_ns: entry.changed_ns,
                });
            }
        }
    }

    /// Returns whether `path` currently exists in the live filesystem view.
    pub fn exists(&self, path: &FileName) -> bool {
        self.find_live(path).is_some()
    }

    /// Returns the live bytes of `path`, if present.
    pub fn contents(&self, path: &FileName) -> Option<&[u8]> {
        self.live.as_slice().iter().find(|e| &e.path == path).map(|e| e.live_bytes.as_slice())
    }

    fn next_tick(&mut self) -> u64 {
        let t = self.tick;
        self.tick = self.tick.saturating_add(1);
        t
    }

    fn next_ino(&mut self) -> Result<u64, FsError> {
        let ino = self.next_ino;
        self.next_ino = ino.checked_add(1).ok_or_else(|| FsError::Io {
            path: None,
            message: "in-memory inode numbers exhausted".into(),
        })?;
        Ok(ino)
    }

    fn find_live(&self, path: &FileName) -> Option<usize> {
        self.live.as_slice().iter().position(|e| &e.path == path)
    }

    fn path_in_dir(path: &FileName, dir: &DirName) -> bool {
        // A directory sync covers its own entries, never the contents of a child directory.
        path.as_str().rsplit_once('/').map(|(parent, _)| parent) == dir.name().map(FileName::as_str)
    }
}

impl<'a> DirectFsBackend for InMemoryDirectFs<'a> {
    fn open_write(&mut self, path: &FileName, create: bool, truncate: bool) -> Result<(), FsError> {
        if let Some(idx) = self.find_live(path) {
            if truncate {
                let tick = self.next_tick();
                if let Some(entry) = self.live.get_mut_at(idx) {
                    entry.live_bytes.clear();
                    entry.modified_ns = tick;
                }
            }
            return Ok(());
        }
        if !create {
            return Err(FsError::NotFound { path: path.share() });
        }
        let ino = self.next_ino()?;
        let tick = self.next_tick();
        with alloc = self.alloc {
            self.live.push(MemFile {
                path: path.share(),
                ino,
                live_bytes: Vec::new(),
                flushed_bytes: Vec::new(),
                modified_ns: tick,
                changed_ns: tick,
            });
        }
        Ok(())
    }

    fn open_read(&mut self, path: &FileName) -> Result<(), FsError> {
        if self.find_live(path).is_some() {
            Ok(())
        } else {
            Err(FsError::NotFound { path: path.share() })
        }
    }

    fn read_at(&mut self, path: &FileName, at: u64, dst: &mut [u8]) -> Result<usize, FsError> {
        if !crate::valid_positional_span(at, dst.len()) {
            return Err(FsError::Io {
                path: Some(path.share()),
                message: "read offset overflow".into(),
            });
        }
        let Some(entry) = self.live.as_slice().iter().find(|e| &e.path == path) else {
            return Err(FsError::NotFound { path: path.share() });
        };
        let src = entry.live_bytes.as_slice();
        let start = usize::try_from(at).unwrap_or(usize::MAX);
        if start >= src.len() {
            return Ok(0);
        }
        let avail = src.len() - start;
        let n = avail.min(dst.len());
        if let (Some(dst_slice), Some(src_slice)) = (dst.get_mut(..n), src.get(start..start + n)) {
            dst_slice.copy_from_slice(src_slice);
        }
        Ok(n)
    }

    fn write_at(&mut self, path: &FileName, at: u64, src: &[u8]) -> Result<(), FsError> {
        if !crate::valid_positional_span(at, src.len()) {
            return Err(FsError::Io {
                path: Some(path.share()),
                message: "write offset overflow".into(),
            });
        }
        let Some(idx) = self.find_live(path) else {
            return Err(FsError::NotFound { path: path.share() });
        };
        if src.is_empty() {
            return Ok(());
        }
        let start = usize::try_from(at).map_err(|_| FsError::Io {
            path: Some(path.share()),
            message: "write offset overflow".into(),
        })?;
        let end = start.checked_add(src.len()).ok_or_else(|| FsError::Io {
            path: Some(path.share()),
            message: "write end overflow".into(),
        })?;
        let tick = self.next_tick();
        let Some(entry) = self.live.get_mut_at(idx) else {
            return Err(FsError::NotFound { path: path.share() });
        };
        if end > entry.live_bytes.len() {
            with alloc = self.alloc {
                entry.live_bytes.try_resize(end, 0).map_err(|error| FsError::Io {
                    path: Some(path.share()),
                    message: fmt_into(format_args!("growing in-memory file to {end} bytes: {error}")),
                })?;
            }
        }
        if let Some(dst_slice) = entry.live_bytes.as_mut_slice().get_mut(start..end) {
            dst_slice.copy_from_slice(src);
        }
        entry.modified_ns = tick;
        Ok(())
    }

    fn flush(&mut self, path: &FileName) -> Result<(), FsError> {
        let Some(idx) = self.find_live(path) else {
            return Err(FsError::NotFound { path: path.share() });
        };
        let Some(entry) = self.live.get_mut_at(idx) else {
            return Err(FsError::NotFound { path: path.share() });
        };
        let ino = entry.ino;
        let modified_ns = entry.modified_ns;
        with alloc = self.alloc {
            let snapshot = Vec::from_slice(entry.live_bytes.as_slice());
            replace_linear(&mut entry.flushed_bytes, snapshot).drop_with(self.alloc);
        }
        // If this inode's directory entry is already durable, flushing updates its on-disk bytes.
        for dur in self.durable.as_mut_slice() {
            if dur.ino == ino {
                let bytes = with alloc = self.alloc { Vec::from_slice(entry.flushed_bytes.as_slice()) };
                replace_linear(&mut dur.bytes, bytes).drop_with(self.alloc);
                dur.modified_ns = modified_ns;
            }
        }
        Ok(())
    }

    fn rename(&mut self, from: &FileName, to: &FileName) -> Result<(), FsError> {
        let Some(from_idx) = self.find_live(from) else {
            return Err(FsError::NotFound { path: from.share() });
        };
        let replaced = if from == to { None } else { self.find_live(to) };
        let tick = self.next_tick();
        let Some(entry) = self.live.get_mut_at(from_idx) else {
            return Err(FsError::NotFound { path: from.share() });
        };
        if from != to {
            entry.path = to.share();
        }
        entry.changed_ns = tick;
        if let Some(to_idx) = replaced {
            let source = self.live.remove_swap(from_idx);
            // A target in the old last slot moved to the source slot.
            let target_idx = if to_idx == self.live.len() { from_idx } else { to_idx };
            let Some(target) = self.live.get_mut_at(target_idx) else {
                source.drop_with(self.alloc);
                return Err(FsError::Io {
                    path: Some(to.share()),
                    message: "lost in-memory rename target".into(),
                });
            };
            replace_linear(target, source).drop_with(self.alloc);
        }
        Ok(())
    }

    fn sync_dir(&mut self, dir: &DirName) -> Result<(), FsError> {
        // Keep the old snapshot intact until every replacement has been allocated.
        // Roll back only the appended suffix if a reserve or copy fails.
        let before = self.durable.len();
        let teardown = &self.alloc;
        let mut staged = LinearGuard::new(&mut self.durable, |files| {
            for i in (before..files.len()).rev() {
                files.remove_swap(i).drop_with(*teardown);
            }
        });
        for entry in self.live.as_slice() {
            if Self::path_in_dir(&entry.path, dir) {
                with alloc = self.alloc {
                    // Take the slot before transferring an owned byte buffer.
                    let no_space = |_| FsError::NoSpace { path: entry.path.share() };
                    staged.try_reserve(1).map_err(no_space)?;
                    let bytes = Vec::try_from_slice(entry.flushed_bytes.as_slice()).map_err(no_space)?;
                    staged.push(DurableFile {
                        path: entry.path.share(),
                        ino: entry.ino,
                        bytes,
                        modified_ns: entry.modified_ns,
                        changed_ns: entry.changed_ns,
                    });
                }
            }
        }
        // Reverse order keeps the unvisited prefix intact across swap removals.
        let files = LinearGuard::dismiss(staged);
        for i in (0..before).rev() {
            if files.get(i).is_some_and(|d| Self::path_in_dir(&d.path, dir)) {
                files.remove_swap(i).drop_with(*teardown);
            }
        }
        Ok(())
    }

    fn stat(&mut self, path: &FileName) -> Result<Option<Meta>, FsError> {
        let Some(entry) = self.live.as_slice().iter().find(|e| &e.path == path) else {
            return Ok(None);
        };
        Ok(Some(Meta {
            len: u64::try_from(entry.live_bytes.len()).unwrap_or(u64::MAX),
            dir: false,
            modified_ns: entry.modified_ns,
            changed_ns: entry.changed_ns,
            ino: entry.ino,
            dev: 1,
        }))
    }
}

/// Direct zero-`Effect`/`Done` implementation of [`DirectFsBackend`] over the real crash-simulable
/// [`Sim`] disk state (`Sim::crash`, `Sim::exists`, `Sim::contents`).
impl DirectFsBackend for Sim {
    #[inline]
    fn open_write(&mut self, path: &FileName, create: bool, truncate: bool) -> Result<(), FsError> {
        self.direct_open_write(path, create, truncate)
    }

    #[inline]
    fn open_read(&mut self, path: &FileName) -> Result<(), FsError> {
        self.direct_open_read(path)
    }

    #[inline]
    fn read_at(&mut self, path: &FileName, at: u64, dst: &mut [u8]) -> Result<usize, FsError> {
        self.direct_read_at(path, at, dst)
    }

    #[inline]
    fn write_at(&mut self, path: &FileName, at: u64, src: &[u8]) -> Result<(), FsError> {
        self.direct_write_at(path, at, src)
    }

    #[inline]
    fn flush(&mut self, path: &FileName) -> Result<(), FsError> {
        self.direct_flush(path)
    }

    #[inline]
    fn rename(&mut self, from: &FileName, to: &FileName) -> Result<(), FsError> {
        self.direct_rename(from, to)
    }

    #[inline]
    fn sync_dir(&mut self, dir: &DirName) -> Result<(), FsError> {
        self.direct_sync_dir(dir)
    }

    #[inline]
    fn stat(&mut self, path: &FileName) -> Result<Option<Meta>, FsError> {
        self.direct_stat(path)
    }
}

/// Zero-`Effect`/`Done`-bridge [`DirectFsBackend`] backed directly by the host OS filesystem
/// under an explicit `root` directory (`crate::fs`).
#[derive(Debug)]
pub struct NativeDirectFs {
    root: PathBuf,
}

impl NativeDirectFs {
    /// Creates a native direct filesystem backend scoped beneath `root`.
    #[inline]
    pub fn new(root: PathBuf) -> Self {
        Self { root }
    }

    /// Returns the root directory path this backend is scoped beneath.
    #[inline]
    pub fn root(&self) -> &Path {
        &self.root
    }

    fn map_io_err(path: &FileName, error: OsError) -> FsError {
        if error.kind() == OsErrorKind::NotFound {
            FsError::NotFound { path: path.share() }
        } else if error.kind() == OsErrorKind::StorageFull {
            FsError::NoSpace { path: path.share() }
        } else {
            FsError::Io { path: Some(path.share()), message: fmt_into(format_args!("{error}")) }
        }
    }

    fn map_dir_io_err(dir: &DirName, error: OsError) -> FsError {
        match dir {
            DirName::Named(path) => Self::map_io_err(path, error),
            DirName::Root => FsError::Io {
                path: None,
                message: fmt_into(format_args!("{error}")),
            },
        }
    }
}

impl DirectFsBackend for NativeDirectFs {
    #[inline(never)]
    fn open_write(&mut self, path: &FileName, create: bool, truncate: bool) -> Result<(), FsError> {
        crate::threads::at(&self.root, path, |p| match (create, truncate) {
            (true, true) => crate::fs::truncate(p, 0),
            // A competing creator's data must survive a non-truncating open.
            (true, false) => crate::fs::append(p, &[]),
            (false, true) => crate::fs::truncate_existing(p, 0),
            (false, false) => crate::fs::open_positional(p, true, crate::Cache::Kept).map(|_| ()),
        })
        .map_err(|e| Self::map_io_err(path, e))
    }

    #[inline(never)]
    fn open_read(&mut self, path: &FileName) -> Result<(), FsError> {
        crate::threads::at(&self.root, path, |p| {
            let file = crate::fs::open_positional(p, false, crate::Cache::Kept)?;
            if file.metadata()?.is_dir() {
                return Err(OsError::other("is a directory"));
            }
            Ok(())
        })
        .map_err(|e| Self::map_io_err(path, e))
    }

    #[inline(never)]
    fn read_at(&mut self, path: &FileName, at: u64, dst: &mut [u8]) -> Result<usize, FsError> {
        crate::threads::at(&self.root, path, |p| {
            let file = crate::fs::open_positional(p, false, crate::Cache::Kept)?;
            crate::fs::read_into(&file, dst, at, crate::Cache::Kept)
        })
        .map_err(|e| Self::map_io_err(path, e))
    }

    #[inline(never)]
    fn write_at(&mut self, path: &FileName, at: u64, src: &[u8]) -> Result<(), FsError> {
        crate::threads::at(&self.root, path, |p| {
            let file = crate::fs::open_positional(p, true, crate::Cache::Kept)?;
            crate::fs::write_from(&file, src, at)
        })
        .map_err(|e| Self::map_io_err(path, e))
    }

    #[inline(never)]
    fn flush(&mut self, path: &FileName) -> Result<(), FsError> {
        crate::threads::at(&self.root, path, crate::fs::sync_existing)
            .map_err(|e| Self::map_io_err(path, e))
    }

    #[inline(never)]
    fn rename(&mut self, from: &FileName, to: &FileName) -> Result<(), FsError> {
        crate::threads::at(&self.root, from, |from_path| {
            crate::threads::at(&self.root, to, |to_path| {
                crate::fs::rename_unsynced(from_path, to_path)
            })
        })
        .map_err(|e| {
            if e.kind() == OsErrorKind::NotFound {
                FsError::NotFound { path: from.share() }
            } else {
                Self::map_io_err(to, e)
            }
        })
    }

    #[inline(never)]
    fn sync_dir(&mut self, dir: &DirName) -> Result<(), FsError> {
        crate::threads::at_dir(&self.root, dir, crate::fs::sync_dir)
            .map_err(|e| Self::map_dir_io_err(dir, e))
    }

    #[inline(never)]
    fn stat(&mut self, path: &FileName) -> Result<Option<Meta>, FsError> {
        crate::threads::at(&self.root, path, |p| crate::fs::stat(p, true))
            .map_err(|e| Self::map_io_err(path, e))
    }
}

/// Handler-level error for [`DirectFsHandler`] (handle leak on normal exit or table capacity hit).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DirectFsHandlerError {
    LeakedHandles(LeakedHandles),
    TableFull(HandleError),
}

impl fmt::Display for DirectFsHandlerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DirectFsHandlerError::LeakedHandles(l) => write!(f, "{l}"),
            DirectFsHandlerError::TableFull(e) => write!(f, "{e}"),
        }
    }
}

/// Zero-`Effect`/`Done`-bridge `blaze_machine::Handler` driving typed filesystem requests directly
/// over a [`DirectFsBackend`] with branded generational handle tables and loud leak detection.
pub struct DirectFsHandler<'io, 'b, B: DirectFsBackend> {
    backend: &'b mut B,
    task: TaskId,
    files: HandleTable<'io, FileKind, OpenFileEntry>,
    dirs: HandleTable<'io, DirKind, DirName>,
    root_dir: Dir<'io, ReadWrite>,
}

impl<'io, 'b, B: DirectFsBackend> DirectFsHandler<'io, 'b, B> {
    /// Creates a `DirectFsHandler` bound to `backend`, branded with `brand`, and backed by `alloc`.
    pub fn new(
        backend: &'b mut B,
        task: TaskId,
        brand: Brand<'io>,
        alloc: Alloc<'io>,
    ) -> Self {
        let files = HandleTable::new(HandleTableOpts { brand, max_slots: 256, alloc });
        let (dirs, root_id) = HandleTable::with_initial(
            HandleTableOpts { brand, max_slots: 64, alloc },
            task,
            DirName::Root,
        );
        let root_dir = Dir::from_id(root_id);
        Self { backend, task, files, dirs, root_dir }
    }

    #[inline]
    pub const fn root(&self) -> Dir<'io, ReadWrite> {
        self.root_dir
    }

    #[inline]
    pub fn backend(&self) -> &B {
        self.backend
    }

    #[inline]
    pub fn backend_mut(&mut self) -> &mut B {
        self.backend
    }

    /// Reclaims any open file handles for this task; fails loudly with
    /// [`DirectFsHandlerError::LeakedHandles`] if any handle remained open on [`ExitKind::Normal`].
    pub fn finish_task(&mut self, exit: ExitKind) -> Result<u32, DirectFsHandlerError> {
        let count = self.files.reclaim_cancelled(self.task, |_| {});
        match exit {
            ExitKind::Cancelled => Ok(count),
            ExitKind::Normal if count == 0 => Ok(0),
            ExitKind::Normal => Err(DirectFsHandlerError::LeakedHandles(LeakedHandles {
                task: self.task,
                count,
            })),
        }
    }

    /// Asserts normal task completion with zero leaked handles (`finish_task(ExitKind::Normal)`).
    #[inline]
    pub fn finish_checked(&mut self) -> Result<(), DirectFsHandlerError> {
        self.finish_task(ExitKind::Normal).map(|_| ())
    }

    #[inline(never)]
    fn exec_open_write(
        &mut self,
        req: OpenWrite<'io>,
    ) -> Result<Result<File<'io, Unflushed>, FsError>, DirectFsHandlerError> {
        let OpenWrite { dir, path, create, truncate } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let full_path = resolve_path(&base, &path);
        self.files.check_capacity().map_err(DirectFsHandlerError::TableFull)?;
        if let Err(e) = self.backend.open_write(&full_path, create, truncate) {
            return Ok(Err(e));
        }
        let id = self
            .files
            .insert(self.task, OpenFileEntry { path: full_path, writable: true })
            .map_err(DirectFsHandlerError::TableFull)?;
        Ok(Ok(File::from_id(id)))
    }

    #[inline(never)]
    fn exec_open_read(
        &mut self,
        req: OpenRead<'io>,
    ) -> Result<Result<File<'io, ReadOnly>, FsError>, DirectFsHandlerError> {
        let OpenRead { dir, path } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let full_path = resolve_path(&base, &path);
        if let Err(e) = self.backend.open_read(&full_path) {
            return Ok(Err(e));
        }
        let id = self
            .files
            .insert(self.task, OpenFileEntry { path: full_path, writable: false })
            .map_err(DirectFsHandlerError::TableFull)?;
        Ok(Ok(File::from_id(id)))
    }

    #[inline(never)]
    fn exec_read_into<'a>(
        &mut self,
        req: ReadInto<'io, 'a>,
    ) -> Result<Result<FilledBuf<'a>, BufError<'a, FsError>>, DirectFsHandlerError> {
        let ReadInto { file, at, mut buf } = req;
        let path = match self.files.get(file) {
            Ok(entry) => entry.path.share(),
            Err(e) => return Ok(Err(BufError { buf, error: FsError::StaleHandle(e) })),
        };
        let pre_sized = !buf.is_empty();
        let want = if pre_sized { buf.len() } else { buf.capacity() };
        let want = want.min(usize::try_from(u32::MAX).unwrap_or(usize::MAX));
        if !pre_sized {
            buf.resize_zero(want);
        }
        let result = match buf.as_mut_slice().get_mut(..want) {
            Some(dst) => self.backend.read_at(&path, at.0, dst),
            None => Err(FsError::Io {
                path: Some(path.share()),
                message: "read exceeds DMA buffer".into(),
            }),
        };
        let error = match result {
            Ok(n) => {
                if let Some(filled) = ByteLen::completed(n, want) {
                    if !pre_sized {
                        buf.bytes.truncate(n);
                    }
                    return Ok(Ok(FilledBuf { buf, filled }));
                }
                FsError::Io {
                    path: Some(path),
                    message: fmt_into(format_args!("read returned {n} bytes for {want} requested")),
                }
            }
            Err(error) => error,
        };
        if !pre_sized {
            buf.bytes.clear();
        }
        Ok(Err(BufError { buf, error }))
    }

    #[inline(never)]
    fn exec_stat(
        &mut self,
        req: Stat<'io>,
    ) -> Result<Result<Option<Meta>, FsError>, DirectFsHandlerError> {
        let Stat { dir, path } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let full_path = resolve_path(&base, &path);
        Ok(self.backend.stat(&full_path))
    }

    #[inline(never)]
    fn exec_batch_stat<const CAP: usize>(
        &mut self,
        batch: Batch<Stat<'io>, CAP>,
    ) -> Result<
        blaze_machine::FixedVec<BatchReady<Result<Option<Meta>, FsError>>, CAP>,
        DirectFsHandlerError,
    > {
        let mut ready: blaze_machine::FixedVec<BatchReady<Result<Option<Meta>, FsError>>, CAP> =
            blaze_machine::FixedVec::new();
        let items = super::handler::indexed_stats(batch).map_err(DirectFsHandlerError::TableFull)?;
        for (index, req) in items {
            let answer = self.exec_stat(req)?;
            ready.push(BatchReady { index, answer })
                .map_err(super::handler::batch_full).map_err(DirectFsHandlerError::TableFull)?;
        }
        Ok(ready)
    }
}

impl<'io, 'b, B: DirectFsBackend> FileOps<'io> for DirectFsHandler<'io, 'b, B> {
    type Failure = DirectFsHandlerError;

    fn remove_file(&mut self, file: FileId<'io>) -> Result<(), HandleError> {
        self.files.remove(file, self.task).map(|_| ())
    }

    #[inline(never)]
    fn exec_write_from<'a>(
        &mut self,
        req: WriteFrom<'io, 'a>,
    ) -> Result<Result<DmaBuf<'a>, BufError<'a, FsError>>, DirectFsHandlerError> {
        let WriteFrom { file, at, buf } = req;
        let path = match self.files.get(file) {
            Ok(entry) if entry.writable => entry.path.share(),
            Ok(entry) => {
                return Ok(Err(BufError {
                    buf,
                    error: FsError::Io {
                        path: Some(entry.path.share()),
                        message: "file handle is read-only".into(),
                    },
                }));
            }
            Err(e) => return Ok(Err(BufError { buf, error: FsError::StaleHandle(e) })),
        };
        match self.backend.write_at(&path, at.0, buf.as_slice()) {
            Ok(()) => Ok(Ok(buf)),
            Err(error) => Ok(Err(BufError { buf, error })),
        }
    }

    #[inline(never)]
    fn exec_flush(
        &mut self,
        req: Flush<'io>,
    ) -> Result<
        Result<(File<'io, Flushed>, FlushedProof), (File<'io, Unflushed>, FsError)>,
        DirectFsHandlerError,
    > {
        let Flush { file } = req;
        let path = match self.files.get(file.id()) {
            Ok(entry) => entry.path.share(),
            Err(e) => return Ok(Err((file, FsError::StaleHandle(e)))),
        };
        match self.backend.flush(&path) {
            Ok(()) => {
                let id = file.into_id();
                Ok(Ok((File::<Flushed>::from_id(id), FlushedProof { path })))
            }
            Err(e) => Ok(Err((file, e))),
        }
    }

    #[inline(never)]
    fn exec_rename_flushed(
        &mut self,
        req: RenameFlushed<'io>,
    ) -> Result<Result<(), FsError>, DirectFsHandlerError> {
        let RenameFlushed { dir, flushed, to } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let to_full = resolve_path(&base, &to);
        Ok(self.backend.rename(&flushed.path, &to_full))
    }

    #[inline(never)]
    fn exec_sync_dir(
        &mut self,
        req: SyncDir<'io>,
    ) -> Result<Result<(), FsError>, DirectFsHandlerError> {
        let dir = req.into_dir();
        let dir_name = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        Ok(self.backend.sync_dir(&dir_name))
    }
}

// Keep these impls concrete. Other crates implement Handler for their own
// requests on this handler, including blaze-world's StoredFileFetchReq.
impl<'io, 'b, B: DirectFsBackend> Handler<OpenWrite<'io>> for DirectFsHandler<'io, 'b, B> {
    type Error = DirectFsHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: OpenWrite<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<OpenWrite<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_open_write(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectFsBackend> Handler<OpenRead<'io>> for DirectFsHandler<'io, 'b, B> {
    type Error = DirectFsHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: OpenRead<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<OpenRead<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_open_read(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectFsBackend> Handler<Close<'io>> for DirectFsHandler<'io, 'b, B> {
    type Error = DirectFsHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: Close<'io>) -> Result<(), Self::Error> {
        self.remove_file(req.into_file()).map_err(Self::Error::TableFull)
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Close<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Close<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_close(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'b, B: DirectFsBackend> Handler<ReadInto<'io, 'a>> for DirectFsHandler<'io, 'b, B> {
    type Error = DirectFsHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: ReadInto<'io, 'a>) -> Result<(), Self::Error> {
        req.into_parts().2.release();
        Ok(())
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: ReadInto<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<ReadInto<'io, 'a> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_read_into(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'b, B: DirectFsBackend> Handler<WriteFrom<'io, 'a>> for DirectFsHandler<'io, 'b, B> {
    type Error = DirectFsHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: WriteFrom<'io, 'a>) -> Result<(), Self::Error> {
        let WriteFrom { file: _, at: _, buf } = req;
        buf.release();
        Ok(())
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: WriteFrom<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<WriteFrom<'io, 'a> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_write_from(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectFsBackend> Handler<Flush<'io>> for DirectFsHandler<'io, 'b, B> {
    type Error = DirectFsHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: Flush<'io>) -> Result<(), Self::Error> {
        let Flush { file } = req;
        self.discard(file.close())
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Flush<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Flush<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_flush(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectFsBackend> Handler<RenameFlushed<'io>> for DirectFsHandler<'io, 'b, B> {
    type Error = DirectFsHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: RenameFlushed<'io>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<RenameFlushed<'io> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_rename_flushed(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectFsBackend> Handler<SyncDir<'io>> for DirectFsHandler<'io, 'b, B> {
    type Error = DirectFsHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: SyncDir<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<SyncDir<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_sync_dir(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectFsBackend> Handler<Stat<'io>> for DirectFsHandler<'io, 'b, B> {
    type Error = DirectFsHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Stat<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Stat<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_stat(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'b, B: DirectFsBackend> Handler<Chain<WriteFrom<'io, 'a>, Flush<'io>>>
    for DirectFsHandler<'io, 'b, B>
{
    type Error = DirectFsHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: Chain<WriteFrom<'io, 'a>, Flush<'io>>) -> Result<(), Self::Error> {
        let (WriteFrom { file: _, at: _, buf }, flush) = req.split();
        buf.release();
        self.discard(flush)
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Chain<WriteFrom<'io, 'a>, Flush<'io>>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<Chain<WriteFrom<'io, 'a>, Flush<'io>> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_chain_write_flush(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectFsBackend> Handler<Chain<Flush<'io>, SyncDir<'io>>>
    for DirectFsHandler<'io, 'b, B>
{
    type Error = DirectFsHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: Chain<Flush<'io>, SyncDir<'io>>) -> Result<(), Self::Error> {
        let (flush, sync) = req.split();
        let _ = sync.into_dir();
        self.discard(flush)
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Chain<Flush<'io>, SyncDir<'io>>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<Chain<Flush<'io>, SyncDir<'io>> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_chain_flush_sync_dir(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectFsBackend> Handler<Chain<RenameFlushed<'io>, SyncDir<'io>>>
    for DirectFsHandler<'io, 'b, B>
{
    type Error = DirectFsHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Chain<RenameFlushed<'io>, SyncDir<'io>>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<Chain<RenameFlushed<'io>, SyncDir<'io>> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_chain_rename_sync_dir(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'b, B: DirectFsBackend, const CAP: usize> Handler<Batch<Stat<'io>, CAP>>
    for DirectFsHandler<'io, 'b, B>
{
    type Error = DirectFsHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Batch<Stat<'io>, CAP>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<Batch<Stat<'io>, CAP> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_batch_stat(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}
