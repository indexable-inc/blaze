//! SOTA ping-pong copy-on-write (CoW) `BlockVol` database substrate (`bstd::storage`).
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero heap allocations,
//! zero stored allocators, zero `Mutex`/`Arc`, zero `core::fmt`, and zero `as` casts:
//!
//! 1. **Minimal hardware `BlockVol` primitives**:
//!    - [`BLOCK_SIZE`] (4 KiB), [`Lba`], 4 KiB-aligned [`Block4K`], and [`IoOp`].
//!    - Bounded [`IoBatch<CAP>`] with a Rule-91 narrow push-only [`IoBatchWriter<'a, CAP>`].
//!    - Zero-byte `Copy` `#[blaze::capability]` [`BlockVol`] minting typed linear
//!      [`blaze_machine::Request`]s ([`BlockBatchReq`], [`BlockSyncReq`], [`BlockTrimReq`],
//!      [`BlockReq`]).
//! 2. **End-to-end checksummed 4 KiB page envelope ([`CheckedPage`], [`VerifiedPage`])**:
//!    - Fixed 32-byte header + 20-byte end-of-page trailer backed by domain-separated BLAKE3
//!      (`bstd::digest::Blake3`) over `(magic, kind, flags, payload_len, lba, gen, payload)`.
//!    - Rule-74 verify-once proof type [`VerifiedPage`] detecting torn writes
//!      ([`StorageError::TornWrite`]), bit-flips ([`StorageError::CorruptPage`] with
//!      `checksum_mismatch: true`), and misdirected writes (`lba != expected_lba`).
//! 3. **Ping-pong CoW superblock engine ([`CowBlockStore`]) + embedded [`CowKv`]**:
//!    - Alternating superblocks at LBA 0 and LBA 1 (`(gen + 1) & 1`).
//!    - Pure sans-IO 2-phase atomic CoW commit state machine ([`PreparedCommit`], [`CommitPhase`]):
//!      allocate fresh LBAs -> batch write new [`CheckedPage`]s -> explicit `sync()` barrier ->
//!      write alternating superblock + `sync()` -> `trim()` superseded LBAs & record `dirty_lbas`.
//!    - Zero-WAL, 0 ms crash recovery ([`CowBlockStore::recover`], [`CowKv::recover`]).
//! 4. **Rule-43 crash, NVMe-reorder, and torn-write DST ([`SimBlockVol`])**:
//!    - Separate durable platter and volatile unsynced write buffer with seeded crash injection
//!      (drop, tear `[1..4095]` bytes, or early-persist reorder), plus bit-flip and misdirected
//!      write injection and a [`CowPlant::SkipPreSuperblockBarrier`] planted-bug control.

#![blaze::sans_io]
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

use core::cell::RefCell;
use core::mem::{align_of, size_of};

use blaze_bytes::le;
use blaze_int::Int;
use blaze_machine::Request;

use blaze_block::{
    Aligned, AlignedMut, BlockError, BlockIo, BlockIoExt, BlockKind, BlockOp, BlockSize,
    Lba as BlockLba,
};
use blaze_digest::Blake3;
use blaze_enum_int::DiscriminantInt;
use blaze_runtime::own::Capability;

pub mod time_travel;

pub use self::time_travel::{
    DELTA_MAGIC, DeltaApplyReport, DeltaSink, DeltaSummary, HostAdminGrant, HostRetentionAdmin,
    MAX_BITMAP_PAGES, MAX_LOGICAL_BLOCKS, MAX_SNAP_LABEL_LEN, MAX_SNAPSHOTS, NANOS_PER_DAY,
    NANOS_PER_HOUR, NANOS_PER_WEEK, PruneReport, RADIX_FANOUT, ReadOnlySnapshot, RetentionPolicy,
    SUPERBLOCK_MAGIC, SliceDeltaSink, SnapId, SnapshotControl, SnapshotMeta, TimeTravelCommitPhase,
    TimeTravelError, TimeTravelPlant, TimeTravelSuperblock, TimeTravelVolume, VerifiedSuperblock,
    VolumeWriter,
};

// ============================================================================
// Part 1: The 4 Minimal Hardware `BlockVol` Primitives
// ============================================================================

/// Hardware block size in bytes (4 KiB).
pub const BLOCK_SIZE: usize = 4096;

/// Hardware block size as `u64`.
pub const BLOCK_SIZE_U64: u64 = 4096;

/// Default logical block capacity of [`BlockVol`] when no const capacity parameter is named.
pub const DEFAULT_VOLUME_BLOCKS: u64 = 1024;

/// Maximum logical blocks tracked by the inline zero-heap free bitmap (`8 * 64 = 512` blocks = 2 MiB).
pub const BITMAP_WORDS: usize = 8;

/// Maximum blocks addressable by [`CowBlockStore`]'s fixed inline allocator.
pub const MAX_VOLUME_BLOCKS: usize = BITMAP_WORDS * 64;

/// Maximum blocks addressable by [`CowBlockStore`] as `u64`.
pub const MAX_VOLUME_BLOCKS_U64: u64 = 512;

/// Default batch operation capacity for CoW transaction batches.
pub const MAX_TX_WRITES: usize = 16;

/// Maximum dirty LBAs tracked inline since the last delta checkpoint.
pub const MAX_DIRTY_LBAS: usize = MAX_VOLUME_BLOCKS;

/// Maximum key-value entries stored in a single 4 KiB CoW directory page.
pub const MAX_KV_ENTRIES: usize = 64;

/// Maximum key byte length supported by [`CowKv`].
pub const MAX_KEY_LEN: usize = 32;

/// Maximum value byte length staged inline by [`CowKv`].
pub const MAX_KV_VAL_LEN: usize = 256;

/// Maximum staged `put`/`delete` mutations per [`CowKv`] transaction.
pub const MAX_STAGED_OPS: usize = 12;

/// Logical Block Address (4 KiB block index).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lba(pub u64);

impl Lba {
    /// Ping-pong superblock slot A (LBA 0).
    pub const SUPERBLOCK_A: Lba = Lba(0);
    /// Ping-pong superblock slot B (LBA 1).
    pub const SUPERBLOCK_B: Lba = Lba(1);
    /// First LBA available for CoW metadata and data pages (LBA 2).
    pub const FIRST_DATA: Lba = Lba(2);

    /// Raw block index.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }

    /// Checked addition of `blocks` to this LBA.
    #[inline]
    #[must_use]
    pub const fn checked_add(self, blocks: u64) -> Option<Lba> {
        match self.0.checked_add(blocks) {
            Some(v) => Some(Lba(v)),
            None => None,
        }
    }

    /// Checked byte offset on the volume (`self.0 * 4096`).
    #[inline]
    #[must_use]
    pub const fn byte_offset(self) -> Option<u64> {
        self.0.checked_mul(BLOCK_SIZE_U64)
    }

    /// Alternating ping-pong superblock LBA for `generation` (`generation & 1`).
    #[inline]
    #[must_use]
    pub const fn superblock_for_gen(generation: u64) -> Lba {
        Lba(generation & 1)
    }
}

/// 4 KiB hardware-aligned block buffer suitable for `O_DIRECT` / NVMe DMA.
#[repr(C, align(4096))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Block4K(pub [u8; BLOCK_SIZE]);

const _: () = {
    assert!(size_of::<Block4K>() == BLOCK_SIZE);
    assert!(align_of::<Block4K>() == BLOCK_SIZE);
};

impl Block4K {
    /// All-zero 4 KiB block constant.
    pub const ZERO: Self = Self([0u8; BLOCK_SIZE]);

    /// Returns an all-zero 4 KiB block.
    #[inline]
    #[must_use]
    pub const fn zeroed() -> Self {
        Self::ZERO
    }

    /// Immutable view of the underlying 4 KiB byte array.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; BLOCK_SIZE] {
        &self.0
    }

    /// Mutable view of the underlying 4 KiB byte array.
    #[inline]
    #[must_use]
    pub const fn as_bytes_mut(&mut self) -> &mut [u8; BLOCK_SIZE] {
        &mut self.0
    }
}

/// One hardware block volume operation inside an [`IoBatch`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum IoOp {
    /// Read 4 KiB from `lba` into DMA buffer `slot`.
    Read { lba: Lba, slot: u16 },
    /// Write 4 KiB from DMA buffer `slot` to `lba` (not durable until `sync()`).
    Write { lba: Lba, slot: u16 },
    /// Reclaim `count` contiguous blocks starting at `start` (`FALLOC_FL_PUNCH_HOLE` / NVMe DSM).
    Trim { start: Lba, count: u32 },
}

/// Typed error returned when pushing into a full [`IoBatchWriter`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BatchFull {
    pub capacity: usize,
}

/// Bounded inline batch of block IO operations (`CAP` entries, zero heap allocation).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct IoBatch<const CAP: usize> {
    ops: [IoOp; CAP],
    len: usize,
}

impl<const CAP: usize> IoBatch<CAP> {
    const EMPTY_OP: IoOp = IoOp::Trim { start: Lba(0), count: 0 };

    /// Creates an empty batch with capacity `CAP`.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { ops: [Self::EMPTY_OP; CAP], len: 0 }
    }

    /// Number of queued operations.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when no operations are queued.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Compile-time capacity of this batch.
    #[inline]
    #[must_use]
    pub const fn capacity(&self) -> usize {
        CAP
    }

    /// Remaining free slots in this batch.
    #[inline]
    #[must_use]
    pub const fn remaining(&self) -> usize {
        CAP - self.len
    }

    /// Slice of queued operations in submission order.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[IoOp] {
        self.ops.get(..self.len).unwrap_or(&[])
    }

    /// Resets the batch to empty for zero-alloc reuse.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Returns a Rule-91 narrow push-only [`IoBatchWriter`] borrowing this batch.
    #[inline]
    #[must_use]
    pub fn writer(&mut self) -> IoBatchWriter<'_, CAP> {
        IoBatchWriter { batch: self, pushed: 0 }
    }

    fn push_raw(&mut self, op: IoOp) -> Result<(), BatchFull> {
        let Some(dst) = self.ops.get_mut(self.len) else {
            return Err(BatchFull { capacity: CAP });
        };
        *dst = op;
        self.len += 1;
        Ok(())
    }
}

/// Rule-91 narrow push-only view over an [`IoBatch`].
///
/// Producers can only append typed [`IoOp`] entries and observe how many they pushed; they cannot
/// clear, truncate, or mutate prior operations.
pub struct IoBatchWriter<'a, const CAP: usize> {
    batch: &'a mut IoBatch<CAP>,
    pushed: usize,
}

impl<const CAP: usize> IoBatchWriter<'_, CAP> {
    /// Appends an [`IoOp::Read`] into `slot` from `lba`.
    #[inline]
    pub fn push_read(&mut self, lba: Lba, slot: u16) -> Result<(), BatchFull> {
        self.batch.push_raw(IoOp::Read { lba, slot })?;
        self.pushed += 1;
        Ok(())
    }

    /// Appends an [`IoOp::Write`] from `slot` to `lba`.
    #[inline]
    pub fn push_write(&mut self, lba: Lba, slot: u16) -> Result<(), BatchFull> {
        self.batch.push_raw(IoOp::Write { lba, slot })?;
        self.pushed += 1;
        Ok(())
    }

    /// Appends an [`IoOp::Trim`] reclaiming `count` blocks from `start`.
    #[inline]
    pub fn push_trim(&mut self, start: Lba, count: u32) -> Result<(), BatchFull> {
        self.batch.push_raw(IoOp::Trim { start, count })?;
        self.pushed += 1;
        Ok(())
    }

    /// Number of operations appended through this writer.
    #[inline]
    #[must_use]
    pub const fn pushed(&self) -> usize {
        self.pushed
    }

    /// Remaining free slots in the underlying batch.
    #[inline]
    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.batch.remaining()
    }
}

/// Typed completion summary of a [`BlockBatchReq`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BatchDone {
    /// Number of operations completed in the batch.
    pub completed: u16,
}

/// Typed error surface for `bstd::storage` operations and integrity checks.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StorageError {
    /// Volume has no free blocks left to allocate fresh CoW pages.
    OutOfSpace,
    /// Block address or trim range exceeds the volume's capacity.
    OutOfBounds,
    /// Fixed-capacity IO batch or volatile device queue is full.
    BatchFull,
    /// Page checksum failed or page self-identifying LBA did not match `expected_lba`.
    CorruptPage { lba: Lba, expected_lba: Lba, checksum_mismatch: bool },
    /// Header/trailer envelope mismatch indicating a partial / torn 4 KiB write.
    TornWrite { lba: Lba },
    /// Neither ping-pong superblock (LBA 0 or LBA 1) passed verification.
    NoValidSuperblock,
    /// Requested key does not exist in the store.
    KeyNotFound,
    /// Fixed-capacity KV directory or transaction staging buffer is full.
    TableFull,
    /// Payload exceeded the maximum 4 KiB page payload or KV value cap.
    PayloadTooLarge { len: usize, max: usize },
    /// Key was empty or exceeded [`MAX_KEY_LEN`].
    InvalidKeyLen { len: usize, max: usize },
    /// Batch operation referenced a DMA buffer slot out of bounds.
    InvalidSlot { slot: u16, slots: usize },
    /// Verified page carried a different [`PageKind`] than the caller required.
    UnexpectedPageKind { lba: Lba, expected: PageKind, found: PageKind },
    /// Mutation (write or trim) attempted on a read-only snapshot or volume view.
    ReadOnly,
    /// Underlying [`BlockIo`] driver error (OS errno, power loss, or misaligned/re-entrant access).
    IoError { lba: Lba, op: BlockOp, errno: u16 },
}

impl From<BatchFull> for StorageError {
    #[inline]
    fn from(_: BatchFull) -> Self {
        StorageError::BatchFull
    }
}

/// Linear request submitting an [`IoBatch<CAP>`] to a block volume driver.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct BlockBatchReq<const CAP: usize> {
    batch: IoBatch<CAP>,
}

impl<const CAP: usize> BlockBatchReq<CAP> {
    /// Inspects the queued batch before execution.
    #[inline]
    #[must_use]
    pub const fn batch(&self) -> &IoBatch<CAP> {
        &self.batch
    }

    /// Linearly consumes the request, returning its [`IoBatch<CAP>`] to the driver.
    #[blaze::consumes]
    #[inline]
    #[must_use]
    pub const fn into_batch(self) -> IoBatch<CAP> {
        self.batch
    }
}

impl<const CAP: usize> Request for BlockBatchReq<CAP> {
    type Answer<'s> = Result<BatchDone, StorageError>;
}

/// Linear request enforcing a hardware durability barrier (`fsync` / `F_FULLFSYNC` / NVMe Flush).
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct BlockSyncReq {
    _private: (),
}

impl BlockSyncReq {
    /// Linearly consumes the durability barrier request in the driver.
    #[blaze::consumes]
    #[inline]
    pub const fn consume(self) {}
}

impl Request for BlockSyncReq {
    type Answer<'s> = Result<(), StorageError>;
}

/// Linear request reclaiming `count` blocks starting at `start` (`FALLOC_FL_PUNCH_HOLE` / NVMe DSM).
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct BlockTrimReq {
    pub start: Lba,
    pub count: u32,
}

impl BlockTrimReq {
    /// Linearly consumes the trim request, returning `(start, count)` to the driver.
    #[blaze::consumes]
    #[inline]
    #[must_use]
    pub const fn into_parts(self) -> (Lba, u32) {
        (self.start, self.count)
    }
}

impl Request for BlockTrimReq {
    type Answer<'s> = Result<u32, StorageError>;
}

/// Unified linear block volume request for driving sans-IO [`blaze_machine::Machine`]s.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum BlockReq<const CAP: usize> {
    Batch(BlockBatchReq<CAP>),
    Sync(BlockSyncReq),
    Trim(BlockTrimReq),
}

/// Unified completion answer matching [`BlockReq`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BlockAns {
    Batch(Result<BatchDone, StorageError>),
    Sync(Result<(), StorageError>),
    Trim(Result<u32, StorageError>),
}

impl<const CAP: usize> Request for BlockReq<CAP> {
    type Answer<'s> = BlockAns;
}

/// Zero-byte `Copy` block-volume capability (`#[blaze::capability]`).
///
/// Pure code cannot forge a `BlockVol`; host/simulation setup mints it once via
/// [`BlockVol::grant_for_host`] and threads it explicitly (Rule 75). It never stores state inside
/// sans-IO cores and produces only typed linear [`Request`] values.
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BlockVol<const CAPACITY_BLOCKS: u64 = DEFAULT_VOLUME_BLOCKS> {
    _private: (),
}

impl<const CAPACITY_BLOCKS: u64> Capability for BlockVol<CAPACITY_BLOCKS> {}

const _: () = {
    assert!(size_of::<BlockVol>() == 0, "BlockVol must be a 0-byte Copy capability");
    assert!(size_of::<BlockVol<64>>() == 0, "BlockVol<N> must be a 0-byte Copy capability");
    const fn assert_copy_send_sync<T: Copy + Send + Sync>() {}
    assert_copy_send_sync::<BlockVol>();
};

impl<const CAPACITY_BLOCKS: u64> BlockVol<CAPACITY_BLOCKS> {
    /// Grants a `BlockVol` capability token at the host or simulation boundary.
    #[inline]
    #[must_use]
    pub const fn grant_for_host() -> Self {
        Self { _private: () }
    }

    /// Mints a linear [`BlockBatchReq`] submitting `batch` to the underlying block device.
    #[inline]
    #[must_use]
    pub const fn submit_batch<const CAP: usize>(&self, batch: &IoBatch<CAP>) -> BlockBatchReq<CAP> {
        BlockBatchReq { batch: *batch }
    }

    /// Mints a linear [`BlockSyncReq`] enforcing a durability barrier before commit points.
    #[inline]
    #[must_use]
    pub const fn sync(&self) -> BlockSyncReq {
        BlockSyncReq { _private: () }
    }

    /// Mints a linear [`BlockTrimReq`] reclaiming `count` blocks starting at `start`.
    #[inline]
    #[must_use]
    pub const fn trim(&self, start: Lba, count: u32) -> BlockTrimReq {
        BlockTrimReq { start, count }
    }

    /// Volume capacity in 4 KiB blocks.
    #[inline]
    #[must_use]
    pub const fn capacity_blocks(&self) -> u64 {
        CAPACITY_BLOCKS
    }
}

/// Thin block-driver execution seam consuming typed [`BlockVol`] requests.
///
/// Implemented by [`SimBlockVol`] in deterministic simulations and by thin host IO drivers
/// (`io_uring` / `pread`+`pwrite`+`fsync`+`FALLOC_FL_PUNCH_HOLE`) outside `#![blaze::sans_io]`.
pub trait BlockDriver {
    /// Total 4 KiB blocks available on the device.
    fn capacity_blocks(&self) -> u64;

    /// Reads one 4 KiB block at `lba` into `dst`.
    fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError>;

    /// Executes a linear [`BlockBatchReq<CAP>`] against caller-provided DMA `slots`.
    fn execute_batch<const CAP: usize>(
        &mut self,
        req: BlockBatchReq<CAP>,
        slots: &mut [Block4K],
    ) -> Result<BatchDone, StorageError>;

    /// Executes a linear durability barrier [`BlockSyncReq`].
    fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError>;

    /// Executes a linear space-reclamation [`BlockTrimReq`].
    fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError>;
}

/// Zero-cost adapter exposing any `bstd::block::BlockIo` driver (`MappedFileIo`, `DirectIo`,
/// `SimBlockIo`, `DeviceBlockIo`) as a [`BlockDriver`].
///
/// Uses `core::cell::RefCell` solely to bridge [`BlockDriver::read_block`]'s `&self` signature to
/// [`BlockIo::read_blocks`]'s `&mut self` without `unsafe` or heap allocation. Mutable batch and
/// sync paths (`&mut self`) access the inner driver directly via `RefCell::get_mut`.
///
/// Because [`BlockIo`] has no physical discard/punch-hole operation, `IoOp::Trim` and
/// [`BlockDriver::execute_trim`] validate range bounds and act as advisory no-ops returning `0`
/// physically reclaimed blocks.
pub struct BlockIoDriver<B> {
    inner: RefCell<B>,
    capacity_blocks: u64,
}

impl<B: BlockIo> BlockIoDriver<B> {
    /// Wraps any [`BlockIo`] driver with an explicit 4 KiB block capacity.
    #[inline]
    #[must_use]
    pub const fn new(io: B, capacity_blocks: u64) -> Self {
        Self { inner: RefCell::new(io), capacity_blocks }
    }

    /// Wraps any [`BlockIoExt`] driver (`MappedFileIo`, `DirectIo`, `SimBlockIo`, `DeviceBlockIo`),
    /// reading its exact 4 KiB block capacity from [`BlockIoExt::total_blocks`].
    #[inline]
    #[must_use]
    pub fn from_ext(io: B) -> Self
    where
        B: BlockIoExt,
    {
        let capacity_blocks = io.total_blocks().0;
        Self { inner: RefCell::new(io), capacity_blocks }
    }

    /// Mutable access to the wrapped [`BlockIo`] driver (e.g., to trigger `SimBlockIo::crash` or
    /// `MappedFileIo::grow`).
    #[inline]
    pub fn inner_mut(&mut self) -> &mut B {
        self.inner.get_mut()
    }

    /// Updates the cached block capacity after growing the underlying driver (e.g. `MappedFileIo::grow`).
    #[inline]
    pub fn set_capacity_blocks(&mut self, capacity_blocks: u64) {
        self.capacity_blocks = capacity_blocks;
    }

    /// Unwraps and returns the inner [`BlockIo`] driver.
    #[inline]
    #[must_use]
    pub fn into_inner(self) -> B {
        self.inner.into_inner()
    }
}

fn map_block_error(lba: Lba, err: BlockError) -> StorageError {
    match err.kind {
        BlockKind::Past { .. } => StorageError::OutOfBounds,
        BlockKind::NoHead => StorageError::NoValidSuperblock,
        BlockKind::Corrupt { .. } => {
            StorageError::CorruptPage { lba, expected_lba: lba, checksum_mismatch: true }
        }
        BlockKind::Errno { code, .. } => StorageError::IoError { lba, op: err.op, errno: code },
        BlockKind::OtherBlock { .. }
        | BlockKind::NotAtomic { .. }
        | BlockKind::Unreadable { .. }
        | BlockKind::Short { .. }
        | BlockKind::Fs(_)
        | BlockKind::Sim(_)
        | BlockKind::Shape(_)
        | BlockKind::Facts(_)
        | BlockKind::Unbuilt { .. }
        | BlockKind::Stopped(_)
        | BlockKind::WalFull
        | BlockKind::InvalidArg { .. }
        | BlockKind::PowerLoss => StorageError::IoError { lba, op: err.op, errno: 0 },
    }
}

impl<B: BlockIo> BlockDriver for BlockIoDriver<B> {
    #[inline]
    fn capacity_blocks(&self) -> u64 {
        self.capacity_blocks
    }

    fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError> {
        if lba.as_u64() >= self.capacity_blocks {
            return Err(StorageError::OutOfBounds);
        }
        let Ok(mut io) = self.inner.try_borrow_mut() else {
            return Err(StorageError::IoError { lba, op: BlockOp::Read, errno: 0 });
        };
        let aligned = AlignedMut::new(dst.as_bytes_mut(), BlockSize::PAGE)
            .map_err(|_| StorageError::IoError { lba, op: BlockOp::Read, errno: 0 })?;
        io.read_blocks(BlockLba(lba.as_u64()), aligned).map_err(|e| map_block_error(lba, e))
    }

    fn execute_batch<const CAP: usize>(
        &mut self,
        req: BlockBatchReq<CAP>,
        slots: &mut [Block4K],
    ) -> Result<BatchDone, StorageError> {
        let batch = req.into_batch();
        let io = self.inner.get_mut();
        let mut completed = 0u16;
        for &op in batch.as_slice() {
            match op {
                IoOp::Read { lba, slot } => {
                    if lba.as_u64() >= self.capacity_blocks {
                        return Err(StorageError::OutOfBounds);
                    }
                    let slot_idx = usize::from(slot);
                    let Some(buf) = slots.get_mut(slot_idx) else {
                        return Err(StorageError::InvalidSlot { slot, slots: slots.len() });
                    };
                    let aligned = AlignedMut::new(buf.as_bytes_mut(), BlockSize::PAGE)
                        .map_err(|_| StorageError::IoError { lba, op: BlockOp::Read, errno: 0 })?;
                    io.read_blocks(BlockLba(lba.as_u64()), aligned)
                        .map_err(|e| map_block_error(lba, e))?;
                }
                IoOp::Write { lba, slot } => {
                    if lba.as_u64() >= self.capacity_blocks {
                        return Err(StorageError::OutOfBounds);
                    }
                    let slot_idx = usize::from(slot);
                    let Some(buf) = slots.get(slot_idx) else {
                        return Err(StorageError::InvalidSlot { slot, slots: slots.len() });
                    };
                    let aligned = Aligned::new(buf.as_bytes(), BlockSize::PAGE)
                        .map_err(|_| StorageError::IoError { lba, op: BlockOp::Write, errno: 0 })?;
                    io.write_blocks(BlockLba(lba.as_u64()), aligned)
                        .map_err(|e| map_block_error(lba, e))?;
                }
                IoOp::Trim { start, count } => {
                    let Some(end) = start.as_u64().checked_add(u64::from(count)) else {
                        return Err(StorageError::OutOfBounds);
                    };
                    if end > self.capacity_blocks {
                        return Err(StorageError::OutOfBounds);
                    }
                }
            }
            completed = completed.saturating_add(1);
        }
        Ok(BatchDone { completed })
    }

    fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError> {
        req.consume();
        self.inner.get_mut().sync_all().map_err(|e| map_block_error(Lba(0), e))
    }

    fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError> {
        let (start, count) = req.into_parts();
        let Some(end) = start.as_u64().checked_add(u64::from(count)) else {
            return Err(StorageError::OutOfBounds);
        };
        if end > self.capacity_blocks {
            return Err(StorageError::OutOfBounds);
        }
        // `BlockIo` does not expose physical punch-hole discard; report 0 blocks physically trimmed.
        Ok(0)
    }
}

// ============================================================================
// Part 2: End-to-End Checksummed 4 KiB Page Envelope (`CheckedPage`)
// ============================================================================

/// 4-byte little-endian header magic (`"BZPG"`).
pub const PAGE_MAGIC: u32 = 0x425A_5047;

/// 4-byte little-endian end-of-page trailer magic (`"GPZB"`).
pub const PAGE_TRAILER_MAGIC: u32 = 0x4750_5A42;

/// Fixed page header length in bytes (`0..32`).
pub const PAGE_HEADER_LEN: usize = 32;

/// Fixed page trailer length in bytes (`4076..4096`).
pub const PAGE_TRAILER_LEN: usize = 20;

/// Byte offset where the end-of-page trailer begins.
pub const PAGE_TRAILER_OFFSET: usize = BLOCK_SIZE - PAGE_TRAILER_LEN;

/// Maximum payload bytes stored inside one 4 KiB [`CheckedPage`] (`4044` bytes).
pub const PAGE_MAX_PAYLOAD: usize = BLOCK_SIZE - PAGE_HEADER_LEN - PAGE_TRAILER_LEN;

const PAGE_HASH_DOMAIN: &[u8; 32] = b"bstd.storage.checked_page.v1\0\0\0\0";

/// Discriminant identifying the role of a checksummed 4 KiB page.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum PageKind {
    Superblock,
    Directory,
    Data,
    FreeBitmap,
}

impl PageKind {
    #[inline]
    const fn to_u8(self) -> u8 {
        match self {
            PageKind::Superblock => 1,
            PageKind::Directory => 2,
            PageKind::Data => 3,
            PageKind::FreeBitmap => 4,
        }
    }

    #[inline]
    const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(PageKind::Superblock),
            2 => Some(PageKind::Directory),
            3 => Some(PageKind::Data),
            4 => Some(PageKind::FreeBitmap),
            _ => None,
        }
    }
}

/// Rule-74 verify-once proof token attesting that a 4 KiB block passed header/trailer tear checks,
/// LBA self-identification, and end-to-end BLAKE3 verification.
///
/// All fields are private; the sole constructor is [`CheckedPage::verify`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedPage<'a> {
    kind: PageKind,
    flags: u8,
    lba: Lba,
    generation: u64,
    checksum: u64,
    payload: &'a [u8],
}

impl<'a> VerifiedPage<'a> {
    /// Verified page kind.
    #[inline]
    #[must_use]
    pub const fn kind(&self) -> PageKind {
        self.kind
    }

    /// Verified page flags byte.
    #[inline]
    #[must_use]
    pub const fn flags(&self) -> u8 {
        self.flags
    }

    /// Verified self-identifying LBA (guaranteed equal to `expected_lba`).
    #[inline]
    #[must_use]
    pub const fn lba(&self) -> Lba {
        self.lba
    }

    /// Verified commit generation.
    #[inline]
    #[must_use]
    pub const fn generation(&self) -> u64 {
        self.generation
    }

    /// Verified 64-bit domain-separated BLAKE3 checksum.
    #[inline]
    #[must_use]
    pub const fn checksum(&self) -> u64 {
        self.checksum
    }

    /// Verified payload slice (`len <= PAGE_MAX_PAYLOAD`).
    #[inline]
    #[must_use]
    pub const fn payload(&self) -> &'a [u8] {
        self.payload
    }
}

/// Encoder and verifier for 4 KiB checksummed, tear-detecting, self-identifying pages.
///
/// Layout (4096 bytes, little-endian):
/// - `0..4`: `magic: u32` (`PAGE_MAGIC`)
/// - `4`: `kind: u8`
/// - `5`: `flags: u8`
/// - `6..8`: `payload_len: u16`
/// - `8..16`: `lba: u64`
/// - `16..24`: `gen: u64`
/// - `24..32`: `checksum: u64` (domain-separated BLAKE3 over `header[0..24]` and `body[32..4076]`)
/// - `32..4076`: payload + deterministic zero padding
/// - `4076..4080`: `trailer_magic: u32` (`PAGE_TRAILER_MAGIC`)
/// - `4080..4088`: `trailer_gen: u64` (mirror of `gen`)
/// - `4088..4096`: `trailer_checksum: u64` (mirror of `checksum`, giving cryptographic avalanche
///   through byte `4095` so partial prefix writes `[1..4095]` are caught immediately)
pub struct CheckedPage;

impl CheckedPage {
    /// Encodes `(kind, lba, generation, payload)` into a freshly constructed 4 KiB block.
    pub fn encode(
        kind: PageKind,
        lba: Lba,
        generation: u64,
        payload: &[u8],
    ) -> Result<Block4K, StorageError> {
        let mut block = Block4K::ZERO;
        Self::encode_into(kind, lba, generation, payload, &mut block)?;
        Ok(block)
    }

    /// Encodes `(kind, lba, generation, payload)` directly into caller-owned `dst` with zero copy.
    pub fn encode_into(
        kind: PageKind,
        lba: Lba,
        generation: u64,
        payload: &[u8],
        dst: &mut Block4K,
    ) -> Result<(), StorageError> {
        if payload.len() > PAGE_MAX_PAYLOAD {
            return Err(StorageError::PayloadTooLarge { len: payload.len(), max: PAGE_MAX_PAYLOAD });
        }
        let Ok(payload_len_u16) = u16::try_from(payload.len()) else {
            return Err(StorageError::PayloadTooLarge { len: payload.len(), max: PAGE_MAX_PAYLOAD });
        };

        let raw = dst.as_bytes_mut();
        raw.fill(0);
        write_u32_le(raw, 0, PAGE_MAGIC);
        raw[4] = kind.to_u8();
        raw[5] = 0;
        write_u16_le(raw, 6, payload_len_u16);
        write_u64_le(raw, 8, lba.as_u64());
        write_u64_le(raw, 16, generation);

        if let Some(body) = raw.get_mut(PAGE_HEADER_LEN..PAGE_HEADER_LEN + payload.len()) {
            body.copy_from_slice(payload);
        }

        let checksum = compute_page_checksum(
            raw.get(0..24).unwrap_or(&[]),
            raw.get(PAGE_HEADER_LEN..PAGE_TRAILER_OFFSET).unwrap_or(&[]),
        );
        write_u64_le(raw, 24, checksum);
        write_u32_le(raw, PAGE_TRAILER_OFFSET, PAGE_TRAILER_MAGIC);
        write_u64_le(raw, PAGE_TRAILER_OFFSET + 4, generation);
        write_u64_le(raw, PAGE_TRAILER_OFFSET + 12, checksum);
        Ok(())
    }

    /// Verifies `block` against `expected_lba` once and mints a [`VerifiedPage`] proof token.
    ///
    /// Loudly classifies hardware faults:
    /// - Partial prefix writes -> [`StorageError::TornWrite`]
    /// - Bit-flips -> [`StorageError::CorruptPage`] (`checksum_mismatch: true`)
    /// - Misdirected writes (`page.lba != expected_lba`) -> [`StorageError::CorruptPage`]
    pub fn verify(expected_lba: Lba, block: &Block4K) -> Result<VerifiedPage<'_>, StorageError> {
        let raw = block.as_bytes();
        let magic = le::get_u32(raw, 0).unwrap_or(0);
        let kind_raw = raw[4];
        let flags = raw[5];
        let payload_len_u16 = le::get_u16(raw, 6).unwrap_or(u16::MAX);
        let page_lba = Lba(le::get_u64(raw, 8).unwrap_or(0));
        let header_gen = le::get_u64(raw, 16).unwrap_or(0);
        let header_checksum = le::get_u64(raw, 24).unwrap_or(0);

        let trailer_magic = le::get_u32(raw, PAGE_TRAILER_OFFSET).unwrap_or(0);
        let trailer_gen = le::get_u64(raw, PAGE_TRAILER_OFFSET + 4).unwrap_or(0);
        let trailer_checksum = le::get_u64(raw, PAGE_TRAILER_OFFSET + 12).unwrap_or(0);

        let actual_checksum = compute_page_checksum(
            raw.get(0..24).unwrap_or(&[]),
            raw.get(PAGE_HEADER_LEN..PAGE_TRAILER_OFFSET).unwrap_or(&[]),
        );

        // 1. Torn-write checks: trailer magic or generation mirror mismatch always indicates a
        //    partial / uninitialized block. If only header magic was flipped while trailer magic,
        //    gen, and checksum mirrors still agree, classify as bit-flip (`CorruptPage`).
        if trailer_magic != PAGE_TRAILER_MAGIC || header_gen != trailer_gen {
            return Err(StorageError::TornWrite { lba: expected_lba });
        }
        if magic != PAGE_MAGIC {
            if header_checksum == trailer_checksum {
                return Err(StorageError::CorruptPage {
                    lba: page_lba,
                    expected_lba,
                    checksum_mismatch: true,
                });
            }
            return Err(StorageError::TornWrite { lba: expected_lba });
        }
        if header_checksum != trailer_checksum {
            // Single-region corruption in header checksum leaves `actual == trailer`; any partial
            // overwrite across payload/trailer is a torn write.
            if actual_checksum == trailer_checksum {
                return Err(StorageError::CorruptPage {
                    lba: page_lba,
                    expected_lba,
                    checksum_mismatch: true,
                });
            }
            return Err(StorageError::TornWrite { lba: expected_lba });
        }

        // 2. Misdirected write and payload/header bit-flip checks.
        let checksum_mismatch = actual_checksum != header_checksum;
        if page_lba != expected_lba {
            return Err(StorageError::CorruptPage {
                lba: page_lba,
                expected_lba,
                checksum_mismatch,
            });
        }
        if checksum_mismatch {
            return Err(StorageError::CorruptPage {
                lba: page_lba,
                expected_lba,
                checksum_mismatch: true,
            });
        }

        // 3. Kind and payload length bounds checks.
        let Some(kind) = PageKind::from_u8(kind_raw) else {
            return Err(StorageError::CorruptPage {
                lba: page_lba,
                expected_lba,
                checksum_mismatch: true,
            });
        };
        let payload_len = usize::from(payload_len_u16);
        if payload_len > PAGE_MAX_PAYLOAD {
            return Err(StorageError::CorruptPage {
                lba: page_lba,
                expected_lba,
                checksum_mismatch: true,
            });
        }
        let Some(payload) = raw.get(PAGE_HEADER_LEN..PAGE_HEADER_LEN + payload_len) else {
            return Err(StorageError::CorruptPage {
                lba: page_lba,
                expected_lba,
                checksum_mismatch: true,
            });
        };

        Ok(VerifiedPage {
            kind,
            flags,
            lba: page_lba,
            generation: header_gen,
            checksum: header_checksum,
            payload,
        })
    }
}

fn compute_page_checksum(header_prefix: &[u8], body: &[u8]) -> u64 {
    let mut hasher = Blake3::new();
    hasher.update(PAGE_HASH_DOMAIN);
    hasher.update(header_prefix);
    hasher.update(body);
    let digest = hasher.finalize();
    le::get_u64(&digest, 0).unwrap_or(0)
}

// ============================================================================
// Part 3: Ping-Pong CoW Superblock Engine (`CowBlockStore`) + Embedded `CowKv`
// ============================================================================

const SUPERBLOCK_PAYLOAD_LEN: usize = 40;
const BITMAP_PAYLOAD_LEN: usize = 8 + BITMAP_WORDS * 8;
const DIR_HEADER_LEN: usize = 4;
const DIR_ENTRY_WIRE_LEN: usize = 1 + 1 + 2 + MAX_KEY_LEN + 8;

const _: () = {
    assert!(SUPERBLOCK_PAYLOAD_LEN <= PAGE_MAX_PAYLOAD);
    assert!(BITMAP_PAYLOAD_LEN <= PAGE_MAX_PAYLOAD);
    assert!(DIR_HEADER_LEN + MAX_KV_ENTRIES * DIR_ENTRY_WIRE_LEN <= PAGE_MAX_PAYLOAD);
};

/// Planted-bug seam for Rule-43 negative controls proving the DST oracle catches durability bugs.
///
/// Always [`CowPlant::None`] in production.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CowPlant {
    /// Production behavior: enforces `sync()` durability barrier between data writes and superblock.
    None,
    /// Planted bug: skips the pre-superblock `sync()` barrier, allowing NVMe write reordering to
    /// persist the new superblock while its referenced root/bitmap/value pages are dropped or torn.
    SkipPreSuperblockBarrier,
}

/// On-disk alternating superblock payload stored at LBA 0 and LBA 1 (`generation & 1`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Superblock {
    pub generation: u64,
    pub root_lba: Lba,
    pub live_blocks: u64,
    pub total_commits: u64,
    pub free_bitmap_lba: Lba,
}

impl Superblock {
    /// Serializes this superblock payload into `dst`.
    pub fn encode_payload(&self, dst: &mut [u8; SUPERBLOCK_PAYLOAD_LEN]) {
        write_u64_le(dst, 0, self.generation);
        write_u64_le(dst, 8, self.root_lba.as_u64());
        write_u64_le(dst, 16, self.live_blocks);
        write_u64_le(dst, 24, self.total_commits);
        write_u64_le(dst, 32, self.free_bitmap_lba.as_u64());
    }

    /// Decodes a [`Superblock`] from a Rule-74 [`VerifiedPage`] proof token.
    pub fn decode_verified(page: &VerifiedPage<'_>) -> Result<Self, StorageError> {
        if page.kind() != PageKind::Superblock {
            return Err(StorageError::UnexpectedPageKind {
                lba: page.lba(),
                expected: PageKind::Superblock,
                found: page.kind(),
            });
        }
        let p = page.payload();
        if p.len() != SUPERBLOCK_PAYLOAD_LEN {
            return Err(StorageError::CorruptPage {
                lba: page.lba(),
                expected_lba: page.lba(),
                checksum_mismatch: true,
            });
        }
        let generation = le::get_u64(p, 0).unwrap_or(0);
        if generation != page.generation() || generation == 0 {
            return Err(StorageError::CorruptPage {
                lba: page.lba(),
                expected_lba: page.lba(),
                checksum_mismatch: true,
            });
        }
        let root_lba = Lba(le::get_u64(p, 8).unwrap_or(0));
        let live_blocks = le::get_u64(p, 16).unwrap_or(0);
        let total_commits = le::get_u64(p, 24).unwrap_or(0);
        let free_bitmap_lba = Lba(le::get_u64(p, 32).unwrap_or(0));
        Ok(Self { generation, root_lba, live_blocks, total_commits, free_bitmap_lba })
    }
}

/// Phase of the sans-IO 2-phase atomic CoW commit state machine.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CommitPhase {
    /// Phase 1: submit batch writing all newly allocated value, directory, and free-bitmap pages.
    WriteDataPages,
    /// Phase 2: enforce `sync()` durability barrier before publishing the new superblock.
    SyncDataBarrier,
    /// Phase 3: submit alternating superblock write at `Lba((generation + 1) & 1)`.
    WriteSuperblock,
    /// Phase 4: enforce `sync()` durability barrier making `generation + 1` atomic & durable.
    SyncSuperblock,
    /// Phase 5: emit `trim()` for superseded old LBAs and record `dirty_lbas`.
    TrimSuperseded,
    /// Terminal phase: commit durable, trimmed, and reflected in memory.
    Committed,
}

/// Summary returned when a CoW commit finishes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CommitReceipt {
    pub generation: u64,
    pub root_lba: Lba,
    pub free_bitmap_lba: Lba,
    pub live_blocks: u64,
    pub written_blocks: u16,
    pub trimmed_blocks: u32,
}

/// Ping-pong copy-on-write superblock and block-allocation engine.
///
/// Tracks the committed [`Superblock`], the exact live-block bitmap, and the deduplicated
/// `dirty_lbas` log since `dirty_since_gen` for incremental delta snapshots / live migration.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CowBlockStore {
    superblock: Superblock,
    capacity_blocks: u64,
    allocated_bitmap: [u64; BITMAP_WORDS],
    dirty_lbas: [Lba; MAX_DIRTY_LBAS],
    dirty_len: usize,
    dirty_since_gen: u64,
    trimmed_blocks_total: u64,
    plant: CowPlant,
}

impl CowBlockStore {
    /// Formats a fresh volume at `gen = 1` with an empty directory page (LBA 2), initial free
    /// bitmap page (LBA 3), and superblock A/B slot (`Lba(1)`).
    pub fn format<const VOL_BLOCKS: u64>(
        vol: BlockVol<VOL_BLOCKS>,
        driver: &mut impl BlockDriver,
    ) -> Result<Self, StorageError> {
        Self::format_with_plant(vol, driver, CowPlant::None)
    }

    /// Formats a fresh volume with an explicit [`CowPlant`] (testing seam).
    pub fn format_with_plant<const VOL_BLOCKS: u64>(
        vol: BlockVol<VOL_BLOCKS>,
        driver: &mut impl BlockDriver,
        plant: CowPlant,
    ) -> Result<Self, StorageError> {
        let capacity = driver.capacity_blocks();
        if capacity < 4 {
            return Err(StorageError::OutOfSpace);
        }
        if capacity > MAX_VOLUME_BLOCKS_U64 {
            return Err(StorageError::OutOfBounds);
        }

        let generation = 1u64;
        let root_lba = Lba(2);
        let free_bitmap_lba = Lba(3);
        let mut bitmap = [0u64; BITMAP_WORDS];
        bitmap_set(&mut bitmap, Lba::SUPERBLOCK_A);
        bitmap_set(&mut bitmap, Lba::SUPERBLOCK_B);
        bitmap_set(&mut bitmap, root_lba);
        bitmap_set(&mut bitmap, free_bitmap_lba);

        let sb = Superblock {
            generation,
            root_lba,
            live_blocks: 4,
            total_commits: 0,
            free_bitmap_lba,
        };

        let mut dir_wire = [0u8; DIR_HEADER_LEN];
        write_u16_le(&mut dir_wire, 0, 0);
        write_u16_le(&mut dir_wire, 2, 0);

        let mut bm_wire = [0u8; BITMAP_PAYLOAD_LEN];
        encode_bitmap_payload(capacity, &bitmap, &mut bm_wire);

        let mut sb_wire = [0u8; SUPERBLOCK_PAYLOAD_LEN];
        sb.encode_payload(&mut sb_wire);

        let mut slots = [Block4K::ZERO; 2];
        CheckedPage::encode_into(
            PageKind::Directory,
            root_lba,
            generation,
            &dir_wire,
            &mut slots[0],
        )?;
        CheckedPage::encode_into(
            PageKind::FreeBitmap,
            free_bitmap_lba,
            generation,
            &bm_wire,
            &mut slots[1],
        )?;

        let mut batch = IoBatch::<2>::new();
        {
            let mut w = batch.writer();
            w.push_write(root_lba, 0)?;
            w.push_write(free_bitmap_lba, 1)?;
        }
        let _ = driver.execute_batch(vol.submit_batch(&batch), &mut slots)?;
        driver.execute_sync(vol.sync())?;

        let sb_lba = Lba::superblock_for_gen(generation);
        let mut sb_slot = [Block4K::ZERO; 1];
        CheckedPage::encode_into(
            PageKind::Superblock,
            sb_lba,
            generation,
            &sb_wire,
            &mut sb_slot[0],
        )?;
        let mut sb_batch = IoBatch::<1>::new();
        sb_batch.writer().push_write(sb_lba, 0)?;
        let _ = driver.execute_batch(vol.submit_batch(&sb_batch), &mut sb_slot)?;
        driver.execute_sync(vol.sync())?;

        let mut store = Self {
            superblock: sb,
            capacity_blocks: capacity,
            allocated_bitmap: bitmap,
            dirty_lbas: [Lba(0); MAX_DIRTY_LBAS],
            dirty_len: 0,
            dirty_since_gen: 0,
            trimmed_blocks_total: 0,
            plant,
        };
        store.record_dirty_lba(root_lba);
        store.record_dirty_lba(free_bitmap_lba);
        store.record_dirty_lba(sb_lba);
        Ok(store)
    }

    /// Recovers the latest valid generation by reading Block 0 and Block 1, verifying both
    /// [`CheckedPage`]s, selecting the higher valid `gen`, and validating its CoW bitmap & root
    /// directory pages (**0 ms recovery, zero WAL replay**).
    pub fn recover(driver: &impl BlockDriver) -> Result<Self, StorageError> {
        Self::recover_with_plant(driver, CowPlant::None)
    }

    /// Recovers with an explicit [`CowPlant`] (testing seam).
    pub fn recover_with_plant(
        driver: &impl BlockDriver,
        plant: CowPlant,
    ) -> Result<Self, StorageError> {
        let capacity = driver.capacity_blocks();
        if capacity < 4 {
            return Err(StorageError::OutOfSpace);
        }
        if capacity > MAX_VOLUME_BLOCKS_U64 {
            return Err(StorageError::OutOfBounds);
        }

        let mut blk_a = Block4K::ZERO;
        let mut blk_b = Block4K::ZERO;
        driver.read_block(Lba::SUPERBLOCK_A, &mut blk_a)?;
        driver.read_block(Lba::SUPERBLOCK_B, &mut blk_b)?;

        let sb_a = match CheckedPage::verify(Lba::SUPERBLOCK_A, &blk_a)
            .and_then(|vp| Superblock::decode_verified(&vp))
        {
            Ok(sb) => Some(sb),
            Err(
                StorageError::TornWrite { .. }
                | StorageError::CorruptPage { .. }
                | StorageError::UnexpectedPageKind { .. },
            ) => None,
            Err(other) => return Err(other),
        };
        let sb_b = match CheckedPage::verify(Lba::SUPERBLOCK_B, &blk_b)
            .and_then(|vp| Superblock::decode_verified(&vp))
        {
            Ok(sb) => Some(sb),
            Err(
                StorageError::TornWrite { .. }
                | StorageError::CorruptPage { .. }
                | StorageError::UnexpectedPageKind { .. },
            ) => None,
            Err(other) => return Err(other),
        };

        let winning = match (sb_a, sb_b) {
            (Some(a), Some(b)) => {
                if a.generation >= b.generation {
                    a
                } else {
                    b
                }
            }
            (Some(a), None) => a,
            (None, Some(b)) => b,
            (None, None) => return Err(StorageError::NoValidSuperblock),
        };

        // Verify the referenced CoW free-bitmap page. Any failure here is a real durability/media
        // violation and must fail loudly (Rule 3: no silent fallback to older superblock!).
        let mut bm_blk = Block4K::ZERO;
        driver.read_block(winning.free_bitmap_lba, &mut bm_blk)?;
        let bm_verified = CheckedPage::verify(winning.free_bitmap_lba, &bm_blk)?;
        let (bm_cap, bitmap) = decode_bitmap_verified(&bm_verified)?;
        if bm_cap != capacity {
            return Err(StorageError::CorruptPage {
                lba: winning.free_bitmap_lba,
                expected_lba: winning.free_bitmap_lba,
                checksum_mismatch: true,
            });
        }
        if bitmap_count_ones(&bitmap) != winning.live_blocks {
            return Err(StorageError::CorruptPage {
                lba: winning.free_bitmap_lba,
                expected_lba: winning.free_bitmap_lba,
                checksum_mismatch: true,
            });
        }

        // Verify the referenced CoW root directory page exists and passes end-to-end verification.
        let mut root_blk = Block4K::ZERO;
        driver.read_block(winning.root_lba, &mut root_blk)?;
        let root_verified = CheckedPage::verify(winning.root_lba, &root_blk)?;
        if root_verified.kind() != PageKind::Directory {
            return Err(StorageError::UnexpectedPageKind {
                lba: winning.root_lba,
                expected: PageKind::Directory,
                found: root_verified.kind(),
            });
        }

        Ok(Self {
            superblock: winning,
            capacity_blocks: capacity,
            allocated_bitmap: bitmap,
            dirty_lbas: [Lba(0); MAX_DIRTY_LBAS],
            dirty_len: 0,
            dirty_since_gen: winning.generation,
            trimmed_blocks_total: 0,
            plant,
        })
    }

    /// Current committed generation.
    #[inline]
    #[must_use]
    pub const fn generation(&self) -> u64 {
        self.superblock.generation
    }

    /// Active committed superblock snapshot.
    #[inline]
    #[must_use]
    pub const fn superblock(&self) -> Superblock {
        self.superblock
    }

    /// LBA of the active committed root directory page.
    #[inline]
    #[must_use]
    pub const fn root_lba(&self) -> Lba {
        self.superblock.root_lba
    }

    /// LBA of the active committed free-bitmap page.
    #[inline]
    #[must_use]
    pub const fn free_bitmap_lba(&self) -> Lba {
        self.superblock.free_bitmap_lba
    }

    /// Exact number of live 4 KiB blocks referenced by the current generation.
    #[inline]
    #[must_use]
    pub const fn live_blocks(&self) -> u64 {
        self.superblock.live_blocks
    }

    /// Exact live on-disk byte footprint (`live_blocks * 4096`).
    #[inline]
    #[must_use]
    pub const fn live_disk_bytes(&self) -> u64 {
        self.superblock.live_blocks * BLOCK_SIZE_U64
    }

    /// Total committed transactions recorded in the superblock.
    #[inline]
    #[must_use]
    pub const fn total_commits(&self) -> u64 {
        self.superblock.total_commits
    }

    /// Total capacity of the backing block volume in 4 KiB blocks.
    #[inline]
    #[must_use]
    pub const fn capacity_blocks(&self) -> u64 {
        self.capacity_blocks
    }

    /// Total superseded blocks reclaimed via `trim()` during this session.
    #[inline]
    #[must_use]
    pub const fn trimmed_blocks_total(&self) -> u64 {
        self.trimmed_blocks_total
    }

    /// Generation watermark from which [`Self::dirty_lbas`] have been accumulated.
    #[inline]
    #[must_use]
    pub const fn dirty_since_gen(&self) -> u64 {
        self.dirty_since_gen
    }

    /// Deduplicated slice of LBAs written since [`Self::dirty_since_gen`], ordered with data and
    /// metadata LBAs before ping-pong superblock LBAs for crash-safe delta replication.
    #[inline]
    #[must_use]
    pub fn dirty_lbas(&self) -> &[Lba] {
        self.dirty_lbas.get(..self.dirty_len).unwrap_or(&[])
    }

    /// Clears the accumulated `dirty_lbas` log and advances `dirty_since_gen` to `self.generation()`.
    #[inline]
    pub fn clear_dirty_lbas(&mut self) {
        self.dirty_len = 0;
        self.dirty_since_gen = self.superblock.generation;
    }

    /// Returns `true` if `lba` is marked live/allocated in the committed bitmap.
    #[inline]
    #[must_use]
    pub fn is_lba_allocated(&self, lba: Lba) -> bool {
        bitmap_is_set(&self.allocated_bitmap, lba)
    }

    /// Number of currently free blocks available for CoW allocation.
    #[inline]
    #[must_use]
    pub const fn free_block_count(&self) -> u64 {
        self.capacity_blocks.saturating_sub(self.superblock.live_blocks)
    }

    fn record_dirty_lba(&mut self, lba: Lba) {
        // Deduplicate: remove any earlier entry for `lba` so re-dirtied superblock LBAs stay at
        // the tail after all data/metadata LBAs they reference.
        let mut idx = 0usize;
        while idx < self.dirty_len {
            if self.dirty_lbas.get(idx).copied() == Some(lba) {
                let mut shift = idx;
                while shift + 1 < self.dirty_len {
                    if let Some(next_lba) = self.dirty_lbas.get(shift + 1).copied() {
                        if let Some(dst) = self.dirty_lbas.get_mut(shift) {
                            *dst = next_lba;
                        }
                    }
                    shift += 1;
                }
                self.dirty_len -= 1;
                break;
            }
            idx += 1;
        }
        if self.dirty_len < MAX_DIRTY_LBAS {
            // Keep non-superblock LBAs (`>= 2`) strictly before superblock LBAs (`0` or `1`) so
            // streaming replication always writes children before superblock pointers.
            if lba.as_u64() < 2 {
                if let Some(dst) = self.dirty_lbas.get_mut(self.dirty_len) {
                    *dst = lba;
                    self.dirty_len += 1;
                }
            } else {
                let mut insert_at = self.dirty_len;
                while insert_at > 0
                    && self.dirty_lbas.get(insert_at - 1).is_some_and(|it| it.as_u64() < 2)
                {
                    if let Some(prev) = self.dirty_lbas.get(insert_at - 1).copied() {
                        if let Some(dst) = self.dirty_lbas.get_mut(insert_at) {
                            *dst = prev;
                        }
                    }
                    insert_at -= 1;
                }
                if let Some(dst) = self.dirty_lbas.get_mut(insert_at) {
                    *dst = lba;
                    self.dirty_len += 1;
                }
            }
        }
    }
}

/// Fixed-size inline value returned by [`CowKv::get`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct KvValue {
    data: [u8; MAX_KV_VAL_LEN],
    len: usize,
}

impl KvValue {
    /// Empty value.
    pub const EMPTY: Self = Self { data: [0u8; MAX_KV_VAL_LEN], len: 0 };

    /// Value byte slice.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        self.data.get(..self.len).unwrap_or(&[])
    }

    /// Value length in bytes.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when the value has length 0.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct DirEntry {
    key: [u8; MAX_KEY_LEN],
    key_len: u8,
    val_len: u16,
    val_lba: Lba,
}

impl DirEntry {
    const EMPTY: Self = Self { key: [0u8; MAX_KEY_LEN], key_len: 0, val_len: 0, val_lba: Lba(0) };

    fn key_slice(&self) -> &[u8] {
        let len = usize::from(self.key_len);
        self.key.get(..len).unwrap_or(&[])
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StagedKind {
    Empty,
    Put,
    Delete,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct StagedOp {
    kind: StagedKind,
    key: [u8; MAX_KEY_LEN],
    key_len: u8,
    val: [u8; MAX_KV_VAL_LEN],
    val_len: u16,
}

impl StagedOp {
    const EMPTY: Self = Self {
        kind: StagedKind::Empty,
        key: [0u8; MAX_KEY_LEN],
        key_len: 0,
        val: [0u8; MAX_KV_VAL_LEN],
        val_len: 0,
    };

    fn key_slice(&self) -> &[u8] {
        let len = usize::from(self.key_len);
        self.key.get(..len).unwrap_or(&[])
    }

    fn val_slice(&self) -> &[u8] {
        let len = usize::from(self.val_len);
        self.val.get(..len).unwrap_or(&[])
    }
}

/// Sans-IO 2-phase atomic CoW commit plan produced by [`CowKv::prepare_commit`].
///
/// Stepping this plan via [`CowKv::step_commit_phase`] executes the exact production 5-phase
/// protocol (`WriteDataPages -> SyncDataBarrier -> WriteSuperblock -> SyncSuperblock ->
/// TrimSuperseded -> Committed`) and lets deterministic simulations inject crashes at every phase
/// boundary without duplicating any logic.
#[derive(Clone, Copy)]
pub struct PreparedCommit {
    phase: CommitPhase,
    next_superblock: Superblock,
    next_bitmap: [u64; BITMAP_WORDS],
    next_entries: [DirEntry; MAX_KV_ENTRIES],
    next_entry_count: usize,
    data_batch: IoBatch<MAX_TX_WRITES>,
    data_pages: [Block4K; MAX_TX_WRITES],
    data_page_count: usize,
    superblock_lba: Lba,
    superblock_page: Block4K,
    trim_lbas: [Lba; MAX_TX_WRITES],
    trim_len: usize,
    dirty_lbas: [Lba; MAX_TX_WRITES],
    dirty_len: usize,
    trimmed_blocks: u32,
}

impl PreparedCommit {
    /// Current phase waiting to be executed.
    #[inline]
    #[must_use]
    pub const fn phase(&self) -> CommitPhase {
        self.phase
    }

    /// Target generation (`old_gen + 1`).
    #[inline]
    #[must_use]
    pub const fn target_gen(&self) -> u64 {
        self.next_superblock.generation
    }

    /// Data + metadata write batch for Phase 1.
    #[inline]
    #[must_use]
    pub const fn data_batch(&self) -> &IoBatch<MAX_TX_WRITES> {
        &self.data_batch
    }

    /// Number of newly allocated CoW pages in Phase 1 (values + root dir + free bitmap).
    #[inline]
    #[must_use]
    pub const fn data_page_count(&self) -> usize {
        self.data_page_count
    }

    /// Read-only view of the Phase 1 encoded [`Block4K`] buffers.
    #[inline]
    #[must_use]
    pub fn data_pages(&self) -> &[Block4K] {
        self.data_pages.get(..self.data_page_count).unwrap_or(&[])
    }

    /// Alternating superblock LBA for Phase 3 (`(gen + 1) & 1`).
    #[inline]
    #[must_use]
    pub const fn superblock_lba(&self) -> Lba {
        self.superblock_lba
    }

    /// Superseded old LBAs scheduled for reclamation in Phase 5.
    #[inline]
    #[must_use]
    pub fn trim_lbas(&self) -> &[Lba] {
        self.trim_lbas.get(..self.trim_len).unwrap_or(&[])
    }

    /// Builds a [`CommitReceipt`] once [`CommitPhase::Committed`] is reached.
    #[inline]
    #[must_use]
    pub fn receipt(&self) -> CommitReceipt {
        let written = (self.data_page_count + 1).saturate::<u16>();
        CommitReceipt {
            generation: self.next_superblock.generation,
            root_lba: self.next_superblock.root_lba,
            free_bitmap_lba: self.next_superblock.free_bitmap_lba,
            live_blocks: self.next_superblock.live_blocks,
            written_blocks: written,
            trimmed_blocks: self.trimmed_blocks,
        }
    }
}

/// Embedded zero-heap Copy-on-Write key-value store backed by [`CowBlockStore`].
#[derive(Clone, Copy)]
pub struct CowKv {
    store: CowBlockStore,
    entries: [DirEntry; MAX_KV_ENTRIES],
    entry_count: usize,
    staged: [StagedOp; MAX_STAGED_OPS],
    staged_len: usize,
}

impl CowKv {
    /// Formats a fresh [`CowKv`] volume at `gen = 1`.
    pub fn format<const VOL_BLOCKS: u64>(
        vol: BlockVol<VOL_BLOCKS>,
        driver: &mut impl BlockDriver,
    ) -> Result<Self, StorageError> {
        Self::format_with_plant(vol, driver, CowPlant::None)
    }

    /// Formats a fresh [`CowKv`] volume with an explicit [`CowPlant`].
    pub fn format_with_plant<const VOL_BLOCKS: u64>(
        vol: BlockVol<VOL_BLOCKS>,
        driver: &mut impl BlockDriver,
        plant: CowPlant,
    ) -> Result<Self, StorageError> {
        let store = CowBlockStore::format_with_plant(vol, driver, plant)?;
        Ok(Self {
            store,
            entries: [DirEntry::EMPTY; MAX_KV_ENTRIES],
            entry_count: 0,
            staged: [StagedOp::EMPTY; MAX_STAGED_OPS],
            staged_len: 0,
        })
    }

    /// Recovers a [`CowKv`] from `driver` in O(1) superblock reads (zero WAL replay).
    pub fn recover(driver: &impl BlockDriver) -> Result<Self, StorageError> {
        Self::recover_with_plant(driver, CowPlant::None)
    }

    /// Recovers a [`CowKv`] with an explicit [`CowPlant`].
    pub fn recover_with_plant(
        driver: &impl BlockDriver,
        plant: CowPlant,
    ) -> Result<Self, StorageError> {
        let store = CowBlockStore::recover_with_plant(driver, plant)?;
        let mut root_blk = Block4K::ZERO;
        driver.read_block(store.root_lba(), &mut root_blk)?;
        let verified_root = CheckedPage::verify(store.root_lba(), &root_blk)?;
        let mut entries = [DirEntry::EMPTY; MAX_KV_ENTRIES];
        let entry_count = decode_directory_verified(&verified_root, &mut entries)?;

        let expected_live = 4u64 + entry_count.widen_to::<u64>();
        if store.live_blocks() != expected_live {
            return Err(StorageError::CorruptPage {
                lba: store.root_lba(),
                expected_lba: store.root_lba(),
                checksum_mismatch: true,
            });
        }
        // Verify every live directory entry points to an allocated data LBA within bounds.
        for entry in entries.get(..entry_count).unwrap_or(&[]) {
            if entry.val_lba.as_u64() < 2
                || entry.val_lba.as_u64() >= store.capacity_blocks()
                || !store.is_lba_allocated(entry.val_lba)
            {
                return Err(StorageError::CorruptPage {
                    lba: store.root_lba(),
                    expected_lba: store.root_lba(),
                    checksum_mismatch: true,
                });
            }
        }

        Ok(Self {
            store,
            entries,
            entry_count,
            staged: [StagedOp::EMPTY; MAX_STAGED_OPS],
            staged_len: 0,
        })
    }

    /// Underlying [`CowBlockStore`] metadata and accounting.
    #[inline]
    #[must_use]
    pub const fn store(&self) -> &CowBlockStore {
        &self.store
    }

    /// Current committed generation.
    #[inline]
    #[must_use]
    pub const fn generation(&self) -> u64 {
        self.store.generation()
    }

    /// Exact number of live 4 KiB blocks on disk.
    #[inline]
    #[must_use]
    pub const fn live_blocks(&self) -> u64 {
        self.store.live_blocks()
    }

    /// Exact live on-disk byte footprint (`live_blocks * 4096`).
    #[inline]
    #[must_use]
    pub const fn live_disk_bytes(&self) -> u64 {
        self.store.live_disk_bytes()
    }

    /// Total committed transactions recorded in the superblock.
    #[inline]
    #[must_use]
    pub const fn total_commits(&self) -> u64 {
        self.store.total_commits()
    }

    /// Deduplicated slice of LBAs dirtied since [`Self::dirty_since_gen`].
    #[inline]
    #[must_use]
    pub fn dirty_lbas(&self) -> &[Lba] {
        self.store.dirty_lbas()
    }

    /// Watermark generation for [`Self::dirty_lbas`].
    #[inline]
    #[must_use]
    pub const fn dirty_since_gen(&self) -> u64 {
        self.store.dirty_since_gen()
    }

    /// Clears accumulated `dirty_lbas` after a delta snapshot/replica catches up.
    #[inline]
    pub fn clear_dirty_lbas(&mut self) {
        self.store.clear_dirty_lbas();
    }

    /// Total superseded blocks reclaimed via `trim()`.
    #[inline]
    #[must_use]
    pub const fn trimmed_blocks_total(&self) -> u64 {
        self.store.trimmed_blocks_total()
    }

    /// Number of committed keys currently live in the directory.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.entry_count
    }

    /// Returns `true` when zero committed keys exist.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.entry_count == 0
    }

    /// Number of uncommitted staged mutations pending [`Self::commit`].
    #[inline]
    #[must_use]
    pub const fn staged_len(&self) -> usize {
        self.staged_len
    }

    /// Returns the `idx`-th committed key slice, if `idx < self.len()`.
    #[inline]
    #[must_use]
    pub fn key_at(&self, idx: usize) -> Option<&[u8]> {
        if idx < self.entry_count {
            self.entries.get(idx).map(DirEntry::key_slice)
        } else {
            None
        }
    }

    /// Reads the value for `key`, checking staged writes first and otherwise reading & verifying
    /// the committed CoW `Data` [`CheckedPage`] from `driver`.
    pub fn get(&self, driver: &impl BlockDriver, key: &[u8]) -> Result<KvValue, StorageError> {
        validate_key(key)?;
        if let Some(staged_idx) = self.find_staged(key) {
            if let Some(op) = self.staged.get(staged_idx) {
                return match op.kind {
                    StagedKind::Put => {
                        let mut out = KvValue::EMPTY;
                        let src = op.val_slice();
                        if let Some(dst) = out.data.get_mut(..src.len()) {
                            dst.copy_from_slice(src);
                        }
                        out.len = src.len();
                        Ok(out)
                    }
                    StagedKind::Delete => Err(StorageError::KeyNotFound),
                    StagedKind::Empty => Err(StorageError::KeyNotFound),
                };
            }
        }
        self.get_committed(driver, key)
    }

    /// Reads and verifies the committed value for `key` directly from `driver`.
    pub fn get_committed(
        &self,
        driver: &impl BlockDriver,
        key: &[u8],
    ) -> Result<KvValue, StorageError> {
        validate_key(key)?;
        let Some(idx) = self.find_committed(key) else {
            return Err(StorageError::KeyNotFound);
        };
        let Some(&entry) = self.entries.get(idx) else {
            return Err(StorageError::KeyNotFound);
        };
        let mut blk = Block4K::ZERO;
        driver.read_block(entry.val_lba, &mut blk)?;
        let verified = CheckedPage::verify(entry.val_lba, &blk)?;
        if verified.kind() != PageKind::Data {
            return Err(StorageError::UnexpectedPageKind {
                lba: entry.val_lba,
                expected: PageKind::Data,
                found: verified.kind(),
            });
        }
        let payload = verified.payload();
        let expected_len = usize::from(entry.val_len);
        if payload.len() != expected_len || payload.len() > MAX_KV_VAL_LEN {
            return Err(StorageError::CorruptPage {
                lba: entry.val_lba,
                expected_lba: entry.val_lba,
                checksum_mismatch: true,
            });
        }
        let mut out = KvValue::EMPTY;
        if let Some(dst) = out.data.get_mut(..payload.len()) {
            dst.copy_from_slice(payload);
        }
        out.len = payload.len();
        Ok(out)
    }

    /// Stages an insert or overwrite of `key -> val` for the next atomic [`Self::commit`].
    pub fn put(&mut self, key: &[u8], val: &[u8]) -> Result<(), StorageError> {
        validate_key(key)?;
        if val.len() > MAX_KV_VAL_LEN {
            return Err(StorageError::PayloadTooLarge { len: val.len(), max: MAX_KV_VAL_LEN });
        }
        let Ok(key_len_u8) = u8::try_from(key.len()) else {
            return Err(StorageError::InvalidKeyLen { len: key.len(), max: MAX_KEY_LEN });
        };
        let Ok(val_len_u16) = u16::try_from(val.len()) else {
            return Err(StorageError::PayloadTooLarge { len: val.len(), max: MAX_KV_VAL_LEN });
        };

        if let Some(idx) = self.find_staged(key) {
            if let Some(op) = self.staged.get_mut(idx) {
                op.kind = StagedKind::Put;
                op.val.fill(0);
                if let Some(dst) = op.val.get_mut(..val.len()) {
                    dst.copy_from_slice(val);
                }
                op.val_len = val_len_u16;
                return Ok(());
            }
        }

        let Some(slot) = self.staged.get_mut(self.staged_len) else {
            return Err(StorageError::TableFull);
        };
        let mut op = StagedOp::EMPTY;
        op.kind = StagedKind::Put;
        if let Some(dst) = op.key.get_mut(..key.len()) {
            dst.copy_from_slice(key);
        }
        op.key_len = key_len_u8;
        if let Some(dst) = op.val.get_mut(..val.len()) {
            dst.copy_from_slice(val);
        }
        op.val_len = val_len_u16;
        *slot = op;
        self.staged_len += 1;
        Ok(())
    }

    /// Stages a deletion of `key` for the next atomic [`Self::commit`].
    pub fn delete(&mut self, key: &[u8]) -> Result<(), StorageError> {
        validate_key(key)?;
        let committed = self.find_committed(key);
        if let Some(staged_idx) = self.find_staged(key) {
            let Some(kind) = self.staged.get(staged_idx).map(|op| op.kind) else {
                return Err(StorageError::KeyNotFound);
            };
            match kind {
                StagedKind::Put => {
                    if committed.is_some() {
                        if let Some(op) = self.staged.get_mut(staged_idx) {
                            op.kind = StagedKind::Delete;
                            op.val.fill(0);
                            op.val_len = 0;
                        }
                    } else {
                        // Cancel a staged insert of a key that never existed on disk.
                        self.remove_staged_at(staged_idx);
                    }
                    return Ok(());
                }
                StagedKind::Delete | StagedKind::Empty => return Err(StorageError::KeyNotFound),
            }
        }
        if committed.is_none() {
            return Err(StorageError::KeyNotFound);
        }
        if self.staged_len >= MAX_STAGED_OPS {
            return Err(StorageError::TableFull);
        }
        let Ok(key_len_u8) = u8::try_from(key.len()) else {
            return Err(StorageError::InvalidKeyLen { len: key.len(), max: MAX_KEY_LEN });
        };
        let Some(slot) = self.staged.get_mut(self.staged_len) else {
            return Err(StorageError::TableFull);
        };
        let mut op = StagedOp::EMPTY;
        op.kind = StagedKind::Delete;
        if let Some(dst) = op.key.get_mut(..key.len()) {
            dst.copy_from_slice(key);
        }
        op.key_len = key_len_u8;
        *slot = op;
        self.staged_len += 1;
        Ok(())
    }

    /// Prepares the complete pure sans-IO 2-phase CoW commit plan without touching `driver` or
    /// mutating `self`.
    ///
    /// Returns `Ok(None)` when no mutations are staged.
    pub fn prepare_commit(&self) -> Result<Option<PreparedCommit>, StorageError> {
        if self.staged_len == 0 {
            return Ok(None);
        }

        let next_gen = self.store.generation().checked_add(1).ok_or(StorageError::OutOfSpace)?;
        let capacity = self.store.capacity_blocks();

        // Allocate strictly from blocks that are FREE in the committed `gen` bitmap so NO live
        // block of `gen` is ever overwritten before `gen + 1` becomes durable!
        let mut alloc_bitmap = self.store.allocated_bitmap;
        let mut next_entries = self.entries;
        let mut next_entry_count = self.entry_count;

        let mut data_batch = IoBatch::<MAX_TX_WRITES>::new();
        let mut data_pages = [Block4K::ZERO; MAX_TX_WRITES];
        let mut data_page_count = 0usize;

        let mut trim_lbas = [Lba(0); MAX_TX_WRITES];
        let mut trim_len = 0usize;

        let mut dirty_lbas = [Lba(0); MAX_TX_WRITES];
        let mut dirty_len = 0usize;

        for op in self.staged.get(..self.staged_len).unwrap_or(&[]) {
            let key = op.key_slice();
            match op.kind {
                StagedKind::Empty => {}
                StagedKind::Put => {
                    let new_lba = alloc_free_lba(&mut alloc_bitmap, capacity)?;
                    let slot = u16::try_from(data_page_count).map_err(|_| StorageError::BatchFull)?;
                    let Some(page_dst) = data_pages.get_mut(data_page_count) else {
                        return Err(StorageError::BatchFull);
                    };
                    CheckedPage::encode_into(
                        PageKind::Data,
                        new_lba,
                        next_gen,
                        op.val_slice(),
                        page_dst,
                    )?;
                    data_batch.writer().push_write(new_lba, slot)?;
                    data_page_count += 1;
                    push_lba(&mut dirty_lbas, &mut dirty_len, new_lba)?;

                    if let Some(pos) = find_dir_entry(&next_entries, next_entry_count, key) {
                        let Some(existing) = next_entries.get_mut(pos) else {
                            return Err(StorageError::TableFull);
                        };
                        let old_lba = existing.val_lba;
                        push_lba(&mut trim_lbas, &mut trim_len, old_lba)?;
                        existing.val_lba = new_lba;
                        existing.val_len = op.val_len;
                    } else {
                        let Some(dst_entry) = next_entries.get_mut(next_entry_count) else {
                            return Err(StorageError::TableFull);
                        };
                        let mut entry = DirEntry::EMPTY;
                        entry.key = op.key;
                        entry.key_len = op.key_len;
                        entry.val_len = op.val_len;
                        entry.val_lba = new_lba;
                        *dst_entry = entry;
                        next_entry_count += 1;
                    }
                }
                StagedKind::Delete => {
                    if let Some(pos) = find_dir_entry(&next_entries, next_entry_count, key) {
                        if let Some(old_lba) = next_entries.get(pos).map(|e| e.val_lba) {
                            push_lba(&mut trim_lbas, &mut trim_len, old_lba)?;
                            let mut shift = pos;
                            while shift + 1 < next_entry_count {
                                if let Some(next_entry) = next_entries.get(shift + 1).copied() {
                                    if let Some(dst) = next_entries.get_mut(shift) {
                                        *dst = next_entry;
                                    }
                                }
                                shift += 1;
                            }
                            next_entry_count -= 1;
                            if let Some(tail) = next_entries.get_mut(next_entry_count) {
                                *tail = DirEntry::EMPTY;
                            }
                        }
                    }
                }
            }
        }

        // Allocate fresh CoW LBAs for the new Directory page and new FreeBitmap page.
        let new_root_lba = alloc_free_lba(&mut alloc_bitmap, capacity)?;
        let new_bitmap_lba = alloc_free_lba(&mut alloc_bitmap, capacity)?;
        push_lba(&mut trim_lbas, &mut trim_len, self.store.root_lba())?;
        push_lba(&mut trim_lbas, &mut trim_len, self.store.free_bitmap_lba())?;

        // Build `next_bitmap`: live in `gen + 1` = newly allocated + surviving, minus superseded.
        let mut next_bitmap = alloc_bitmap;
        for &old_lba in trim_lbas.get(..trim_len).unwrap_or(&[]) {
            bitmap_clear(&mut next_bitmap, old_lba);
        }

        // Encode new Directory page.
        if data_page_count + 2 > MAX_TX_WRITES {
            return Err(StorageError::BatchFull);
        }
        let mut dir_buf = [0u8; DIR_HEADER_LEN + MAX_KV_ENTRIES * DIR_ENTRY_WIRE_LEN];
        let dir_wire_len = encode_directory_payload(&next_entries, next_entry_count, &mut dir_buf);
        let dir_slot = u16::try_from(data_page_count).map_err(|_| StorageError::BatchFull)?;
        let Some(dir_page_dst) = data_pages.get_mut(data_page_count) else {
            return Err(StorageError::BatchFull);
        };
        CheckedPage::encode_into(
            PageKind::Directory,
            new_root_lba,
            next_gen,
            dir_buf.get(..dir_wire_len).unwrap_or(&[]),
            dir_page_dst,
        )?;
        data_batch.writer().push_write(new_root_lba, dir_slot)?;
        data_page_count += 1;
        push_lba(&mut dirty_lbas, &mut dirty_len, new_root_lba)?;

        // Encode new FreeBitmap page.
        let mut bm_wire = [0u8; BITMAP_PAYLOAD_LEN];
        encode_bitmap_payload(capacity, &next_bitmap, &mut bm_wire);
        let bm_slot = u16::try_from(data_page_count).map_err(|_| StorageError::BatchFull)?;
        let Some(bm_page_dst) = data_pages.get_mut(data_page_count) else {
            return Err(StorageError::BatchFull);
        };
        CheckedPage::encode_into(
            PageKind::FreeBitmap,
            new_bitmap_lba,
            next_gen,
            &bm_wire,
            bm_page_dst,
        )?;
        data_batch.writer().push_write(new_bitmap_lba, bm_slot)?;
        data_page_count += 1;
        push_lba(&mut dirty_lbas, &mut dirty_len, new_bitmap_lba)?;

        // Encode alternating Superblock page at `Lba(next_gen & 1)`.
        let live_blocks = 4u64 + next_entry_count.widen_to::<u64>();
        let next_superblock = Superblock {
            generation: next_gen,
            root_lba: new_root_lba,
            live_blocks,
            total_commits: self.store.total_commits().saturating_add(1),
            free_bitmap_lba: new_bitmap_lba,
        };
        let superblock_lba = Lba::superblock_for_gen(next_gen);
        let mut sb_wire = [0u8; SUPERBLOCK_PAYLOAD_LEN];
        next_superblock.encode_payload(&mut sb_wire);
        let superblock_page =
            CheckedPage::encode(PageKind::Superblock, superblock_lba, next_gen, &sb_wire)?;
        push_lba(&mut dirty_lbas, &mut dirty_len, superblock_lba)?;

        Ok(Some(PreparedCommit {
            phase: CommitPhase::WriteDataPages,
            next_superblock,
            next_bitmap,
            next_entries,
            next_entry_count,
            data_batch,
            data_pages,
            data_page_count,
            superblock_lba,
            superblock_page,
            trim_lbas,
            trim_len,
            dirty_lbas,
            dirty_len,
            trimmed_blocks: 0,
        }))
    }

    /// Advances `prepared` by exactly one [`CommitPhase`] against `driver`, returning the new phase.
    pub fn step_commit_phase<const VOL_BLOCKS: u64>(
        &mut self,
        prepared: &mut PreparedCommit,
        vol: BlockVol<VOL_BLOCKS>,
        driver: &mut impl BlockDriver,
    ) -> Result<CommitPhase, StorageError> {
        match prepared.phase {
            CommitPhase::WriteDataPages => {
                let slice =
                    prepared.data_pages.get_mut(..prepared.data_page_count).unwrap_or(&mut []);
                let _ = driver.execute_batch(vol.submit_batch(&prepared.data_batch), slice)?;
                prepared.phase = match self.store.plant {
                    CowPlant::None => CommitPhase::SyncDataBarrier,
                    CowPlant::SkipPreSuperblockBarrier => CommitPhase::WriteSuperblock,
                };
            }
            CommitPhase::SyncDataBarrier => {
                driver.execute_sync(vol.sync())?;
                prepared.phase = CommitPhase::WriteSuperblock;
            }
            CommitPhase::WriteSuperblock => {
                let mut sb_batch = IoBatch::<1>::new();
                sb_batch.writer().push_write(prepared.superblock_lba, 0)?;
                let mut sb_slots = [prepared.superblock_page];
                let _ = driver.execute_batch(vol.submit_batch(&sb_batch), &mut sb_slots)?;
                prepared.phase = CommitPhase::SyncSuperblock;
            }
            CommitPhase::SyncSuperblock => {
                driver.execute_sync(vol.sync())?;
                // Commit point is now durable on platter; update in-memory committed state!
                self.store.superblock = prepared.next_superblock;
                self.store.allocated_bitmap = prepared.next_bitmap;
                for &lba in prepared.dirty_lbas.get(..prepared.dirty_len).unwrap_or(&[]) {
                    self.store.record_dirty_lba(lba);
                }
                self.entries = prepared.next_entries;
                self.entry_count = prepared.next_entry_count;
                self.staged_len = 0;
                prepared.phase = CommitPhase::TrimSuperseded;
            }
            CommitPhase::TrimSuperseded => {
                let mut reclaimed = 0u32;
                for &old_lba in prepared.trim_lbas.get(..prepared.trim_len).unwrap_or(&[]) {
                    reclaimed = reclaimed.saturating_add(driver.execute_trim(vol.trim(old_lba, 1))?);
                }
                prepared.trimmed_blocks = reclaimed;
                self.store.trimmed_blocks_total =
                    self.store.trimmed_blocks_total.saturating_add(u64::from(reclaimed));
                prepared.phase = CommitPhase::Committed;
            }
            CommitPhase::Committed => {}
        }
        Ok(prepared.phase)
    }

    /// Runs the complete 2-phase atomic CoW commit (`WriteDataPages -> SyncDataBarrier ->
    /// WriteSuperblock -> SyncSuperblock -> TrimSuperseded`) through `driver`.
    pub fn commit<const VOL_BLOCKS: u64>(
        &mut self,
        vol: BlockVol<VOL_BLOCKS>,
        driver: &mut impl BlockDriver,
    ) -> Result<CommitReceipt, StorageError> {
        let Some(mut prepared) = self.prepare_commit()? else {
            return Ok(CommitReceipt {
                generation: self.store.generation(),
                root_lba: self.store.root_lba(),
                free_bitmap_lba: self.store.free_bitmap_lba(),
                live_blocks: self.store.live_blocks(),
                written_blocks: 0,
                trimmed_blocks: 0,
            });
        };
        while prepared.phase != CommitPhase::Committed {
            let _ = self.step_commit_phase(&mut prepared, vol, driver)?;
        }
        Ok(prepared.receipt())
    }

    fn find_committed(&self, key: &[u8]) -> Option<usize> {
        find_dir_entry(&self.entries, self.entry_count, key)
    }

    fn find_staged(&self, key: &[u8]) -> Option<usize> {
        let mut idx = 0usize;
        while idx < self.staged_len {
            if self.staged.get(idx).is_some_and(|op| op.key_slice() == key) {
                return Some(idx);
            }
            idx += 1;
        }
        None
    }

    fn remove_staged_at(&mut self, idx: usize) {
        let mut shift = idx;
        while shift + 1 < self.staged_len {
            if let Some(next_op) = self.staged.get(shift + 1).copied() {
                if let Some(dst) = self.staged.get_mut(shift) {
                    *dst = next_op;
                }
            }
            shift += 1;
        }
        if self.staged_len > 0 {
            self.staged_len -= 1;
            if let Some(tail) = self.staged.get_mut(self.staged_len) {
                *tail = StagedOp::EMPTY;
            }
        }
    }
}

// ============================================================================
// Part 4: Rule-43 Crash, Reorder & Torn-Write Simulator (`SimBlockVol`)
// ============================================================================

/// Summary of volatile-buffer fates during one simulated power loss ([`SimBlockVol::crash`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CrashReport {
    /// Unsynced writes lost completely in volatile device DRAM.
    pub dropped: usize,
    /// Unsynced writes partially written (`1..=4095` prefix bytes) onto the platter.
    pub torn: usize,
    /// Unsynced writes flushed intact onto the platter out of order before power loss.
    pub persisted: usize,
}

/// Deterministic simulated NVMe block volume with a separate volatile unsynced write buffer and
/// durable platter (zero heap allocations, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`).
///
/// - `write` stages blocks into `unsynced` and never touches `platter` until `sync()`.
/// - `crash(seed)` randomly drops, tears (`1..=4095` bytes), or persists each unsynced block
///   independently (modeling NVMe write reordering & power cuts) while preserving all previously
///   `sync()`ed blocks.
/// - `inject_bitflip` and `inject_misdirected_write` inject durable media / DMA faults directly.
#[derive(Clone, Copy)]
pub struct SimBlockVol<const BLOCKS: usize, const UNSYNCED_CAP: usize = 24> {
    platter: [Block4K; BLOCKS],
    platter_allocated: [bool; BLOCKS],
    unsynced_lba: [Lba; UNSYNCED_CAP],
    unsynced_data: [Block4K; UNSYNCED_CAP],
    unsynced_len: usize,
    sync_count: u64,
    write_count: u64,
    trimmed_blocks: u64,
    crash_count: u64,
}

impl<const BLOCKS: usize, const UNSYNCED_CAP: usize> SimBlockVol<BLOCKS, UNSYNCED_CAP> {
    /// Creates an all-zero simulated NVMe volume of `BLOCKS` 4 KiB blocks.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            platter: [Block4K::ZERO; BLOCKS],
            platter_allocated: [false; BLOCKS],
            unsynced_lba: [Lba(0); UNSYNCED_CAP],
            unsynced_data: [Block4K::ZERO; UNSYNCED_CAP],
            unsynced_len: 0,
            sync_count: 0,
            write_count: 0,
            trimmed_blocks: 0,
            crash_count: 0,
        }
    }

    /// Number of currently buffered unsynced writes not yet made durable by `sync()`.
    #[inline]
    #[must_use]
    pub const fn unsynced_len(&self) -> usize {
        self.unsynced_len
    }

    /// Total `sync()` durability barriers completed.
    #[inline]
    #[must_use]
    pub const fn sync_count(&self) -> u64 {
        self.sync_count
    }

    /// Total block writes staged.
    #[inline]
    #[must_use]
    pub const fn write_count(&self) -> u64 {
        self.write_count
    }

    /// Total allocated blocks reclaimed via `trim()`.
    #[inline]
    #[must_use]
    pub const fn trimmed_blocks(&self) -> u64 {
        self.trimmed_blocks
    }

    /// Total power-loss crashes simulated.
    #[inline]
    #[must_use]
    pub const fn crash_count(&self) -> u64 {
        self.crash_count
    }

    /// Direct immutable view of the durable platter block at `lba` (ignoring unsynced cache).
    pub fn platter_block(&self, lba: Lba) -> Result<&Block4K, StorageError> {
        let idx = lba_to_index(lba, BLOCKS)?;
        self.platter.get(idx).ok_or(StorageError::OutOfBounds)
    }

    /// Stages a 4 KiB write into the volatile `unsynced` buffer (NOT durable until [`Self::sync`]).
    pub fn write_unsynced(&mut self, lba: Lba, src: &Block4K) -> Result<(), StorageError> {
        let _ = lba_to_index(lba, BLOCKS)?;
        let mut idx = 0usize;
        while idx < self.unsynced_len {
            if self.unsynced_lba.get(idx).copied() == Some(lba) {
                if let Some(dst) = self.unsynced_data.get_mut(idx) {
                    *dst = *src;
                }
                self.write_count = self.write_count.saturating_add(1);
                return Ok(());
            }
            idx += 1;
        }
        let (Some(lba_slot), Some(data_slot)) = (
            self.unsynced_lba.get_mut(self.unsynced_len),
            self.unsynced_data.get_mut(self.unsynced_len),
        ) else {
            return Err(StorageError::BatchFull);
        };
        *lba_slot = lba;
        *data_slot = *src;
        self.unsynced_len += 1;
        self.write_count = self.write_count.saturating_add(1);
        Ok(())
    }

    /// Flushes all staged `unsynced` writes atomically onto the durable `platter`.
    pub fn sync_platter(&mut self) -> Result<(), StorageError> {
        for i in 0..self.unsynced_len {
            let Some(&lba) = self.unsynced_lba.get(i) else {
                break;
            };
            let Some(&data) = self.unsynced_data.get(i) else {
                break;
            };
            let idx = lba_to_index(lba, BLOCKS)?;
            let Some(platter_slot) = self.platter.get_mut(idx) else {
                return Err(StorageError::OutOfBounds);
            };
            let Some(alloc_slot) = self.platter_allocated.get_mut(idx) else {
                return Err(StorageError::OutOfBounds);
            };
            *platter_slot = data;
            *alloc_slot = true;
        }
        self.unsynced_len = 0;
        self.sync_count = self.sync_count.saturating_add(1);
        Ok(())
    }

    /// Reclaims `count` contiguous blocks starting at `start`, zeroing the platter and dropping any
    /// staged volatile writes for those LBAs.
    pub fn trim_range(&mut self, start: Lba, count: u32) -> Result<u32, StorageError> {
        let count_u64 = u64::from(count);
        let blocks_u64 = BLOCKS.widen_to::<u64>();
        let Some(end) = start.as_u64().checked_add(count_u64) else {
            return Err(StorageError::OutOfBounds);
        };
        if end > blocks_u64 {
            return Err(StorageError::OutOfBounds);
        }
        let mut reclaimed = 0u32;
        let mut offset = 0u64;
        while offset < count_u64 {
            let lba = Lba(start.as_u64() + offset);
            let idx = lba_to_index(lba, BLOCKS)?;
            self.remove_unsynced(lba);
            let Some(platter_slot) = self.platter.get_mut(idx) else {
                return Err(StorageError::OutOfBounds);
            };
            let Some(alloc_slot) = self.platter_allocated.get_mut(idx) else {
                return Err(StorageError::OutOfBounds);
            };
            *platter_slot = Block4K::ZERO;
            if *alloc_slot {
                *alloc_slot = false;
                reclaimed = reclaimed.saturating_add(1);
                self.trimmed_blocks = self.trimmed_blocks.saturating_add(1);
            }
            offset += 1;
        }
        Ok(reclaimed)
    }

    /// Simulates sudden power loss using deterministic `seed`:
    /// - Every previously `sync()`ed platter block stays intact.
    /// - Every pending block in `unsynced` is independently dropped, torn (`1..=4095` prefix bytes
    ///   copied onto the platter), or persisted intact (NVMe write reordering).
    pub fn crash(&mut self, seed: u64) -> CrashReport {
        let mut rng = SplitMix64::new(seed);
        let mut report = CrashReport { dropped: 0, torn: 0, persisted: 0 };

        for i in 0..self.unsynced_len {
            let Some(&lba) = self.unsynced_lba.get(i) else {
                break;
            };
            let Ok(idx) = lba_to_index(lba, BLOCKS) else {
                continue;
            };
            match rng.next_u64() % 3 {
                0 => {
                    // Drop: volatile write lost on power cut.
                    report.dropped += 1;
                }
                1 => {
                    // Tear: partial prefix [1..=4095] reaches the platter before power fails.
                    let span = BLOCK_SIZE_U64 - 1;
                    let tear_u64 = 1 + (rng.next_u64() % span);
                    let tear_len = tear_u64.saturate::<usize>();
                    if let Some(dst_blk) = self.platter.get_mut(idx) {
                        if let Some(src_blk) = self.unsynced_data.get(i) {
                            if let (Some(dst), Some(src)) =
                                (dst_blk.0.get_mut(..tear_len), src_blk.0.get(..tear_len))
                            {
                                dst.copy_from_slice(src);
                            }
                        }
                    }
                    if let Some(alloc_slot) = self.platter_allocated.get_mut(idx) {
                        *alloc_slot = true;
                    }
                    report.torn += 1;
                }
                _ => {
                    // Persist: NVMe write reordering flushed this block early.
                    if let Some(src_blk) = self.unsynced_data.get(i).copied() {
                        if let Some(dst_blk) = self.platter.get_mut(idx) {
                            *dst_blk = src_blk;
                        }
                    }
                    if let Some(alloc_slot) = self.platter_allocated.get_mut(idx) {
                        *alloc_slot = true;
                    }
                    report.persisted += 1;
                }
            }
        }
        self.unsynced_len = 0;
        self.crash_count = self.crash_count.saturating_add(1);
        report
    }

    /// Injects a single-bit flip at `byte_idx` inside durable platter block `lba`.
    pub fn inject_bitflip(&mut self, lba: Lba, byte_idx: usize) -> Result<(), StorageError> {
        let idx = lba_to_index(lba, BLOCKS)?;
        let Some(blk) = self.platter.get_mut(idx) else {
            return Err(StorageError::OutOfBounds);
        };
        let Some(byte) = blk.0.get_mut(byte_idx) else {
            return Err(StorageError::OutOfBounds);
        };
        *byte ^= 0x01;
        Ok(())
    }

    /// Injects a misdirected write by copying the durable page at `src_lba` onto `dst_lba`.
    pub fn inject_misdirected_write(
        &mut self,
        src_lba: Lba,
        dst_lba: Lba,
    ) -> Result<(), StorageError> {
        let src_idx = lba_to_index(src_lba, BLOCKS)?;
        let dst_idx = lba_to_index(dst_lba, BLOCKS)?;
        let Some(&src_blk) = self.platter.get(src_idx) else {
            return Err(StorageError::OutOfBounds);
        };
        let Some(dst_blk) = self.platter.get_mut(dst_idx) else {
            return Err(StorageError::OutOfBounds);
        };
        let Some(alloc_slot) = self.platter_allocated.get_mut(dst_idx) else {
            return Err(StorageError::OutOfBounds);
        };
        *dst_blk = src_blk;
        *alloc_slot = true;
        Ok(())
    }

    fn remove_unsynced(&mut self, lba: Lba) {
        let mut i = 0usize;
        while i < self.unsynced_len {
            if self.unsynced_lba.get(i).copied() == Some(lba) {
                let mut shift = i;
                while shift + 1 < self.unsynced_len {
                    if let Some(next_lba) = self.unsynced_lba.get(shift + 1).copied() {
                        if let Some(dst_lba) = self.unsynced_lba.get_mut(shift) {
                            *dst_lba = next_lba;
                        }
                    }
                    if let Some(next_data) = self.unsynced_data.get(shift + 1).copied() {
                        if let Some(dst_data) = self.unsynced_data.get_mut(shift) {
                            *dst_data = next_data;
                        }
                    }
                    shift += 1;
                }
                self.unsynced_len -= 1;
                return;
            }
            i += 1;
        }
    }
}

impl<const BLOCKS: usize, const UNSYNCED_CAP: usize> BlockDriver
    for SimBlockVol<BLOCKS, UNSYNCED_CAP>
{
    fn capacity_blocks(&self) -> u64 {
        BLOCKS.widen_to::<u64>()
    }

    fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError> {
        let idx = lba_to_index(lba, BLOCKS)?;
        // Volatile NVMe cache hit: return latest staged write if present.
        let mut i = self.unsynced_len;
        while i > 0 {
            i -= 1;
            if self.unsynced_lba.get(i).copied() == Some(lba) {
                if let Some(&data) = self.unsynced_data.get(i) {
                    *dst = data;
                    return Ok(());
                }
            }
        }
        let Some(&blk) = self.platter.get(idx) else {
            return Err(StorageError::OutOfBounds);
        };
        *dst = blk;
        Ok(())
    }

    fn execute_batch<const CAP: usize>(
        &mut self,
        req: BlockBatchReq<CAP>,
        slots: &mut [Block4K],
    ) -> Result<BatchDone, StorageError> {
        let batch = req.into_batch();
        let mut completed = 0u16;
        for &op in batch.as_slice() {
            match op {
                IoOp::Read { lba, slot } => {
                    let slot_idx = usize::from(slot);
                    let Some(buf) = slots.get_mut(slot_idx) else {
                        return Err(StorageError::InvalidSlot { slot, slots: slots.len() });
                    };
                    self.read_block(lba, buf)?;
                }
                IoOp::Write { lba, slot } => {
                    let slot_idx = usize::from(slot);
                    let Some(buf) = slots.get(slot_idx) else {
                        return Err(StorageError::InvalidSlot { slot, slots: slots.len() });
                    };
                    self.write_unsynced(lba, buf)?;
                }
                IoOp::Trim { start, count } => {
                    let _ = self.trim_range(start, count)?;
                }
            }
            completed = completed.saturating_add(1);
        }
        Ok(BatchDone { completed })
    }

    fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError> {
        req.consume();
        self.sync_platter()
    }

    fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError> {
        let (start, count) = req.into_parts();
        self.trim_range(start, count)
    }
}

// ============================================================================
// Internal Wire, Bitmap & Deterministic PRNG Helpers (Zero `as` Casts)
// ============================================================================

#[derive(Clone, Copy)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self { state: seed.wrapping_add(0x9E37_79B9_7F4A_7C15) }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

fn lba_to_index(lba: Lba, blocks: usize) -> Result<usize, StorageError> {
    let idx = usize::try_from(lba.as_u64()).map_err(|_| StorageError::OutOfBounds)?;
    if idx >= blocks {
        return Err(StorageError::OutOfBounds);
    }
    Ok(idx)
}

fn validate_key(key: &[u8]) -> Result<(), StorageError> {
    if key.is_empty() || key.len() > MAX_KEY_LEN {
        return Err(StorageError::InvalidKeyLen { len: key.len(), max: MAX_KEY_LEN });
    }
    Ok(())
}

fn push_lba(buf: &mut [Lba; MAX_TX_WRITES], len: &mut usize, lba: Lba) -> Result<(), StorageError> {
    let Some(slot) = buf.get_mut(*len) else {
        return Err(StorageError::BatchFull);
    };
    *slot = lba;
    *len += 1;
    Ok(())
}

fn find_dir_entry(entries: &[DirEntry; MAX_KV_ENTRIES], count: usize, key: &[u8]) -> Option<usize> {
    let mut i = 0usize;
    while i < count {
        if entries.get(i).is_some_and(|e| e.key_slice() == key) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn bitmap_word_bit(lba: Lba) -> Option<(usize, u32)> {
    let raw = lba.as_u64();
    if raw >= MAX_VOLUME_BLOCKS_U64 {
        return None;
    }
    let bit_idx = raw.saturate::<usize>();
    let word = bit_idx / 64;
    if word >= BITMAP_WORDS {
        return None;
    }
    let bit = (bit_idx % 64).saturate::<u32>();
    Some((word, bit))
}

fn bitmap_set(bitmap: &mut [u64; BITMAP_WORDS], lba: Lba) {
    if let Some((word, bit)) = bitmap_word_bit(lba) {
        if let Some(slot) = bitmap.get_mut(word) {
            *slot |= 1u64 << bit;
        }
    }
}

fn bitmap_clear(bitmap: &mut [u64; BITMAP_WORDS], lba: Lba) {
    if let Some((word, bit)) = bitmap_word_bit(lba) {
        if let Some(slot) = bitmap.get_mut(word) {
            *slot &= !(1u64 << bit);
        }
    }
}

fn bitmap_is_set(bitmap: &[u64; BITMAP_WORDS], lba: Lba) -> bool {
    let Some((word, bit)) = bitmap_word_bit(lba) else {
        return false;
    };
    bitmap.get(word).is_some_and(|&w| (w & (1u64 << bit)) != 0)
}

fn bitmap_count_ones(bitmap: &[u64; BITMAP_WORDS]) -> u64 {
    let mut total = 0u64;
    for &word in bitmap {
        total += u64::from(word.count_ones());
    }
    total
}

fn alloc_free_lba(
    bitmap: &mut [u64; BITMAP_WORDS],
    capacity_blocks: u64,
) -> Result<Lba, StorageError> {
    let mut cand = Lba::FIRST_DATA.as_u64();
    while cand < capacity_blocks {
        let lba = Lba(cand);
        if !bitmap_is_set(bitmap, lba) {
            bitmap_set(bitmap, lba);
            return Ok(lba);
        }
        cand += 1;
    }
    Err(StorageError::OutOfSpace)
}

fn encode_bitmap_payload(
    capacity_blocks: u64,
    bitmap: &[u64; BITMAP_WORDS],
    dst: &mut [u8; BITMAP_PAYLOAD_LEN],
) {
    write_u64_le(dst, 0, capacity_blocks);
    for (i, &word) in bitmap.iter().enumerate() {
        write_u64_le(dst, 8 + i * 8, word);
    }
}

fn decode_bitmap_verified(
    page: &VerifiedPage<'_>,
) -> Result<(u64, [u64; BITMAP_WORDS]), StorageError> {
    if page.kind() != PageKind::FreeBitmap {
        return Err(StorageError::UnexpectedPageKind {
            lba: page.lba(),
            expected: PageKind::FreeBitmap,
            found: page.kind(),
        });
    }
    let p = page.payload();
    if p.len() != BITMAP_PAYLOAD_LEN {
        return Err(StorageError::CorruptPage {
            lba: page.lba(),
            expected_lba: page.lba(),
            checksum_mismatch: true,
        });
    }
    let capacity = le::get_u64(p, 0).unwrap_or(0);
    let mut bitmap = [0u64; BITMAP_WORDS];
    for (i, word) in bitmap.iter_mut().enumerate() {
        *word = le::get_u64(p, 8 + i * 8).unwrap_or(0);
    }
    Ok((capacity, bitmap))
}

fn encode_directory_payload(
    entries: &[DirEntry; MAX_KV_ENTRIES],
    count: usize,
    dst: &mut [u8; DIR_HEADER_LEN + MAX_KV_ENTRIES * DIR_ENTRY_WIRE_LEN],
) -> usize {
    let count_u16 = count.saturate::<u16>();
    write_u16_le(dst, 0, count_u16);
    write_u16_le(dst, 2, 0);
    let mut off = DIR_HEADER_LEN;
    for entry in entries.get(..count).unwrap_or(&[]) {
        if let Some(slot) = dst.get_mut(off) {
            *slot = entry.key_len;
        }
        if let Some(slot) = dst.get_mut(off + 1) {
            *slot = 0;
        }
        write_u16_le(dst, off + 2, entry.val_len);
        if let Some(kdst) = dst.get_mut(off + 4..off + 4 + MAX_KEY_LEN) {
            kdst.copy_from_slice(&entry.key);
        }
        write_u64_le(dst, off + 4 + MAX_KEY_LEN, entry.val_lba.as_u64());
        off += DIR_ENTRY_WIRE_LEN;
    }
    off
}

fn decode_directory_verified(
    page: &VerifiedPage<'_>,
    out: &mut [DirEntry; MAX_KV_ENTRIES],
) -> Result<usize, StorageError> {
    if page.kind() != PageKind::Directory {
        return Err(StorageError::UnexpectedPageKind {
            lba: page.lba(),
            expected: PageKind::Directory,
            found: page.kind(),
        });
    }
    let p = page.payload();
    if p.len() < DIR_HEADER_LEN {
        return Err(StorageError::CorruptPage {
            lba: page.lba(),
            expected_lba: page.lba(),
            checksum_mismatch: true,
        });
    }
    let count = usize::from(le::get_u16(p, 0).unwrap_or(u16::MAX));
    let expected_len = DIR_HEADER_LEN + count * DIR_ENTRY_WIRE_LEN;
    if count > MAX_KV_ENTRIES || p.len() != expected_len {
        return Err(StorageError::CorruptPage {
            lba: page.lba(),
            expected_lba: page.lba(),
            checksum_mismatch: true,
        });
    }
    let mut off = DIR_HEADER_LEN;
    for slot in out.get_mut(..count).unwrap_or(&mut []) {
        let Some(&key_len) = p.get(off) else {
            return Err(StorageError::CorruptPage {
                lba: page.lba(),
                expected_lba: page.lba(),
                checksum_mismatch: true,
            });
        };
        if key_len == 0 || usize::from(key_len) > MAX_KEY_LEN {
            return Err(StorageError::CorruptPage {
                lba: page.lba(),
                expected_lba: page.lba(),
                checksum_mismatch: true,
            });
        }
        let val_len = le::get_u16(p, off + 2).unwrap_or(u16::MAX);
        if usize::from(val_len) > MAX_KV_VAL_LEN {
            return Err(StorageError::CorruptPage {
                lba: page.lba(),
                expected_lba: page.lba(),
                checksum_mismatch: true,
            });
        }
        let mut entry = DirEntry::EMPTY;
        entry.key_len = key_len;
        entry.val_len = val_len;
        if let Some(ksrc) = p.get(off + 4..off + 4 + MAX_KEY_LEN) {
            entry.key.copy_from_slice(ksrc);
        }
        entry.val_lba = Lba(le::get_u64(p, off + 4 + MAX_KEY_LEN).unwrap_or(0));
        *slot = entry;
        off += DIR_ENTRY_WIRE_LEN;
    }
    Ok(count)
}

// Page and filesystem fields use the same fixed-width little-endian wire encoding.
#[inline]
fn write_field<const N: usize>(bytes: &mut [u8], off: usize, field: [u8; N]) {
    if let Some(dst) = bytes.get_mut(off..).and_then(|tail| tail.get_mut(..N)) {
        dst.copy_from_slice(&field);
    }
}

/// Write a little-endian u16 at the byte offset, leaving a short buffer unchanged.
#[inline]
pub fn write_u16_le(bytes: &mut [u8], off: usize, v: u16) {
    write_field(bytes, off, v.to_le_bytes());
}

/// Write a little-endian u32 at the byte offset, leaving a short buffer unchanged.
#[inline]
pub fn write_u32_le(bytes: &mut [u8], off: usize, v: u32) {
    write_field(bytes, off, v.to_le_bytes());
}

/// Write a little-endian u64 at the byte offset, leaving a short buffer unchanged.
#[inline]
pub fn write_u64_le(bytes: &mut [u8], off: usize, v: u64) {
    write_field(bytes, off, v.to_le_bytes());
}

// ============================================================================
// Part 5: Rule-43 Deterministic Simulation & Integrity Tests (Zero Heap)
// ============================================================================

#[cfg(test)]
mod tests {
    use core::fmt;
    use core::mem::size_of;

    use super::{
        BLOCK_SIZE, BLOCK_SIZE_U64, BatchFull, Block4K, BlockDriver, BlockVol, CheckedPage,
        CommitPhase, CowBlockStore, CowKv, CowPlant, IoBatch, Lba, MAX_KV_VAL_LEN,
        PAGE_HEADER_LEN, PAGE_TRAILER_OFFSET, PageKind, SimBlockVol, SplitMix64, StorageError,
    };

    impl fmt::Debug for Lba {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_tuple("Lba").field(&self.0).finish()
        }
    }

    impl fmt::Debug for BatchFull {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("BatchFull").field("capacity", &self.capacity).finish()
        }
    }

    impl fmt::Debug for PageKind {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                PageKind::Superblock => f.write_str("Superblock"),
                PageKind::Directory => f.write_str("Directory"),
                PageKind::Data => f.write_str("Data"),
                PageKind::FreeBitmap => f.write_str("FreeBitmap"),
            }
        }
    }

    impl fmt::Debug for CommitPhase {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                CommitPhase::WriteDataPages => f.write_str("WriteDataPages"),
                CommitPhase::SyncDataBarrier => f.write_str("SyncDataBarrier"),
                CommitPhase::WriteSuperblock => f.write_str("WriteSuperblock"),
                CommitPhase::SyncSuperblock => f.write_str("SyncSuperblock"),
                CommitPhase::TrimSuperseded => f.write_str("TrimSuperseded"),
                CommitPhase::Committed => f.write_str("Committed"),
            }
        }
    }

    impl fmt::Debug for StorageError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                StorageError::OutOfSpace => f.write_str("OutOfSpace"),
                StorageError::OutOfBounds => f.write_str("OutOfBounds"),
                StorageError::BatchFull => f.write_str("BatchFull"),
                StorageError::CorruptPage { lba, expected_lba, checksum_mismatch } => f
                    .debug_struct("CorruptPage")
                    .field("lba", lba)
                    .field("expected_lba", expected_lba)
                    .field("checksum_mismatch", checksum_mismatch)
                    .finish(),
                StorageError::TornWrite { lba } => {
                    f.debug_struct("TornWrite").field("lba", lba).finish()
                }
                StorageError::NoValidSuperblock => f.write_str("NoValidSuperblock"),
                StorageError::KeyNotFound => f.write_str("KeyNotFound"),
                StorageError::TableFull => f.write_str("TableFull"),
                StorageError::PayloadTooLarge { len, max } => {
                    f.debug_struct("PayloadTooLarge").field("len", len).field("max", max).finish()
                }
                StorageError::InvalidKeyLen { len, max } => {
                    f.debug_struct("InvalidKeyLen").field("len", len).field("max", max).finish()
                }
                StorageError::InvalidSlot { slot, slots } => {
                    f.debug_struct("InvalidSlot").field("slot", slot).field("slots", slots).finish()
                }
                StorageError::UnexpectedPageKind { lba, expected, found } => f
                    .debug_struct("UnexpectedPageKind")
                    .field("lba", lba)
                    .field("expected", expected)
                    .field("found", found)
                    .finish(),
                StorageError::ReadOnly => f.write_str("ReadOnly"),
                StorageError::IoError { lba, op, errno } => f
                    .debug_struct("IoError")
                    .field("lba", lba)
                    .field("op", op)
                    .field("errno", errno)
                    .finish(),
            }
        }
    }

    const ORACLE_KEYS: usize = 16;

    #[derive(Clone, Copy, PartialEq, Eq)]
    struct ShadowOracle {
        generation: u64,
        present: [bool; ORACLE_KEYS],
        vals: [[u8; 64]; ORACLE_KEYS],
        lens: [usize; ORACLE_KEYS],
    }

    impl ShadowOracle {
        const fn new(generation: u64) -> Self {
            Self {
                generation,
                present: [false; ORACLE_KEYS],
                vals: [[0u8; 64]; ORACLE_KEYS],
                lens: [0; ORACLE_KEYS],
            }
        }

        fn put(&mut self, key_id: usize, data: &[u8]) {
            self.present[key_id] = true;
            self.vals[key_id].fill(0);
            if let Some(dst) = self.vals[key_id].get_mut(..data.len()) {
                dst.copy_from_slice(data);
            }
            self.lens[key_id] = data.len();
        }

        fn delete(&mut self, key_id: usize) {
            self.present[key_id] = false;
            self.vals[key_id].fill(0);
            self.lens[key_id] = 0;
        }

        fn live_count(&self) -> u64 {
            let mut n = 0u64;
            for &p in &self.present {
                if p {
                    n += 1;
                }
            }
            n
        }

        fn matches_kv<const BLOCKS: usize, const UNSYNCED: usize>(
            &self,
            kv: &CowKv,
            vol: &SimBlockVol<BLOCKS, UNSYNCED>,
        ) -> Result<bool, StorageError> {
            if kv.generation() != self.generation {
                return Ok(false);
            }
            let live = self.live_count();
            if kv.live_disk_bytes() != (4 + live) * BLOCK_SIZE_U64 {
                return Ok(false);
            }
            if u64::try_from(kv.len()).unwrap_or(u64::MAX) != live {
                return Ok(false);
            }
            for key_id in 0..ORACLE_KEYS {
                let key = make_key(key_id);
                if self.present[key_id] {
                    let got = kv.get(vol, &key)?;
                    let expected = self.vals[key_id].get(..self.lens[key_id]).unwrap_or(&[]);
                    if got.as_slice() != expected {
                        return Ok(false);
                    }
                } else {
                    match kv.get(vol, &key) {
                        Err(StorageError::KeyNotFound) => {}
                        Ok(_) => return Ok(false),
                        Err(other) => return Err(other),
                    }
                }
            }
            Ok(true)
        }
    }

    fn make_key(id: usize) -> [u8; 4] {
        let id_u8 = u8::try_from(id).unwrap_or(0);
        [b'k', b'_', b'a' + (id_u8 / 10), b'0' + (id_u8 % 10)]
    }

    fn make_val(rng: &mut SplitMix64, out: &mut [u8; 64]) -> usize {
        let len_u64 = 1 + (rng.next_u64() % 48);
        let len = usize::try_from(len_u64).unwrap_or(1);
        for slot in out.get_mut(..len).unwrap_or(&mut []) {
            let b = u8::try_from(rng.next_u64() & 0xFF).unwrap_or(0);
            *slot = b;
        }
        len
    }

    fn stage_random_tx(
        rng: &mut SplitMix64,
        kv: &mut CowKv,
        oracle_next: &mut ShadowOracle,
    ) -> bool {
        let ops_u64 = 1 + (rng.next_u64() % 4);
        let ops = usize::try_from(ops_u64).unwrap_or(1);
        for _ in 0..ops {
            let key_id = usize::try_from(rng.next_u64() % u64::try_from(ORACLE_KEYS).unwrap_or(1))
                .unwrap_or(0);
            let key = make_key(key_id);
            let do_delete = (rng.next_u64() % 4) == 0 && oracle_next.present[key_id];
            if do_delete {
                if kv.delete(&key).is_ok() {
                    oracle_next.delete(key_id);
                }
            } else {
                let mut val_buf = [0u8; 64];
                let len = make_val(rng, &mut val_buf);
                let slice = val_buf.get(..len).unwrap_or(&[]);
                if kv.put(&key, slice).is_ok() {
                    oracle_next.put(key_id, slice);
                }
            }
        }
        kv.staged_len() > 0
    }

    #[test]
    fn cow_store_256_seed_crash_reorder_and_torn_write_dst() {
        let vol = BlockVol::<64>::grant_for_host();
        let mut total_dropped = 0usize;
        let mut total_torn = 0usize;
        let mut total_persisted = 0usize;
        let mut total_trimmed = 0u64;
        let mut mid_sb_rolled_back = 0usize;
        let mut mid_sb_committed = 0usize;

        for seed in 0u64..256 {
            let mut rng = SplitMix64::new(seed.wrapping_mul(0xD1B5_4A32_D192_ED03) ^ 0xA5A5_1337);
            let mut sim = SimBlockVol::<64, 24>::new();
            let mut kv = CowKv::format(vol, &mut sim).expect("format must succeed");
            let mut oracle = ShadowOracle::new(1);

            for tx in 0u64..8 {
                let oracle_prev = oracle;
                let mut oracle_next = oracle;
                if !stage_random_tx(&mut rng, &mut kv, &mut oracle_next) {
                    continue;
                }
                oracle_next.generation = oracle_prev.generation + 1;

                // Cycle through all 5 execution modes (4 crash phases + clean commit) so every
                // seed exercises mid-data-batch, pre-barrier, mid-superblock-write,
                // post-commit-pre-trim, and clean trim-reclamation commits.
                let mode = (seed + tx) % 5;
                let crash_seed = seed.wrapping_mul(1009).wrapping_add(tx.wrapping_mul(97)).wrapping_add(mode);

                match mode {
                    0 => {
                        // Clean full 5-phase commit (advances gen and exercises trim reclamation).
                        let receipt = kv.commit(vol, &mut sim).expect("clean commit must succeed");
                        assert_eq!(receipt.generation, oracle_next.generation);
                        oracle = oracle_next;
                        assert!(
                            oracle.matches_kv(&kv, &sim).expect("clean verify"),
                            "seed {seed} tx {tx}: clean commit diverged from oracle"
                        );
                    }
                    1 => {
                        // Crash Phase A: Mid-data-batch (submit only a partial prefix of Phase 1
                        // data writes, then sudden power loss).
                        let prepared = kv
                            .prepare_commit()
                            .expect("prepare_commit")
                            .expect("non-empty staged tx");
                        let batch_slice = prepared.data_batch().as_slice();
                        let prefix_u64 = 1 + (rng.next_u64() % u64::try_from(batch_slice.len()).unwrap_or(1));
                        let prefix = usize::try_from(prefix_u64).unwrap_or(1);
                        let pages = prepared.data_pages();
                        for op in batch_slice.get(..prefix).unwrap_or(&[]) {
                            if let super::IoOp::Write { lba, slot } = *op {
                                let page = &pages[usize::from(slot)];
                                sim.write_unsynced(lba, page).expect("partial write");
                            }
                        }
                        let cr = sim.crash(crash_seed);
                        total_dropped += cr.dropped;
                        total_torn += cr.torn;
                        total_persisted += cr.persisted;

                        kv = CowKv::recover(&sim).expect("recover after mid-data-batch crash");
                        assert!(
                            oracle_prev.matches_kv(&kv, &sim).expect("verify prev"),
                            "seed {seed} tx {tx}: mid-data-batch crash must recover exact gen"
                        );
                        oracle = oracle_prev;
                    }
                    2 => {
                        // Crash Phase B: Pre-barrier (full data/dir/bitmap batch written to
                        // volatile cache, NO sync() barrier yet, then power loss).
                        let mut prepared = kv
                            .prepare_commit()
                            .expect("prepare_commit")
                            .expect("non-empty staged tx");
                        let phase = kv
                            .step_commit_phase(&mut prepared, vol, &mut sim)
                            .expect("phase 1 write data");
                        assert_eq!(phase, CommitPhase::SyncDataBarrier);
                        let cr = sim.crash(crash_seed);
                        total_dropped += cr.dropped;
                        total_torn += cr.torn;
                        total_persisted += cr.persisted;

                        kv = CowKv::recover(&sim).expect("recover after pre-barrier crash");
                        assert!(
                            oracle_prev.matches_kv(&kv, &sim).expect("verify prev"),
                            "seed {seed} tx {tx}: pre-barrier crash must recover exact gen"
                        );
                        oracle = oracle_prev;
                    }
                    3 => {
                        // Crash Phase C: Mid-superblock-write (data/dir/bitmap synced on platter,
                        // alternating superblock staged in volatile buffer, crash before sync).
                        let mut prepared = kv
                            .prepare_commit()
                            .expect("prepare_commit")
                            .expect("non-empty staged tx");
                        assert_eq!(
                            kv.step_commit_phase(&mut prepared, vol, &mut sim).expect("p1"),
                            CommitPhase::SyncDataBarrier
                        );
                        assert_eq!(
                            kv.step_commit_phase(&mut prepared, vol, &mut sim).expect("p2"),
                            CommitPhase::WriteSuperblock
                        );
                        assert_eq!(
                            kv.step_commit_phase(&mut prepared, vol, &mut sim).expect("p3"),
                            CommitPhase::SyncSuperblock
                        );
                        let cr = sim.crash(crash_seed);
                        total_dropped += cr.dropped;
                        total_torn += cr.torn;
                        total_persisted += cr.persisted;

                        kv = CowKv::recover(&sim).expect("recover after mid-superblock crash");
                        let is_prev = oracle_prev.matches_kv(&kv, &sim).expect("verify prev");
                        let is_next = oracle_next.matches_kv(&kv, &sim).expect("verify next");
                        assert!(
                            is_prev ^ is_next,
                            "seed {seed} tx {tx}: mid-superblock crash must equal exact gen or gen+1"
                        );
                        if is_next {
                            oracle = oracle_next;
                            mid_sb_committed += 1;
                        } else {
                            oracle = oracle_prev;
                            mid_sb_rolled_back += 1;
                        }
                    }
                    _ => {
                        // Crash Phase D: Post-commit-pre-trim (superblock synced -> acknowledged!
                        // Crash before Phase 5 trim executes: MUST equal exact gen + 1!).
                        let mut prepared = kv
                            .prepare_commit()
                            .expect("prepare_commit")
                            .expect("non-empty staged tx");
                        assert_eq!(
                            kv.step_commit_phase(&mut prepared, vol, &mut sim).expect("p1"),
                            CommitPhase::SyncDataBarrier
                        );
                        assert_eq!(
                            kv.step_commit_phase(&mut prepared, vol, &mut sim).expect("p2"),
                            CommitPhase::WriteSuperblock
                        );
                        assert_eq!(
                            kv.step_commit_phase(&mut prepared, vol, &mut sim).expect("p3"),
                            CommitPhase::SyncSuperblock
                        );
                        assert_eq!(
                            kv.step_commit_phase(&mut prepared, vol, &mut sim).expect("p4"),
                            CommitPhase::TrimSuperseded
                        );
                        let cr = sim.crash(crash_seed);
                        total_dropped += cr.dropped;
                        total_torn += cr.torn;
                        total_persisted += cr.persisted;

                        kv = CowKv::recover(&sim).expect("recover after post-commit-pre-trim");
                        assert!(
                            oracle_next.matches_kv(&kv, &sim).expect("verify acknowledged"),
                            "seed {seed} tx {tx}: acknowledged commit must NEVER be lost"
                        );
                        oracle = oracle_next;
                    }
                }
            }
            total_trimmed += sim.trimmed_blocks();
        }

        // Proof that every fault class and both atomic outcomes actually fired across 256 seeds.
        assert!(total_dropped > 0, "DST must exercise dropped unsynced writes");
        assert!(total_torn > 0, "DST must exercise torn 4 KiB writes");
        assert!(total_persisted > 0, "DST must exercise reordered early persists");
        assert!(total_trimmed > 0, "DST must exercise trim reclamation of freed LBAs");
        assert!(mid_sb_rolled_back > 0, "mid-superblock crashes must exercise rollback to gen");
        assert!(mid_sb_committed > 0, "mid-superblock crashes must exercise commit to gen+1");
    }

    #[test]
    fn cow_store_planted_bug_missing_barrier_caught_by_dst() {
        let vol = BlockVol::<64>::grant_for_host();
        let mut caught_corrupt_or_torn = 0usize;

        for seed in 0u64..128 {
            let mut sim = SimBlockVol::<64, 24>::new();
            let mut kv =
                CowKv::format_with_plant(vol, &mut sim, CowPlant::SkipPreSuperblockBarrier)
                    .expect("format");
            let mut oracle_prev = ShadowOracle::new(1);
            let mut oracle_next = ShadowOracle::new(2);

            let key0 = make_key(0);
            let key1 = make_key(1);
            let val0 = b"planted-bug-value-zero";
            let val1 = b"planted-bug-value-one";
            kv.put(&key0, val0).expect("put 0");
            kv.put(&key1, val1).expect("put 1");
            oracle_next.put(0, val0);
            oracle_next.put(1, val1);

            let mut prepared = kv.prepare_commit().expect("prepare").expect("staged");
            // With `SkipPreSuperblockBarrier`, Phase 1 jumps straight to `WriteSuperblock`!
            assert_eq!(
                kv.step_commit_phase(&mut prepared, vol, &mut sim).expect("p1"),
                CommitPhase::WriteSuperblock
            );
            assert_eq!(
                kv.step_commit_phase(&mut prepared, vol, &mut sim).expect("p3"),
                CommitPhase::SyncSuperblock
            );

            // Both data/dir/bitmap pages AND the new superblock sit in `unsynced` concurrently!
            let _ = sim.crash(seed.wrapping_mul(31_337).wrapping_add(7));

            match CowKv::recover(&sim) {
                Err(StorageError::TornWrite { .. })
                | Err(StorageError::CorruptPage { .. })
                | Err(StorageError::UnexpectedPageKind { .. }) => {
                    caught_corrupt_or_torn += 1;
                }
                Err(other) => {
                    panic!("seed {seed}: unexpected recovery error: {other:?}");
                }
                Ok(recovered) => {
                    // Check full value readability (dangling value page is also caught!).
                    let prev_ok = oracle_prev.matches_kv(&recovered, &sim);
                    let next_ok = oracle_next.matches_kv(&recovered, &sim);
                    match (prev_ok, next_ok) {
                        (Err(_), _) | (_, Err(_)) => caught_corrupt_or_torn += 1,
                        (Ok(false), Ok(false)) => caught_corrupt_or_torn += 1,
                        _ => {}
                    }
                }
            }
        }

        assert!(
            caught_corrupt_or_torn > 0,
            "DST oracle MUST catch missing pre-superblock sync() barrier"
        );
    }

    #[test]
    fn checked_page_catches_bitflip_torn_write_and_misdirected_lba() {
        // 0-byte Copy capability + narrow IoBatchWriter bounds check.
        assert_eq!(size_of::<BlockVol>(), 0);
        let mut tiny_batch = IoBatch::<2>::new();
        {
            let mut w = tiny_batch.writer();
            assert!(w.push_read(Lba(0), 0).is_ok());
            assert!(w.push_write(Lba(2), 1).is_ok());
            assert_eq!(w.push_trim(Lba(3), 1), Err(BatchFull { capacity: 2 }));
            assert_eq!(w.pushed(), 2);
            assert_eq!(w.remaining(), 0);
        }

        // Unformatted volume fails loudly with NoValidSuperblock.
        let blank = SimBlockVol::<16, 8>::new();
        assert_eq!(CowBlockStore::recover(&blank).err(), Some(StorageError::NoValidSuperblock));

        let lba_a = Lba(5);
        let lba_b = Lba(6);
        let payload_v1 = b"alpha-generation-one-payload";
        let payload_v2 = b"beta-generation-two-payload-extended";
        let page_v1 =
            CheckedPage::encode(PageKind::Data, lba_a, 1, payload_v1).expect("encode v1");
        let page_v2 =
            CheckedPage::encode(PageKind::Data, lba_a, 2, payload_v2).expect("encode v2");

        // Sanity: valid page verifies once into VerifiedPage proof token.
        let verified = CheckedPage::verify(lba_a, &page_v1).expect("valid v1");
        assert_eq!(verified.kind(), PageKind::Data);
        assert_eq!(verified.lba(), lba_a);
        assert_eq!(verified.generation(), 1);
        assert_eq!(verified.payload(), payload_v1);

        // (a) Bit-flips across payload, header magic, header checksum, and LBA field.
        let mut sim = SimBlockVol::<16, 8>::new();
        sim.write_unsynced(lba_a, &page_v1).expect("write a");
        sim.write_unsynced(lba_b, &page_v2).expect("write b");
        sim.sync_platter().expect("sync");

        for &byte_idx in &[0usize, 4, 24, PAGE_HEADER_LEN, PAGE_HEADER_LEN + 10, 2048] {
            let mut flipped_sim = sim;
            flipped_sim.inject_bitflip(lba_a, byte_idx).expect("bitflip");
            let mut blk = Block4K::ZERO;
            flipped_sim.read_block(lba_a, &mut blk).expect("read");
            let err = CheckedPage::verify(lba_a, &blk).err();
            assert_eq!(
                err,
                Some(StorageError::CorruptPage {
                    lba: lba_a,
                    expected_lba: lba_a,
                    checksum_mismatch: true,
                }),
                "bitflip at byte {byte_idx} must fail with CorruptPage(checksum_mismatch: true)"
            );
        }

        // (b) Torn writes: partial prefix [1..4095] over empty block AND over prior generation.
        for &tear_len in &[1usize, 16, 20, 28, 32, 512, 2048, PAGE_TRAILER_OFFSET + 2, 4092] {
            // Over blank block:
            let mut torn_blank = Block4K::ZERO;
            torn_blank.0[..tear_len].copy_from_slice(&page_v2.0[..tear_len]);
            assert_eq!(
                CheckedPage::verify(lba_a, &torn_blank).err(),
                Some(StorageError::TornWrite { lba: lba_a }),
                "torn fresh write of {tear_len} bytes must fail with TornWrite"
            );
        }
        for &tear_len in &[20usize, 28, 64, 512, 2048, PAGE_TRAILER_OFFSET + 6, 4092] {
            // Over prior valid generation (v1 -> v2):
            let mut torn_overwrite = page_v1;
            torn_overwrite.0[..tear_len].copy_from_slice(&page_v2.0[..tear_len]);
            assert_eq!(
                CheckedPage::verify(lba_a, &torn_overwrite).err(),
                Some(StorageError::TornWrite { lba: lba_a }),
                "torn overwrite of {tear_len} bytes must fail with TornWrite"
            );
        }

        // (c) Misdirected write: valid page encoded for `lba_a` written onto `lba_b`.
        let mut misdirected_sim = sim;
        misdirected_sim.inject_misdirected_write(lba_a, lba_b).expect("misdirect");
        let mut dst_blk = Block4K::ZERO;
        misdirected_sim.read_block(lba_b, &mut dst_blk).expect("read dst");
        assert_eq!(
            CheckedPage::verify(lba_b, &dst_blk).err(),
            Some(StorageError::CorruptPage {
                lba: lba_a,
                expected_lba: lba_b,
                checksum_mismatch: false,
            })
        );

        // Oversized payload fails loudly with PayloadTooLarge.
        let huge = [0xABu8; BLOCK_SIZE];
        assert!(matches!(
            CheckedPage::encode(PageKind::Data, lba_a, 1, &huge),
            Err(StorageError::PayloadTooLarge { .. })
        ));
        let mut kv_tmp = CowKv::format(BlockVol::<16>::grant_for_host(), &mut sim).expect("fmt");
        let too_big_val = [0u8; MAX_KV_VAL_LEN + 1];
        assert!(matches!(
            kv_tmp.put(b"k", &too_big_val),
            Err(StorageError::PayloadTooLarge { .. })
        ));
    }

    #[test]
    fn cow_store_dirty_lba_delta_and_trim_accounting() {
        let vol = BlockVol::<48>::grant_for_host();
        let mut primary = SimBlockVol::<48, 24>::new();
        let mut replica = SimBlockVol::<48, 24>::new();

        let mut kv = CowKv::format(vol, &mut primary).expect("format primary");
        assert_eq!(kv.generation(), 1);
        assert_eq!(kv.live_disk_bytes(), 4 * BLOCK_SIZE_U64);

        // Commit 1: insert 4 keys.
        kv.put(b"alpha", b"v1-alpha").expect("put alpha");
        kv.put(b"beta", b"v1-beta").expect("put beta");
        kv.put(b"gamma", b"v1-gamma").expect("put gamma");
        kv.put(b"delta", b"v1-delta").expect("put delta");
        let r1 = kv.commit(vol, &mut primary).expect("commit 1");
        assert_eq!(r1.generation, 2);
        assert_eq!(r1.trimmed_blocks, 2); // old root dir + old free bitmap reclaimed
        assert_eq!(kv.live_disk_bytes(), 8 * BLOCK_SIZE_U64);

        // Full initial delta replication to replica.
        replicate_dirty(&kv, &primary, &mut replica);
        kv.clear_dirty_lbas();
        assert_eq!(kv.dirty_lbas().len(), 0);
        assert_eq!(kv.dirty_since_gen(), 2);

        // Commit 2: overwrite alpha, delete beta, insert epsilon.
        kv.put(b"alpha", b"v2-alpha-updated").expect("overwrite alpha");
        kv.delete(b"beta").expect("delete beta");
        kv.put(b"epsilon", b"v2-epsilon").expect("insert epsilon");
        let r2 = kv.commit(vol, &mut primary).expect("commit 2");
        assert_eq!(r2.generation, 3);
        // Superseded: old alpha + old beta + old root + old bitmap = 4 blocks trimmed!
        assert_eq!(r2.trimmed_blocks, 4);
        assert_eq!(kv.live_disk_bytes(), 8 * BLOCK_SIZE_U64); // 4 metadata + 4 keys

        // Commit 3: delete gamma, overwrite epsilon.
        kv.delete(b"gamma").expect("delete gamma");
        kv.put(b"epsilon", b"v3-epsilon-final").expect("overwrite epsilon");
        let r3 = kv.commit(vol, &mut primary).expect("commit 3");
        assert_eq!(r3.generation, 4);
        // Superseded: old gamma + old epsilon + old root + old bitmap = 4 blocks trimmed!
        assert_eq!(r3.trimmed_blocks, 4);
        assert_eq!(kv.live_disk_bytes(), 7 * BLOCK_SIZE_U64); // 4 metadata + 3 live keys
        assert_eq!(kv.trimmed_blocks_total(), 10);
        assert_eq!(primary.trimmed_blocks(), 10);

        // Incremental delta replication (ONLY `dirty_lbas` since gen 2!).
        assert!(!kv.dirty_lbas().is_empty());
        // Verify non-superblock LBAs precede superblock LBAs in dirty_lbas.
        let mut seen_superblock = false;
        for &lba in kv.dirty_lbas() {
            if lba.as_u64() < 2 {
                seen_superblock = true;
            } else {
                assert!(!seen_superblock, "data/meta dirty LBAs must precede superblock LBAs");
            }
        }
        replicate_dirty(&kv, &primary, &mut replica);

        // Boot fresh CowKv instances from BOTH primary and replica and compare bit-for-bit!
        let primary_rec = CowKv::recover(&primary).expect("recover primary");
        let replica_rec = CowKv::recover(&replica).expect("recover replica");

        assert_eq!(replica_rec.generation(), primary_rec.generation());
        assert_eq!(replica_rec.total_commits(), primary_rec.total_commits());
        assert_eq!(replica_rec.live_blocks(), primary_rec.live_blocks());
        assert_eq!(replica_rec.live_disk_bytes(), primary_rec.live_disk_bytes());
        assert_eq!(replica_rec.len(), 3);

        for &(k, expected) in &[
            (b"alpha".as_slice(), b"v2-alpha-updated".as_slice()),
            (b"delta".as_slice(), b"v1-delta".as_slice()),
            (b"epsilon".as_slice(), b"v3-epsilon-final".as_slice()),
        ] {
            let pv = primary_rec.get(&primary, k).expect("primary get");
            let rv = replica_rec.get(&replica, k).expect("replica get");
            assert_eq!(pv.as_slice(), expected);
            assert_eq!(rv.as_slice(), pv.as_slice());
        }
        for &deleted in &[b"beta".as_slice(), b"gamma".as_slice()] {
            assert_eq!(primary_rec.get(&primary, deleted).err(), Some(StorageError::KeyNotFound));
            assert_eq!(replica_rec.get(&replica, deleted).err(), Some(StorageError::KeyNotFound));
        }

        // Every live LBA on replica must be bit-for-bit identical to primary's platter.
        for lba_u64 in 2u64..48 {
            let lba = Lba(lba_u64);
            if primary_rec.store().is_lba_allocated(lba) {
                assert!(
                    replica.platter_block(lba).expect("replica blk")
                        == primary.platter_block(lba).expect("primary blk"),
                    "live LBA {lba_u64} must be bit-for-bit identical on replica"
                );
            }
        }
    }

    fn replicate_dirty<const BLOCKS: usize, const UNSYNCED: usize>(
        kv: &CowKv,
        primary: &SimBlockVol<BLOCKS, UNSYNCED>,
        replica: &mut SimBlockVol<BLOCKS, UNSYNCED>,
    ) {
        let mut buf = Block4K::ZERO;
        for &lba in kv.dirty_lbas() {
            primary.read_block(lba, &mut buf).expect("read dirty from primary");
            replica.write_unsynced(lba, &buf).expect("write dirty to replica");
        }
        replica.sync_platter().expect("sync replica");
    }

    #[test]
    fn block_io_driver_bridges_sim_block_io_to_cow_kv() {
        let sim_io = blaze_block::SimBlockIo::new_4k(
            blaze_block::Blocks(32),
            12345,
            std::alloc::System,
        )
        .expect("sim block io");
        let mut drv = super::BlockIoDriver::from_ext(sim_io);
        assert_eq!(drv.capacity_blocks(), 32);

        let vol = BlockVol::<32>::grant_for_host();
        let mut kv = CowKv::format(vol, &mut drv).expect("format over BlockIoDriver");
        kv.put(b"hello", b"block-io-bridge").expect("put");
        let receipt = kv.commit(vol, &mut drv).expect("commit");
        assert_eq!(receipt.generation, 2);

        let recovered = CowKv::recover(&drv).expect("recover over BlockIoDriver");
        let got = recovered.get(&drv, b"hello").expect("get");
        assert_eq!(got.as_slice(), b"block-io-bridge");
    }
}
