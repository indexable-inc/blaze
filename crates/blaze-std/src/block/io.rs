//! Sans-IO 4 KiB-page block storage seam (`BlockIo`) and planted-bug controls (`StoragePlant`).
//!
//! Designed in the TigerBeetle style: storage engines (`AlternatingSuperblock`, `RingWal`,
//! `AppendSlab`, and higher-level transactional stores such as `blaze-code-db`) speak ONLY
//! three synchronous 4 KiB-page operations (`read_blocks`, `write_blocks`, `sync_all`) over
//! [`Aligned`] / [`AlignedMut`] buffers.
//!
//! Drivers ([`super::SimBlockIo`], [`super::MappedFileIo`], Linux [`super::DirectIo`], and the
//! [`DeviceBlockIo`] adapter over [`super::Block`]) stay thin and hold zero storage logic.

#![blaze::sans_io]

use blaze_core::DirName;
use blaze_core::planted::{Planted, Plants};

use super::{
    Aligned, AlignedMut, Block, BlockError, BlockKind, BlockOp, BlockPlant, BlockSize, Blocks, Device, Durable, Lba,
    Range,
};
use crate::cx::Cx;

/// The page size of the [`BlockIo`] seam: 4,096 bytes ([`BlockSize::PAGE`]).
pub const PAGE_BYTES: usize = 4096;

/// One 4 KiB-aligned page buffer on the stack or inside a struct, zero-alloc and guaranteed
/// page-aligned in both address and length.
#[repr(C, align(4096))]
#[derive(Clone)]
pub struct PageBuf {
    bytes: [u8; PAGE_BYTES],
}

impl PageBuf {
    /// A zero-filled 4 KiB page buffer.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn zeroed() -> Self {
        Self { bytes: [0u8; PAGE_BYTES] }
    }

    /// Borrow the raw 4,096-byte slice.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn as_slice(&self) -> &[u8] {
        &self.bytes
    }

    /// Mutably borrow the raw 4,096-byte slice.
    #[inline]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        &mut self.bytes
    }

    /// Zero all 4,096 bytes in place.
    #[inline]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub fn clear(&mut self) {
        self.bytes.fill(0);
    }

    /// View as an infallible 4 KiB [`Aligned`] buffer (guaranteed by `#[repr(C, align(4096))]`).
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn as_aligned(&self) -> Aligned<'_> {
        Aligned { bytes: &self.bytes, size: BlockSize::PAGE }
    }

    /// View as an infallible 4 KiB [`AlignedMut`] buffer (guaranteed by `#[repr(C, align(4096))]`).
    #[inline]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub fn as_aligned_mut(&mut self) -> AlignedMut<'_> {
        AlignedMut { bytes: &mut self.bytes, size: BlockSize::PAGE }
    }
}

/// 4 KiB-page sans-IO block IO seam (TigerBeetle style).
///
/// Offsets ([`Lba`], in 4 KiB pages) and buffer lengths are whole multiples of
/// [`BlockSize::PAGE`] (4,096 bytes), enforced by [`Aligned`] / [`AlignedMut`].
pub trait BlockIo {
    /// Read whole 4 KiB-aligned blocks starting at page `at` into `into` (exact length).
    fn read_blocks(&mut self, at: Lba, into: AlignedMut<'_>) -> Result<(), BlockError>;

    /// Write whole 4 KiB-aligned blocks starting at page `at` from `from`.
    ///
    /// Written bytes may remain in a volatile write cache (and be torn across 512-byte sectors on
    /// power loss) until [`BlockIo::sync_all`] returns `Ok(())`.
    fn write_blocks(&mut self, at: Lba, from: Aligned<'_>) -> Result<(), BlockError>;

    /// Durability barrier + flush: every completed [`BlockIo::write_blocks`] before this call is
    /// durable on power loss once this returns `Ok(())`.
    fn sync_all(&mut self) -> Result<(), BlockError>;
}

/// Optional device geometry and zero-copy read-mapping extension for [`BlockIo`].
pub trait BlockIoExt: BlockIo {
    /// Total addressable 4 KiB pages on the backing file or device.
    fn total_blocks(&self) -> Blocks;

    /// Zero-copy read-only byte slice from a memory-mapped backing window, if available.
    ///
    /// Drivers such as [`super::MappedFileIo`] return `Some` when `byte_offset..byte_offset+len`
    /// lies inside the active read-only mapping; direct/simulated drivers return `None` so
    /// callers read through [`BlockIo::read_blocks`] into a task [`blaze_mem::Frame`].
    fn mapped_slice(&self, byte_offset: u64, len: usize) -> Option<&[u8]> {
        let _ = (byte_offset, len);
        None
    }
}

/// Planted-bug controls for the `bstd::block` storage engine DST (`storage_tests.rs`, Rule 43).
///
/// Each non-`None` variant disables exactly one crash-safety invariant so the DST oracle proves
/// it catches every safeguard's removal.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoragePlant {
    /// Production behavior: all invariants enforced.
    None,
    /// Omit the pre-flip `sync_all()` barrier before writing the alternating superblock:
    /// a crash can persist the new superblock before the WAL/slab data it references is durable.
    SkipPreFlipSync,
    /// Overwrite BOTH alternating superblock slots (`LBA 0` and `LBA 1`) in one commit step:
    /// a power cut with 512-byte torn sectors can corrupt both slots and leave `BlockKind::NoHead`.
    BothSlotsInOneStep,
    /// Skip CRC-32 verification when replaying ring WAL records: a torn 512-byte tail sector
    /// whose header landed is accepted with corrupted payload bytes.
    SkipWalCrc,
    /// Skip BLAKE3 digest verification when opening the alternating superblock: a 512-byte torn
    /// superblock write whose first sector (magic + generation) landed is accepted with stale or
    /// zeroed payload sectors.
    TornSuperblockWrite,
}

impl Plants for StoragePlant {}

/// Constructs a typed [`BlockError`] for sans-IO storage core layers without a host device path.
#[inline]
pub(crate) fn core_error(op: BlockOp, range: Option<Range>, kind: BlockKind) -> BlockError {
    BlockError { device: DirName::Root, range, op, kind }
}

/// Validates that a buffer's block size is a multiple of 4 KiB (`BlockSize::PAGE`).
#[inline]
pub(crate) fn check_page_buffer(
    device: &DirName,
    op: BlockOp,
    at: Lba,
    size: BlockSize,
    byte_len: usize,
) -> Result<Blocks, BlockError> {
    let blocks = Blocks((byte_len as u64) / (PAGE_BYTES as u64));
    let range = Some(Range { at, len: blocks });
    if !BlockSize::PAGE.divides(size) || byte_len == 0 || !byte_len.is_multiple_of(PAGE_BYTES) {
        return Err(BlockError {
            // clone: error path only, refcounted DirName.
            device: device.clone(),
            range,
            op,
            kind: BlockKind::OtherBlock { buffer: size, logical: BlockSize::PAGE },
        });
    }
    Ok(blocks)
}

/// Bridge adapter exposing any existing D182 [`Block<D, P>`] grant + [`Cx`] as a 4 KiB
/// [`BlockIo`] + [`BlockIoExt`].
pub struct DeviceBlockIo<'a, D: Device, P: Planted<BlockPlant>> {
    block: &'a mut Block<D, P>,
    cx: &'a Cx,
    logical_per_page: u64,
    total_pages: Blocks,
}

impl<'a, D: Device, P: Planted<BlockPlant>> DeviceBlockIo<'a, D, P> {
    /// Wrap `block` for 4 KiB-page IO. Fails if the device's logical block does not divide
    /// 4,096 bytes.
    pub fn new(block: &'a mut Block<D, P>, cx: &'a Cx) -> Result<Self, BlockError> {
        let facts = block.facts();
        if !facts.logical.divides(BlockSize::PAGE) {
            let device = DirName::Named(block.device_mut().name().clone());
            return Err(BlockError {
                device,
                range: None,
                op: BlockOp::Open,
                kind: BlockKind::OtherBlock { buffer: BlockSize::PAGE, logical: facts.logical },
            });
        }
        let logical_per_page = BlockSize::PAGE.bytes() / facts.logical.bytes();
        let total_pages = Blocks(facts.size.0 / logical_per_page);
        Ok(Self { block, cx, logical_per_page, total_pages })
    }

    fn device_lba(&self, page_lba: Lba, op: BlockOp, len: Blocks) -> Result<Lba, BlockError> {
        page_lba.0.checked_mul(self.logical_per_page).map(Lba).ok_or_else(|| {
            core_error(op, Some(Range { at: page_lba, len }), BlockKind::Past { size: self.total_pages })
        })
    }
}

impl<D: Device, P: Planted<BlockPlant>> BlockIo for DeviceBlockIo<'_, D, P> {
    fn read_blocks(&mut self, at: Lba, into: AlignedMut<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&DirName::Root, BlockOp::Read, at, into.size(), into.bytes().len())?;
        let dev_lba = self.device_lba(at, BlockOp::Read, pages)?;
        self.block.read(self.cx, dev_lba, into)
    }

    fn write_blocks(&mut self, at: Lba, from: Aligned<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&DirName::Root, BlockOp::Write, at, from.size(), from.bytes().len())?;
        let dev_lba = self.device_lba(at, BlockOp::Write, pages)?;
        self.block.write(self.cx, dev_lba, from, Durable::No)
    }

    fn sync_all(&mut self) -> Result<(), BlockError> {
        self.block.flush(self.cx)
    }
}

impl<D: Device, P: Planted<BlockPlant>> BlockIoExt for DeviceBlockIo<'_, D, P> {
    fn total_blocks(&self) -> Blocks {
        self.total_pages
    }
}
