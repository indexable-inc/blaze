//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]` Copy-on-Write block
//! filesystem (`BlockFs<D: BlockDriver>`) over any 4 KiB [`crate::storage::BlockDriver`].
//!
//! Implements [`crate::vfs::ReadOnlyFileSystem`] and [`crate::vfs::FileSystem`] directly, so
//! application code and VFS combinators ([`crate::vfs::SubtreeFs`], [`crate::vfs::OverlayFs`],
//! [`crate::vfs::ReadOnlyFs`]) run identically over raw `BlockDriver`s (`DirectIo`,
//! `MappedFileIo`, `SimBlockVol`, bare-metal NVMe) AND time-traveling snapshots
//! (`TimeTravelVolume::open_at(snap)` via [`BlockFs::open_read_only`]).
//!
//! # Power-Loss-Safe On-Disk Layout (`BZFS01\0\0`)
//! - **LBA 0 & LBA 1 (Dual-Slot Alternating Superblocks):** slot `(txg & 1)` stores magic
//!   `BZFS01\0\0`, `txg`, `inode_table_root_pba`, `free_bitmap_pba`, `next_ino`, `total_blocks`,
//!   `used_blocks`, self-identifying `slot_lba`, a full 256-bit domain-separated BLAKE3 checksum,
//!   and an end-of-block `(trailer_txg, trailer_checksum)` mirror catching torn writes `[1..4095]`.
//! - **2-Phase Strict-Barrier CoW Commit:** Every mutation allocates fresh blocks strictly from
//!   the committed `txg` free bitmap -> batch writes all new data/dir/indirect/inode/bitmap blocks
//!   -> issues mandatory `sync()` durability barrier -> writes alternating superblock -> issues
//!   post-superblock `sync()` -> reclaims superseded blocks via `trim()`.
//! - **Inode Table & Extents:** Fixed 160-byte `Inode`s (`25` per 4 KiB leaf, `500` leaves in
//!   root = `12,500` inodes) with 12 direct pointers + single indirect (`500` blocks) + double
//!   indirect (`250,000` blocks -> ~1 GB max file size) + zero-cost sparse holes (`pba == 0`).
//! - **Sorted Directory Streams:** Directories store an offset-indexed sorted table of
//!   `(name_bytes -> InodeId)` entries giving O(log N) binary-search lookup and single-commit
//!   atomic POSIX `rename`.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use blaze_int::Int as _;

use crate::digest::{BLAKE3_LEN, Blake3};
use crate::storage::{
    BLOCK_SIZE, Block4K, BlockDriver, BlockVol, DEFAULT_VOLUME_BLOCKS, IoBatch, Lba, StorageError,
};
use crate::vfs::{
    DirEntry, FileKind, FileMeta, FileSystem, FsError, MAX_NAME_LEN, ReadOnlyFileSystem, VfsPath,
};

// ============================================================================
// On-Disk Format Constants (`BZFS01\0\0`)
// ============================================================================

/// 8-byte on-disk superblock magic (`"BZFS01\0\0"`).
pub const SUPERBLOCK_MAGIC: [u8; 8] = *b"BZFS01\0\0";

/// Current on-disk filesystem format version.
pub const SUPERBLOCK_VERSION: u32 = 1;

/// 4-byte little-endian metadata/data block magic (`"BZFM"`).
pub const BLOCK_MAGIC: u32 = 0x425A_464D;

/// Alternating superblock slot A (LBA 0).
pub const SUPERBLOCK_SLOT_A: Lba = Lba(0);

/// Alternating superblock slot B (LBA 1).
pub const SUPERBLOCK_SLOT_B: Lba = Lba(1);

/// First LBA available for filesystem metadata and file data (LBA 2).
pub const FIRST_DATA_LBA: u64 = 2;

/// Minimum volume size in 4 KiB blocks required to format a [`BlockFs`] (ensures headroom for
/// CoW file creation, metadata updates, and deletion).
pub const MIN_VOLUME_BLOCKS: u64 = 16;

/// Root directory inode ID (always `InodeId(1)`).
pub const ROOT_INODE_ID: InodeId = InodeId(1);

/// Header length in bytes for every checksummed 4 KiB metadata/data block.
pub const BLOCK_HEADER_LEN: usize = 64;

/// End-of-block checksum mirror length in bytes (`4064..4096`).
pub const BLOCK_TRAILER_LEN: usize = 32;

/// Byte offset where the end-of-block checksum mirror begins.
pub const BLOCK_TRAILER_OFFSET: usize = BLOCK_SIZE - BLOCK_TRAILER_LEN;

/// Usable payload bytes inside every checksummed 4 KiB block (`4000` bytes).
pub const BLOCK_PAYLOAD_LEN: usize = BLOCK_SIZE - BLOCK_HEADER_LEN - BLOCK_TRAILER_LEN;

/// Usable payload bytes per block as `u64`.
pub const BLOCK_PAYLOAD_U64: u64 = 4000;

/// Number of `u64` words in the 4 KiB free-bitmap block (`500 * 64 = 32,000` blocks = 125 MiB).
pub const BITMAP_WORDS: usize = BLOCK_PAYLOAD_LEN / 8;

/// Maximum volume capacity tracked by the single-block CoW free bitmap (`32,000` blocks).
pub const MAX_VOLUME_BLOCKS: u64 = 32_000;

/// Number of direct block pointers embedded in every on-disk `Inode`.
pub const DIRECT_PTRS: usize = 12;

/// Number of `u64` block pointers stored in one single- or double-indirect block (`500`).
pub const INDIRECT_PTRS: usize = BLOCK_PAYLOAD_LEN / 8;

/// Maximum logical blocks addressable by one file (`12 + 500 + 500*500 = 250,512`).
pub const MAX_FILE_BLOCKS: u64 = 12 + 500 + 500 * 500;

/// Maximum file size in bytes (`250,512 * 4000 = 1,002,048,000` bytes).
pub const MAX_FILE_BYTES: u64 = MAX_FILE_BLOCKS * BLOCK_PAYLOAD_U64;

/// Fixed serialized size of one on-disk `Inode` in bytes (`160` bytes).
pub const INODE_WIRE_LEN: usize = 160;

/// Number of `Inode` slots packed into one `InodeLeaf` block (`25` inodes, zero slack).
pub const INODES_PER_LEAF: usize = BLOCK_PAYLOAD_LEN / INODE_WIRE_LEN;

/// Number of `InodeLeaf` pointers in the `InodeRoot` block (`500` leaves).
pub const INODE_ROOT_LEAVES: usize = BLOCK_PAYLOAD_LEN / 8;

/// Maximum valid inode ID exclusive (`500 * 25 = 12,500`; `0` is empty, `1` is root).
pub const MAX_INODE_ID: u64 = 12_500;

/// Maximum serialized size of a single directory stream (`16 MiB`).
const MAX_DIR_STREAM_BYTES: u64 = 16 * 1024 * 1024;

const SUPERBLOCK_TRAILER_TXG_OFF: usize = 4056;
const SUPERBLOCK_TRAILER_CSUM_OFF: usize = 4064;
const TX_IO_BATCH_CAP: usize = 16;

const SB_HASH_DOMAIN: &[u8; 32] = b"bstd.block_fs.superblock.v1\0\0\0\0\0";
const BLK_HASH_DOMAIN: &[u8; 32] = b"bstd.block_fs.block.v1\0\0\0\0\0\0\0\0\0\0";

const _: () = {
    assert!(BLOCK_SIZE == 4096);
    assert!(BLOCK_HEADER_LEN + BLOCK_PAYLOAD_LEN + BLOCK_TRAILER_LEN == BLOCK_SIZE);
    assert!(BLOCK_TRAILER_OFFSET == 4064);
    assert!(INODES_PER_LEAF * INODE_WIRE_LEN == BLOCK_PAYLOAD_LEN);
    assert!(INDIRECT_PTRS * 8 == BLOCK_PAYLOAD_LEN);
    assert!(BITMAP_WORDS * 8 == BLOCK_PAYLOAD_LEN);
    assert!(BITMAP_WORDS * 64 == 32_000);
    assert!(INODE_ROOT_LEAVES * INODES_PER_LEAF == 12_500);
    assert!(SUPERBLOCK_TRAILER_CSUM_OFF + BLAKE3_LEN == BLOCK_SIZE);
};

// ============================================================================
// Core Public Types (`InodeId`, `InodeKind`, `Superblock`, `BlockFsPlant`)
// ============================================================================

/// Stable inode identifier (`InodeId(1)` is always the root directory; `0` is unused).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct InodeId(pub u64);

/// Kind of an on-disk `Inode`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum InodeKind {
    File,
    Dir,
}

impl InodeKind {
    #[inline]
    const fn to_u8(self) -> u8 {
        match self {
            InodeKind::File => 1,
            InodeKind::Dir => 2,
        }
    }

    #[inline]
    const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(InodeKind::File),
            2 => Some(InodeKind::Dir),
            _ => None,
        }
    }

    #[inline]
    const fn to_file_kind(self) -> FileKind {
        match self {
            InodeKind::File => FileKind::File,
            InodeKind::Dir => FileKind::Dir,
        }
    }
}

/// On-disk alternating superblock (`BZFS01\0\0`), stored at LBA 0 and LBA 1.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Superblock {
    pub txg: u64,
    pub inode_table_root_pba: Lba,
    pub free_bitmap_pba: Lba,
    pub next_ino: u64,
    pub total_blocks: u64,
    pub used_blocks: u64,
    pub root_ino: InodeId,
}

impl fmt::Debug for Superblock {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Superblock")
            .field("txg", &self.txg)
            .field("inode_table_root_pba", &self.inode_table_root_pba.as_u64())
            .field("free_bitmap_pba", &self.free_bitmap_pba.as_u64())
            .field("next_ino", &self.next_ino)
            .field("total_blocks", &self.total_blocks)
            .field("used_blocks", &self.used_blocks)
            .field("root_ino", &self.root_ino)
            .finish()
    }
}

/// Rule-43 planted-bug seam proving the crash-recovery DST oracle catches barrier violations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BlockFsPlant {
    /// Production behavior: enforces `sync()` barrier before flipping the alternating superblock.
    None,
    /// Planted bug: skips the pre-superblock `sync()` barrier, letting volatile write reordering
    /// persist the new superblock before its referenced metadata/data blocks hit the platter.
    SkipPreSuperblockSync,
}

/// Integrity and block-accounting summary returned by [`BlockFs::audit_invariants`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BlockFsAudit {
    pub txg: u64,
    pub used_blocks: u64,
    pub total_blocks: u64,
    pub file_count: u64,
    pub dir_count: u64,
    pub verified_blocks: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BlockKind {
    InodeRoot,
    InodeLeaf,
    FreeBitmap,
    Indirect,
    DoubleIndirect,
    DirBlock,
    DataBlock,
}

impl BlockKind {
    #[inline]
    const fn to_u8(self) -> u8 {
        match self {
            BlockKind::InodeRoot => 1,
            BlockKind::InodeLeaf => 2,
            BlockKind::FreeBitmap => 3,
            BlockKind::Indirect => 4,
            BlockKind::DoubleIndirect => 5,
            BlockKind::DirBlock => 6,
            BlockKind::DataBlock => 7,
        }
    }

    #[inline]
    const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(BlockKind::InodeRoot),
            2 => Some(BlockKind::InodeLeaf),
            3 => Some(BlockKind::FreeBitmap),
            4 => Some(BlockKind::Indirect),
            5 => Some(BlockKind::DoubleIndirect),
            6 => Some(BlockKind::DirBlock),
            7 => Some(BlockKind::DataBlock),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Inode {
    id: InodeId,
    kind: InodeKind,
    size_bytes: u64,
    created_ns: u64,
    modified_ns: u64,
    generation: u64,
    direct: [u64; DIRECT_PTRS],
    indirect: u64,
    double_indirect: u64,
}

impl Inode {
    const EMPTY: Self = Self {
        id: InodeId(0),
        kind: InodeKind::File,
        size_bytes: 0,
        created_ns: 0,
        modified_ns: 0,
        generation: 0,
        direct: [0; DIRECT_PTRS],
        indirect: 0,
        double_indirect: 0,
    };

    #[inline]
    const fn is_empty(&self) -> bool {
        self.id.0 == 0
    }

    fn encode(&self, dst: &mut [u8]) {
        dst.fill(0);
        write_u64_le(dst, 0, self.id.0);
        if let Some(slot) = dst.get_mut(8) {
            *slot = if self.is_empty() { 0 } else { self.kind.to_u8() };
        }
        write_u64_le(dst, 16, self.size_bytes);
        write_u64_le(dst, 24, self.created_ns);
        write_u64_le(dst, 32, self.modified_ns);
        write_u64_le(dst, 40, self.generation);
        for (i, &pba) in self.direct.iter().enumerate() {
            write_u64_le(dst, 48 + i * 8, pba);
        }
        write_u64_le(dst, 144, self.indirect);
        write_u64_le(dst, 152, self.double_indirect);
    }

    fn decode(src: &[u8]) -> Result<Self, FsError> {
        if src.len() < INODE_WIRE_LEN {
            return Err(FsError::Corrupt("truncated inode record"));
        }
        let id = InodeId(read_u64_le(src, 0).ok_or(FsError::Corrupt("inode id"))?);
        if id.0 == 0 {
            return Ok(Self::EMPTY);
        }
        let kind_raw = *src.get(8).ok_or(FsError::Corrupt("inode kind"))?;
        let kind = InodeKind::from_u8(kind_raw).ok_or(FsError::Corrupt("invalid inode kind"))?;
        let size_bytes = read_u64_le(src, 16).ok_or(FsError::Corrupt("inode size"))?;
        let max_size = match kind {
            InodeKind::File => MAX_FILE_BYTES,
            InodeKind::Dir => MAX_DIR_STREAM_BYTES,
        };
        if size_bytes > max_size {
            return Err(FsError::Corrupt("inode size exceeds maximum"));
        }
        let created_ns = read_u64_le(src, 24).ok_or(FsError::Corrupt("inode created"))?;
        let modified_ns = read_u64_le(src, 32).ok_or(FsError::Corrupt("inode modified"))?;
        let generation = read_u64_le(src, 40).ok_or(FsError::Corrupt("inode generation"))?;
        let mut direct = [0u64; DIRECT_PTRS];
        for (i, slot) in direct.iter_mut().enumerate() {
            *slot = read_u64_le(src, 48 + i * 8).ok_or(FsError::Corrupt("inode direct ptr"))?;
        }
        let indirect = read_u64_le(src, 144).ok_or(FsError::Corrupt("inode indirect ptr"))?;
        let double_indirect =
            read_u64_le(src, 152).ok_or(FsError::Corrupt("inode double indirect ptr"))?;
        Ok(Self {
            id,
            kind,
            size_bytes,
            created_ns,
            modified_ns,
            generation,
            direct,
            indirect,
            double_indirect,
        })
    }
}

// ============================================================================
// Block & Superblock Encoding / Verification (256-bit BLAKE3 + Tear Mirrors)
// ============================================================================

fn compute_superblock_checksum(raw: &[u8; BLOCK_SIZE]) -> [u8; BLAKE3_LEN] {
    let mut h = Blake3::new();
    h.update(SB_HASH_DOMAIN);
    if let Some(head) = raw.get(0..80) {
        h.update(head);
    }
    if let Some(mid) = raw.get(112..SUPERBLOCK_TRAILER_TXG_OFF) {
        h.update(mid);
    }
    h.finalize()
}

fn encode_superblock(sb: &Superblock, slot_lba: Lba) -> Block4K {
    let mut blk = Block4K::ZERO;
    let raw = blk.as_bytes_mut();
    if let Some(m) = raw.get_mut(0..8) {
        m.copy_from_slice(&SUPERBLOCK_MAGIC);
    }
    write_u32_le(raw, 8, SUPERBLOCK_VERSION);
    write_u32_le(raw, 12, 0);
    write_u64_le(raw, 16, sb.txg);
    write_u64_le(raw, 24, sb.inode_table_root_pba.as_u64());
    write_u64_le(raw, 32, sb.free_bitmap_pba.as_u64());
    write_u64_le(raw, 40, sb.next_ino);
    write_u64_le(raw, 48, sb.total_blocks);
    write_u64_le(raw, 56, sb.used_blocks);
    write_u64_le(raw, 64, sb.root_ino.0);
    write_u64_le(raw, 72, slot_lba.as_u64());

    let csum = compute_superblock_checksum(raw);
    if let Some(dst) = raw.get_mut(80..112) {
        dst.copy_from_slice(&csum);
    }
    write_u64_le(raw, SUPERBLOCK_TRAILER_TXG_OFF, sb.txg);
    if let Some(dst) = raw.get_mut(SUPERBLOCK_TRAILER_CSUM_OFF..BLOCK_SIZE) {
        dst.copy_from_slice(&csum);
    }
    blk
}

fn verify_superblock(expected_slot: Lba, blk: &Block4K) -> Result<Superblock, FsError> {
    let raw = blk.as_bytes();
    if raw.get(0..8) != Some(SUPERBLOCK_MAGIC.as_slice()) {
        return Err(FsError::Corrupt("invalid superblock magic"));
    }
    let version = read_u32_le(raw, 8).ok_or(FsError::Corrupt("superblock version"))?;
    if version != SUPERBLOCK_VERSION {
        return Err(FsError::Corrupt("unsupported superblock version"));
    }
    let txg = read_u64_le(raw, 16).ok_or(FsError::Corrupt("superblock txg"))?;
    let trailer_txg = read_u64_le(raw, SUPERBLOCK_TRAILER_TXG_OFF)
        .ok_or(FsError::Corrupt("superblock trailer txg"))?;
    if txg == 0 || txg != trailer_txg {
        return Err(FsError::Corrupt("torn superblock txg"));
    }
    let header_csum = raw.get(80..112).ok_or(FsError::Corrupt("superblock header checksum"))?;
    let trailer_csum = raw
        .get(SUPERBLOCK_TRAILER_CSUM_OFF..BLOCK_SIZE)
        .ok_or(FsError::Corrupt("superblock trailer checksum"))?;
    if header_csum != trailer_csum {
        return Err(FsError::Corrupt("torn superblock checksum mirror"));
    }
    let actual_csum = compute_superblock_checksum(raw);
    if header_csum != actual_csum.as_slice() {
        return Err(FsError::Corrupt("superblock BLAKE3 checksum mismatch"));
    }
    let slot_lba = Lba(read_u64_le(raw, 72).ok_or(FsError::Corrupt("superblock slot lba"))?);
    if slot_lba != expected_slot {
        return Err(FsError::Corrupt("misdirected superblock slot"));
    }
    if Lba(txg & 1) != expected_slot {
        return Err(FsError::Corrupt("superblock txg parity mismatch"));
    }
    let inode_table_root_pba =
        Lba(read_u64_le(raw, 24).ok_or(FsError::Corrupt("inode_table_root_pba"))?);
    let free_bitmap_pba = Lba(read_u64_le(raw, 32).ok_or(FsError::Corrupt("free_bitmap_pba"))?);
    let next_ino = read_u64_le(raw, 40).ok_or(FsError::Corrupt("next_ino"))?;
    let total_blocks = read_u64_le(raw, 48).ok_or(FsError::Corrupt("total_blocks"))?;
    let used_blocks = read_u64_le(raw, 56).ok_or(FsError::Corrupt("used_blocks"))?;
    let root_ino = InodeId(read_u64_le(raw, 64).ok_or(FsError::Corrupt("root_ino"))?);

    if total_blocks < MIN_VOLUME_BLOCKS || total_blocks > MAX_VOLUME_BLOCKS {
        return Err(FsError::Corrupt("superblock total_blocks out of range"));
    }
    if used_blocks > total_blocks || root_ino != ROOT_INODE_ID || next_ino < 2 {
        return Err(FsError::Corrupt("superblock invariant violated"));
    }
    if inode_table_root_pba.as_u64() < FIRST_DATA_LBA
        || inode_table_root_pba.as_u64() >= total_blocks
        || free_bitmap_pba.as_u64() < FIRST_DATA_LBA
        || free_bitmap_pba.as_u64() >= total_blocks
    {
        return Err(FsError::Corrupt("superblock root PBA out of bounds"));
    }

    Ok(Superblock {
        txg,
        inode_table_root_pba,
        free_bitmap_pba,
        next_ino,
        total_blocks,
        used_blocks,
        root_ino,
    })
}

fn compute_block_checksum(raw: &[u8; BLOCK_SIZE]) -> [u8; BLAKE3_LEN] {
    let mut h = Blake3::new();
    h.update(BLK_HASH_DOMAIN);
    if let Some(head) = raw.get(0..32) {
        h.update(head);
    }
    if let Some(body) = raw.get(BLOCK_HEADER_LEN..BLOCK_TRAILER_OFFSET) {
        h.update(body);
    }
    h.finalize()
}

fn encode_block(kind: BlockKind, lba: Lba, txg: u64, payload: &[u8]) -> Result<Block4K, FsError> {
    if payload.len() > BLOCK_PAYLOAD_LEN {
        return Err(FsError::Corrupt("block payload exceeds 4000 bytes"));
    }
    let mut blk = Block4K::ZERO;
    let raw = blk.as_bytes_mut();
    write_u32_le(raw, 0, BLOCK_MAGIC);
    if let Some(slot) = raw.get_mut(4) {
        *slot = kind.to_u8();
    }
    write_u64_le(raw, 8, lba.as_u64());
    write_u64_le(raw, 16, txg);
    write_u64_le(raw, 24, payload.len().widen_to::<u64>());
    if let Some(dst) = raw.get_mut(BLOCK_HEADER_LEN..BLOCK_HEADER_LEN + payload.len()) {
        dst.copy_from_slice(payload);
    }
    let csum = compute_block_checksum(raw);
    if let Some(dst) = raw.get_mut(32..64) {
        dst.copy_from_slice(&csum);
    }
    if let Some(dst) = raw.get_mut(BLOCK_TRAILER_OFFSET..BLOCK_SIZE) {
        dst.copy_from_slice(&csum);
    }
    Ok(blk)
}

fn verify_block(
    expected_lba: Lba,
    expected_kind: BlockKind,
    blk: &Block4K,
) -> Result<&[u8], FsError> {
    let raw = blk.as_bytes();
    let magic = read_u32_le(raw, 0).ok_or(FsError::Corrupt("block magic"))?;
    if magic != BLOCK_MAGIC {
        return Err(FsError::Corrupt("invalid block magic"));
    }
    let header_csum = raw.get(32..64).ok_or(FsError::Corrupt("block header checksum"))?;
    let trailer_csum =
        raw.get(BLOCK_TRAILER_OFFSET..BLOCK_SIZE).ok_or(FsError::Corrupt("block trailer"))?;
    if header_csum != trailer_csum {
        return Err(FsError::Corrupt("torn block checksum mirror"));
    }
    let actual_csum = compute_block_checksum(raw);
    if header_csum != actual_csum.as_slice() {
        return Err(FsError::Corrupt("block BLAKE3 checksum mismatch"));
    }
    let lba = Lba(read_u64_le(raw, 8).ok_or(FsError::Corrupt("block lba"))?);
    if lba != expected_lba {
        return Err(FsError::Corrupt("misdirected block LBA"));
    }
    let kind_raw = *raw.get(4).ok_or(FsError::Corrupt("block kind"))?;
    let kind = BlockKind::from_u8(kind_raw).ok_or(FsError::Corrupt("unknown block kind"))?;
    if kind != expected_kind {
        return Err(FsError::Corrupt("unexpected block kind"));
    }
    let payload_len_u64 = read_u64_le(raw, 24).ok_or(FsError::Corrupt("block payload len"))?;
    let payload_len =
        usize::try_from(payload_len_u64).map_err(|_| FsError::Corrupt("block payload overflow"))?;
    if payload_len > BLOCK_PAYLOAD_LEN {
        return Err(FsError::Corrupt("block payload length out of bounds"));
    }
    raw.get(BLOCK_HEADER_LEN..BLOCK_HEADER_LEN + payload_len)
        .ok_or(FsError::Corrupt("block payload slice out of bounds"))
}

// ============================================================================
// Payload Codecs (FreeBitmap, InodeRoot, InodeLeaf, Indirect, Sorted Dir)
// ============================================================================

fn encode_u64_table<const N: usize>(table: &[u64; N]) -> [u8; BLOCK_PAYLOAD_LEN] {
    let mut buf = [0u8; BLOCK_PAYLOAD_LEN];
    for (i, &val) in table.iter().enumerate() {
        write_u64_le(&mut buf, i * 8, val);
    }
    buf
}

fn decode_u64_table<const N: usize>(payload: &[u8]) -> Result<[u64; N], FsError> {
    if payload.len() != N * 8 {
        return Err(FsError::Corrupt("unexpected u64 table payload length"));
    }
    let mut out = [0u64; N];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = read_u64_le(payload, i * 8).ok_or(FsError::Corrupt("u64 table entry"))?;
    }
    Ok(out)
}

fn encode_inode_leaf(inodes: &[Inode; INODES_PER_LEAF]) -> [u8; BLOCK_PAYLOAD_LEN] {
    let mut buf = [0u8; BLOCK_PAYLOAD_LEN];
    for (i, inode) in inodes.iter().enumerate() {
        if let Some(dst) = buf.get_mut(i * INODE_WIRE_LEN..(i + 1) * INODE_WIRE_LEN) {
            inode.encode(dst);
        }
    }
    buf
}

fn decode_inode_leaf(payload: &[u8]) -> Result<[Inode; INODES_PER_LEAF], FsError> {
    if payload.len() != BLOCK_PAYLOAD_LEN {
        return Err(FsError::Corrupt("unexpected inode leaf payload length"));
    }
    let mut out = [Inode::EMPTY; INODES_PER_LEAF];
    for (i, slot) in out.iter_mut().enumerate() {
        let slice = payload
            .get(i * INODE_WIRE_LEN..(i + 1) * INODE_WIRE_LEN)
            .ok_or(FsError::Corrupt("inode leaf slot"))?;
        *slot = Inode::decode(slice)?;
    }
    Ok(out)
}

/// Encodes sorted `(name, InodeId)` entries into an offset-indexed directory stream supporting
/// O(log N) binary search without deserializing every entry.
fn encode_dir_stream(entries: &[(String, InodeId)]) -> Result<Vec<u8>, FsError> {
    let count_u32 = u32::try_from(entries.len()).map_err(|_| FsError::FileTooLarge)?;
    let header_len = 8usize
        .checked_add(entries.len().checked_mul(4).ok_or(FsError::FileTooLarge)?)
        .ok_or(FsError::FileTooLarge)?;

    let mut records_len = 0usize;
    for (name, _) in entries {
        if name.is_empty() || name.len() > MAX_NAME_LEN {
            return Err(FsError::Corrupt("invalid directory entry name length"));
        }
        let rec_len = 10usize.checked_add(name.len()).ok_or(FsError::FileTooLarge)?;
        records_len = records_len.checked_add(rec_len).ok_or(FsError::FileTooLarge)?;
    }
    let total_len = header_len.checked_add(records_len).ok_or(FsError::FileTooLarge)?;
    if total_len.widen_to::<u64>() > MAX_FILE_BYTES {
        return Err(FsError::FileTooLarge);
    }

    let mut out = Vec::new();
    out.try_reserve_exact(total_len).map_err(|_| FsError::OutOfSpace)?;
    out.resize(total_len, 0);
    write_u32_le(&mut out, 0, count_u32);
    write_u32_le(&mut out, 4, 0);

    let mut rec_off = 0usize;
    for (idx, (name, ino)) in entries.iter().enumerate() {
        let rec_off_u32 = u32::try_from(rec_off).map_err(|_| FsError::FileTooLarge)?;
        write_u32_le(&mut out, 8 + idx * 4, rec_off_u32);
        let abs = header_len + rec_off;
        write_u64_le(&mut out, abs, ino.0);
        let name_len_u16 = u16::try_from(name.len()).map_err(|_| FsError::FileTooLarge)?;
        write_u16_le(&mut out, abs + 8, name_len_u16);
        if let Some(dst) = out.get_mut(abs + 10..abs + 10 + name.len()) {
            dst.copy_from_slice(name.as_bytes());
        }
        rec_off += 10 + name.len();
    }
    Ok(out)
}

fn read_dir_record(
    stream: &[u8],
    header_len: usize,
    idx: usize,
) -> Result<(&str, InodeId), FsError> {
    let rel_off = usize::try_from(
        read_u32_le(stream, 8 + idx * 4).ok_or(FsError::Corrupt("dir offset entry"))?,
    )
    .map_err(|_| FsError::Corrupt("dir offset overflow"))?;
    let abs = header_len.checked_add(rel_off).ok_or(FsError::Corrupt("dir offset overflow"))?;
    let ino = InodeId(read_u64_le(stream, abs).ok_or(FsError::Corrupt("dir entry ino"))?);
    if ino.0 == 0 || ino.0 >= MAX_INODE_ID {
        return Err(FsError::Corrupt("dir entry invalid inode id"));
    }
    let name_len =
        usize::from(read_u16_le(stream, abs + 8).ok_or(FsError::Corrupt("dir entry name_len"))?);
    if name_len == 0 || name_len > MAX_NAME_LEN {
        return Err(FsError::Corrupt("dir entry invalid name_len"));
    }
    let name_bytes =
        stream.get(abs + 10..abs + 10 + name_len).ok_or(FsError::Corrupt("dir entry truncated"))?;
    let name = core::str::from_utf8(name_bytes).map_err(|_| FsError::Corrupt("dir entry UTF-8"))?;
    if name.as_bytes().contains(&b'/')
        || name.as_bytes().contains(&b'\\')
        || name.as_bytes().contains(&0)
        || name == "."
        || name == ".."
    {
        return Err(FsError::Corrupt("dir entry contains forbidden path syntax"));
    }
    Ok((name, ino))
}

/// O(log N) binary search over a serialized sorted directory stream.
fn lookup_in_dir_stream(stream: &[u8], target: &str) -> Result<Option<InodeId>, FsError> {
    if stream.len() < 8 {
        return Err(FsError::Corrupt("truncated directory stream header"));
    }
    let count = usize::try_from(read_u32_le(stream, 0).ok_or(FsError::Corrupt("dir count"))?)
        .map_err(|_| FsError::Corrupt("dir count overflow"))?;
    let header_len =
        8usize.checked_add(count.checked_mul(4).ok_or(FsError::Corrupt("dir header overflow"))?)
            .ok_or(FsError::Corrupt("dir header overflow"))?;
    if header_len > stream.len() {
        return Err(FsError::Corrupt("directory offset table exceeds stream"));
    }

    let mut lo = 0usize;
    let mut hi = count;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let (name, ino) = read_dir_record(stream, header_len, mid)?;
        match name.as_bytes().cmp(target.as_bytes()) {
            core::cmp::Ordering::Equal => return Ok(Some(ino)),
            core::cmp::Ordering::Less => lo = mid + 1,
            core::cmp::Ordering::Greater => hi = mid,
        }
    }
    Ok(None)
}

fn decode_dir_stream(stream: &[u8]) -> Result<Vec<(String, InodeId)>, FsError> {
    if stream.len() < 8 {
        return Err(FsError::Corrupt("truncated directory stream header"));
    }
    let count = usize::try_from(read_u32_le(stream, 0).ok_or(FsError::Corrupt("dir count"))?)
        .map_err(|_| FsError::Corrupt("dir count overflow"))?;
    let header_len =
        8usize.checked_add(count.checked_mul(4).ok_or(FsError::Corrupt("dir header overflow"))?)
            .ok_or(FsError::Corrupt("dir header overflow"))?;
    if header_len > stream.len() {
        return Err(FsError::Corrupt("directory offset table exceeds stream"));
    }
    let mut out = Vec::with_capacity(count);
    let mut prev: Option<&str> = None;
    for i in 0..count {
        let (name, ino) = read_dir_record(stream, header_len, i)?;
        if let Some(p) = prev
            && name.as_bytes() <= p.as_bytes()
        {
            return Err(FsError::Corrupt("directory entries not strictly sorted"));
        }
        prev = Some(name);
        out.push((String::from(name), ino));
    }
    Ok(out)
}

// ============================================================================
// Bitmap & Integer Helpers (Zero `as` Casts)
// ============================================================================

fn map_storage_err(err: StorageError) -> FsError {
    match err {
        StorageError::OutOfSpace => FsError::OutOfSpace,
        StorageError::OutOfBounds => FsError::Corrupt("block address out of volume bounds"),
        StorageError::BatchFull => FsError::Io(String::from("block driver volatile batch full")),
        StorageError::CorruptPage { .. } => FsError::Corrupt("storage corrupt page"),
        StorageError::TornWrite { .. } => FsError::Corrupt("storage torn write"),
        StorageError::NoValidSuperblock => FsError::Corrupt("no valid superblock"),
        StorageError::KeyNotFound => FsError::NotFound,
        StorageError::TableFull => FsError::OutOfSpace,
        StorageError::PayloadTooLarge { .. } => FsError::FileTooLarge,
        StorageError::InvalidKeyLen { .. } => FsError::Corrupt("invalid storage key length"),
        StorageError::InvalidSlot { slot, .. } => {
            FsError::Io(alloc::format!("invalid storage DMA slot {slot}"))
        }
        StorageError::UnexpectedPageKind { .. } => FsError::Corrupt("unexpected storage page kind"),
        StorageError::ReadOnly => FsError::ReadOnly,
        StorageError::IoError { lba, op, errno } => FsError::Io(alloc::format!(
            "block driver {op:?} failed at LBA {} (errno={errno})",
            lba.as_u64()
        )),
    }
}

fn bitmap_pos(lba: Lba, total_blocks: u64) -> Option<(usize, u32)> {
    let raw = lba.as_u64();
    if raw >= total_blocks || raw >= MAX_VOLUME_BLOCKS {
        return None;
    }
    let idx = usize::try_from(raw).ok()?;
    let word = idx / 64;
    if word >= BITMAP_WORDS {
        return None;
    }
    let bit = u32::try_from(idx % 64).ok()?;
    Some((word, bit))
}

fn bitmap_set(bm: &mut [u64; BITMAP_WORDS], lba: Lba, total_blocks: u64) {
    if let Some((word, bit)) = bitmap_pos(lba, total_blocks)
        && let Some(slot) = bm.get_mut(word)
    {
        *slot |= 1u64 << bit;
    }
}

fn bitmap_clear(bm: &mut [u64; BITMAP_WORDS], lba: Lba, total_blocks: u64) {
    if let Some((word, bit)) = bitmap_pos(lba, total_blocks)
        && let Some(slot) = bm.get_mut(word)
    {
        *slot &= !(1u64 << bit);
    }
}

fn bitmap_is_set(bm: &[u64; BITMAP_WORDS], lba: Lba, total_blocks: u64) -> bool {
    let Some((word, bit)) = bitmap_pos(lba, total_blocks) else {
        return false;
    };
    bm.get(word).is_some_and(|&w| (w & (1u64 << bit)) != 0)
}

fn bitmap_count_ones(bm: &[u64; BITMAP_WORDS]) -> u64 {
    let mut total = 0u64;
    for &w in bm {
        total += u64::from(w.count_ones());
    }
    total
}

fn alloc_free_block(bm: &mut [u64; BITMAP_WORDS], total_blocks: u64) -> Result<Lba, FsError> {
    let limit = total_blocks.min(MAX_VOLUME_BLOCKS);
    let mut cand = FIRST_DATA_LBA;
    while cand < limit {
        let lba = Lba(cand);
        if !bitmap_is_set(bm, lba, limit) {
            bitmap_set(bm, lba, limit);
            return Ok(lba);
        }
        cand += 1;
    }
    Err(FsError::OutOfSpace)
}

fn inode_coords(id: InodeId) -> Result<(usize, usize), FsError> {
    if id.0 == 0 || id.0 >= MAX_INODE_ID {
        return Err(FsError::Corrupt("inode id out of range"));
    }
    let idx = usize::try_from(id.0).map_err(|_| FsError::Corrupt("inode id overflow"))?;
    Ok((idx / INODES_PER_LEAF, idx % INODES_PER_LEAF))
}

#[inline]
fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let &arr = bytes.get(off..)?.first_chunk::<2>()?;
    Some(u16::from_le_bytes(arr))
}

#[inline]
fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let &arr = bytes.get(off..)?.first_chunk::<4>()?;
    Some(u32::from_le_bytes(arr))
}

#[inline]
fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let &arr = bytes.get(off..)?.first_chunk::<8>()?;
    Some(u64::from_le_bytes(arr))
}

#[inline]
fn write_u16_le(bytes: &mut [u8], off: usize, v: u16) {
    if let Some(dst) = bytes.get_mut(off..off + 2) {
        dst.copy_from_slice(&v.to_le_bytes());
    }
}

#[inline]
fn write_u32_le(bytes: &mut [u8], off: usize, v: u32) {
    if let Some(dst) = bytes.get_mut(off..off + 4) {
        dst.copy_from_slice(&v.to_le_bytes());
    }
}

#[inline]
fn write_u64_le(bytes: &mut [u8], off: usize, v: u64) {
    if let Some(dst) = bytes.get_mut(off..off + 8) {
        dst.copy_from_slice(&v.to_le_bytes());
    }
}

// ============================================================================
// CoW Transaction Builder (`FsTx`) & Prepared Commit (`PreparedFsCommit`)
// ============================================================================

struct PreparedFsCommit {
    staged_writes: Vec<(Lba, Block4K)>,
    sb_lba: Lba,
    sb_block: Block4K,
    next_superblock: Superblock,
    next_bitmap: [u64; BITMAP_WORDS],
    next_inode_root: [u64; INODE_ROOT_LEAVES],
    to_free: Vec<Lba>,
}

struct FsTx {
    txg: u64,
    total_blocks: u64,
    /// Strictly monotone allocation bitmap during this tx (never clears committed `txg` bits!).
    alloc_bitmap: [u64; BITMAP_WORDS],
    /// Newly written blocks belonging solely to `self.txg`.
    staged: BTreeMap<Lba, Block4K>,
    /// Committed blocks from `txg - 1` superseded or freed by this tx (cleared in `next_bitmap`).
    freed_from_old: BTreeSet<Lba>,
    inode_root: [u64; INODE_ROOT_LEAVES],
    dirty_leaves: BTreeMap<usize, [Inode; INODES_PER_LEAF]>,
    next_ino: u64,
    clock_ns: u64,
    old_inode_root_pba: Lba,
    old_free_bitmap_pba: Lba,
}

impl FsTx {
    fn begin<D: BlockDriver>(fs: &BlockFs<D>) -> Result<Self, FsError> {
        let next_txg = fs.superblock.txg.checked_add(1).ok_or(FsError::OutOfSpace)?;
        Ok(Self {
            txg: next_txg,
            total_blocks: fs.superblock.total_blocks,
            alloc_bitmap: fs.used_bitmap,
            staged: BTreeMap::new(),
            freed_from_old: BTreeSet::new(),
            inode_root: fs.inode_root,
            dirty_leaves: BTreeMap::new(),
            next_ino: fs.superblock.next_ino,
            clock_ns: fs.clock_ns.saturating_add(1),
            old_inode_root_pba: fs.superblock.inode_table_root_pba,
            old_free_bitmap_pba: fs.superblock.free_bitmap_pba,
        })
    }

    fn read_verified_block<D: BlockDriver>(
        &self,
        driver: &D,
        lba: Lba,
        kind: BlockKind,
    ) -> Result<Block4K, FsError> {
        if lba.as_u64() < FIRST_DATA_LBA || lba.as_u64() >= self.total_blocks {
            return Err(FsError::Corrupt("block LBA out of volume bounds"));
        }
        if let Some(&blk) = self.staged.get(&lba) {
            let _ = verify_block(lba, kind, &blk)?;
            return Ok(blk);
        }
        let mut blk = Block4K::ZERO;
        driver.read_block(lba, &mut blk).map_err(map_storage_err)?;
        let _ = verify_block(lba, kind, &blk)?;
        Ok(blk)
    }

    fn stage_cow_replace(
        &mut self,
        old_lba: Lba,
        kind: BlockKind,
        payload: &[u8],
    ) -> Result<Lba, FsError> {
        let target_lba = if old_lba.as_u64() != 0 && self.staged.contains_key(&old_lba) {
            old_lba
        } else {
            let fresh = alloc_free_block(&mut self.alloc_bitmap, self.total_blocks)?;
            if old_lba.as_u64() != 0 {
                self.freed_from_old.insert(old_lba);
            }
            fresh
        };
        let blk = encode_block(kind, target_lba, self.txg, payload)?;
        self.staged.insert(target_lba, blk);
        Ok(target_lba)
    }

    fn free_lba(&mut self, lba: Lba) {
        if lba.as_u64() < FIRST_DATA_LBA {
            return;
        }
        if self.staged.remove(&lba).is_some() {
            bitmap_clear(&mut self.alloc_bitmap, lba, self.total_blocks);
        } else {
            self.freed_from_old.insert(lba);
        }
    }

    fn load_leaf<D: BlockDriver>(
        &self,
        driver: &D,
        leaf_idx: usize,
    ) -> Result<[Inode; INODES_PER_LEAF], FsError> {
        if let Some(&leaf) = self.dirty_leaves.get(&leaf_idx) {
            return Ok(leaf);
        }
        let pba = *self.inode_root.get(leaf_idx).ok_or(FsError::Corrupt("inode leaf index"))?;
        if pba == 0 {
            return Ok([Inode::EMPTY; INODES_PER_LEAF]);
        }
        let blk = self.read_verified_block(driver, Lba(pba), BlockKind::InodeLeaf)?;
        let payload = verify_block(Lba(pba), BlockKind::InodeLeaf, &blk)?;
        decode_inode_leaf(payload)
    }

    fn get_inode<D: BlockDriver>(&self, driver: &D, id: InodeId) -> Result<Option<Inode>, FsError> {
        let (leaf_idx, slot_idx) = inode_coords(id)?;
        let leaf = self.load_leaf(driver, leaf_idx)?;
        let inode = *leaf.get(slot_idx).ok_or(FsError::Corrupt("inode slot"))?;
        if inode.is_empty() {
            Ok(None)
        } else if inode.id != id {
            Err(FsError::Corrupt("inode slot id mismatch"))
        } else {
            Ok(Some(inode))
        }
    }

    fn require_inode<D: BlockDriver>(&self, driver: &D, id: InodeId) -> Result<Inode, FsError> {
        self.get_inode(driver, id)?.ok_or(FsError::Corrupt("dangling inode reference"))
    }

    fn put_inode<D: BlockDriver>(&mut self, driver: &D, inode: Inode) -> Result<(), FsError> {
        let (leaf_idx, slot_idx) = inode_coords(inode.id)?;
        let mut leaf = self.load_leaf(driver, leaf_idx)?;
        if let Some(slot) = leaf.get_mut(slot_idx) {
            *slot = inode;
        }
        self.dirty_leaves.insert(leaf_idx, leaf);
        Ok(())
    }

    fn clear_inode<D: BlockDriver>(&mut self, driver: &D, id: InodeId) -> Result<(), FsError> {
        let (leaf_idx, slot_idx) = inode_coords(id)?;
        let mut leaf = self.load_leaf(driver, leaf_idx)?;
        if let Some(slot) = leaf.get_mut(slot_idx) {
            *slot = Inode::EMPTY;
        }
        self.dirty_leaves.insert(leaf_idx, leaf);
        Ok(())
    }

    fn alloc_inode_id<D: BlockDriver>(&mut self, driver: &D) -> Result<InodeId, FsError> {
        if self.next_ino < MAX_INODE_ID {
            let id = InodeId(self.next_ino);
            self.next_ino += 1;
            return Ok(id);
        }
        // Recycle any freed slot in `2..MAX_INODE_ID`.
        let mut cand = 2u64;
        while cand < MAX_INODE_ID {
            let id = InodeId(cand);
            if self.get_inode(driver, id)?.is_none() {
                return Ok(id);
            }
            cand += 1;
        }
        Err(FsError::OutOfSpace)
    }

    fn read_u64_table_block<D: BlockDriver>(
        &self,
        driver: &D,
        lba: Lba,
        kind: BlockKind,
    ) -> Result<[u64; INDIRECT_PTRS], FsError> {
        let blk = self.read_verified_block(driver, lba, kind)?;
        let payload = verify_block(lba, kind, &blk)?;
        decode_u64_table::<INDIRECT_PTRS>(payload)
    }

    fn get_logical_block_pba<D: BlockDriver>(
        &self,
        driver: &D,
        inode: &Inode,
        block_idx: u64,
    ) -> Result<u64, FsError> {
        let direct_u64 = DIRECT_PTRS.widen_to::<u64>();
        let ind_u64 = INDIRECT_PTRS.widen_to::<u64>();
        if block_idx < direct_u64 {
            let i = usize::try_from(block_idx).map_err(|_| FsError::FileTooLarge)?;
            return Ok(inode.direct.get(i).copied().unwrap_or(0));
        }
        let after_direct = block_idx - direct_u64;
        if after_direct < ind_u64 {
            if inode.indirect == 0 {
                return Ok(0);
            }
            let ptrs = self.read_u64_table_block(driver, Lba(inode.indirect), BlockKind::Indirect)?;
            let i = usize::try_from(after_direct).map_err(|_| FsError::FileTooLarge)?;
            return Ok(ptrs.get(i).copied().unwrap_or(0));
        }
        let after_single = after_direct - ind_u64;
        let outer_idx = after_single / ind_u64;
        let inner_idx = after_single % ind_u64;
        if outer_idx >= ind_u64 {
            return Err(FsError::FileTooLarge);
        }
        if inode.double_indirect == 0 {
            return Ok(0);
        }
        let outer_ptrs = self.read_u64_table_block(
            driver,
            Lba(inode.double_indirect),
            BlockKind::DoubleIndirect,
        )?;
        let oi = usize::try_from(outer_idx).map_err(|_| FsError::FileTooLarge)?;
        let inner_pba = outer_ptrs.get(oi).copied().unwrap_or(0);
        if inner_pba == 0 {
            return Ok(0);
        }
        let inner_ptrs =
            self.read_u64_table_block(driver, Lba(inner_pba), BlockKind::Indirect)?;
        let ii = usize::try_from(inner_idx).map_err(|_| FsError::FileTooLarge)?;
        Ok(inner_ptrs.get(ii).copied().unwrap_or(0))
    }

    fn set_logical_block_pba<D: BlockDriver>(
        &mut self,
        driver: &D,
        inode: &mut Inode,
        block_idx: u64,
        new_pba: u64,
    ) -> Result<(), FsError> {
        let direct_u64 = DIRECT_PTRS.widen_to::<u64>();
        let ind_u64 = INDIRECT_PTRS.widen_to::<u64>();
        if block_idx < direct_u64 {
            let i = usize::try_from(block_idx).map_err(|_| FsError::FileTooLarge)?;
            if let Some(slot) = inode.direct.get_mut(i) {
                *slot = new_pba;
            }
            return Ok(());
        }
        let after_direct = block_idx - direct_u64;
        if after_direct < ind_u64 {
            let mut ptrs = if inode.indirect == 0 {
                [0u64; INDIRECT_PTRS]
            } else {
                self.read_u64_table_block(driver, Lba(inode.indirect), BlockKind::Indirect)?
            };
            let i = usize::try_from(after_direct).map_err(|_| FsError::FileTooLarge)?;
            if let Some(slot) = ptrs.get_mut(i) {
                *slot = new_pba;
            }
            let raw = encode_u64_table(&ptrs);
            let updated =
                self.stage_cow_replace(Lba(inode.indirect), BlockKind::Indirect, &raw)?;
            inode.indirect = updated.as_u64();
            return Ok(());
        }
        let after_single = after_direct - ind_u64;
        let outer_idx = after_single / ind_u64;
        let inner_idx = after_single % ind_u64;
        if outer_idx >= ind_u64 {
            return Err(FsError::FileTooLarge);
        }
        let oi = usize::try_from(outer_idx).map_err(|_| FsError::FileTooLarge)?;
        let ii = usize::try_from(inner_idx).map_err(|_| FsError::FileTooLarge)?;

        let mut outer_ptrs = if inode.double_indirect == 0 {
            [0u64; INDIRECT_PTRS]
        } else {
            self.read_u64_table_block(
                driver,
                Lba(inode.double_indirect),
                BlockKind::DoubleIndirect,
            )?
        };
        let old_inner_pba = outer_ptrs.get(oi).copied().unwrap_or(0);
        let mut inner_ptrs = if old_inner_pba == 0 {
            [0u64; INDIRECT_PTRS]
        } else {
            self.read_u64_table_block(driver, Lba(old_inner_pba), BlockKind::Indirect)?
        };
        if let Some(slot) = inner_ptrs.get_mut(ii) {
            *slot = new_pba;
        }
        let inner_raw = encode_u64_table(&inner_ptrs);
        let new_inner_lba =
            self.stage_cow_replace(Lba(old_inner_pba), BlockKind::Indirect, &inner_raw)?;
        if let Some(slot) = outer_ptrs.get_mut(oi) {
            *slot = new_inner_lba.as_u64();
        }
        let outer_raw = encode_u64_table(&outer_ptrs);
        let new_outer_lba = self.stage_cow_replace(
            Lba(inode.double_indirect),
            BlockKind::DoubleIndirect,
            &outer_raw,
        )?;
        inode.double_indirect = new_outer_lba.as_u64();
        Ok(())
    }

    fn read_inode_all<D: BlockDriver>(
        &self,
        driver: &D,
        inode: &Inode,
        kind: BlockKind,
    ) -> Result<Vec<u8>, FsError> {
        let total = usize::try_from(inode.size_bytes).map_err(|_| FsError::FileTooLarge)?;
        let mut out = Vec::new();
        out.try_reserve_exact(total).map_err(|_| FsError::OutOfSpace)?;
        out.resize(total, 0);
        let mut off = 0usize;
        while off < total {
            let block_idx = off.widen_to::<u64>() / BLOCK_PAYLOAD_U64;
            let chunk_len = (total - off).min(BLOCK_PAYLOAD_LEN);
            let pba = self.get_logical_block_pba(driver, inode, block_idx)?;
            if pba != 0 {
                let blk = self.read_verified_block(driver, Lba(pba), kind)?;
                let payload = verify_block(Lba(pba), kind, &blk)?;
                let copy_len = chunk_len.min(payload.len());
                if let (Some(dst), Some(src)) =
                    (out.get_mut(off..off + copy_len), payload.get(..copy_len))
                {
                    dst.copy_from_slice(src);
                }
            }
            off += chunk_len;
        }
        Ok(out)
    }

    fn write_inode_range<D: BlockDriver>(
        &mut self,
        driver: &D,
        inode: &mut Inode,
        kind: BlockKind,
        offset: u64,
        data: &[u8],
    ) -> Result<(), FsError> {
        let end = offset.checked_add(data.len().widen_to::<u64>()).ok_or(FsError::FileTooLarge)?;
        if end > MAX_FILE_BYTES {
            return Err(FsError::FileTooLarge);
        }
        if data.is_empty() {
            inode.modified_ns = self.clock_ns;
            inode.generation = inode.generation.saturating_add(1);
            return Ok(());
        }

        let mut written = 0usize;
        let mut cur_off = offset;
        while written < data.len() {
            let block_idx = cur_off / BLOCK_PAYLOAD_U64;
            let in_block =
                usize::try_from(cur_off % BLOCK_PAYLOAD_U64).map_err(|_| FsError::FileTooLarge)?;
            let chunk_len = (BLOCK_PAYLOAD_LEN - in_block).min(data.len() - written);

            let old_pba = self.get_logical_block_pba(driver, inode, block_idx)?;
            let mut buf = [0u8; BLOCK_PAYLOAD_LEN];
            if old_pba != 0 && (in_block > 0 || chunk_len < BLOCK_PAYLOAD_LEN) {
                let old_blk = self.read_verified_block(driver, Lba(old_pba), kind)?;
                let old_payload = verify_block(Lba(old_pba), kind, &old_blk)?;
                if let Some(dst) = buf.get_mut(..old_payload.len()) {
                    dst.copy_from_slice(old_payload);
                }
            }
            if let (Some(dst), Some(src)) =
                (buf.get_mut(in_block..in_block + chunk_len), data.get(written..written + chunk_len))
            {
                dst.copy_from_slice(src);
            }
            let new_lba = self.stage_cow_replace(Lba(old_pba), kind, &buf)?;
            self.set_logical_block_pba(driver, inode, block_idx, new_lba.as_u64())?;

            written += chunk_len;
            cur_off += chunk_len.widen_to::<u64>();
        }

        if end > inode.size_bytes {
            inode.size_bytes = end;
        }
        inode.modified_ns = self.clock_ns;
        inode.generation = inode.generation.saturating_add(1);
        Ok(())
    }

    fn truncate_inode_bytes<D: BlockDriver>(
        &mut self,
        driver: &D,
        inode: &mut Inode,
        kind: BlockKind,
        new_size: u64,
    ) -> Result<(), FsError> {
        if new_size > MAX_FILE_BYTES {
            return Err(FsError::FileTooLarge);
        }
        if new_size < inode.size_bytes {
            let keep_blocks = new_size.div_ceil(BLOCK_PAYLOAD_U64);
            let tail_rem =
                usize::try_from(new_size % BLOCK_PAYLOAD_U64).map_err(|_| FsError::FileTooLarge)?;
            if tail_rem > 0 && keep_blocks > 0 {
                let last_idx = keep_blocks - 1;
                let old_pba = self.get_logical_block_pba(driver, inode, last_idx)?;
                if old_pba != 0 {
                    let old_blk = self.read_verified_block(driver, Lba(old_pba), kind)?;
                    let old_payload = verify_block(Lba(old_pba), kind, &old_blk)?;
                    let mut buf = [0u8; BLOCK_PAYLOAD_LEN];
                    let keep_len = tail_rem.min(old_payload.len());
                    if let (Some(dst), Some(src)) = (buf.get_mut(..keep_len), old_payload.get(..keep_len)) {
                        dst.copy_from_slice(src);
                    }
                    let new_lba = self.stage_cow_replace(Lba(old_pba), kind, &buf)?;
                    self.set_logical_block_pba(driver, inode, last_idx, new_lba.as_u64())?;
                }
            }
            self.free_blocks_from(driver, inode, keep_blocks)?;
        }
        inode.size_bytes = new_size;
        inode.modified_ns = self.clock_ns;
        inode.generation = inode.generation.saturating_add(1);
        Ok(())
    }

    fn free_blocks_from<D: BlockDriver>(
        &mut self,
        driver: &D,
        inode: &mut Inode,
        keep_blocks: u64,
    ) -> Result<(), FsError> {
        let direct_u64 = DIRECT_PTRS.widen_to::<u64>();
        let ind_u64 = INDIRECT_PTRS.widen_to::<u64>();

        for i in 0..DIRECT_PTRS {
            if i.widen_to::<u64>() >= keep_blocks
                && let Some(slot) = inode.direct.get_mut(i)
                && *slot != 0
            {
                let old = Lba(*slot);
                *slot = 0;
                self.free_lba(old);
            }
        }

        if inode.indirect != 0 {
            let mut ptrs =
                self.read_u64_table_block(driver, Lba(inode.indirect), BlockKind::Indirect)?;
            let mut any_left = false;
            let mut changed = false;
            for (i, slot) in ptrs.iter_mut().enumerate() {
                let logical = direct_u64 + i.widen_to::<u64>();
                if logical >= keep_blocks {
                    if *slot != 0 {
                        let old = Lba(*slot);
                        *slot = 0;
                        self.free_lba(old);
                        changed = true;
                    }
                } else if *slot != 0 {
                    any_left = true;
                }
            }
            if !any_left {
                let old_ind = Lba(inode.indirect);
                inode.indirect = 0;
                self.free_lba(old_ind);
            } else if changed {
                let raw = encode_u64_table(&ptrs);
                let updated =
                    self.stage_cow_replace(Lba(inode.indirect), BlockKind::Indirect, &raw)?;
                inode.indirect = updated.as_u64();
            }
        }

        if inode.double_indirect != 0 {
            let mut outer_ptrs = self.read_u64_table_block(
                driver,
                Lba(inode.double_indirect),
                BlockKind::DoubleIndirect,
            )?;
            let mut any_outer_left = false;
            let mut outer_changed = false;
            let double_base = direct_u64 + ind_u64;

            for (oi, outer_slot) in outer_ptrs.iter_mut().enumerate() {
                if *outer_slot == 0 {
                    continue;
                }
                let group_start = double_base + oi.widen_to::<u64>() * ind_u64;
                let group_end = group_start + ind_u64;
                if group_end <= keep_blocks {
                    any_outer_left = true;
                    continue;
                }
                let old_inner_lba = Lba(*outer_slot);
                let mut inner_ptrs =
                    self.read_u64_table_block(driver, old_inner_lba, BlockKind::Indirect)?;
                let mut any_inner_left = false;
                let mut inner_changed = false;
                for (ii, inner_slot) in inner_ptrs.iter_mut().enumerate() {
                    let logical = group_start + ii.widen_to::<u64>();
                    if logical >= keep_blocks {
                        if *inner_slot != 0 {
                            let old_data = Lba(*inner_slot);
                            *inner_slot = 0;
                            self.free_lba(old_data);
                            inner_changed = true;
                        }
                    } else if *inner_slot != 0 {
                        any_inner_left = true;
                    }
                }
                if !any_inner_left {
                    *outer_slot = 0;
                    self.free_lba(old_inner_lba);
                    outer_changed = true;
                } else {
                    any_outer_left = true;
                    if inner_changed {
                        let raw = encode_u64_table(&inner_ptrs);
                        let updated =
                            self.stage_cow_replace(old_inner_lba, BlockKind::Indirect, &raw)?;
                        *outer_slot = updated.as_u64();
                        outer_changed = true;
                    }
                }
            }

            if !any_outer_left {
                let old_dbl = Lba(inode.double_indirect);
                inode.double_indirect = 0;
                self.free_lba(old_dbl);
            } else if outer_changed {
                let raw = encode_u64_table(&outer_ptrs);
                let updated = self.stage_cow_replace(
                    Lba(inode.double_indirect),
                    BlockKind::DoubleIndirect,
                    &raw,
                )?;
                inode.double_indirect = updated.as_u64();
            }
        }
        Ok(())
    }

    fn replace_inode_stream<D: BlockDriver>(
        &mut self,
        driver: &D,
        inode: &mut Inode,
        kind: BlockKind,
        new_bytes: &[u8],
    ) -> Result<(), FsError> {
        self.free_blocks_from(driver, inode, 0)?;
        inode.size_bytes = 0;
        if !new_bytes.is_empty() {
            self.write_inode_range(driver, inode, kind, 0, new_bytes)?;
        } else {
            inode.modified_ns = self.clock_ns;
            inode.generation = inode.generation.saturating_add(1);
        }
        Ok(())
    }

    fn read_dir_entries<D: BlockDriver>(
        &self,
        driver: &D,
        dir_inode: &Inode,
    ) -> Result<Vec<(String, InodeId)>, FsError> {
        if dir_inode.kind != InodeKind::Dir {
            return Err(FsError::NotADirectory);
        }
        let stream = self.read_inode_all(driver, dir_inode, BlockKind::DirBlock)?;
        decode_dir_stream(&stream)
    }

    fn write_dir_entries<D: BlockDriver>(
        &mut self,
        driver: &D,
        dir_inode: &mut Inode,
        entries: &[(String, InodeId)],
    ) -> Result<(), FsError> {
        let stream = encode_dir_stream(entries)?;
        self.replace_inode_stream(driver, dir_inode, BlockKind::DirBlock, &stream)
    }

    fn resolve_path<D: BlockDriver>(
        &self,
        driver: &D,
        path: VfsPath<'_>,
    ) -> Result<InodeId, FsError> {
        let mut cur = ROOT_INODE_ID;
        for seg in path.segments() {
            let inode = self.require_inode(driver, cur)?;
            if inode.kind != InodeKind::Dir {
                return Err(FsError::NotADirectory);
            }
            let stream = self.read_inode_all(driver, &inode, BlockKind::DirBlock)?;
            cur = lookup_in_dir_stream(&stream, seg)?.ok_or(FsError::NotFound)?;
        }
        Ok(cur)
    }

    fn resolve_parent<'a, D: BlockDriver>(
        &self,
        driver: &D,
        path: VfsPath<'a>,
    ) -> Result<(InodeId, &'a str), FsError> {
        let Some(parent) = path.parent() else {
            return Err(FsError::InvalidOperation("root has no parent"));
        };
        let Some(name) = path.file_name() else {
            return Err(FsError::InvalidOperation("root has no file name"));
        };
        let parent_id = self.resolve_path(driver, parent)?;
        let parent_inode = self.require_inode(driver, parent_id)?;
        if parent_inode.kind != InodeKind::Dir {
            return Err(FsError::NotADirectory);
        }
        Ok((parent_id, name))
    }

    fn destroy_inode_subtree<D: BlockDriver>(
        &mut self,
        driver: &D,
        root_id: InodeId,
    ) -> Result<(), FsError> {
        let mut stack = Vec::new();
        stack.push(root_id);
        while let Some(id) = stack.pop() {
            let mut inode = self.require_inode(driver, id)?;
            if inode.kind == InodeKind::Dir {
                let entries = self.read_dir_entries(driver, &inode)?;
                for (_, child_id) in entries {
                    stack.push(child_id);
                }
            }
            self.free_blocks_from(driver, &mut inode, 0)?;
            self.clear_inode(driver, id)?;
        }
        Ok(())
    }

    fn finalize(mut self) -> Result<PreparedFsCommit, FsError> {
        // 1. Flush all modified InodeLeaf blocks (reclaiming empty leaves).
        let leaves: Vec<(usize, [Inode; INODES_PER_LEAF])> =
            self.dirty_leaves.into_iter().collect();
        self.dirty_leaves = BTreeMap::new();
        for (leaf_idx, leaf_inodes) in leaves {
            let old_leaf_pba =
                *self.inode_root.get(leaf_idx).ok_or(FsError::Corrupt("inode leaf index"))?;
            let all_empty = leaf_inodes.iter().all(Inode::is_empty);
            if all_empty {
                if old_leaf_pba != 0 {
                    self.free_lba(Lba(old_leaf_pba));
                    if let Some(slot) = self.inode_root.get_mut(leaf_idx) {
                        *slot = 0;
                    }
                }
            } else {
                let raw = encode_inode_leaf(&leaf_inodes);
                let new_leaf_lba =
                    self.stage_cow_replace(Lba(old_leaf_pba), BlockKind::InodeLeaf, &raw)?;
                if let Some(slot) = self.inode_root.get_mut(leaf_idx) {
                    *slot = new_leaf_lba.as_u64();
                }
            }
        }

        // 2. Flush updated InodeRoot block.
        let root_raw = encode_u64_table(&self.inode_root);
        let new_inode_root_lba =
            self.stage_cow_replace(self.old_inode_root_pba, BlockKind::InodeRoot, &root_raw)?;

        // 3. Allocate fresh FreeBitmap block and compute exact `next_bitmap`.
        let new_bitmap_lba = alloc_free_block(&mut self.alloc_bitmap, self.total_blocks)?;
        if self.old_free_bitmap_pba.as_u64() >= FIRST_DATA_LBA {
            self.freed_from_old.insert(self.old_free_bitmap_pba);
        }
        let mut next_bitmap = self.alloc_bitmap;
        for &old_lba in &self.freed_from_old {
            bitmap_clear(&mut next_bitmap, old_lba, self.total_blocks);
        }
        let used_blocks = bitmap_count_ones(&next_bitmap);
        let bm_raw = encode_u64_table(&next_bitmap);
        let bm_block = encode_block(BlockKind::FreeBitmap, new_bitmap_lba, self.txg, &bm_raw)?;
        self.staged.insert(new_bitmap_lba, bm_block);

        // 4. Encode alternating Superblock at `Lba(txg & 1)`.
        let next_superblock = Superblock {
            txg: self.txg,
            inode_table_root_pba: new_inode_root_lba,
            free_bitmap_pba: new_bitmap_lba,
            next_ino: self.next_ino,
            total_blocks: self.total_blocks,
            used_blocks,
            root_ino: ROOT_INODE_ID,
        };
        let sb_lba = Lba(self.txg & 1);
        let sb_block = encode_superblock(&next_superblock, sb_lba);

        let staged_writes: Vec<(Lba, Block4K)> = self.staged.into_iter().collect();
        let to_free: Vec<Lba> = self.freed_from_old.into_iter().collect();

        Ok(PreparedFsCommit {
            staged_writes,
            sb_lba,
            sb_block,
            next_superblock,
            next_bitmap,
            next_inode_root: self.inode_root,
            to_free,
        })
    }
}

// ============================================================================
// BlockFs<D: BlockDriver>
// ============================================================================

/// Pure-Blaze Copy-on-Write block filesystem over any 4 KiB [`BlockDriver`].
///
/// Supports both read-write mounts ([`BlockFs::format`], [`BlockFs::open`]) and zero-write
/// read-only mounts ([`BlockFs::open_read_only`], ideal for `TimeTravelVolume::open_at(snap)`).
pub struct BlockFs<D: BlockDriver> {
    driver: D,
    read_only: bool,
    poisoned: bool,
    superblock: Superblock,
    used_bitmap: [u64; BITMAP_WORDS],
    inode_root: [u64; INODE_ROOT_LEAVES],
    clock_ns: u64,
    plant: BlockFsPlant,
}

impl<D: BlockDriver> BlockFs<D> {
    /// Formats a brand-new `BZFS01\0\0` filesystem on `driver` and mounts it read-write.
    pub fn format(driver: D) -> Result<Self, FsError> {
        Self::format_with_plant(driver, BlockFsPlant::None)
    }

    /// Formats a brand-new filesystem with a Rule-43 [`BlockFsPlant`] seam (for DST controls).
    pub fn format_with_plant(mut driver: D, plant: BlockFsPlant) -> Result<Self, FsError> {
        let total_blocks = driver.capacity_blocks().min(MAX_VOLUME_BLOCKS);
        if total_blocks < MIN_VOLUME_BLOCKS {
            return Err(FsError::OutOfSpace);
        }

        let txg = 1u64;
        let mut bitmap = [0u64; BITMAP_WORDS];
        bitmap_set(&mut bitmap, SUPERBLOCK_SLOT_A, total_blocks);
        bitmap_set(&mut bitmap, SUPERBLOCK_SLOT_B, total_blocks);

        let root_dir_lba = alloc_free_block(&mut bitmap, total_blocks)?;
        let inode_leaf_lba = alloc_free_block(&mut bitmap, total_blocks)?;
        let inode_root_lba = alloc_free_block(&mut bitmap, total_blocks)?;
        let free_bitmap_lba = alloc_free_block(&mut bitmap, total_blocks)?;

        let empty_dir_stream = encode_dir_stream(&[])?;
        let root_dir_blk =
            encode_block(BlockKind::DirBlock, root_dir_lba, txg, &empty_dir_stream)?;

        let mut root_inode = Inode::EMPTY;
        root_inode.id = ROOT_INODE_ID;
        root_inode.kind = InodeKind::Dir;
        root_inode.size_bytes = empty_dir_stream.len().widen_to::<u64>();
        root_inode.created_ns = 1;
        root_inode.modified_ns = 1;
        root_inode.generation = 1;
        root_inode.direct[0] = root_dir_lba.as_u64();

        let mut leaf0 = [Inode::EMPTY; INODES_PER_LEAF];
        leaf0[1] = root_inode;
        let leaf0_raw = encode_inode_leaf(&leaf0);
        let leaf0_blk = encode_block(BlockKind::InodeLeaf, inode_leaf_lba, txg, &leaf0_raw)?;

        let mut inode_root = [0u64; INODE_ROOT_LEAVES];
        inode_root[0] = inode_leaf_lba.as_u64();
        let inode_root_raw = encode_u64_table(&inode_root);
        let inode_root_blk =
            encode_block(BlockKind::InodeRoot, inode_root_lba, txg, &inode_root_raw)?;

        let used_blocks = bitmap_count_ones(&bitmap);
        let bm_raw = encode_u64_table(&bitmap);
        let bm_blk = encode_block(BlockKind::FreeBitmap, free_bitmap_lba, txg, &bm_raw)?;

        let superblock = Superblock {
            txg,
            inode_table_root_pba: inode_root_lba,
            free_bitmap_pba: free_bitmap_lba,
            next_ino: 2,
            total_blocks,
            used_blocks,
            root_ino: ROOT_INODE_ID,
        };
        let sb_lba = Lba(txg & 1);
        let sb_blk = encode_superblock(&superblock, sb_lba);

        let vol = BlockVol::<DEFAULT_VOLUME_BLOCKS>::grant_for_host();

        // Phase 1: write initial metadata blocks.
        let mut batch = IoBatch::<4>::new();
        {
            let mut w = batch.writer();
            w.push_write(root_dir_lba, 0).map_err(|_| FsError::OutOfSpace)?;
            w.push_write(inode_leaf_lba, 1).map_err(|_| FsError::OutOfSpace)?;
            w.push_write(inode_root_lba, 2).map_err(|_| FsError::OutOfSpace)?;
            w.push_write(free_bitmap_lba, 3).map_err(|_| FsError::OutOfSpace)?;
        }
        let mut slots = [root_dir_blk, leaf0_blk, inode_root_blk, bm_blk];
        let done = driver
            .execute_batch(vol.submit_batch(&batch), &mut slots)
            .map_err(map_storage_err)?;
        if done.completed != 4 {
            return Err(FsError::Io(String::from("short metadata write batch during format")));
        }

        // Phase 2: mandatory pre-superblock sync barrier.
        driver.execute_sync(vol.sync()).map_err(map_storage_err)?;

        // Phase 3 & 4: zero competing slot A (prevents stale higher-txg takeover on reused media),
        // write fresh superblock slot B (`txg = 1`), and sync.
        let mut sb_batch = IoBatch::<2>::new();
        {
            let mut w = sb_batch.writer();
            w.push_write(SUPERBLOCK_SLOT_A, 0).map_err(|_| FsError::OutOfSpace)?;
            w.push_write(sb_lba, 1).map_err(|_| FsError::OutOfSpace)?;
        }
        let mut sb_slots = [Block4K::ZERO, sb_blk];
        let sb_done = driver
            .execute_batch(vol.submit_batch(&sb_batch), &mut sb_slots)
            .map_err(map_storage_err)?;
        if sb_done.completed != 2 {
            return Err(FsError::Io(String::from("short superblock write batch during format")));
        }
        driver.execute_sync(vol.sync()).map_err(map_storage_err)?;

        Ok(Self {
            driver,
            read_only: false,
            poisoned: false,
            superblock,
            used_bitmap: bitmap,
            inode_root,
            clock_ns: 1,
            plant,
        })
    }

    /// Opens an existing `BZFS01\0\0` filesystem read-write, recovering the highest valid
    /// alternating superblock (LBA 0 or LBA 1) without writing any blocks during mount.
    pub fn open(driver: D) -> Result<Self, FsError> {
        Self::open_internal(driver, false, BlockFsPlant::None)
    }

    /// Opens an existing `BZFS01\0\0` filesystem in strict read-only mode without issuing a
    /// single write, sync, or trim to `driver`.
    ///
    /// Mounts directly over read-only `BlockDriver`s such as `TimeTravelVolume::open_at(snap)`.
    pub fn open_read_only(driver: D) -> Result<Self, FsError> {
        Self::open_internal(driver, true, BlockFsPlant::None)
    }

    /// Opens an existing filesystem read-write with a Rule-43 [`BlockFsPlant`] (for DST controls).
    pub fn open_with_plant(driver: D, plant: BlockFsPlant) -> Result<Self, FsError> {
        Self::open_internal(driver, false, plant)
    }

    fn open_internal(driver: D, read_only: bool, plant: BlockFsPlant) -> Result<Self, FsError> {
        let cap = driver.capacity_blocks();
        if cap < MIN_VOLUME_BLOCKS {
            return Err(FsError::Corrupt("volume smaller than minimum block count"));
        }

        let mut sb_a_blk = Block4K::ZERO;
        let mut sb_b_blk = Block4K::ZERO;
        let sb_a = driver
            .read_block(SUPERBLOCK_SLOT_A, &mut sb_a_blk)
            .ok()
            .and_then(|()| verify_superblock(SUPERBLOCK_SLOT_A, &sb_a_blk).ok());
        let sb_b = driver
            .read_block(SUPERBLOCK_SLOT_B, &mut sb_b_blk)
            .ok()
            .and_then(|()| verify_superblock(SUPERBLOCK_SLOT_B, &sb_b_blk).ok());

        // Select the highest-`txg` superblock whose own BLAKE3 checksum + tear mirror verified.
        // Never silently roll back past an intact higher-`txg` superblock if its referenced tree
        // is corrupt (Rule 3: surface media corruption or barrier violations loudly).
        let superblock = match (sb_a, sb_b) {
            (Some(a), Some(b)) => {
                if a.txg >= b.txg {
                    a
                } else {
                    b
                }
            }
            (Some(a), None) => a,
            (None, Some(b)) => b,
            (None, None) => return Err(FsError::Corrupt("neither superblock slot is valid")),
        };

        let (used_bitmap, inode_root) =
            Self::validate_mount_candidate(&driver, cap, superblock)?;
        Ok(Self {
            driver,
            read_only,
            poisoned: false,
            superblock,
            used_bitmap,
            inode_root,
            clock_ns: superblock.txg.saturating_add(1),
            plant,
        })
    }

    fn validate_mount_candidate(
        driver: &D,
        cap: u64,
        superblock: Superblock,
    ) -> Result<([u64; BITMAP_WORDS], [u64; INODE_ROOT_LEAVES]), FsError> {
        if superblock.total_blocks > cap {
            return Err(FsError::Corrupt("superblock exceeds driver capacity"));
        }

        let mut bm_blk = Block4K::ZERO;
        driver
            .read_block(superblock.free_bitmap_pba, &mut bm_blk)
            .map_err(map_storage_err)?;
        let bm_payload = verify_block(superblock.free_bitmap_pba, BlockKind::FreeBitmap, &bm_blk)?;
        let used_bitmap = decode_u64_table::<BITMAP_WORDS>(bm_payload)?;
        if bitmap_count_ones(&used_bitmap) != superblock.used_blocks {
            return Err(FsError::Corrupt("free bitmap population disagrees with superblock"));
        }
        if !bitmap_is_set(&used_bitmap, SUPERBLOCK_SLOT_A, superblock.total_blocks)
            || !bitmap_is_set(&used_bitmap, SUPERBLOCK_SLOT_B, superblock.total_blocks)
            || !bitmap_is_set(&used_bitmap, superblock.inode_table_root_pba, superblock.total_blocks)
            || !bitmap_is_set(&used_bitmap, superblock.free_bitmap_pba, superblock.total_blocks)
        {
            return Err(FsError::Corrupt("free bitmap missing mandatory root metadata bits"));
        }

        let mut ir_blk = Block4K::ZERO;
        driver
            .read_block(superblock.inode_table_root_pba, &mut ir_blk)
            .map_err(map_storage_err)?;
        let ir_payload =
            verify_block(superblock.inode_table_root_pba, BlockKind::InodeRoot, &ir_blk)?;
        let inode_root = decode_u64_table::<INODE_ROOT_LEAVES>(ir_payload)?;

        // Verify root directory inode is present, properly addressed, and has kind `Dir`.
        let root_leaf_pba = inode_root[0];
        if root_leaf_pba < FIRST_DATA_LBA || root_leaf_pba >= superblock.total_blocks {
            return Err(FsError::Corrupt("root inode leaf PBA out of bounds"));
        }
        if !bitmap_is_set(&used_bitmap, Lba(root_leaf_pba), superblock.total_blocks) {
            return Err(FsError::Corrupt("root inode leaf missing from free bitmap"));
        }
        let mut leaf_blk = Block4K::ZERO;
        driver.read_block(Lba(root_leaf_pba), &mut leaf_blk).map_err(map_storage_err)?;
        let leaf_payload = verify_block(Lba(root_leaf_pba), BlockKind::InodeLeaf, &leaf_blk)?;
        let leaf = decode_inode_leaf(leaf_payload)?;
        let root_inode = leaf[1];
        if root_inode.id != ROOT_INODE_ID || root_inode.kind != InodeKind::Dir {
            return Err(FsError::Corrupt("root inode is missing or not a directory"));
        }
        Ok((used_bitmap, inode_root))
    }

    /// Current committed [`Superblock`] snapshot.
    #[inline]
    #[must_use]
    pub const fn superblock(&self) -> Superblock {
        self.superblock
    }

    /// Returns `true` if this filesystem was mounted via [`BlockFs::open_read_only`].
    #[inline]
    #[must_use]
    pub const fn is_read_only(&self) -> bool {
        self.read_only
    }

    /// Borrows the underlying [`BlockDriver`].
    #[inline]
    #[must_use]
    pub const fn driver(&self) -> &D {
        &self.driver
    }

    /// Mutably borrows the underlying [`BlockDriver`] (refused on read-only mounts).
    #[inline]
    pub fn driver_mut(&mut self) -> Result<&mut D, FsError> {
        if self.read_only {
            return Err(FsError::ReadOnly);
        }
        Ok(&mut self.driver)
    }

    /// Consumes the filesystem and returns the underlying [`BlockDriver`].
    #[inline]
    #[must_use]
    pub fn into_driver(self) -> D {
        self.driver
    }

    /// Sets the Rule-43 [`BlockFsPlant`] seam (production default is [`BlockFsPlant::None`]).
    #[inline]
    pub fn set_plant(&mut self, plant: BlockFsPlant) {
        self.plant = plant;
    }

    /// Audits every reachable block's 256-bit BLAKE3 checksum, verifies zero block aliasing,
    /// and proves exact bitmap accounting (zero leaked blocks, zero dangling pointers).
    pub fn audit_invariants(&self) -> Result<BlockFsAudit, FsError> {
        let mut reachable = BTreeSet::new();
        let mut verified_blocks = 0u64;

        let mark = |set: &mut BTreeSet<Lba>, lba: Lba| -> Result<(), FsError> {
            if lba.as_u64() >= self.superblock.total_blocks {
                return Err(FsError::Corrupt("audit: reachable LBA out of bounds"));
            }
            if !set.insert(lba) {
                return Err(FsError::Corrupt("audit: duplicate/aliased live block"));
            }
            Ok(())
        };

        mark(&mut reachable, SUPERBLOCK_SLOT_A)?;
        mark(&mut reachable, SUPERBLOCK_SLOT_B)?;
        mark(&mut reachable, self.superblock.inode_table_root_pba)?;
        mark(&mut reachable, self.superblock.free_bitmap_pba)?;

        let mut ir_blk = Block4K::ZERO;
        self.driver
            .read_block(self.superblock.inode_table_root_pba, &mut ir_blk)
            .map_err(map_storage_err)?;
        let ir_payload =
            verify_block(self.superblock.inode_table_root_pba, BlockKind::InodeRoot, &ir_blk)?;
        let disk_inode_root = decode_u64_table::<INODE_ROOT_LEAVES>(ir_payload)?;
        if disk_inode_root != self.inode_root {
            return Err(FsError::Corrupt("audit: on-disk inode root disagrees with cached root"));
        }
        verified_blocks += 1;

        let mut bm_blk = Block4K::ZERO;
        self.driver
            .read_block(self.superblock.free_bitmap_pba, &mut bm_blk)
            .map_err(map_storage_err)?;
        let bm_payload =
            verify_block(self.superblock.free_bitmap_pba, BlockKind::FreeBitmap, &bm_blk)?;
        let disk_bitmap = decode_u64_table::<BITMAP_WORDS>(bm_payload)?;
        if disk_bitmap != self.used_bitmap {
            return Err(FsError::Corrupt("audit: on-disk bitmap disagrees with cached bitmap"));
        }
        verified_blocks += 1;

        // Mark all allocated inode leaves and collect all live inodes in the table.
        let mut table_inodes = BTreeSet::new();
        for (leaf_idx, &leaf_pba) in disk_inode_root.iter().enumerate() {
            if leaf_pba == 0 {
                continue;
            }
            let lba = Lba(leaf_pba);
            mark(&mut reachable, lba)?;
            let mut blk = Block4K::ZERO;
            self.driver.read_block(lba, &mut blk).map_err(map_storage_err)?;
            let payload = verify_block(lba, BlockKind::InodeLeaf, &blk)?;
            verified_blocks += 1;
            let leaf = decode_inode_leaf(payload)?;
            for (slot_idx, inode) in leaf.iter().enumerate() {
                if !inode.is_empty() {
                    let expected = inode_coords(inode.id)?;
                    if expected != (leaf_idx, slot_idx) {
                        return Err(FsError::Corrupt("audit: inode placed in wrong table slot"));
                    }
                    if !table_inodes.insert(inode.id) {
                        return Err(FsError::Corrupt("audit: duplicate inode id in table"));
                    }
                }
            }
        }

        // Walk the live directory tree starting from root.
        let mut visited_inodes = BTreeSet::new();
        let mut stack = Vec::new();
        stack.push(ROOT_INODE_ID);
        let mut file_count = 0u64;
        let mut dir_count = 0u64;

        while let Some(id) = stack.pop() {
            if !visited_inodes.insert(id) {
                return Err(FsError::Corrupt("audit: cycle or hardlink in directory tree"));
            }
            let inode = self.read_inode(id)?;
            let data_kind = match inode.kind {
                InodeKind::File => {
                    file_count += 1;
                    BlockKind::DataBlock
                }
                InodeKind::Dir => {
                    dir_count += 1;
                    BlockKind::DirBlock
                }
            };

            let keep_blocks = inode.size_bytes.div_ceil(BLOCK_PAYLOAD_U64);
            let direct_u64 = DIRECT_PTRS.widen_to::<u64>();
            let ind_u64 = INDIRECT_PTRS.widen_to::<u64>();

            // Verify every direct, indirect, double-indirect, and data block owned by this inode
            // (and verify zero extents exist beyond `keep_blocks`).
            for (i, &pba) in inode.direct.iter().enumerate() {
                if pba != 0 {
                    if i.widen_to::<u64>() >= keep_blocks {
                        return Err(FsError::Corrupt("audit: direct extent beyond EOF"));
                    }
                    let lba = Lba(pba);
                    mark(&mut reachable, lba)?;
                    let mut blk = Block4K::ZERO;
                    self.driver.read_block(lba, &mut blk).map_err(map_storage_err)?;
                    let _ = verify_block(lba, data_kind, &blk)?;
                    verified_blocks += 1;
                }
            }
            if inode.indirect != 0 {
                let ind_lba = Lba(inode.indirect);
                mark(&mut reachable, ind_lba)?;
                let mut blk = Block4K::ZERO;
                self.driver.read_block(ind_lba, &mut blk).map_err(map_storage_err)?;
                let payload = verify_block(ind_lba, BlockKind::Indirect, &blk)?;
                verified_blocks += 1;
                let ptrs = decode_u64_table::<INDIRECT_PTRS>(payload)?;
                for (i, &pba) in ptrs.iter().enumerate() {
                    if pba != 0 {
                        if direct_u64 + i.widen_to::<u64>() >= keep_blocks {
                            return Err(FsError::Corrupt("audit: indirect extent beyond EOF"));
                        }
                        let lba = Lba(pba);
                        mark(&mut reachable, lba)?;
                        let mut dblk = Block4K::ZERO;
                        self.driver.read_block(lba, &mut dblk).map_err(map_storage_err)?;
                        let _ = verify_block(lba, data_kind, &dblk)?;
                        verified_blocks += 1;
                    }
                }
            }
            if inode.double_indirect != 0 {
                let dbl_lba = Lba(inode.double_indirect);
                mark(&mut reachable, dbl_lba)?;
                let mut blk = Block4K::ZERO;
                self.driver.read_block(dbl_lba, &mut blk).map_err(map_storage_err)?;
                let payload = verify_block(dbl_lba, BlockKind::DoubleIndirect, &blk)?;
                verified_blocks += 1;
                let outer_ptrs = decode_u64_table::<INDIRECT_PTRS>(payload)?;
                let double_base = direct_u64 + ind_u64;
                for (oi, &inner_pba) in outer_ptrs.iter().enumerate() {
                    if inner_pba == 0 {
                        continue;
                    }
                    let inner_lba = Lba(inner_pba);
                    mark(&mut reachable, inner_lba)?;
                    let mut iblk = Block4K::ZERO;
                    self.driver.read_block(inner_lba, &mut iblk).map_err(map_storage_err)?;
                    let ipayload = verify_block(inner_lba, BlockKind::Indirect, &iblk)?;
                    verified_blocks += 1;
                    let inner_ptrs = decode_u64_table::<INDIRECT_PTRS>(ipayload)?;
                    let group_start = double_base + oi.widen_to::<u64>() * ind_u64;
                    for (ii, &pba) in inner_ptrs.iter().enumerate() {
                        if pba != 0 {
                            if group_start + ii.widen_to::<u64>() >= keep_blocks {
                                return Err(FsError::Corrupt(
                                    "audit: double-indirect extent beyond EOF",
                                ));
                            }
                            let lba = Lba(pba);
                            mark(&mut reachable, lba)?;
                            let mut dblk = Block4K::ZERO;
                            self.driver.read_block(lba, &mut dblk).map_err(map_storage_err)?;
                            let _ = verify_block(lba, data_kind, &dblk)?;
                            verified_blocks += 1;
                        }
                    }
                }
            }

            if inode.kind == InodeKind::Dir {
                let stream = self.read_inode_stream(&inode, BlockKind::DirBlock)?;
                let entries = decode_dir_stream(&stream)?;
                for (_, child_id) in entries {
                    stack.push(child_id);
                }
            }
        }

        if visited_inodes != table_inodes {
            return Err(FsError::Corrupt("audit: orphan inode present in inode table"));
        }

        // Exact bitmap equivalence check: zero leaked blocks, zero dangling free bits.
        let mut lba_idx = 0u64;
        while lba_idx < self.superblock.total_blocks {
            let lba = Lba(lba_idx);
            let in_bm = bitmap_is_set(&self.used_bitmap, lba, self.superblock.total_blocks);
            let in_tree = reachable.contains(&lba);
            if in_bm != in_tree {
                return Err(FsError::Corrupt(if in_bm {
                    "audit: leaked block set in bitmap"
                } else {
                    "audit: live block missing from bitmap"
                }));
            }
            lba_idx += 1;
        }
        if reachable.len().widen_to::<u64>() != self.superblock.used_blocks {
            return Err(FsError::Corrupt("audit: superblock used_blocks mismatch"));
        }

        Ok(BlockFsAudit {
            txg: self.superblock.txg,
            used_blocks: self.superblock.used_blocks,
            total_blocks: self.superblock.total_blocks,
            file_count,
            dir_count,
            verified_blocks,
        })
    }

    // ---- Read-only internal helpers (zero writes to `self.driver`) ----

    fn read_block_checked_ro(
        &self,
        lba: Lba,
        kind: BlockKind,
        dst: &mut Block4K,
    ) -> Result<(), FsError> {
        if lba.as_u64() < FIRST_DATA_LBA || lba.as_u64() >= self.superblock.total_blocks {
            return Err(FsError::Corrupt("block LBA out of volume bounds"));
        }
        self.driver.read_block(lba, dst).map_err(map_storage_err)?;
        let _ = verify_block(lba, kind, dst)?;
        Ok(())
    }

    fn read_inode(&self, id: InodeId) -> Result<Inode, FsError> {
        let (leaf_idx, slot_idx) = inode_coords(id)?;
        let pba = *self.inode_root.get(leaf_idx).ok_or(FsError::Corrupt("inode leaf index"))?;
        if pba == 0 {
            return Err(FsError::NotFound);
        }
        let mut blk = Block4K::ZERO;
        self.read_block_checked_ro(Lba(pba), BlockKind::InodeLeaf, &mut blk)?;
        let payload = verify_block(Lba(pba), BlockKind::InodeLeaf, &blk)?;
        let leaf = decode_inode_leaf(payload)?;
        let inode = *leaf.get(slot_idx).ok_or(FsError::Corrupt("inode slot"))?;
        if inode.is_empty() {
            return Err(FsError::NotFound);
        }
        if inode.id != id {
            return Err(FsError::Corrupt("inode slot id mismatch"));
        }
        Ok(inode)
    }

    fn read_u64_table_ro(
        &self,
        lba: Lba,
        kind: BlockKind,
    ) -> Result<[u64; INDIRECT_PTRS], FsError> {
        let mut blk = Block4K::ZERO;
        self.read_block_checked_ro(lba, kind, &mut blk)?;
        let payload = verify_block(lba, kind, &blk)?;
        decode_u64_table::<INDIRECT_PTRS>(payload)
    }

    fn lookup_logical_pba_ro(&self, inode: &Inode, block_idx: u64) -> Result<u64, FsError> {
        let direct_u64 = DIRECT_PTRS.widen_to::<u64>();
        let ind_u64 = INDIRECT_PTRS.widen_to::<u64>();
        if block_idx < direct_u64 {
            let i = usize::try_from(block_idx).map_err(|_| FsError::FileTooLarge)?;
            return Ok(inode.direct.get(i).copied().unwrap_or(0));
        }
        let after_direct = block_idx - direct_u64;
        if after_direct < ind_u64 {
            if inode.indirect == 0 {
                return Ok(0);
            }
            let ptrs = self.read_u64_table_ro(Lba(inode.indirect), BlockKind::Indirect)?;
            let i = usize::try_from(after_direct).map_err(|_| FsError::FileTooLarge)?;
            return Ok(ptrs.get(i).copied().unwrap_or(0));
        }
        let after_single = after_direct - ind_u64;
        let outer_idx = after_single / ind_u64;
        let inner_idx = after_single % ind_u64;
        if outer_idx >= ind_u64 {
            return Err(FsError::FileTooLarge);
        }
        if inode.double_indirect == 0 {
            return Ok(0);
        }
        let outer_ptrs =
            self.read_u64_table_ro(Lba(inode.double_indirect), BlockKind::DoubleIndirect)?;
        let oi = usize::try_from(outer_idx).map_err(|_| FsError::FileTooLarge)?;
        let inner_pba = outer_ptrs.get(oi).copied().unwrap_or(0);
        if inner_pba == 0 {
            return Ok(0);
        }
        let inner_ptrs = self.read_u64_table_ro(Lba(inner_pba), BlockKind::Indirect)?;
        let ii = usize::try_from(inner_idx).map_err(|_| FsError::FileTooLarge)?;
        Ok(inner_ptrs.get(ii).copied().unwrap_or(0))
    }

    fn read_inode_stream(&self, inode: &Inode, kind: BlockKind) -> Result<Vec<u8>, FsError> {
        let total = usize::try_from(inode.size_bytes).map_err(|_| FsError::FileTooLarge)?;
        let mut out = Vec::new();
        out.try_reserve_exact(total).map_err(|_| FsError::OutOfSpace)?;
        out.resize(total, 0);
        let mut off = 0usize;
        while off < total {
            let block_idx = off.widen_to::<u64>() / BLOCK_PAYLOAD_U64;
            let chunk_len = (total - off).min(BLOCK_PAYLOAD_LEN);
            let pba = self.lookup_logical_pba_ro(inode, block_idx)?;
            if pba != 0 {
                let mut blk = Block4K::ZERO;
                self.read_block_checked_ro(Lba(pba), kind, &mut blk)?;
                let payload = verify_block(Lba(pba), kind, &blk)?;
                let copy_len = chunk_len.min(payload.len());
                if let (Some(dst), Some(src)) =
                    (out.get_mut(off..off + copy_len), payload.get(..copy_len))
                {
                    dst.copy_from_slice(src);
                }
            }
            off += chunk_len;
        }
        Ok(out)
    }

    fn resolve_path_ro(&self, path: VfsPath<'_>) -> Result<Inode, FsError> {
        let mut cur = self.read_inode(ROOT_INODE_ID)?;
        for seg in path.segments() {
            if cur.kind != InodeKind::Dir {
                return Err(FsError::NotADirectory);
            }
            let stream = self.read_inode_stream(&cur, BlockKind::DirBlock)?;
            let next_id = lookup_in_dir_stream(&stream, seg)?.ok_or(FsError::NotFound)?;
            cur = self.read_inode(next_id)?;
        }
        Ok(cur)
    }

    // ---- 2-Phase Strict-Barrier CoW Commit Execution ----

    fn ensure_writable(&self) -> Result<(), FsError> {
        if self.read_only {
            return Err(FsError::ReadOnly);
        }
        if self.poisoned {
            return Err(FsError::Io(String::from(
                "filesystem requires remount after ambiguous commit failure",
            )));
        }
        Ok(())
    }

    fn execute_commit(&mut self, prepared: PreparedFsCommit) -> Result<(), FsError> {
        let vol = BlockVol::<DEFAULT_VOLUME_BLOCKS>::grant_for_host();

        // Phase 1: Batch-write all staged data/metadata blocks in chunks of `TX_IO_BATCH_CAP`.
        let mut idx = 0usize;
        while idx < prepared.staged_writes.len() {
            let end = (idx + TX_IO_BATCH_CAP).min(prepared.staged_writes.len());
            let mut batch = IoBatch::<TX_IO_BATCH_CAP>::new();
            let mut slots = [Block4K::ZERO; TX_IO_BATCH_CAP];
            let chunk_len = end - idx;
            let expected_u16 = u16::try_from(chunk_len)
                .map_err(|_| FsError::Io(String::from("batch length overflow")))?;
            {
                let mut w = batch.writer();
                for offset in 0..chunk_len {
                    let Some(&(lba, blk)) = prepared.staged_writes.get(idx + offset) else {
                        return Err(FsError::Corrupt("staged write slice"));
                    };
                    let slot_u16 = u16::try_from(offset)
                        .map_err(|_| FsError::Io(String::from("batch slot overflow")))?;
                    if let Some(dst) = slots.get_mut(offset) {
                        *dst = blk;
                    }
                    w.push_write(lba, slot_u16)
                        .map_err(|_| FsError::Io(String::from("IO batch full")))?;
                }
            }
            let slice = slots.get_mut(..chunk_len).unwrap_or(&mut []);
            let done = self
                .driver
                .execute_batch(vol.submit_batch(&batch), slice)
                .map_err(map_storage_err)?;
            if done.completed != expected_u16 {
                return Err(FsError::Io(String::from("short data/metadata write batch")));
            }
            idx = end;
        }

        // Phase 2: Mandatory pre-superblock durability barrier (`sync()`).
        match self.plant {
            BlockFsPlant::None => {
                self.driver.execute_sync(vol.sync()).map_err(map_storage_err)?;
            }
            BlockFsPlant::SkipPreSuperblockSync => {
                // Planted bug for Rule-43 negative control: skips barrier before superblock flip.
            }
        }

        // Phase 3: Flip alternating superblock at `Lba(next_txg & 1)`.
        // Once publication starts, any write or sync failure leaves platter state ambiguous, so
        // poison this mount to forbid further writes until a clean `BlockFs::open` recovery.
        let mut sb_batch = IoBatch::<1>::new();
        sb_batch
            .writer()
            .push_write(prepared.sb_lba, 0)
            .map_err(|_| FsError::Io(String::from("superblock batch full")))?;
        let mut sb_slots = [prepared.sb_block];
        match self.driver.execute_batch(vol.submit_batch(&sb_batch), &mut sb_slots) {
            Ok(done) if done.completed == 1 => {}
            Ok(_) => {
                self.poisoned = true;
                return Err(FsError::Io(String::from("short superblock write batch")));
            }
            Err(err) => {
                self.poisoned = true;
                return Err(map_storage_err(err));
            }
        }

        // Phase 4: Post-superblock durability barrier (`sync()`).
        if let Err(err) = self.driver.execute_sync(vol.sync()) {
            self.poisoned = true;
            return Err(map_storage_err(err));
        }

        // Commit point is now durable on platter: promote in-memory committed state.
        self.superblock = prepared.next_superblock;
        self.used_bitmap = prepared.next_bitmap;
        self.inode_root = prepared.next_inode_root;
        self.clock_ns = self.clock_ns.saturating_add(1);

        // Phase 5: Best-effort reclamation of superseded blocks via `trim()`.
        // The commit is already durable and `next_bitmap` already marks these blocks free, so a
        // trim error never rolls back or fails the committed mutation.
        for old_lba in prepared.to_free {
            if self.driver.execute_trim(vol.trim(old_lba, 1)).is_err() {
                break;
            }
        }
        Ok(())
    }

    fn run_tx<R>(&mut self, build: impl FnOnce(&mut FsTx, &D) -> Result<R, FsError>) -> Result<R, FsError> {
        self.ensure_writable()?;
        let mut tx = FsTx::begin(self)?;
        let out = build(&mut tx, &self.driver)?;
        let prepared = tx.finalize()?;
        self.execute_commit(prepared)?;
        Ok(out)
    }
}

// ============================================================================
// ReadOnlyFileSystem & FileSystem Implementations for BlockFs<D>
// ============================================================================

impl<D: BlockDriver> ReadOnlyFileSystem for BlockFs<D> {
    fn stat(&self, path: VfsPath<'_>) -> Result<FileMeta, FsError> {
        let inode = self.resolve_path_ro(path)?;
        Ok(FileMeta {
            kind: inode.kind.to_file_kind(),
            size: match inode.kind {
                InodeKind::File => inode.size_bytes,
                InodeKind::Dir => 0,
            },
            created_ns: inode.created_ns,
            modified_ns: inode.modified_ns,
            ino: inode.id.0,
        })
    }

    fn read_file(&self, path: VfsPath<'_>, offset: u64, buf: &mut [u8]) -> Result<usize, FsError> {
        let inode = self.resolve_path_ro(path)?;
        if inode.kind != InodeKind::File {
            return Err(FsError::IsADirectory);
        }
        if offset >= inode.size_bytes || buf.is_empty() {
            return Ok(0);
        }
        let avail_u64 = inode.size_bytes - offset;
        let to_read = usize::try_from(avail_u64).unwrap_or(usize::MAX).min(buf.len());
        let mut read_done = 0usize;
        let mut cur_off = offset;

        while read_done < to_read {
            let block_idx = cur_off / BLOCK_PAYLOAD_U64;
            let in_block =
                usize::try_from(cur_off % BLOCK_PAYLOAD_U64).map_err(|_| FsError::FileTooLarge)?;
            let chunk = (BLOCK_PAYLOAD_LEN - in_block).min(to_read - read_done);

            let pba = self.lookup_logical_pba_ro(&inode, block_idx)?;
            if pba == 0 {
                // Sparse zero hole: zero-fill without issuing any block read!
                if let Some(dst) = buf.get_mut(read_done..read_done + chunk) {
                    dst.fill(0);
                }
            } else {
                let mut blk = Block4K::ZERO;
                self.read_block_checked_ro(Lba(pba), BlockKind::DataBlock, &mut blk)?;
                let payload = verify_block(Lba(pba), BlockKind::DataBlock, &blk)?;
                if let Some(dst) = buf.get_mut(read_done..read_done + chunk) {
                    dst.fill(0);
                    if in_block < payload.len() {
                        let copy_len = chunk.min(payload.len() - in_block);
                        if let (Some(d), Some(s)) =
                            (dst.get_mut(..copy_len), payload.get(in_block..in_block + copy_len))
                        {
                            d.copy_from_slice(s);
                        }
                    }
                }
            }
            read_done += chunk;
            cur_off += chunk.widen_to::<u64>();
        }
        Ok(read_done)
    }

    fn read_dir(&self, path: VfsPath<'_>) -> Result<Vec<DirEntry>, FsError> {
        let dir_inode = self.resolve_path_ro(path)?;
        if dir_inode.kind != InodeKind::Dir {
            return Err(FsError::NotADirectory);
        }
        let stream = self.read_inode_stream(&dir_inode, BlockKind::DirBlock)?;
        let raw_entries = decode_dir_stream(&stream)?;
        let mut out = Vec::with_capacity(raw_entries.len());
        for (name, child_id) in raw_entries {
            let child = self.read_inode(child_id)?;
            out.push(DirEntry {
                name,
                kind: child.kind.to_file_kind(),
                size: match child.kind {
                    InodeKind::File => child.size_bytes,
                    InodeKind::Dir => 0,
                },
                ino: child.id.0,
            });
        }
        Ok(out)
    }
}

impl<D: BlockDriver> FileSystem for BlockFs<D> {
    fn write_file(
        &mut self,
        path: VfsPath<'_>,
        offset: u64,
        data: &[u8],
    ) -> Result<usize, FsError> {
        self.ensure_writable()?;
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        self.run_tx(|tx, driver| {
            let (parent_id, name) = tx.resolve_parent(driver, path)?;
            let mut parent_inode = tx.require_inode(driver, parent_id)?;
            let mut entries = tx.read_dir_entries(driver, &parent_inode)?;

            match entries.binary_search_by(|(n, _)| n.as_bytes().cmp(name.as_bytes())) {
                Ok(pos) => {
                    let child_id = entries.get(pos).ok_or(FsError::NotFound)?.1;
                    let mut inode = tx.require_inode(driver, child_id)?;
                    if inode.kind != InodeKind::File {
                        return Err(FsError::IsADirectory);
                    }
                    tx.write_inode_range(driver, &mut inode, BlockKind::DataBlock, offset, data)?;
                    tx.put_inode(driver, inode)?;
                }
                Err(insert_pos) => {
                    let new_id = tx.alloc_inode_id(driver)?;
                    let mut inode = Inode::EMPTY;
                    inode.id = new_id;
                    inode.kind = InodeKind::File;
                    inode.created_ns = tx.clock_ns;
                    inode.modified_ns = tx.clock_ns;
                    inode.generation = 1;
                    tx.write_inode_range(driver, &mut inode, BlockKind::DataBlock, offset, data)?;
                    tx.put_inode(driver, inode)?;
                    entries.insert(insert_pos, (String::from(name), new_id));
                    tx.write_dir_entries(driver, &mut parent_inode, &entries)?;
                    tx.put_inode(driver, parent_inode)?;
                }
            }
            Ok(data.len())
        })
    }

    fn write_all(&mut self, path: VfsPath<'_>, data: &[u8]) -> Result<(), FsError> {
        self.ensure_writable()?;
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        self.run_tx(|tx, driver| {
            let (parent_id, name) = tx.resolve_parent(driver, path)?;
            let mut parent_inode = tx.require_inode(driver, parent_id)?;
            let mut entries = tx.read_dir_entries(driver, &parent_inode)?;

            match entries.binary_search_by(|(n, _)| n.as_bytes().cmp(name.as_bytes())) {
                Ok(pos) => {
                    let child_id = entries.get(pos).ok_or(FsError::NotFound)?.1;
                    let mut inode = tx.require_inode(driver, child_id)?;
                    if inode.kind != InodeKind::File {
                        return Err(FsError::IsADirectory);
                    }
                    tx.replace_inode_stream(driver, &mut inode, BlockKind::DataBlock, data)?;
                    tx.put_inode(driver, inode)?;
                }
                Err(insert_pos) => {
                    let new_id = tx.alloc_inode_id(driver)?;
                    let mut inode = Inode::EMPTY;
                    inode.id = new_id;
                    inode.kind = InodeKind::File;
                    inode.created_ns = tx.clock_ns;
                    inode.modified_ns = tx.clock_ns;
                    inode.generation = 1;
                    if !data.is_empty() {
                        tx.write_inode_range(driver, &mut inode, BlockKind::DataBlock, 0, data)?;
                    }
                    tx.put_inode(driver, inode)?;
                    entries.insert(insert_pos, (String::from(name), new_id));
                    tx.write_dir_entries(driver, &mut parent_inode, &entries)?;
                    tx.put_inode(driver, parent_inode)?;
                }
            }
            Ok(())
        })
    }

    fn truncate(&mut self, path: VfsPath<'_>, len: u64) -> Result<(), FsError> {
        self.ensure_writable()?;
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        self.run_tx(|tx, driver| {
            let id = tx.resolve_path(driver, path)?;
            let mut inode = tx.require_inode(driver, id)?;
            if inode.kind != InodeKind::File {
                return Err(FsError::IsADirectory);
            }
            tx.truncate_inode_bytes(driver, &mut inode, BlockKind::DataBlock, len)?;
            tx.put_inode(driver, inode)?;
            Ok(())
        })
    }

    fn create_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        self.ensure_writable()?;
        if path.is_root() {
            return Err(FsError::AlreadyExists);
        }
        self.run_tx(|tx, driver| {
            let (parent_id, name) = tx.resolve_parent(driver, path)?;
            let mut parent_inode = tx.require_inode(driver, parent_id)?;
            let mut entries = tx.read_dir_entries(driver, &parent_inode)?;

            let insert_pos = match entries.binary_search_by(|(n, _)| n.as_bytes().cmp(name.as_bytes())) {
                Ok(_) => return Err(FsError::AlreadyExists),
                Err(pos) => pos,
            };

            let new_id = tx.alloc_inode_id(driver)?;
            let mut dir_inode = Inode::EMPTY;
            dir_inode.id = new_id;
            dir_inode.kind = InodeKind::Dir;
            dir_inode.created_ns = tx.clock_ns;
            dir_inode.modified_ns = tx.clock_ns;
            dir_inode.generation = 1;
            tx.write_dir_entries(driver, &mut dir_inode, &[])?;
            tx.put_inode(driver, dir_inode)?;

            entries.insert(insert_pos, (String::from(name), new_id));
            tx.write_dir_entries(driver, &mut parent_inode, &entries)?;
            tx.put_inode(driver, parent_inode)?;
            Ok(())
        })
    }

    fn create_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        self.ensure_writable()?;
        if path.is_root() {
            return Ok(());
        }
        let mut current = crate::vfs::VfsPathBuf::root();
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

    fn remove_file(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        self.ensure_writable()?;
        if path.is_root() {
            return Err(FsError::IsADirectory);
        }
        self.run_tx(|tx, driver| {
            let (parent_id, name) = tx.resolve_parent(driver, path)?;
            let mut parent_inode = tx.require_inode(driver, parent_id)?;
            let mut entries = tx.read_dir_entries(driver, &parent_inode)?;

            let pos = entries
                .binary_search_by(|(n, _)| n.as_bytes().cmp(name.as_bytes()))
                .map_err(|_| FsError::NotFound)?;
            let child_id = entries.get(pos).ok_or(FsError::NotFound)?.1;
            let mut child = tx.require_inode(driver, child_id)?;
            if child.kind != InodeKind::File {
                return Err(FsError::IsADirectory);
            }

            entries.remove(pos);
            tx.write_dir_entries(driver, &mut parent_inode, &entries)?;
            tx.put_inode(driver, parent_inode)?;
            tx.free_blocks_from(driver, &mut child, 0)?;
            tx.clear_inode(driver, child_id)?;
            Ok(())
        })
    }

    fn remove_dir(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        self.ensure_writable()?;
        if path.is_root() {
            return Err(FsError::InvalidOperation("cannot remove root directory"));
        }
        self.run_tx(|tx, driver| {
            let (parent_id, name) = tx.resolve_parent(driver, path)?;
            let mut parent_inode = tx.require_inode(driver, parent_id)?;
            let mut entries = tx.read_dir_entries(driver, &parent_inode)?;

            let pos = entries
                .binary_search_by(|(n, _)| n.as_bytes().cmp(name.as_bytes()))
                .map_err(|_| FsError::NotFound)?;
            let child_id = entries.get(pos).ok_or(FsError::NotFound)?.1;
            let mut child = tx.require_inode(driver, child_id)?;
            if child.kind != InodeKind::Dir {
                return Err(FsError::NotADirectory);
            }
            let child_entries = tx.read_dir_entries(driver, &child)?;
            if !child_entries.is_empty() {
                return Err(FsError::DirectoryNotEmpty);
            }

            entries.remove(pos);
            tx.write_dir_entries(driver, &mut parent_inode, &entries)?;
            tx.put_inode(driver, parent_inode)?;
            tx.free_blocks_from(driver, &mut child, 0)?;
            tx.clear_inode(driver, child_id)?;
            Ok(())
        })
    }

    fn remove_dir_all(&mut self, path: VfsPath<'_>) -> Result<(), FsError> {
        self.ensure_writable()?;
        if path.is_root() {
            return Err(FsError::InvalidOperation("cannot remove root directory"));
        }
        self.run_tx(|tx, driver| {
            let (parent_id, name) = tx.resolve_parent(driver, path)?;
            let mut parent_inode = tx.require_inode(driver, parent_id)?;
            let mut entries = tx.read_dir_entries(driver, &parent_inode)?;

            let pos = entries
                .binary_search_by(|(n, _)| n.as_bytes().cmp(name.as_bytes()))
                .map_err(|_| FsError::NotFound)?;
            let child_id = entries.get(pos).ok_or(FsError::NotFound)?.1;
            let child = tx.require_inode(driver, child_id)?;
            if child.kind != InodeKind::Dir {
                return Err(FsError::NotADirectory);
            }

            entries.remove(pos);
            tx.write_dir_entries(driver, &mut parent_inode, &entries)?;
            tx.put_inode(driver, parent_inode)?;
            tx.destroy_inode_subtree(driver, child_id)?;
            Ok(())
        })
    }

    fn rename(&mut self, from: VfsPath<'_>, to: VfsPath<'_>) -> Result<(), FsError> {
        self.ensure_writable()?;
        if from.is_root() || to.is_root() {
            return Err(FsError::InvalidOperation("cannot rename root directory"));
        }
        if to.is_descendant_of(from) {
            return Err(FsError::InvalidOperation(
                "cannot rename directory into its own descendant",
            ));
        }
        if from == to {
            let _ = self.stat(from)?;
            return Ok(());
        }

        // Single atomic CoW superblock commit updating source dir, dest dir, and any replaced inode!
        self.run_tx(|tx, driver| {
            let (from_parent_id, from_name) = tx.resolve_parent(driver, from)?;
            let (to_parent_id, to_name) = tx.resolve_parent(driver, to)?;

            let mut from_parent = tx.require_inode(driver, from_parent_id)?;
            let mut from_entries = tx.read_dir_entries(driver, &from_parent)?;
            let from_pos = from_entries
                .binary_search_by(|(n, _)| n.as_bytes().cmp(from_name.as_bytes()))
                .map_err(|_| FsError::NotFound)?;
            let moving_id = from_entries.get(from_pos).ok_or(FsError::NotFound)?.1;
            let moving_inode = tx.require_inode(driver, moving_id)?;

            if from_parent_id == to_parent_id {
                let replaced_id = match from_entries
                    .binary_search_by(|(n, _)| n.as_bytes().cmp(to_name.as_bytes()))
                {
                    Ok(to_pos) => {
                        let existing_id = from_entries.get(to_pos).ok_or(FsError::NotFound)?.1;
                        let existing_inode = tx.require_inode(driver, existing_id)?;
                        validate_rename_replace(tx, driver, moving_inode.kind, &existing_inode)?;
                        Some((to_pos, existing_id))
                    }
                    Err(_) => None,
                };

                from_entries.remove(from_pos);
                if let Some((_, existing_id)) = replaced_id {
                    if let Ok(new_to_pos) = from_entries
                        .binary_search_by(|(n, _)| n.as_bytes().cmp(to_name.as_bytes()))
                        && let Some(slot) = from_entries.get_mut(new_to_pos)
                    {
                        slot.1 = moving_id;
                    }
                    let mut existing_inode = tx.require_inode(driver, existing_id)?;
                    tx.free_blocks_from(driver, &mut existing_inode, 0)?;
                    tx.clear_inode(driver, existing_id)?;
                } else {
                    let insert_pos = match from_entries
                        .binary_search_by(|(n, _)| n.as_bytes().cmp(to_name.as_bytes()))
                    {
                        Ok(p) | Err(p) => p,
                    };
                    from_entries.insert(insert_pos, (String::from(to_name), moving_id));
                }

                tx.write_dir_entries(driver, &mut from_parent, &from_entries)?;
                tx.put_inode(driver, from_parent)?;
            } else {
                let mut to_parent = tx.require_inode(driver, to_parent_id)?;
                let mut to_entries = tx.read_dir_entries(driver, &to_parent)?;

                let replaced_id = match to_entries
                    .binary_search_by(|(n, _)| n.as_bytes().cmp(to_name.as_bytes()))
                {
                    Ok(to_pos) => {
                        let existing_id = to_entries.get(to_pos).ok_or(FsError::NotFound)?.1;
                        let existing_inode = tx.require_inode(driver, existing_id)?;
                        validate_rename_replace(tx, driver, moving_inode.kind, &existing_inode)?;
                        if let Some(slot) = to_entries.get_mut(to_pos) {
                            slot.1 = moving_id;
                        }
                        Some(existing_id)
                    }
                    Err(insert_pos) => {
                        to_entries.insert(insert_pos, (String::from(to_name), moving_id));
                        None
                    }
                };

                from_entries.remove(from_pos);
                tx.write_dir_entries(driver, &mut from_parent, &from_entries)?;
                tx.put_inode(driver, from_parent)?;
                tx.write_dir_entries(driver, &mut to_parent, &to_entries)?;
                tx.put_inode(driver, to_parent)?;

                if let Some(existing_id) = replaced_id {
                    let mut existing_inode = tx.require_inode(driver, existing_id)?;
                    tx.free_blocks_from(driver, &mut existing_inode, 0)?;
                    tx.clear_inode(driver, existing_id)?;
                }
            }
            Ok(())
        })
    }

    fn sync(&mut self) -> Result<(), FsError> {
        self.ensure_writable()?;
        let vol = BlockVol::<DEFAULT_VOLUME_BLOCKS>::grant_for_host();
        self.driver.execute_sync(vol.sync()).map_err(map_storage_err)
    }
}

fn validate_rename_replace<D: BlockDriver>(
    tx: &FsTx,
    driver: &D,
    from_kind: InodeKind,
    to_inode: &Inode,
) -> Result<(), FsError> {
    match (from_kind, to_inode.kind) {
        (InodeKind::File, InodeKind::Dir) => Err(FsError::IsADirectory),
        (InodeKind::Dir, InodeKind::File) => Err(FsError::NotADirectory),
        (InodeKind::Dir, InodeKind::Dir) => {
            if !tx.read_dir_entries(driver, to_inode)?.is_empty() {
                return Err(FsError::DirectoryNotEmpty);
            }
            Ok(())
        }
        (InodeKind::File, InodeKind::File) => Ok(()),
    }
}

// ============================================================================
// Rule-43 Crash, Torn-Write, Indirect-Extent & Planted-Bug DST Suite
// ============================================================================

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::format;
    use alloc::string::String;
    use alloc::vec::Vec;

    use blaze_int::Int as _;
    use blaze_sim::{Broke, Config};

    use super::{BLOCK_PAYLOAD_U64, BlockFs, BlockFsPlant, DIRECT_PTRS, INDIRECT_PTRS};
    use crate::storage::{
        BatchDone, Block4K, BlockBatchReq, BlockDriver, BlockSyncReq, BlockTrimReq, IoOp, Lba,
        SimBlockVol, StorageError,
    };
    use crate::vfs::{FileKind, FileSystem, FsError, MemFs, ReadOnlyFileSystem, VfsPath, VfsPathBuf};

    /// Heap-backed `BlockDriver` for multi-megabyte dense file & double-indirect extent tests
    /// without consuming thread stack space.
    struct HeapBlockVol {
        blocks: Vec<Block4K>,
    }

    impl HeapBlockVol {
        fn new(num_blocks: usize) -> Self {
            Self { blocks: alloc::vec![Block4K::ZERO; num_blocks] }
        }
    }

    impl BlockDriver for HeapBlockVol {
        fn capacity_blocks(&self) -> u64 {
            self.blocks.len().widen_to::<u64>()
        }

        fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError> {
            let idx = usize::try_from(lba.as_u64()).map_err(|_| StorageError::OutOfBounds)?;
            let blk = self.blocks.get(idx).ok_or(StorageError::OutOfBounds)?;
            *dst = *blk;
            Ok(())
        }

        fn execute_batch<const CAP: usize>(
            &mut self,
            req: BlockBatchReq<CAP>,
            slots: &mut [Block4K],
        ) -> Result<BatchDone, StorageError> {
            let batch = req.into_batch();
            let mut done = 0u16;
            for &op in batch.as_slice() {
                match op {
                    IoOp::Read { lba, slot } => {
                        let num_slots = slots.len();
                        let dst = slots
                            .get_mut(usize::from(slot))
                            .ok_or(StorageError::InvalidSlot { slot, slots: num_slots })?;
                        self.read_block(lba, dst)?;
                    }
                    IoOp::Write { lba, slot } => {
                        let num_slots = slots.len();
                        let src = slots
                            .get(usize::from(slot))
                            .ok_or(StorageError::InvalidSlot { slot, slots: num_slots })?;
                        let idx =
                            usize::try_from(lba.as_u64()).map_err(|_| StorageError::OutOfBounds)?;
                        let dst = self.blocks.get_mut(idx).ok_or(StorageError::OutOfBounds)?;
                        *dst = *src;
                    }
                    IoOp::Trim { start, count } => {
                        let start_idx = usize::try_from(start.as_u64())
                            .map_err(|_| StorageError::OutOfBounds)?;
                        let count_usize = usize::try_from(count)
                            .map_err(|_| StorageError::OutOfBounds)?;
                        for i in 0..count_usize {
                            if let Some(dst) = self.blocks.get_mut(start_idx + i) {
                                *dst = Block4K::ZERO;
                            }
                        }
                    }
                }
                done = done.saturating_add(1);
            }
            Ok(BatchDone { completed: done })
        }

        fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError> {
            req.consume();
            Ok(())
        }

        fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError> {
            let (start, count) = req.into_parts();
            let start_idx =
                usize::try_from(start.as_u64()).map_err(|_| StorageError::OutOfBounds)?;
            let count_usize =
                usize::try_from(count).map_err(|_| StorageError::OutOfBounds)?;
            for i in 0..count_usize {
                if let Some(dst) = self.blocks.get_mut(start_idx + i) {
                    *dst = Block4K::ZERO;
                }
            }
            Ok(count)
        }
    }

    /// Strict read-only `BlockDriver` wrapper (simulates `TimeTravelVolume::open_at(snap)`),
    /// asserting that zero writes, syncs, or trims ever reach the underlying volume.
    struct ReadOnlyBlockDriver<'a, D: BlockDriver> {
        inner: &'a D,
    }

    impl<D: BlockDriver> BlockDriver for ReadOnlyBlockDriver<'_, D> {
        fn capacity_blocks(&self) -> u64 {
            self.inner.capacity_blocks()
        }

        fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError> {
            self.inner.read_block(lba, dst)
        }

        fn execute_batch<const CAP: usize>(
            &mut self,
            req: BlockBatchReq<CAP>,
            _slots: &mut [Block4K],
        ) -> Result<BatchDone, StorageError> {
            let _batch = req.into_batch();
            panic!("read-only BlockFs must never call execute_batch")
        }

        fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError> {
            req.consume();
            panic!("read-only BlockFs must never call execute_sync")
        }

        fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError> {
            let _parts = req.into_parts();
            panic!("read-only BlockFs must never call execute_trim")
        }
    }

    /// Deterministic crash-injection seam over `SimBlockVol` that triggers a power loss during
    /// real production `FileSystem` trait calls at exact commit phases!
    #[derive(Clone, Copy, Debug)]
    enum CrashTrigger {
        None,
        /// Crash after writing `prefix` blocks inside the first data batch (Phase 1 partial).
        MidDataBatch { prefix: usize, crash_seed: u64 },
        /// Crash right before the Phase 2 pre-superblock `sync()` barrier.
        BeforePreSbSync { crash_seed: u64 },
        /// Crash right before the Phase 4 post-superblock `sync()` barrier (superblock unsynced!).
        BeforePostSbSync { crash_seed: u64 },
        /// Crash right before the Phase 5 `trim()` call (commit already durable!).
        BeforeTrim { crash_seed: u64 },
    }

    struct CrashSimDriver<const BLOCKS: usize, const UNSYNCED: usize> {
        sim: SimBlockVol<BLOCKS, UNSYNCED>,
        trigger: CrashTrigger,
        sync_seen: u32,
        crashed: bool,
        dropped_total: usize,
        torn_total: usize,
        persisted_total: usize,
    }

    impl<const BLOCKS: usize, const UNSYNCED: usize> CrashSimDriver<BLOCKS, UNSYNCED> {
        fn new() -> Self {
            Self {
                sim: SimBlockVol::new(),
                trigger: CrashTrigger::None,
                sync_seen: 0,
                crashed: false,
                dropped_total: 0,
                torn_total: 0,
                persisted_total: 0,
            }
        }

        fn arm(&mut self, trigger: CrashTrigger) {
            self.trigger = trigger;
            self.sync_seen = 0;
            self.crashed = false;
        }

        fn fire_crash(&mut self, seed: u64) -> StorageError {
            let report = self.sim.crash(seed);
            self.dropped_total += report.dropped;
            self.torn_total += report.torn;
            self.persisted_total += report.persisted;
            self.crashed = true;
            self.trigger = CrashTrigger::None;
            StorageError::BatchFull
        }
    }

    impl<const BLOCKS: usize, const UNSYNCED: usize> BlockDriver
        for CrashSimDriver<BLOCKS, UNSYNCED>
    {
        fn capacity_blocks(&self) -> u64 {
            self.sim.capacity_blocks()
        }

        fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError> {
            self.sim.read_block(lba, dst)
        }

        fn execute_batch<const CAP: usize>(
            &mut self,
            req: BlockBatchReq<CAP>,
            slots: &mut [Block4K],
        ) -> Result<BatchDone, StorageError> {
            if let CrashTrigger::MidDataBatch { prefix, crash_seed } = self.trigger {
                let batch = req.into_batch();
                let ops = batch.as_slice();
                let take = prefix.min(ops.len());
                for op in ops.get(..take).unwrap_or(&[]) {
                    if let IoOp::Write { lba, slot } = *op {
                        if let Some(blk) = slots.get(usize::from(slot)) {
                            self.sim.write_unsynced(lba, blk).expect("partial crash prefix write");
                        }
                    }
                }
                return Err(self.fire_crash(crash_seed));
            }
            self.sim.execute_batch(req, slots)
        }

        fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError> {
            self.sync_seen += 1;
            match self.trigger {
                CrashTrigger::BeforePreSbSync { crash_seed } if self.sync_seen == 1 => {
                    req.consume();
                    return Err(self.fire_crash(crash_seed));
                }
                CrashTrigger::BeforePostSbSync { crash_seed } if self.sync_seen == 2 => {
                    req.consume();
                    return Err(self.fire_crash(crash_seed));
                }
                CrashTrigger::None
                | CrashTrigger::MidDataBatch { .. }
                | CrashTrigger::BeforePreSbSync { .. }
                | CrashTrigger::BeforePostSbSync { .. }
                | CrashTrigger::BeforeTrim { .. } => {}
            }
            self.sim.execute_sync(req)
        }

        fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError> {
            if let CrashTrigger::BeforeTrim { crash_seed } = self.trigger {
                let _parts = req.into_parts();
                return Err(self.fire_crash(crash_seed));
            }
            self.sim.execute_trim(req)
        }
    }

    fn p(raw: &str) -> VfsPath<'_> {
        VfsPath::parse(raw).expect("valid test VfsPath")
    }

    /// Recursively snapshots an entire filesystem tree into a canonical sorted map of
    /// `(path -> None for dir | Some(bytes) for file)` for oracle equivalence comparison.
    fn snapshot_tree<F: ReadOnlyFileSystem>(
        fs: &F,
    ) -> Result<BTreeMap<String, Option<Vec<u8>>>, FsError> {
        let mut out = BTreeMap::new();
        let mut stack = Vec::new();
        stack.push(VfsPathBuf::root());
        while let Some(dir) = stack.pop() {
            let entries = fs.read_dir(dir.as_path())?;
            for entry in entries {
                let child = dir.join_segment(entry.name.as_str())?;
                match entry.kind {
                    FileKind::Dir => {
                        out.insert(String::from(child.as_str()), None);
                        stack.push(child);
                    }
                    FileKind::File => {
                        let bytes = fs.read_all(child.as_path())?;
                        out.insert(String::from(child.as_str()), Some(bytes));
                    }
                }
            }
        }
        Ok(out)
    }

    #[test]
    fn block_fs_sparse_holes_and_multi_megabyte_double_indirect_files() {
        // 1. Multi-megabyte sparse file on a tiny 64-block volume (proves holes allocate 0 blocks!).
        let sim = SimBlockVol::<64, 32>::new();
        let mut tiny_fs = BlockFs::format(sim).expect("format tiny volume");
        let sparse_off: u64 = 2 * 1024 * 1024;
        tiny_fs.write_file(p("sparse.bin"), sparse_off, b"tail-marker").expect("sparse write");
        let meta = tiny_fs.stat(p("sparse.bin")).expect("stat sparse");
        assert_eq!(meta.size, sparse_off + 11);

        let mut hole_buf = [0xAAu8; 64];
        assert_eq!(tiny_fs.read_file(p("sparse.bin"), 4096, &mut hole_buf).expect("read hole"), 64);
        assert_eq!(hole_buf, [0u8; 64]);

        let mut tail_buf = [0u8; 11];
        assert_eq!(
            tiny_fs.read_file(p("sparse.bin"), sparse_off, &mut tail_buf).expect("read tail"),
            11
        );
        assert_eq!(&tail_buf, b"tail-marker");
        let _ = tiny_fs.audit_invariants().expect("sparse audit");

        // 2. Dense multi-megabyte file crossing direct (12) + single-indirect (500) into
        //    double-indirect (>= 512 blocks = > 2.048 MB)!
        let target_blocks = DIRECT_PTRS + INDIRECT_PTRS + 16; // 528 blocks = 2,112,000 bytes
        let vol = HeapBlockVol::new(2048);
        let mut big_fs = BlockFs::format(vol).expect("format 8 MiB heap volume");
        let total_bytes = target_blocks * 4000;
        let mut payload = Vec::with_capacity(total_bytes);
        for i in 0..total_bytes {
            let b = u8::try_from((i.wrapping_mul(31) ^ (i >> 8)) & 0xFF).unwrap_or(0);
            payload.push(b);
        }
        big_fs.write_all(p("big.dat"), &payload).expect("write >2 MiB dense file");
        assert_eq!(big_fs.read_all(p("big.dat")).expect("read >2 MiB"), payload);
        let audit_full = big_fs.audit_invariants().expect("audit after >2 MiB write");
        assert!(audit_full.used_blocks > 530);

        // Truncate down into direct range and verify every indirect + double-indirect block is freed!
        big_fs.truncate(p("big.dat"), 100).expect("truncate down");
        assert_eq!(big_fs.read_all(p("big.dat")).expect("read truncated"), &payload[..100]);
        let audit_small = big_fs.audit_invariants().expect("audit after truncate");
        assert!(audit_small.used_blocks < 20, "all indirect blocks must be reclaimed");

        // Grow back up via truncate and verify zero-fill of truncated tail!
        big_fs.truncate(p("big.dat"), 8192).expect("truncate up");
        let grown = big_fs.read_all(p("big.dat")).expect("read grown");
        assert_eq!(grown.len(), 8192);
        assert_eq!(&grown[..100], &payload[..100]);
        assert!(grown[100..].iter().all(|&b| b == 0));

        // Mount read-only over a zero-write `ReadOnlyBlockDriver` and verify reads & read-only refusal!
        let ro_drv = ReadOnlyBlockDriver { inner: big_fs.driver() };
        let mut ro_fs = BlockFs::open_read_only(ro_drv).expect("read-only mount");
        assert!(ro_fs.is_read_only());
        assert!(matches!(ro_fs.driver_mut(), Err(FsError::ReadOnly)));
        assert_eq!(ro_fs.read_all(p("big.dat")).expect("ro read"), grown);
        assert_eq!(ro_fs.write_all(p("x"), b"no"), Err(FsError::ReadOnly));
        assert_eq!(ro_fs.create_dir_all(VfsPath::ROOT), Err(FsError::ReadOnly));
        assert_eq!(ro_fs.remove_file(p("big.dat")), Err(FsError::ReadOnly));
        assert_eq!(ro_fs.sync(), Err(FsError::ReadOnly));
        let _ = ro_fs.audit_invariants().expect("ro audit");
    }

    #[test]
    fn block_fs_detects_bitflip_and_recovers_from_torn_superblock() {
        let mut drv = CrashSimDriver::<64, 32>::new();
        drv.arm(CrashTrigger::None);
        let mut fs = BlockFs::format(drv).expect("format");
        fs.write_all(p("a.txt"), b"v1").expect("write v1");
        let txg_v1 = fs.superblock().txg;

        // Crash mid-superblock-write while committing `v2` (BEFORE Phase 5 trims `v1`'s blocks!).
        fs.driver_mut()
            .expect("writable")
            .arm(CrashTrigger::BeforePostSbSync { crash_seed: 1234 });
        let write_v2 = fs.write_all(p("a.txt"), b"v2");
        assert!(write_v2.is_err(), "mid-superblock crash must fail commit");
        // Poisoned mount must refuse further writes until cleanly remounted!
        assert!(fs.write_all(p("poison.txt"), b"x").is_err());

        // Explicitly corrupt the newer superblock slot `(txg_v1 + 1) & 1` so recovery MUST fall
        // back to the intact prior superblock (`txg_v1`), whose tree was never trimmed!
        let mut sim = fs.into_driver().sim;
        let newer_slot = Lba((txg_v1 + 1) & 1);
        sim.inject_bitflip(newer_slot, 200).expect("corrupt newer sb");
        let recovered = BlockFs::open(sim).expect("fallback to prior superblock");
        assert_eq!(recovered.superblock().txg, txg_v1);
        assert_eq!(recovered.read_all(p("a.txt")).expect("read v1"), b"v1");
        let _ = recovered.audit_invariants().expect("audit after sb fallback");

        // Locate the EXACT live data block pointer of `a.txt` and flip a bit in its payload.
        let live_inode = recovered.resolve_path_ro(p("a.txt")).expect("resolve live a.txt");
        let target = Lba(live_inode.direct[0]);
        assert!(target.as_u64() >= 2, "a.txt must have a live direct data block");
        let mut sim2 = recovered.into_driver();
        sim2.inject_bitflip(target, 70).expect("flip live data bit");
        let fs_bad = BlockFs::open(sim2).expect("open succeeds before reading corrupted data");
        assert!(matches!(fs_bad.read_all(p("a.txt")), Err(FsError::Corrupt(_))));
        assert!(matches!(fs_bad.audit_invariants(), Err(FsError::Corrupt(_))));
    }

    /// Randomized crash & torn-write DST on `BlockFs<SimBlockVol>` using `blaze-sim`:
    /// drives randomized create/write/truncate/mkdir/rename/remove + mid-commit crashes across
    /// all 4 crash phases, verifying atomic POSIX rename, zero torn files, zero leaked blocks,
    /// and read-only mount recovery!
    #[test]
    fn block_fs_crash_and_torn_write_dst() {
        const NAMES: [&str; 6] = ["alpha", "beta", "gamma", "dir_a/x", "dir_a/y", "dir_b/z"];

        blaze_sim::check(Config::cases(64), |tape| {
            let mut drv = CrashSimDriver::<128, 64>::new();
            drv.arm(CrashTrigger::None);
            let mut fs = BlockFs::format(drv).expect("format");
            let mut model = MemFs::new();

            // Pre-create two directories in both fs and model.
            fs.create_dir(p("dir_a")).expect("mkdir dir_a");
            fs.create_dir(p("dir_b")).expect("mkdir dir_b");
            model.create_dir(p("dir_a")).expect("model mkdir dir_a");
            model.create_dir(p("dir_b")).expect("model mkdir dir_b");

            let steps = usize::try_from(tape.int_in(4..=18u64, "steps")).unwrap_or(6);
            for step in 0..steps {
                let op = tape.int_in(0..=6u64, "op");
                let crash_mode = tape.int_in(0..=4u64, "crash_mode");
                let crash_seed = tape.next_u64("crash_seed");
                let name_idx =
                    usize::try_from(tape.int_in(0..=5u64, "name")).unwrap_or(0);
                let path_str = NAMES[name_idx];
                let path = p(path_str);

                let snap_before = snapshot_tree(&model).expect("model snap before");
                let mut model_after = model.clone();

                let trigger = match crash_mode {
                    0 => CrashTrigger::None,
                    1 => CrashTrigger::MidDataBatch {
                        prefix: usize::try_from(tape.int_in(1..=4u64, "prefix")).unwrap_or(1),
                        crash_seed,
                    },
                    2 => CrashTrigger::BeforePreSbSync { crash_seed },
                    3 => CrashTrigger::BeforePostSbSync { crash_seed },
                    _ => CrashTrigger::BeforeTrim { crash_seed },
                };
                fs.driver_mut().expect("writable").arm(trigger);

                let (fs_res, model_res): (Result<(), FsError>, Result<(), FsError>) = match op {
                    0 | 1 => {
                        let len = usize::try_from(tape.int_in(0..=160u64, "len")).unwrap_or(16);
                        let fill = u8::try_from(tape.int_in(0..=255u64, "byte")).unwrap_or(7);
                        let mut data = Vec::with_capacity(len);
                        for i in 0..len {
                            let b = fill.wrapping_add(u8::try_from(i & 0xFF).unwrap_or(0));
                            data.push(b);
                        }
                        (fs.write_all(path, &data), model_after.write_all(path, &data))
                    }
                    2 => {
                        let off = tape.int_in(0..=BLOCK_PAYLOAD_U64 * 2, "off");
                        let len = usize::try_from(tape.int_in(1..=48u64, "wlen")).unwrap_or(8);
                        let fill = u8::try_from(tape.int_in(0..=255u64, "wbyte")).unwrap_or(3);
                        let data = alloc::vec![fill; len];
                        (
                            fs.write_file(path, off, &data).map(|_| ()),
                            model_after.write_file(path, off, &data).map(|_| ()),
                        )
                    }
                    3 => {
                        let new_len = tape.int_in(0..=5000u64, "trunc");
                        (fs.truncate(path, new_len), model_after.truncate(path, new_len))
                    }
                    4 => (fs.remove_file(path), model_after.remove_file(path)),
                    5 => {
                        let dst_idx =
                            usize::try_from(tape.int_in(0..=5u64, "dst")).unwrap_or(0);
                        let dst = p(NAMES[dst_idx]);
                        (fs.rename(path, dst), model_after.rename(path, dst))
                    }
                    _ => {
                        let dname = if step % 2 == 0 { "sub_tmp" } else { "dir_a/nested" };
                        let dp = p(dname);
                        if model_after.exists(dp).unwrap_or(false) {
                            (fs.remove_dir_all(dp), model_after.remove_dir_all(dp))
                        } else {
                            (fs.create_dir(dp), model_after.create_dir(dp))
                        }
                    }
                };

                let did_crash = fs.driver().crashed;
                fs.driver_mut().expect("writable").arm(CrashTrigger::None);

                if !did_crash {
                    assert_eq!(
                        fs_res.is_ok(),
                        model_res.is_ok(),
                        "step {step}: fs_res={fs_res:?} model_res={model_res:?}"
                    );
                    if model_res.is_ok() {
                        model = model_after;
                    }
                    let got = snapshot_tree(&fs).expect("fs snap");
                    let want = snapshot_tree(&model).expect("model snap");
                    assert_eq!(got, want, "step {step}: live tree diverged from model");
                    let _ = fs.audit_invariants().expect("clean step audit");
                } else {
                    // Crash occurred: remount BOTH read-only AND read-write from the crashed disk!
                    let drv_after = fs.into_driver();
                    let ro_drv = ReadOnlyBlockDriver { inner: &drv_after };
                    let ro_fs = BlockFs::open_read_only(ro_drv)
                        .expect("read-only recovery after crash must succeed");
                    let ro_snap = snapshot_tree(&ro_fs).expect("ro snap after crash");
                    let _ = ro_fs.audit_invariants().expect("ro audit after crash");
                    drop(ro_fs);

                    fs = BlockFs::open(drv_after).expect("rw recovery after crash must succeed");
                    let rw_snap = snapshot_tree(&fs).expect("rw snap after crash");
                    assert_eq!(ro_snap, rw_snap, "ro and rw mounts must agree after crash");
                    let _ = fs.audit_invariants().expect("rw audit after crash");

                    let snap_after = snapshot_tree(&model_after).expect("model snap after");
                    let is_before = rw_snap == snap_before;
                    let is_after = model_res.is_ok() && rw_snap == snap_after;
                    // Strict phase-exact crash durability assertions:
                    match trigger {
                        CrashTrigger::MidDataBatch { .. } | CrashTrigger::BeforePreSbSync { .. } => {
                            assert!(
                                is_before,
                                "step {step}: pre-superblock crash must recover exact prior state"
                            );
                        }
                        CrashTrigger::BeforePostSbSync { .. } => {
                            assert!(
                                is_before || is_after,
                                "step {step}: mid-superblock crash must equal exact before or after"
                            );
                            if is_after && !is_before {
                                model = model_after;
                            }
                        }
                        CrashTrigger::BeforeTrim { .. } => {
                            assert!(
                                is_after,
                                "step {step}: post-sync pre-trim crash must keep committed state"
                            );
                            model = model_after;
                        }
                        CrashTrigger::None => unreachable!("crash fired with trigger None"),
                    }
                }
            }
        });
    }

    /// Rule-43 planted-bug control: proves `BlockFsPlant::SkipPreSuperblockSync` fails the
    /// crash-recovery oracle under `blaze_sim::control`!
    #[test]
    fn block_fs_planted_bug_skip_pre_sb_sync_caught_by_oracle() {
        blaze_sim::control(
            Config::cases(128),
            BlockFsPlant::None,
            BlockFsPlant::SkipPreSuperblockSync,
            "corrupt",
            |tape, plant| {
                let mut drv = CrashSimDriver::<96, 48>::new();
                drv.arm(CrashTrigger::None);
                let mut fs = BlockFs::format_with_plant(drv, plant)
                    .map_err(|e| Broke::Oracle(format!("format failed: {e}")))?;

                let seed = tape.next_u64("crash_seed");
                let payload_len = usize::try_from(tape.int_in(16..=200u64, "len")).unwrap_or(64);
                let payload = alloc::vec![0x5Au8; payload_len];

                // Under `SkipPreSuperblockSync`, Phase 2 sync is skipped, so the FIRST sync the
                // driver sees is Phase 4 (post-superblock)! Arming `BeforePreSbSync` (sync #1)
                // cuts power while BOTH new data/metadata AND the new superblock sit unsynced!
                // Under `BlockFsPlant::None`, sync #1 is Phase 2 (before superblock write), so
                // recovery ALWAYS succeeds cleanly with the exact prior state!
                fs.driver_mut()
                    .map_err(|e| Broke::Oracle(format!("driver_mut failed: {e}")))?
                    .arm(CrashTrigger::BeforePreSbSync { crash_seed: seed });
                if fs.write_all(p("atomic.bin"), &payload).is_ok() {
                    return Err(Broke::Oracle(String::from("expected injected crash during commit")));
                }

                let drv_after = fs.into_driver();
                let recovered = BlockFs::open(drv_after)
                    .map_err(|e| Broke::Oracle(format!("recovery failed: {e}")))?;
                let _ = recovered
                    .audit_invariants()
                    .map_err(|e| Broke::Oracle(format!("audit failed: {e}")))?;
                let snap = snapshot_tree(&recovered)
                    .map_err(|e| Broke::Oracle(format!("tree read failed: {e}")))?;

                let empty_ok = snap.is_empty();
                let full_ok = snap.len() == 1
                    && snap.get("atomic.bin").and_then(|v| v.as_deref())
                        == Some(payload.as_slice());
                if !empty_ok && !full_ok {
                    return Err(Broke::Oracle(format!(
                        "recovered neither empty nor complete file: {snap:?}"
                    )));
                }
                Ok(())
            },
        );
    }
}
