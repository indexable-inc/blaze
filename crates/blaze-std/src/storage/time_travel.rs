//! Time-Travel Copy-on-Write Block Volume Primitive (`bstd::storage::time_travel`).
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero heap allocations,
//! zero stored allocators, zero `core::fmt`, and zero `as` casts.
//!
//! Wraps any raw [`BlockDriver`] (including [`super::BlockIoDriver`] over `MappedFileIo` /
//! `DirectIo` / `SimBlockIo`, and [`super::SimBlockVol`]) and itself implements [`BlockDriver`] so
//! upper layers (SQL engines, KV stores, tenant actors) transparently gain power-loss-safe CoW
//! persistence, O(1) instant snapshots, non-destructive O(1) rollback, WORM retention locks,
//! ZFS-style dead-list pruning, and O(changed blocks) `BZTD01` incremental delta streaming.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::mem::size_of;

use blaze_core::planted::Plants;
use blaze_int::Int;

use super::{
    BLOCK_SIZE, BatchDone, Block4K, BlockBatchReq, BlockDriver, BlockSyncReq, BlockTrimReq,
    BlockVol, IoBatch, IoOp, Lba, StorageError, read_u32_le, read_u64_le, write_u32_le,
    write_u64_le,
};
use crate::digest::{BLAKE3_LEN, Blake3};
use crate::own::Capability;

// ============================================================================
// Constants & On-Disk Magic / Geometry
// ============================================================================

/// 8-byte superblock magic (`"BZTT01\0\0"`).
pub const SUPERBLOCK_MAGIC: [u8; 8] = *b"BZTT01\0\0";

/// 8-byte superblock end-of-page trailer magic (`"10TTZB\0\0"`).
const SUPERBLOCK_TRAILER_MAGIC: [u8; 8] = *b"10TTZB\0\0";

/// 8-byte snapshot table page magic (`"BZST01\0\0"`).
const SNAP_TABLE_MAGIC: [u8; 8] = *b"BZST01\0\0";

/// 8-byte dead-list page magic (`"BZDL01\0\0"`).
const DEAD_LIST_MAGIC: [u8; 8] = *b"BZDL01\0\0";

/// 8-byte incremental off-box delta wire stream magic (`"BZTD01\0\0"`).
pub const DELTA_MAGIC: [u8; 8] = *b"BZTD01\0\0";

/// Superblock format version.
const SUPERBLOCK_VERSION: u32 = 1;

/// Superblock flag bit: a non-destructive `restore()` branched history (enables exact probe check
/// on dead-list reclamation).
const SB_FLAG_HAS_RESTORE_BRANCH: u32 = 1 << 0;

/// Snapshot flag bit: snapshot is undergoing bounded multi-chunk dead-list reclamation and is
/// no longer readable or restorable.
const SNAP_FLAG_DELETING: u8 = 1 << 0;

/// Fanout of each 4 KiB Radix-128 internal/leaf node (`128 * 32 B = 4,096 B`).
pub const RADIX_FANOUT: usize = 128;

/// Bits of logical LBA indexed per radix tree level (`2^7 = 128`).
const RADIX_BITS: u32 = 7;

/// Bitmask for one radix level index (`0..128`).
const RADIX_MASK: u64 = 0x7F;

/// Wire size of one [`RadixEntry`] in bytes.
const RADIX_ENTRY_BYTES: usize = 32;

/// Maximum addressable logical 4 KiB blocks in a 3-level Radix-128 volume (`128^3 = 2,097,152` = 8 GiB).
pub const MAX_LOGICAL_BLOCKS: u64 = 128 * 128 * 128;

/// Physical blocks tracked per 4 KiB bitmap leaf page (`4096 * 8 = 32,768` = 128 MiB/leaf).
const BITS_PER_BITMAP_PAGE: u64 = 32_768;

/// Maximum bitmap leaf pages referenced by one 4 KiB Bitmap Directory page (`128 * 32 B = 4,096 B`,
/// covering up to `4,194,304` physical blocks = 16 GiB physical backing storage).
pub const MAX_BITMAP_PAGES: usize = 128;

/// Maximum concurrent snapshots stored in the 4 KiB Snapshot Table page.
pub const MAX_SNAPSHOTS: usize = 32;

/// Maximum UTF-8/byte label length stored per snapshot.
pub const MAX_SNAP_LABEL_LEN: usize = 32;

/// Header bytes at the start of a 4 KiB Snapshot Table page.
const SNAP_TABLE_HEADER_BYTES: usize = 32;

/// Wire bytes per [`SnapshotMeta`] record inside the 4 KiB Snapshot Table page.
const SNAP_RECORD_BYTES: usize = 116;

/// Header bytes at the start of a 4 KiB Dead-List page.
const DEAD_PAGE_HEADER_BYTES: usize = 32;

/// Wire bytes per [`DeadEntry`] inside a 4 KiB Dead-List page.
const DEAD_ENTRY_BYTES: usize = 32;

/// Maximum dead entries stored inside one 4 KiB Dead-List page (`32 + 127 * 32 = 4,096 B`).
const DEAD_ENTRIES_PER_PAGE: usize = 127;

/// Nanoseconds in one hour (GFS hourly bucket).
pub const NANOS_PER_HOUR: u64 = 3_600_000_000_000;

/// Nanoseconds in one day (GFS daily bucket).
pub const NANOS_PER_DAY: u64 = 86_400_000_000_000;

/// Nanoseconds in one week (GFS weekly bucket).
pub const NANOS_PER_WEEK: u64 = 604_800_000_000_000;

/// Superblock header bytes authenticated before the 256-bit checksum field (`0..192`).
const SB_CHECKSUM_OFFSET: usize = 192;

/// Superblock end-of-page trailer offset (`4048..4096`, 48 bytes).
const SB_TRAILER_OFFSET: usize = BLOCK_SIZE - 48;

/// Minimum free physical blocks required beyond initial metadata when formatting a volume
/// (first CoW write requires 1 data + 3 radix + 1 bitmap dir + 1 bitmap leaf = 6 blocks; 8 gives
/// headroom for writes + checkpoints).
const MIN_SPARE_BLOCKS: u64 = 8;

/// Maximum physical block allocations buffered in one transaction.
const MAX_TX_ALLOCS: usize = 160;

/// Maximum physical block frees buffered in one transaction.
const MAX_TX_FREES: usize = 512;

/// Free-list slots reserved for `finalize_commit` (old bitmap dir + dirty bitmap leaves + old snap
/// table) so restore/prune chunking never runs out of `tx.frees` headroom.
const BITMAP_FREE_RESERVE: usize = MAX_BITMAP_PAGES + 4;

/// Maximum logical write/trim operations committed together in a single `execute_batch` chunk.
const MAX_BATCH_CHUNK_OPS: usize = 4;

/// Maximum chain length walked for a single dead-list (Rule 18 bounded-progress guard).
const MAX_DEAD_LIST_PAGES: usize = 512;

/// Wire header size for `BZTD01` incremental delta streams.
const DELTA_HEADER_BYTES: usize = 48;

/// Delta header flag bit: `to_txg` came from a snapshot rather than live head.
const DELTA_FLAG_SNAPSHOT_TARGET: u64 = 1 << 0;

/// Delta header flag bit: stream contains full live state at `to_txg` (`from_txg == 0` or a
/// rollback occurred after `from_txg`); `apply_delta` clears stale live blocks on the replica
/// before replaying.
const DELTA_FLAG_FULL_REPLACE: u64 = 1 << 1;

/// Wire record tags for `BZTD01` incremental delta streams.
const DELTA_TAG_DATA_BLOCK: u8 = 1;
const DELTA_TAG_ZERO_HOLE: u8 = 2;
const DELTA_TAG_SNAPSHOT_META: u8 = 3;
const DELTA_TAG_TRAILER: u8 = 0xFF;

const DELTA_DATA_RECORD_BYTES: usize = 32 + BLOCK_SIZE;
const DELTA_HOLE_RECORD_BYTES: usize = 32;
const DELTA_SNAP_RECORD_BYTES: usize = 72;
const DELTA_TRAILER_BYTES: usize = 64;

// Domain-separation tags for all BLAKE3 hashes (32 bytes each).
const DOMAIN_SUPERBLOCK: &[u8; 32] = b"bstd.storage.ttv.superblock.v1\0\0";
const DOMAIN_RADIX_NODE: &[u8; 32] = b"bstd.storage.ttv.radix_node.v1\0\0";
const DOMAIN_DATA_BLOCK: &[u8; 32] = b"bstd.storage.ttv.data_block.v1\0\0";
const DOMAIN_BITMAP_DIR: &[u8; 32] = b"bstd.storage.ttv.bitmap_dir.v1\0\0";
const DOMAIN_BITMAP_LEAF: &[u8; 32] = b"bstd.storage.ttv.bitmap_leaf.v1\0";
const DOMAIN_SNAP_TABLE: &[u8; 32] = b"bstd.storage.ttv.snap_table.v1\0\0";
const DOMAIN_DEAD_LIST: &[u8; 32] = b"bstd.storage.ttv.dead_list.v1\0\0\0";
const DOMAIN_DELTA_STREAM: &[u8; 32] = b"bstd.storage.ttv.delta_stream.v1";

const _: () = {
    assert!(RADIX_FANOUT * RADIX_ENTRY_BYTES == BLOCK_SIZE);
    assert!(MAX_BITMAP_PAGES * 32 == BLOCK_SIZE);
    assert!(SNAP_TABLE_HEADER_BYTES + MAX_SNAPSHOTS * SNAP_RECORD_BYTES <= BLOCK_SIZE);
    assert!(DEAD_PAGE_HEADER_BYTES + DEAD_ENTRIES_PER_PAGE * DEAD_ENTRY_BYTES == BLOCK_SIZE);
    assert!(SB_CHECKSUM_OFFSET + BLAKE3_LEN <= SB_TRAILER_OFFSET);
    assert!(SB_TRAILER_OFFSET + 8 + 8 + BLAKE3_LEN == BLOCK_SIZE);
    assert!(size_of::<HostAdminGrant>() == 0);
    const fn assert_copy_send_sync<T: Copy + Send + Sync>() {}
    assert_copy_send_sync::<HostAdminGrant>();
};

// ============================================================================
// Strong Domain Newtypes, Errors, Capabilities & Plant Seam
// ============================================================================

/// Strongly typed monotonic snapshot identifier (never 0).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SnapId(pub u64);

impl SnapId {
    /// Raw `u64` identifier.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }
}

/// Zero-byte `Copy` host/platform capability required to mint [`HostRetentionAdmin`].
///
/// Untrusted tenant or application code only receives [`VolumeWriter`] or [`SnapshotControl`] and
/// cannot forge `HostAdminGrant` to weaken `retention_floor_ns` or unlock WORM snapshots.
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HostAdminGrant {
    _private: (),
}

impl Capability for HostAdminGrant {}

impl HostAdminGrant {
    /// Grants host/platform retention administration authority at the host boundary.
    #[inline]
    #[must_use]
    pub const fn grant_for_host() -> Self {
        Self { _private: () }
    }
}

/// Planted-bug seam for Rule-43 negative controls proving the DST oracle catches every safeguard.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TimeTravelPlant {
    /// Production behavior: all durability and CoW snapshot isolation invariants enforced.
    None,
    /// Planted bug: omits the pre-superblock `sync()` durability barrier before writing the
    /// rotating superblock, allowing NVMe write reordering to persist a superblock pointing at
    /// dropped or torn radix/data/bitmap pages.
    SkipPreSuperblockSync,
    /// Planted bug: immediately reclaims overwritten physical blocks even when referenced by a
    /// surviving snapshot, allowing subsequent writes/trims to corrupt historical snapshots.
    ReclaimReferencedBlock,
}

impl Plants for TimeTravelPlant {}

/// Commit lifecycle phases exposed to simulation hooks for deterministic mid-commit crash testing.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TimeTravelCommitPhase {
    /// Phase 1 finished: data, radix, dead-list, snapshot-table, and bitmap pages written to
    /// volatile driver cache (not yet synced).
    DataWritten,
    /// Phase 2 finished: pre-superblock `sync()` durability barrier completed.
    DataSynced,
    /// Phase 3 finished: alternating superblock written to volatile driver cache (not yet synced).
    SuperblockWritten,
    /// Phase 4 finished: superblock `sync()` durability barrier completed (commit is durable!).
    SuperblockSynced,
    /// Phase 5 finished: superseded unreferenced physical blocks trimmed.
    Trimmed,
}

/// Typed error surface for [`TimeTravelVolume`] operations.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TimeTravelError {
    /// Underlying [`BlockDriver`] failed.
    Storage(StorageError),
    /// Backing physical volume has no free blocks left for CoW allocation.
    OutOfSpace,
    /// Logical block address or count exceeded volume capacity.
    OutOfBounds { lba: u64, limit: u64 },
    /// Neither rotating superblock slot (PBA 0 or PBA 1) passed verification.
    NoValidSuperblock,
    /// Superblock slot failed tear/magic/version/txg-mirror check.
    TornSuperblock { slot: Lba },
    /// Physical block failed domain-separated BLAKE3 Merkle verification.
    CorruptBlock { pba: u64, expected_hash: u64, actual_hash: u64 },
    /// Requested snapshot ID does not exist.
    SnapshotNotFound { snap_id: SnapId },
    /// No snapshot existed at or before `target_ns`.
    SnapshotAtTimeNotFound { target_ns: u64 },
    /// Snapshot table reached [`MAX_SNAPSHOTS`].
    SnapshotTableFull { max: usize },
    /// Snapshot label exceeded [`MAX_SNAP_LABEL_LEN`] bytes.
    LabelTooLong { len: usize, max: usize },
    /// Attempted to delete or prune a WORM-locked snapshot before `locked_until_ns`.
    RetentionLocked { snap_id: SnapId, locked_until_ns: u64, now_ns: u64 },
    /// Invalid geometry, range, or argument (`code` identifies the violated precondition).
    InvalidArg { code: u8 },
    /// `BZTD01` incremental delta stream failed framing, bounds, or BLAKE3 verification.
    CorruptDelta { offset: usize },
    /// Caller's [`DeltaSink`] ran out of space.
    DeltaBufferFull,
    /// Write or trim attempted on a read-only view.
    ReadOnly,
    /// Deterministic simulation hook aborted the in-flight commit on a simulated power cut.
    SimulatedCrash,
}

impl From<StorageError> for TimeTravelError {
    #[inline]
    fn from(err: StorageError) -> Self {
        TimeTravelError::Storage(err)
    }
}

fn time_travel_err_to_storage(err: TimeTravelError) -> StorageError {
    match err {
        TimeTravelError::Storage(e) => e,
        TimeTravelError::OutOfSpace => StorageError::OutOfSpace,
        TimeTravelError::OutOfBounds { .. } => StorageError::OutOfBounds,
        TimeTravelError::NoValidSuperblock => StorageError::NoValidSuperblock,
        TimeTravelError::TornSuperblock { slot } => StorageError::TornWrite { lba: slot },
        TimeTravelError::CorruptBlock { pba, .. } => StorageError::CorruptPage {
            lba: Lba(pba),
            expected_lba: Lba(pba),
            checksum_mismatch: true,
        },
        TimeTravelError::SnapshotNotFound { .. }
        | TimeTravelError::SnapshotAtTimeNotFound { .. } => StorageError::KeyNotFound,
        TimeTravelError::SnapshotTableFull { .. } => StorageError::TableFull,
        TimeTravelError::LabelTooLong { len, max } => StorageError::PayloadTooLarge { len, max },
        TimeTravelError::ReadOnly | TimeTravelError::RetentionLocked { .. } => {
            StorageError::ReadOnly
        }
        TimeTravelError::InvalidArg { .. }
        | TimeTravelError::CorruptDelta { .. }
        | TimeTravelError::DeltaBufferFull
        | TimeTravelError::SimulatedCrash => {
            StorageError::IoError { lba: Lba(0), op: crate::block::BlockOp::Write, errno: 0 }
        }
    }
}

// ============================================================================
// On-Disk Structures & Rule-74 Verify-Once Proof Tokens
// ============================================================================

/// Rotating dual-slot superblock stored at PBA 0 and PBA 1 (`Lba(txg & 1)`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct TimeTravelSuperblock {
    pub txg: u64,
    pub root_pba: u64,
    pub root_born_txg: u64,
    pub root_blake3_64: u64,
    pub root_max_born_txg: u64,
    pub logical_blocks: u64,
    pub physical_blocks: u64,
    pub snap_table_pba: u64,
    pub snap_table_blake3_64: u64,
    pub snap_count: u32,
    pub bitmap_pages: u32,
    pub free_bitmap_pba: u64,
    pub free_bitmap_blake3_64: u64,
    pub retention_floor_ns: u64,
    pub last_backup_txg: u64,
    pub next_snap_id: u64,
    pub live_physical_blocks: u64,
    pub active_dead_list_pba: u64,
    pub active_dead_list_blake3_64: u64,
    pub auto_checkpoint_interval_ns: u64,
    pub last_checkpoint_ns: u64,
    pub last_restore_txg: u64,
    /// Monotonic WORM clock high-water mark (prevents backdating new checkpoint locks).
    pub clock_watermark_ns: u64,
    pub flags: u32,
}

impl TimeTravelSuperblock {
    /// Returns `true` when a non-destructive `restore()` has created branched history.
    #[inline]
    #[must_use]
    pub const fn has_restore_branch(&self) -> bool {
        (self.flags & SB_FLAG_HAS_RESTORE_BRANCH) != 0
    }

    /// Alternating physical slot (`Lba(0)` for even `txg`, `Lba(1)` for odd `txg`).
    #[inline]
    #[must_use]
    pub const fn slot_lba(&self) -> Lba {
        Lba(self.txg & 1)
    }

    fn encode_into(&self, dst: &mut Block4K) {
        let raw = dst.as_bytes_mut();
        raw.fill(0);
        if let Some(m) = raw.get_mut(0..8) {
            m.copy_from_slice(&SUPERBLOCK_MAGIC);
        }
        write_u32_le(raw, 8, SUPERBLOCK_VERSION);
        write_u32_le(raw, 12, self.flags);
        write_u64_le(raw, 16, self.txg);
        write_u64_le(raw, 24, self.root_pba);
        write_u64_le(raw, 32, self.root_born_txg);
        write_u64_le(raw, 40, self.root_blake3_64);
        write_u64_le(raw, 48, self.root_max_born_txg);
        write_u64_le(raw, 56, self.logical_blocks);
        write_u64_le(raw, 64, self.physical_blocks);
        write_u64_le(raw, 72, self.snap_table_pba);
        write_u64_le(raw, 80, self.snap_table_blake3_64);
        write_u32_le(raw, 88, self.snap_count);
        write_u32_le(raw, 92, self.bitmap_pages);
        write_u64_le(raw, 96, self.free_bitmap_pba);
        write_u64_le(raw, 104, self.free_bitmap_blake3_64);
        write_u64_le(raw, 112, self.retention_floor_ns);
        write_u64_le(raw, 120, self.last_backup_txg);
        write_u64_le(raw, 128, self.next_snap_id);
        write_u64_le(raw, 136, self.live_physical_blocks);
        write_u64_le(raw, 144, self.active_dead_list_pba);
        write_u64_le(raw, 152, self.active_dead_list_blake3_64);
        write_u64_le(raw, 160, self.auto_checkpoint_interval_ns);
        write_u64_le(raw, 168, self.last_checkpoint_ns);
        write_u64_le(raw, 176, self.last_restore_txg);
        write_u64_le(raw, 184, self.clock_watermark_ns);

        let checksum = compute_superblock_checksum(self.slot_lba().as_u64(), raw);
        if let Some(dst_ck) = raw.get_mut(SB_CHECKSUM_OFFSET..SB_CHECKSUM_OFFSET + BLAKE3_LEN) {
            dst_ck.copy_from_slice(&checksum);
        }
        if let Some(tm) = raw.get_mut(SB_TRAILER_OFFSET..SB_TRAILER_OFFSET + 8) {
            tm.copy_from_slice(&SUPERBLOCK_TRAILER_MAGIC);
        }
        write_u64_le(raw, SB_TRAILER_OFFSET + 8, self.txg);
        if let Some(tck) =
            raw.get_mut(SB_TRAILER_OFFSET + 16..SB_TRAILER_OFFSET + 16 + BLAKE3_LEN)
        {
            tck.copy_from_slice(&checksum);
        }
    }
}

/// Rule-74 verify-once proof token attesting that a 4 KiB rotating superblock page passed magic,
/// trailer tear checks, slot identity, and full 256-bit domain-separated BLAKE3 verification.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedSuperblock {
    inner: TimeTravelSuperblock,
    checksum: [u8; BLAKE3_LEN],
}

impl VerifiedSuperblock {
    /// Verifies `block` at `expected_slot` (`Lba(0)` or `Lba(1)`) once and mints a proof token.
    pub fn verify(expected_slot: Lba, block: &Block4K) -> Result<Self, TimeTravelError> {
        let raw = block.as_bytes();
        let magic_ok = raw.get(0..8) == Some(SUPERBLOCK_MAGIC.as_slice());
        let trailer_magic_ok =
            raw.get(SB_TRAILER_OFFSET..SB_TRAILER_OFFSET + 8) == Some(SUPERBLOCK_TRAILER_MAGIC.as_slice());
        let version = read_u32_le(raw, 8).unwrap_or(0);
        let flags = read_u32_le(raw, 12).unwrap_or(0);
        let txg = read_u64_le(raw, 16).unwrap_or(0);
        let trailer_txg = read_u64_le(raw, SB_TRAILER_OFFSET + 8).unwrap_or(0);

        if !trailer_magic_ok || !magic_ok || txg == 0 || txg != trailer_txg {
            return Err(TimeTravelError::TornSuperblock { slot: expected_slot });
        }

        let Some(hdr_ck) = raw.get(SB_CHECKSUM_OFFSET..SB_CHECKSUM_OFFSET + BLAKE3_LEN) else {
            return Err(TimeTravelError::TornSuperblock { slot: expected_slot });
        };
        let Some(trl_ck) =
            raw.get(SB_TRAILER_OFFSET + 16..SB_TRAILER_OFFSET + 16 + BLAKE3_LEN)
        else {
            return Err(TimeTravelError::TornSuperblock { slot: expected_slot });
        };
        if hdr_ck != trl_ck {
            return Err(TimeTravelError::TornSuperblock { slot: expected_slot });
        }

        let actual = compute_superblock_checksum(expected_slot.as_u64(), raw);
        if hdr_ck != actual.as_slice() {
            return Err(TimeTravelError::CorruptBlock {
                pba: expected_slot.as_u64(),
                expected_hash: read_u64_le(hdr_ck, 0).unwrap_or(0),
                actual_hash: read_u64_le(&actual, 0).unwrap_or(0),
            });
        }

        if version != SUPERBLOCK_VERSION || (txg & 1) != expected_slot.as_u64() {
            return Err(TimeTravelError::TornSuperblock { slot: expected_slot });
        }

        let logical_blocks = read_u64_le(raw, 56).unwrap_or(0);
        let physical_blocks = read_u64_le(raw, 64).unwrap_or(0);
        let snap_count = read_u32_le(raw, 88).unwrap_or(u32::MAX);
        let bitmap_pages = read_u32_le(raw, 92).unwrap_or(0);
        if logical_blocks == 0
            || logical_blocks > MAX_LOGICAL_BLOCKS
            || usize::try_from(snap_count).map_or(true, |n| n > MAX_SNAPSHOTS)
            || bitmap_pages == 0
            || usize::try_from(bitmap_pages).map_or(true, |n| n > MAX_BITMAP_PAGES)
        {
            return Err(TimeTravelError::TornSuperblock { slot: expected_slot });
        }

        let inner = TimeTravelSuperblock {
            txg,
            root_pba: read_u64_le(raw, 24).unwrap_or(0),
            root_born_txg: read_u64_le(raw, 32).unwrap_or(0),
            root_blake3_64: read_u64_le(raw, 40).unwrap_or(0),
            root_max_born_txg: read_u64_le(raw, 48).unwrap_or(0),
            logical_blocks,
            physical_blocks,
            snap_table_pba: read_u64_le(raw, 72).unwrap_or(0),
            snap_table_blake3_64: read_u64_le(raw, 80).unwrap_or(0),
            snap_count,
            bitmap_pages,
            free_bitmap_pba: read_u64_le(raw, 96).unwrap_or(0),
            free_bitmap_blake3_64: read_u64_le(raw, 104).unwrap_or(0),
            retention_floor_ns: read_u64_le(raw, 112).unwrap_or(0),
            last_backup_txg: read_u64_le(raw, 120).unwrap_or(0),
            next_snap_id: read_u64_le(raw, 128).unwrap_or(1),
            live_physical_blocks: read_u64_le(raw, 136).unwrap_or(0),
            active_dead_list_pba: read_u64_le(raw, 144).unwrap_or(0),
            active_dead_list_blake3_64: read_u64_le(raw, 152).unwrap_or(0),
            auto_checkpoint_interval_ns: read_u64_le(raw, 160).unwrap_or(0),
            last_checkpoint_ns: read_u64_le(raw, 168).unwrap_or(0),
            last_restore_txg: read_u64_le(raw, 176).unwrap_or(0),
            clock_watermark_ns: read_u64_le(raw, 184).unwrap_or(0),
            flags,
        };
        Ok(Self { inner, checksum: actual })
    }

    /// Verified superblock fields.
    #[inline]
    #[must_use]
    pub const fn superblock(&self) -> TimeTravelSuperblock {
        self.inner
    }

    /// Verified 256-bit BLAKE3 digest of the superblock page.
    #[inline]
    #[must_use]
    pub const fn checksum(&self) -> &[u8; BLAKE3_LEN] {
        &self.checksum
    }
}

/// One 32-byte Merkle entry inside a 4 KiB Radix-128 internal or leaf node.
#[derive(Clone, Copy, PartialEq, Eq)]
struct RadixEntry {
    physical_pba: u64,
    born_txg: u64,
    max_born_txg: u64,
    blake3_64: u64,
}

impl RadixEntry {
    const EMPTY: Self = Self { physical_pba: 0, born_txg: 0, max_born_txg: 0, blake3_64: 0 };
}

/// Rule-74 verify-once proof token for a 4 KiB Radix-128 node.
#[derive(Clone, Copy)]
struct VerifiedRadixNode {
    entries: [RadixEntry; RADIX_FANOUT],
}

impl VerifiedRadixNode {
    fn decode_verified(
        level: u8,
        pba: u64,
        expected_hash: u64,
        block: &Block4K,
    ) -> Result<Self, TimeTravelError> {
        let actual = compute_radix_node_hash(level, pba, block);
        if actual != expected_hash {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        }
        let raw = block.as_bytes();
        let mut entries = [RadixEntry::EMPTY; RADIX_FANOUT];
        for (i, slot) in entries.iter_mut().enumerate() {
            let off = i * RADIX_ENTRY_BYTES;
            *slot = RadixEntry {
                physical_pba: read_u64_le(raw, off).unwrap_or(0),
                born_txg: read_u64_le(raw, off + 8).unwrap_or(0),
                max_born_txg: read_u64_le(raw, off + 16).unwrap_or(0),
                blake3_64: read_u64_le(raw, off + 24).unwrap_or(0),
            };
        }
        Ok(Self { entries })
    }

    fn encode_into(entries: &[RadixEntry; RADIX_FANOUT], level: u8, pba: u64, dst: &mut Block4K) -> u64 {
        let raw = dst.as_bytes_mut();
        for (i, entry) in entries.iter().enumerate() {
            let off = i * RADIX_ENTRY_BYTES;
            write_u64_le(raw, off, entry.physical_pba);
            write_u64_le(raw, off + 8, entry.born_txg);
            write_u64_le(raw, off + 16, entry.max_born_txg);
            write_u64_le(raw, off + 24, entry.blake3_64);
        }
        compute_radix_node_hash(level, pba, dst)
    }

    fn max_born_txg(entries: &[RadixEntry; RADIX_FANOUT]) -> u64 {
        let mut max_txg = 0u64;
        for entry in entries {
            if entry.max_born_txg > max_txg {
                max_txg = entry.max_born_txg;
            }
        }
        max_txg
    }
}

/// One 32-byte entry inside the 4 KiB Bitmap Directory page.
#[derive(Clone, Copy, PartialEq, Eq)]
struct BitmapDirEntry {
    pba: u64,
    born_txg: u64,
    free_count: u64,
    blake3_64: u64,
}

impl BitmapDirEntry {
    const EMPTY: Self = Self { pba: 0, born_txg: 0, free_count: 0, blake3_64: 0 };
}

/// Rule-74 verify-once proof token for the 4 KiB Bitmap Directory page.
#[derive(Clone, Copy)]
struct VerifiedBitmapDir {
    entries: [BitmapDirEntry; MAX_BITMAP_PAGES],
}

impl VerifiedBitmapDir {
    fn decode_verified(
        pba: u64,
        expected_hash: u64,
        block: &Block4K,
    ) -> Result<Self, TimeTravelError> {
        let actual = compute_bitmap_dir_hash(pba, block);
        if actual != expected_hash {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        }
        let raw = block.as_bytes();
        let mut entries = [BitmapDirEntry::EMPTY; MAX_BITMAP_PAGES];
        for (i, slot) in entries.iter_mut().enumerate() {
            let off = i * 32;
            *slot = BitmapDirEntry {
                pba: read_u64_le(raw, off).unwrap_or(0),
                born_txg: read_u64_le(raw, off + 8).unwrap_or(0),
                free_count: read_u64_le(raw, off + 16).unwrap_or(0),
                blake3_64: read_u64_le(raw, off + 24).unwrap_or(0),
            };
        }
        Ok(Self { entries })
    }

    fn encode_into(entries: &[BitmapDirEntry; MAX_BITMAP_PAGES], pba: u64, dst: &mut Block4K) -> u64 {
        let raw = dst.as_bytes_mut();
        for (i, entry) in entries.iter().enumerate() {
            let off = i * 32;
            write_u64_le(raw, off, entry.pba);
            write_u64_le(raw, off + 8, entry.born_txg);
            write_u64_le(raw, off + 16, entry.free_count);
            write_u64_le(raw, off + 24, entry.blake3_64);
        }
        compute_bitmap_dir_hash(pba, dst)
    }
}

/// Persistent metadata describing one pinned point-in-time snapshot.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SnapshotMeta {
    pub id: SnapId,
    pub txg: u64,
    pub root_pba: u64,
    pub root_born_txg: u64,
    pub root_blake3_64: u64,
    pub root_max_born_txg: u64,
    pub dead_list_pba: u64,
    pub dead_list_blake3_64: u64,
    pub timestamp_ns: u64,
    pub locked_until_ns: u64,
    label: [u8; MAX_SNAP_LABEL_LEN],
    label_len: u8,
    pub flags: u8,
}

impl SnapshotMeta {
    const EMPTY: Self = Self {
        id: SnapId(0),
        txg: 0,
        root_pba: 0,
        root_born_txg: 0,
        root_blake3_64: 0,
        root_max_born_txg: 0,
        dead_list_pba: 0,
        dead_list_blake3_64: 0,
        timestamp_ns: 0,
        locked_until_ns: 0,
        label: [0u8; MAX_SNAP_LABEL_LEN],
        label_len: 0,
        flags: 0,
    };

    /// Human/application label bytes attached at `checkpoint()`.
    #[inline]
    #[must_use]
    pub fn label(&self) -> &[u8] {
        let len = usize::from(self.label_len);
        self.label.get(..len).unwrap_or(&[])
    }

    /// Returns `true` if WORM retention prevents non-admin deletion at `now_ns`.
    #[inline]
    #[must_use]
    pub const fn is_locked(&self, now_ns: u64) -> bool {
        now_ns < self.locked_until_ns
    }
}

/// Rule-74 verify-once proof token for the 4 KiB Snapshot Table page.
#[derive(Clone, Copy)]
struct VerifiedSnapTable {
    snapshots: [SnapshotMeta; MAX_SNAPSHOTS],
    count: usize,
}

impl VerifiedSnapTable {
    fn decode_verified(
        pba: u64,
        expected_hash: u64,
        expected_count: u32,
        block: &Block4K,
    ) -> Result<Self, TimeTravelError> {
        let actual = compute_snap_table_hash(pba, block);
        if actual != expected_hash {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        }
        let raw = block.as_bytes();
        if raw.get(0..8) != Some(SNAP_TABLE_MAGIC.as_slice()) {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        }
        let count_u32 = read_u32_le(raw, 8).unwrap_or(u32::MAX);
        if count_u32 != expected_count {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        }
        let Ok(count) = usize::try_from(count_u32) else {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        };
        if count > MAX_SNAPSHOTS {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        }
        let mut snapshots = [SnapshotMeta::EMPTY; MAX_SNAPSHOTS];
        for (i, dst) in snapshots.get_mut(..count).unwrap_or(&mut []).iter_mut().enumerate() {
            let off = SNAP_TABLE_HEADER_BYTES + i * SNAP_RECORD_BYTES;
            let mut label = [0u8; MAX_SNAP_LABEL_LEN];
            if let Some(src) = raw.get(off + 80..off + 80 + MAX_SNAP_LABEL_LEN) {
                label.copy_from_slice(src);
            }
            let label_len = raw.get(off + 112).copied().unwrap_or(0);
            if usize::from(label_len) > MAX_SNAP_LABEL_LEN {
                return Err(TimeTravelError::CorruptBlock {
                    pba,
                    expected_hash,
                    actual_hash: actual,
                });
            }
            let flags = raw.get(off + 113).copied().unwrap_or(0);
            *dst = SnapshotMeta {
                id: SnapId(read_u64_le(raw, off).unwrap_or(0)),
                txg: read_u64_le(raw, off + 8).unwrap_or(0),
                root_pba: read_u64_le(raw, off + 16).unwrap_or(0),
                root_born_txg: read_u64_le(raw, off + 24).unwrap_or(0),
                root_blake3_64: read_u64_le(raw, off + 32).unwrap_or(0),
                root_max_born_txg: read_u64_le(raw, off + 40).unwrap_or(0),
                dead_list_pba: read_u64_le(raw, off + 48).unwrap_or(0),
                dead_list_blake3_64: read_u64_le(raw, off + 56).unwrap_or(0),
                timestamp_ns: read_u64_le(raw, off + 64).unwrap_or(0),
                locked_until_ns: read_u64_le(raw, off + 72).unwrap_or(0),
                label,
                label_len,
                flags,
            };
        }
        Ok(Self { snapshots, count })
    }

    fn encode_into(
        snapshots: &[SnapshotMeta; MAX_SNAPSHOTS],
        count: usize,
        pba: u64,
        dst: &mut Block4K,
    ) -> u64 {
        let raw = dst.as_bytes_mut();
        raw.fill(0);
        if let Some(m) = raw.get_mut(0..8) {
            m.copy_from_slice(&SNAP_TABLE_MAGIC);
        }
        write_u32_le(raw, 8, count.saturate::<u32>());
        for (i, snap) in snapshots.get(..count).unwrap_or(&[]).iter().enumerate() {
            let off = SNAP_TABLE_HEADER_BYTES + i * SNAP_RECORD_BYTES;
            write_u64_le(raw, off, snap.id.as_u64());
            write_u64_le(raw, off + 8, snap.txg);
            write_u64_le(raw, off + 16, snap.root_pba);
            write_u64_le(raw, off + 24, snap.root_born_txg);
            write_u64_le(raw, off + 32, snap.root_blake3_64);
            write_u64_le(raw, off + 40, snap.root_max_born_txg);
            write_u64_le(raw, off + 48, snap.dead_list_pba);
            write_u64_le(raw, off + 56, snap.dead_list_blake3_64);
            write_u64_le(raw, off + 64, snap.timestamp_ns);
            write_u64_le(raw, off + 72, snap.locked_until_ns);
            if let Some(ldst) = raw.get_mut(off + 80..off + 80 + MAX_SNAP_LABEL_LEN) {
                ldst.copy_from_slice(&snap.label);
            }
            if let Some(slot) = raw.get_mut(off + 112) {
                *slot = snap.label_len;
            }
            if let Some(slot) = raw.get_mut(off + 113) {
                *slot = snap.flags;
            }
        }
        compute_snap_table_hash(pba, dst)
    }
}

/// One 32-byte ZFS-style dead-list entry tracking a physical block unlinked from a newer root
/// while still referenced by an older snapshot.
#[derive(Clone, Copy, PartialEq, Eq)]
struct DeadEntry {
    pba: u64,
    logical_lba: u64,
    born_txg: u64,
    level: u8,
}

impl DeadEntry {
    const EMPTY: Self = Self { pba: 0, logical_lba: 0, born_txg: 0, level: 0 };
}

/// Rule-74 verify-once proof token for a 4 KiB Dead-List page.
#[derive(Clone, Copy)]
struct VerifiedDeadListPage {
    next_pba: u64,
    next_blake3_64: u64,
    entries: [DeadEntry; DEAD_ENTRIES_PER_PAGE],
    count: usize,
}

impl VerifiedDeadListPage {
    fn decode_verified(
        pba: u64,
        expected_hash: u64,
        block: &Block4K,
    ) -> Result<Self, TimeTravelError> {
        let actual = compute_dead_list_hash(pba, block);
        if actual != expected_hash {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        }
        let raw = block.as_bytes();
        if raw.get(0..8) != Some(DEAD_LIST_MAGIC.as_slice()) {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        }
        let next_pba = read_u64_le(raw, 8).unwrap_or(0);
        let next_blake3_64 = read_u64_le(raw, 16).unwrap_or(0);
        let count_u32 = read_u32_le(raw, 24).unwrap_or(u32::MAX);
        let Ok(count) = usize::try_from(count_u32) else {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        };
        if count > DEAD_ENTRIES_PER_PAGE {
            return Err(TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash: actual });
        }
        let mut entries = [DeadEntry::EMPTY; DEAD_ENTRIES_PER_PAGE];
        for (i, dst) in entries.get_mut(..count).unwrap_or(&mut []).iter_mut().enumerate() {
            let off = DEAD_PAGE_HEADER_BYTES + i * DEAD_ENTRY_BYTES;
            *dst = DeadEntry {
                pba: read_u64_le(raw, off).unwrap_or(0),
                logical_lba: read_u64_le(raw, off + 8).unwrap_or(0),
                born_txg: read_u64_le(raw, off + 16).unwrap_or(0),
                level: raw.get(off + 24).copied().unwrap_or(0),
            };
        }
        Ok(Self { next_pba, next_blake3_64, entries, count })
    }

    fn encode_into(
        next_pba: u64,
        next_blake3_64: u64,
        entries: &[DeadEntry; DEAD_ENTRIES_PER_PAGE],
        count: usize,
        pba: u64,
        dst: &mut Block4K,
    ) -> u64 {
        let raw = dst.as_bytes_mut();
        raw.fill(0);
        if let Some(m) = raw.get_mut(0..8) {
            m.copy_from_slice(&DEAD_LIST_MAGIC);
        }
        write_u64_le(raw, 8, next_pba);
        write_u64_le(raw, 16, next_blake3_64);
        write_u32_le(raw, 24, count.saturate::<u32>());
        for (i, entry) in entries.get(..count).unwrap_or(&[]).iter().enumerate() {
            let off = DEAD_PAGE_HEADER_BYTES + i * DEAD_ENTRY_BYTES;
            write_u64_le(raw, off, entry.pba);
            write_u64_le(raw, off + 8, entry.logical_lba);
            write_u64_le(raw, off + 16, entry.born_txg);
            if let Some(slot) = raw.get_mut(off + 24) {
                *slot = entry.level;
            }
        }
        compute_dead_list_hash(pba, dst)
    }
}

// ============================================================================
// Retention Policy, Reports & Delta Streaming Interfaces
// ============================================================================

/// Grandfather-Father-Son (GFS) exponential snapshot retention policy.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RetentionPolicy {
    /// Keep every snapshot with age `<= keep_all_for_ns` relative to `now_ns`.
    pub keep_all_for_ns: u64,
    /// Keep the newest snapshot per hour bucket within `keep_hourly_for_ns`.
    pub keep_hourly_for_ns: u64,
    /// Keep the newest snapshot per day bucket within `keep_daily_for_ns`.
    pub keep_daily_for_ns: u64,
    /// Keep the newest snapshot per week bucket within `keep_weekly_for_ns`.
    pub keep_weekly_for_ns: u64,
    /// Hard upper bound on total surviving snapshots (newest kept first).
    pub max_snapshots: u32,
}

/// Summary returned by snapshot deletion and GFS pruning operations.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PruneReport {
    /// Number of expired snapshots deleted.
    pub snapshots_deleted: u32,
    /// Number of expired snapshots preserved because of WORM `locked_until_ns`.
    pub skipped_locked: u32,
    /// Number of unreferenced physical 4 KiB blocks freed back to the bitmap.
    pub reclaimed_blocks: u64,
}

/// Rule-91 narrow push-only sink for streaming `BZTD01` incremental delta backups.
pub trait DeltaSink {
    /// Appends `bytes` to the outgoing delta stream.
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), TimeTravelError>;
}

/// Zero-heap [`DeltaSink`] writing directly into a caller-provided byte slice.
pub struct SliceDeltaSink<'a> {
    buf: &'a mut [u8],
    written: usize,
}

impl<'a> SliceDeltaSink<'a> {
    /// Creates a slice sink over `buf`.
    #[inline]
    #[must_use]
    pub fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, written: 0 }
    }

    /// Bytes written so far.
    #[inline]
    #[must_use]
    pub const fn written(&self) -> usize {
        self.written
    }

    /// Immutable slice of the written `BZTD01` wire stream.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        self.buf.get(..self.written).unwrap_or(&[])
    }
}

impl DeltaSink for SliceDeltaSink<'_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), TimeTravelError> {
        let Some(end) = self.written.checked_add(bytes.len()) else {
            return Err(TimeTravelError::DeltaBufferFull);
        };
        let Some(dst) = self.buf.get_mut(self.written..end) else {
            return Err(TimeTravelError::DeltaBufferFull);
        };
        dst.copy_from_slice(bytes);
        self.written = end;
        Ok(())
    }
}

/// Summary returned by [`TimeTravelVolume::export_delta`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DeltaSummary {
    pub from_txg: u64,
    pub to_txg: u64,
    pub blocks_exported: u64,
    pub holes_exported: u64,
    pub snapshots_exported: u64,
    /// Number of unchanged Radix-128 subtrees skipped in O(1) via `max_born_txg <= from_txg`.
    pub subtrees_skipped: u64,
    pub bytes_written: usize,
    pub stream_blake3: [u8; BLAKE3_LEN],
}

/// Summary returned by [`TimeTravelVolume::apply_delta`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DeltaApplyReport {
    pub from_txg: u64,
    pub to_txg: u64,
    pub blocks_applied: u64,
    pub holes_applied: u64,
    pub snapshots_recorded: u64,
    pub resulting_txg: u64,
}

// ============================================================================
// Transaction Scratchpad (Zero Heap, Bounded Stack)
// ============================================================================

struct TxAllocSet {
    allocs: [u64; MAX_TX_ALLOCS],
    alloc_len: usize,
    frees: [u64; MAX_TX_FREES],
    free_len: usize,
}

impl TxAllocSet {
    const fn new() -> Self {
        Self {
            allocs: [0u64; MAX_TX_ALLOCS],
            alloc_len: 0,
            frees: [0u64; MAX_TX_FREES],
            free_len: 0,
        }
    }

    fn contains_alloc(&self, pba: u64) -> bool {
        let mut i = 0usize;
        while i < self.alloc_len {
            if self.allocs.get(i).copied() == Some(pba) {
                return true;
            }
            i += 1;
        }
        false
    }

    fn push_alloc(&mut self, pba: u64) -> Result<(), TimeTravelError> {
        if self.contains_alloc(pba) {
            return Ok(());
        }
        let Some(slot) = self.allocs.get_mut(self.alloc_len) else {
            return Err(TimeTravelError::OutOfSpace);
        };
        *slot = pba;
        self.alloc_len += 1;
        Ok(())
    }

    fn push_free(&mut self, pba: u64) -> Result<(), TimeTravelError> {
        if pba < 2 {
            return Ok(());
        }
        let mut i = 0usize;
        while i < self.free_len {
            if self.frees.get(i).copied() == Some(pba) {
                return Ok(());
            }
            i += 1;
        }
        let Some(slot) = self.frees.get_mut(self.free_len) else {
            return Err(TimeTravelError::OutOfSpace);
        };
        *slot = pba;
        self.free_len += 1;
        Ok(())
    }

    fn allocs_slice(&self) -> &[u64] {
        self.allocs.get(..self.alloc_len).unwrap_or(&[])
    }

    fn frees_slice(&self) -> &[u64] {
        self.frees.get(..self.free_len).unwrap_or(&[])
    }
}

/// Bundled allocation context passed to internal CoW/dead-list helpers (Rule 96: collapses
/// repeated allocator parameter bags into one context struct).
struct AllocCtx<'a> {
    bm_dir: &'a [BitmapDirEntry; MAX_BITMAP_PAGES],
    bm_pages: usize,
    physical_blocks: u64,
    alloc_hint: &'a mut u64,
    tx: &'a mut TxAllocSet,
}

/// Staging buffer that streams dead entries directly into CoW 4 KiB Dead-List pages when full.
struct DeadListAppender {
    head_pba: u64,
    head_hash: u64,
    buf: [DeadEntry; DEAD_ENTRIES_PER_PAGE],
    len: usize,
    old_head_to_free: u64,
}

impl DeadListAppender {
    const fn new(cur_head_pba: u64, cur_head_hash: u64) -> Self {
        Self {
            head_pba: cur_head_pba,
            head_hash: cur_head_hash,
            buf: [DeadEntry::EMPTY; DEAD_ENTRIES_PER_PAGE],
            len: 0,
            old_head_to_free: 0,
        }
    }

    fn load_head_if_room<D: BlockDriver>(
        &mut self,
        driver: &D,
    ) -> Result<(), TimeTravelError> {
        if self.head_pba == 0 || self.len > 0 || self.old_head_to_free != 0 {
            return Ok(());
        }
        let mut blk = Block4K::ZERO;
        driver.read_block(Lba(self.head_pba), &mut blk)?;
        let verified =
            VerifiedDeadListPage::decode_verified(self.head_pba, self.head_hash, &blk)?;
        if verified.count < DEAD_ENTRIES_PER_PAGE {
            self.old_head_to_free = self.head_pba;
            self.head_pba = verified.next_pba;
            self.head_hash = verified.next_blake3_64;
            self.buf = verified.entries;
            self.len = verified.count;
        }
        Ok(())
    }

    fn push<D: BlockDriver>(
        &mut self,
        driver: &mut D,
        alloc: &mut AllocCtx<'_>,
        entry: DeadEntry,
    ) -> Result<(), TimeTravelError> {
        self.load_head_if_room(driver)?;
        if self.len >= DEAD_ENTRIES_PER_PAGE {
            self.flush_page(driver, alloc)?;
        }
        if let Some(slot) = self.buf.get_mut(self.len) {
            *slot = entry;
            self.len += 1;
        }
        Ok(())
    }

    fn flush_page<D: BlockDriver>(
        &mut self,
        driver: &mut D,
        alloc: &mut AllocCtx<'_>,
    ) -> Result<(), TimeTravelError> {
        if self.len == 0 {
            return Ok(());
        }
        let new_pba = alloc_free_pba(
            driver,
            alloc.bm_dir,
            alloc.bm_pages,
            alloc.physical_blocks,
            alloc.alloc_hint,
            alloc.tx,
        )?;
        let mut blk = Block4K::ZERO;
        let hash = VerifiedDeadListPage::encode_into(
            self.head_pba,
            self.head_hash,
            &self.buf,
            self.len,
            new_pba,
            &mut blk,
        );
        write_single_block(driver, Lba(new_pba), &blk)?;
        if self.old_head_to_free != 0 {
            alloc.tx.push_free(self.old_head_to_free)?;
            self.old_head_to_free = 0;
        }
        self.head_pba = new_pba;
        self.head_hash = hash;
        self.buf = [DeadEntry::EMPTY; DEAD_ENTRIES_PER_PAGE];
        self.len = 0;
        Ok(())
    }
}

// ============================================================================
// Core Time-Travel CoW Block Volume (`TimeTravelVolume<D>`)
// ============================================================================

/// Power-loss-safe, `#![no_std]`, `#![blaze::sans_io]` Copy-on-Write Time-Travel Block Volume.
///
/// Wraps any [`BlockDriver`] and itself implements [`BlockDriver`], providing:
/// - 3-level CoW Radix-128 Merkle tree (up to `2,097,152` logical 4 KiB blocks = 8 GiB)
/// - Multi-page persistent free-block bitmap (up to `4,194,304` physical 4 KiB blocks = 16 GiB)
/// - Dual-slot rotating 256-bit BLAKE3 superblock (`BZTT01\0\0`)
/// - O(1) instant snapshots (`checkpoint`), O(1) read-only views (`open_at`, `open_at_time`),
///   non-destructive O(1) rollback (`restore`)
/// - ZFS-style per-snapshot dead-list pruning with GFS exponential retention & WORM locks
/// - Capability-separated [`VolumeWriter`], [`SnapshotControl`], and [`HostRetentionAdmin`]
/// - O(changed blocks) `BZTD01` incremental delta export & verified replay
pub struct TimeTravelVolume<D> {
    driver: D,
    superblock: TimeTravelSuperblock,
    snapshots: [SnapshotMeta; MAX_SNAPSHOTS],
    snap_count: usize,
    plant: TimeTravelPlant,
    alloc_hint: u64,
}

impl<D: BlockDriver> TimeTravelVolume<D> {
    /// Formats a fresh Time-Travel CoW volume over `driver` exposing `logical_blocks` 4 KiB
    /// logical blocks (up to [`MAX_LOGICAL_BLOCKS`] = 8 GiB).
    pub fn format(driver: D, logical_blocks: u64) -> Result<Self, TimeTravelError> {
        Self::format_with_plant(driver, logical_blocks, TimeTravelPlant::None)
    }

    /// Formats a fresh volume with an explicit [`TimeTravelPlant`] (Rule-43 testing seam).
    pub fn format_with_plant(
        mut driver: D,
        logical_blocks: u64,
        plant: TimeTravelPlant,
    ) -> Result<Self, TimeTravelError> {
        let physical_blocks = driver.capacity_blocks();
        if logical_blocks == 0 || logical_blocks > MAX_LOGICAL_BLOCKS {
            return Err(TimeTravelError::InvalidArg { code: 1 });
        }
        let bm_pages_u64 = bitmap_pages_for_physical(physical_blocks)?;
        let Ok(bitmap_pages) = usize::try_from(bm_pages_u64) else {
            return Err(TimeTravelError::InvalidArg { code: 2 });
        };
        let Ok(bitmap_pages_u32) = u32::try_from(bm_pages_u64) else {
            return Err(TimeTravelError::InvalidArg { code: 2 });
        };

        // Minimum layout: SB A (0), SB B (1), SnapTable (2), BitmapDir (3),
        // BitmapLeaves (4..4+bitmap_pages), plus >= MIN_SPARE_BLOCKS free blocks so the first CoW
        // write + checkpoint always succeed.
        let initial_live = 4u64.checked_add(bm_pages_u64).ok_or(TimeTravelError::OutOfSpace)?;
        let min_phys =
            initial_live.checked_add(MIN_SPARE_BLOCKS).ok_or(TimeTravelError::OutOfSpace)?;
        if physical_blocks < min_phys {
            return Err(TimeTravelError::OutOfSpace);
        }

        let snap_table_pba = 2u64;
        let free_bitmap_pba = 3u64;
        let snapshots = [SnapshotMeta::EMPTY; MAX_SNAPSHOTS];

        // 1. Write initial empty Snapshot Table at PBA 2.
        let mut scratch = Block4K::ZERO;
        let snap_table_hash = VerifiedSnapTable::encode_into(&snapshots, 0, snap_table_pba, &mut scratch);
        write_single_block(&mut driver, Lba(snap_table_pba), &scratch)?;

        // 2. Write initial Bitmap Leaf pages at PBAs 4 .. 4 + bitmap_pages.
        let mut bm_dir = [BitmapDirEntry::EMPTY; MAX_BITMAP_PAGES];
        for s in 0..bitmap_pages {
            let leaf_pba = 4u64 + s.widen_to::<u64>();
            scratch = Block4K::ZERO;
            if s == 0 {
                // Mark PBAs 0 .. initial_live as allocated.
                let mut pba = 0u64;
                while pba < initial_live && pba < BITS_PER_BITMAP_PAGE {
                    leaf_bitmap_set(&mut scratch, pba);
                    pba += 1;
                }
            }
            let valid_bits = shard_valid_bits(s, physical_blocks);
            let allocated = leaf_count_ones_in_range(&scratch, valid_bits);
            let free_count = valid_bits.saturating_sub(allocated);
            let leaf_hash = compute_bitmap_leaf_hash(s, leaf_pba, &scratch);
            write_single_block(&mut driver, Lba(leaf_pba), &scratch)?;
            if let Some(slot) = bm_dir.get_mut(s) {
                *slot = BitmapDirEntry {
                    pba: leaf_pba,
                    born_txg: 1,
                    free_count,
                    blake3_64: leaf_hash,
                };
            }
        }

        // 3. Write Bitmap Directory at PBA 3.
        scratch = Block4K::ZERO;
        let bm_dir_hash = VerifiedBitmapDir::encode_into(&bm_dir, free_bitmap_pba, &mut scratch);
        write_single_block(&mut driver, Lba(free_bitmap_pba), &scratch)?;

        // 3b. Invalidate alternate superblock slot A (LBA 0) so reformatting a previously-used
        // device can NEVER revive a stale higher-txg superblock from slot A!
        scratch = Block4K::ZERO;
        write_single_block(&mut driver, Lba::SUPERBLOCK_A, &scratch)?;

        // 4. Phase 2 pre-superblock sync barrier.
        sync_driver(&mut driver)?;

        // 5. Phase 3 write rotating superblock at Lba(1) (`txg = 1`).
        let sb = TimeTravelSuperblock {
            txg: 1,
            root_pba: 0,
            root_born_txg: 0,
            root_blake3_64: 0,
            root_max_born_txg: 0,
            logical_blocks,
            physical_blocks,
            snap_table_pba,
            snap_table_blake3_64: snap_table_hash,
            snap_count: 0,
            bitmap_pages: bitmap_pages_u32,
            free_bitmap_pba,
            free_bitmap_blake3_64: bm_dir_hash,
            retention_floor_ns: 0,
            last_backup_txg: 0,
            next_snap_id: 1,
            live_physical_blocks: initial_live,
            active_dead_list_pba: 0,
            active_dead_list_blake3_64: 0,
            auto_checkpoint_interval_ns: 0,
            last_checkpoint_ns: 0,
            last_restore_txg: 0,
            clock_watermark_ns: 0,
            flags: 0,
        };
        scratch = Block4K::ZERO;
        sb.encode_into(&mut scratch);
        write_single_block(&mut driver, sb.slot_lba(), &scratch)?;

        // 6. Phase 4 superblock durability sync barrier.
        sync_driver(&mut driver)?;

        Ok(Self {
            driver,
            superblock: sb,
            snapshots,
            snap_count: 0,
            plant,
            alloc_hint: initial_live,
        })
    }

    /// Recovers a [`TimeTravelVolume`] from `driver` in O(1) superblock reads (zero WAL replay),
    /// validating the winning superblock and all immediate Merkle roots (bitmap, snapshot table,
    /// active radix root, and active dead-list head).
    pub fn recover(driver: D) -> Result<Self, TimeTravelError> {
        Self::recover_with_plant(driver, TimeTravelPlant::None)
    }

    /// Recovers with an explicit [`TimeTravelPlant`] (Rule-43 testing seam).
    pub fn recover_with_plant(driver: D, plant: TimeTravelPlant) -> Result<Self, TimeTravelError> {
        let physical_blocks = driver.capacity_blocks();
        if physical_blocks < 4 + 1 + MIN_SPARE_BLOCKS {
            return Err(TimeTravelError::OutOfSpace);
        }

        // Read both rotating superblock slots independently so an I/O error on one slot never
        // prevents recovering from the other healthy slot.
        let mut blk0 = Block4K::ZERO;
        let mut blk1 = Block4K::ZERO;
        let read0 = driver.read_block(Lba::SUPERBLOCK_A, &mut blk0);
        let read1 = driver.read_block(Lba::SUPERBLOCK_B, &mut blk1);

        let sb0 = match read0 {
            Ok(()) => match VerifiedSuperblock::verify(Lba::SUPERBLOCK_A, &blk0) {
                Ok(v) => Some(v.superblock()),
                Err(
                    TimeTravelError::TornSuperblock { .. } | TimeTravelError::CorruptBlock { .. },
                ) => None,
                Err(other) => return Err(other),
            },
            Err(_) => None,
        };
        let sb1 = match read1 {
            Ok(()) => match VerifiedSuperblock::verify(Lba::SUPERBLOCK_B, &blk1) {
                Ok(v) => Some(v.superblock()),
                Err(
                    TimeTravelError::TornSuperblock { .. } | TimeTravelError::CorruptBlock { .. },
                ) => None,
                Err(other) => return Err(other),
            },
            Err(_) => None,
        };

        let winning = match (sb0, sb1) {
            (Some(a), Some(b)) => {
                if a.txg >= b.txg {
                    a
                } else {
                    b
                }
            }
            (Some(a), None) => a,
            (None, Some(b)) => b,
            (None, None) => {
                if let (Err(e0), Err(_)) = (read0, read1) {
                    return Err(TimeTravelError::Storage(e0));
                }
                return Err(TimeTravelError::NoValidSuperblock);
            }
        };

        if winning.physical_blocks != physical_blocks {
            return Err(TimeTravelError::CorruptBlock {
                pba: winning.slot_lba().as_u64(),
                expected_hash: physical_blocks,
                actual_hash: winning.physical_blocks,
            });
        }
        let expected_bm_pages = bitmap_pages_for_physical(physical_blocks)?;
        if u64::from(winning.bitmap_pages) != expected_bm_pages {
            return Err(TimeTravelError::CorruptBlock {
                pba: winning.free_bitmap_pba,
                expected_hash: expected_bm_pages,
                actual_hash: u64::from(winning.bitmap_pages),
            });
        }

        // Rule 3: NEVER silently fall back to the older superblock when the winning superblock's
        // referenced metadata or root fails verification!
        let mut blk = Block4K::ZERO;
        driver.read_block(Lba(winning.free_bitmap_pba), &mut blk)?;
        let bm_dir = VerifiedBitmapDir::decode_verified(
            winning.free_bitmap_pba,
            winning.free_bitmap_blake3_64,
            &blk,
        )?;
        let Ok(bm_pages) = usize::try_from(winning.bitmap_pages) else {
            return Err(TimeTravelError::InvalidArg { code: 3 });
        };
        let mut total_free = 0u64;
        for s in 0..bm_pages {
            let Some(&entry) = bm_dir.entries.get(s) else {
                return Err(TimeTravelError::InvalidArg { code: 4 });
            };
            if entry.pba < 2 || entry.pba >= physical_blocks {
                return Err(TimeTravelError::CorruptBlock {
                    pba: entry.pba,
                    expected_hash: entry.blake3_64,
                    actual_hash: 0,
                });
            }
            driver.read_block(Lba(entry.pba), &mut blk)?;
            let leaf_hash = compute_bitmap_leaf_hash(s, entry.pba, &blk);
            if leaf_hash != entry.blake3_64 {
                return Err(TimeTravelError::CorruptBlock {
                    pba: entry.pba,
                    expected_hash: entry.blake3_64,
                    actual_hash: leaf_hash,
                });
            }
            let valid_bits = shard_valid_bits(s, physical_blocks);
            let actual_free = valid_bits.saturating_sub(leaf_count_ones_in_range(&blk, valid_bits));
            if actual_free != entry.free_count {
                return Err(TimeTravelError::CorruptBlock {
                    pba: entry.pba,
                    expected_hash: entry.free_count,
                    actual_hash: actual_free,
                });
            }
            total_free = total_free.saturating_add(actual_free);
        }
        let expected_live = physical_blocks.saturating_sub(total_free);
        if expected_live != winning.live_physical_blocks {
            return Err(TimeTravelError::CorruptBlock {
                pba: winning.free_bitmap_pba,
                expected_hash: winning.live_physical_blocks,
                actual_hash: expected_live,
            });
        }

        // Verify Snapshot Table.
        driver.read_block(Lba(winning.snap_table_pba), &mut blk)?;
        let snap_table = VerifiedSnapTable::decode_verified(
            winning.snap_table_pba,
            winning.snap_table_blake3_64,
            winning.snap_count,
            &blk,
        )?;

        // Verify active Radix-128 root if non-empty.
        if winning.root_pba != 0 {
            driver.read_block(Lba(winning.root_pba), &mut blk)?;
            let _ = VerifiedRadixNode::decode_verified(
                3,
                winning.root_pba,
                winning.root_blake3_64,
                &blk,
            )?;
        }

        // Verify active dead-list head if non-empty.
        if winning.active_dead_list_pba != 0 {
            driver.read_block(Lba(winning.active_dead_list_pba), &mut blk)?;
            let _ = VerifiedDeadListPage::decode_verified(
                winning.active_dead_list_pba,
                winning.active_dead_list_blake3_64,
                &blk,
            )?;
        }

        Ok(Self {
            driver,
            superblock: winning,
            snapshots: snap_table.snapshots,
            snap_count: snap_table.count,
            plant,
            alloc_hint: 2,
        })
    }

    // ------------------------------------------------------------------------
    // Accessors & Capability Narrowing
    // ------------------------------------------------------------------------

    /// Current committed transaction group (`txg`).
    #[inline]
    #[must_use]
    pub const fn txg(&self) -> u64 {
        self.superblock.txg
    }

    /// Snapshot of the current committed superblock.
    #[inline]
    #[must_use]
    pub const fn superblock(&self) -> TimeTravelSuperblock {
        self.superblock
    }

    /// Logical volume capacity in 4 KiB blocks.
    #[inline]
    #[must_use]
    pub const fn logical_blocks(&self) -> u64 {
        self.superblock.logical_blocks
    }

    /// Underlying physical backing volume capacity in 4 KiB blocks.
    #[inline]
    #[must_use]
    pub const fn physical_blocks(&self) -> u64 {
        self.superblock.physical_blocks
    }

    /// Exact number of currently allocated physical 4 KiB blocks on the backing driver.
    #[inline]
    #[must_use]
    pub const fn live_physical_blocks(&self) -> u64 {
        self.superblock.live_physical_blocks
    }

    /// Exact number of free physical 4 KiB blocks available for CoW writes.
    #[inline]
    #[must_use]
    pub const fn free_physical_blocks(&self) -> u64 {
        self.superblock.physical_blocks.saturating_sub(self.superblock.live_physical_blocks)
    }

    /// Slice of all surviving snapshots in ascending `txg` order.
    #[inline]
    #[must_use]
    pub fn list_snapshots(&self) -> &[SnapshotMeta] {
        self.snapshots.get(..self.snap_count).unwrap_or(&[])
    }

    /// Looks up metadata for `snap_id`.
    #[inline]
    #[must_use]
    pub fn snapshot_meta(&self, snap_id: SnapId) -> Option<&SnapshotMeta> {
        let idx = self.find_snapshot_idx(snap_id)?;
        self.snapshots.get(idx)
    }

    /// Immutable reference to the underlying raw block driver.
    #[inline]
    #[must_use]
    pub const fn driver(&self) -> &D {
        &self.driver
    }

    /// Mutable reference to the underlying raw block driver (e.g., for simulation crashes/faults).
    #[inline]
    pub fn driver_mut(&mut self) -> &mut D {
        &mut self.driver
    }

    /// Unwraps and returns the underlying raw block driver.
    #[inline]
    #[must_use]
    pub fn into_driver(self) -> D {
        self.driver
    }

    /// Narrows authority to a [`VolumeWriter`] (read/write/sync/trim `BlockDriver` ONLY; cannot
    /// touch snapshots, retention locks, or rollbacks).
    #[inline]
    #[must_use]
    pub fn writer(&mut self) -> VolumeWriter<'_, D> {
        VolumeWriter { vol: self }
    }

    /// Narrows authority to a [`SnapshotControl`] handle (app time-travel & delta API; cannot
    /// shorten `retention_floor_ns` or delete WORM-locked snapshots).
    #[inline]
    #[must_use]
    pub fn snapshot_control(&mut self) -> SnapshotControl<'_, D> {
        SnapshotControl { vol: self }
    }

    /// Mints a host/platform [`HostRetentionAdmin`] handle requiring an unforgeable
    /// [`HostAdminGrant`].
    #[inline]
    #[must_use]
    pub fn host_admin(&mut self, _grant: HostAdminGrant) -> HostRetentionAdmin<'_, D> {
        HostRetentionAdmin { vol: self }
    }

    // ------------------------------------------------------------------------
    // Block Read / CoW Write / Trim Operations
    // ------------------------------------------------------------------------

    /// Reads and BLAKE3-verifies logical 4 KiB block `lba` from the live head.
    pub fn read_logical(&self, lba: Lba, dst: &mut Block4K) -> Result<(), TimeTravelError> {
        read_logical_from_root(
            &self.driver,
            self.superblock.logical_blocks,
            self.superblock.root_pba,
            self.superblock.root_blake3_64,
            lba,
            dst,
        )
    }

    /// Atomically CoW-writes `block` to logical `lba` in a new `txg`.
    pub fn write_block(&mut self, lba: Lba, block: &Block4K) -> Result<u64, TimeTravelError> {
        let ops = [LogicalMutation::Write { lba, slot: 0 }];
        self.commit_mutations(&ops, core::slice::from_ref(block), |_, _| Ok(()))
    }

    /// Atomically CoW-writes `block` to logical `lba` while invoking `on_phase` at every commit
    /// boundary (used by Rule-43 DSTs to inject mid-commit power cuts without duplicating logic).
    pub fn write_block_with_phase_hook(
        &mut self,
        lba: Lba,
        block: &Block4K,
        on_phase: impl FnMut(&mut D, TimeTravelCommitPhase) -> Result<(), TimeTravelError>,
    ) -> Result<u64, TimeTravelError> {
        let ops = [LogicalMutation::Write { lba, slot: 0 }];
        self.commit_mutations(&ops, core::slice::from_ref(block), on_phase)
    }

    /// Atomically CoW-trims `count` logical blocks starting at `start` (converting them to sparse
    /// zero holes while preserving historical physical blocks referenced by snapshots).
    pub fn trim_logical(&mut self, start: Lba, count: u32) -> Result<u32, TimeTravelError> {
        let count_u64 = u64::from(count);
        let Some(end) = start.as_u64().checked_add(count_u64) else {
            return Err(TimeTravelError::OutOfBounds {
                lba: start.as_u64(),
                limit: self.superblock.logical_blocks,
            });
        };
        if end > self.superblock.logical_blocks {
            return Err(TimeTravelError::OutOfBounds {
                lba: end,
                limit: self.superblock.logical_blocks,
            });
        }
        let mut offset = 0u64;
        let mut trimmed = 0u32;
        while offset < count_u64 {
            let mut chunk = [LogicalMutation::Trim { lba: Lba(0) }; MAX_BATCH_CHUNK_OPS];
            let mut chunk_len = 0usize;
            while chunk_len < MAX_BATCH_CHUNK_OPS && offset < count_u64 {
                if let Some(slot) = chunk.get_mut(chunk_len) {
                    *slot = LogicalMutation::Trim { lba: Lba(start.as_u64() + offset) };
                    chunk_len += 1;
                }
                offset += 1;
            }
            if let Some(slice) = chunk.get(..chunk_len) {
                let _ = self.commit_mutations(slice, &[], |_, _| Ok(()))?;
                trimmed = trimmed.saturating_add(chunk_len.saturate::<u32>());
            }
        }
        Ok(trimmed)
    }

    // ------------------------------------------------------------------------
    // Time-Travel Snapshot, View, Restore & Pruning APIs
    // ------------------------------------------------------------------------

    /// O(1) instant snapshot pinning the current live root with **0 data bytes copied**.
    ///
    /// Enforces `locked_until_ns = now_ns.saturating_add(retention_floor_ns.max(extra_lock_ns))`
    /// so applications may extend WORM lock duration but can never shorten below host policy.
    pub fn checkpoint(
        &mut self,
        label: &[u8],
        now_ns: u64,
        extra_lock_ns: u64,
    ) -> Result<SnapId, TimeTravelError> {
        self.checkpoint_with_phase_hook(label, now_ns, extra_lock_ns, |_, _| Ok(()))
    }

    /// O(1) instant snapshot with a phase hook for mid-commit crash testing.
    pub fn checkpoint_with_phase_hook(
        &mut self,
        label: &[u8],
        now_ns: u64,
        extra_lock_ns: u64,
        on_phase: impl FnMut(&mut D, TimeTravelCommitPhase) -> Result<(), TimeTravelError>,
    ) -> Result<SnapId, TimeTravelError> {
        if label.len() > MAX_SNAP_LABEL_LEN {
            return Err(TimeTravelError::LabelTooLong { len: label.len(), max: MAX_SNAP_LABEL_LEN });
        }
        if self.snap_count >= MAX_SNAPSHOTS {
            return Err(TimeTravelError::SnapshotTableFull { max: MAX_SNAPSHOTS });
        }
        let Ok(label_len) = u8::try_from(label.len()) else {
            return Err(TimeTravelError::LabelTooLong { len: label.len(), max: MAX_SNAP_LABEL_LEN });
        };

        let next_txg = self.superblock.txg.checked_add(1).ok_or(TimeTravelError::OutOfSpace)?;
        let snap_id = SnapId(self.superblock.next_snap_id);
        let next_snap_id =
            self.superblock.next_snap_id.checked_add(1).ok_or(TimeTravelError::OutOfSpace)?;
        // Enforce monotonic WORM clock watermark so untrusted callers cannot backdate a new
        // checkpoint's retention window into the past.
        let effective_lock_base = now_ns.max(self.superblock.clock_watermark_ns);
        let lock_dur = self.superblock.retention_floor_ns.max(extra_lock_ns);
        let locked_until_ns = effective_lock_base.saturating_add(lock_dur);

        let mut label_arr = [0u8; MAX_SNAP_LABEL_LEN];
        if let Some(dst) = label_arr.get_mut(..label.len()) {
            dst.copy_from_slice(label);
        }

        let new_snap = SnapshotMeta {
            id: snap_id,
            txg: next_txg,
            root_pba: self.superblock.root_pba,
            root_born_txg: self.superblock.root_born_txg,
            root_blake3_64: self.superblock.root_blake3_64,
            root_max_born_txg: self.superblock.root_max_born_txg,
            dead_list_pba: self.superblock.active_dead_list_pba,
            dead_list_blake3_64: self.superblock.active_dead_list_blake3_64,
            timestamp_ns: now_ns,
            locked_until_ns,
            label: label_arr,
            label_len,
            flags: 0,
        };

        let mut next_snaps = self.snapshots;
        if let Some(slot) = next_snaps.get_mut(self.snap_count) {
            *slot = new_snap;
        }
        let next_snap_count = self.snap_count + 1;

        let bm_dir = self.load_bitmap_dir()?;
        let bm_pages = self.bitmap_pages_usize()?;
        let mut tx = TxAllocSet::new();
        let mut alloc_hint = self.alloc_hint;

        // Allocate fresh CoW Snapshot Table page (0 data bytes copied!).
        let new_snap_pba = alloc_free_pba(
            &self.driver,
            &bm_dir.entries,
            bm_pages,
            self.superblock.physical_blocks,
            &mut alloc_hint,
            &mut tx,
        )?;
        let mut snap_blk = Block4K::ZERO;
        let snap_hash =
            VerifiedSnapTable::encode_into(&next_snaps, next_snap_count, new_snap_pba, &mut snap_blk);
        write_single_block(&mut self.driver, Lba(new_snap_pba), &snap_blk)?;
        tx.push_free(self.superblock.snap_table_pba)?;

        let mut next_sb = self.superblock;
        next_sb.txg = next_txg;
        next_sb.snap_table_pba = new_snap_pba;
        next_sb.snap_table_blake3_64 = snap_hash;
        next_sb.snap_count = next_snap_count.saturate::<u32>();
        next_sb.next_snap_id = next_snap_id;
        // Dead-list transfers to the newly created snapshot; live head starts an empty dead-list.
        next_sb.active_dead_list_pba = 0;
        next_sb.active_dead_list_blake3_64 = 0;
        next_sb.last_checkpoint_ns = now_ns;
        next_sb.clock_watermark_ns = effective_lock_base;

        self.finalize_commit(
            bm_dir.entries,
            bm_pages,
            &mut alloc_hint,
            &mut tx,
            next_sb,
            next_snaps,
            next_snap_count,
            on_phase,
        )?;
        Ok(snap_id)
    }

    /// Opens an O(1) read-only [`BlockDriver`] view pinned to `snap_id`.
    pub fn open_at(&self, snap_id: SnapId) -> Result<ReadOnlySnapshot<'_, D>, TimeTravelError> {
        let Some(meta) = self.snapshot_meta(snap_id).copied() else {
            return Err(TimeTravelError::SnapshotNotFound { snap_id });
        };
        if (meta.flags & SNAP_FLAG_DELETING) != 0 {
            return Err(TimeTravelError::SnapshotNotFound { snap_id });
        }
        Ok(ReadOnlySnapshot {
            driver: &self.driver,
            logical_blocks: self.superblock.logical_blocks,
            meta,
        })
    }

    /// Opens an O(1) read-only [`BlockDriver`] view at the latest snapshot whose
    /// `timestamp_ns <= target_ns`.
    pub fn open_at_time(&self, target_ns: u64) -> Result<ReadOnlySnapshot<'_, D>, TimeTravelError> {
        let mut best: Option<SnapshotMeta> = None;
        for &snap in self.list_snapshots() {
            if (snap.flags & SNAP_FLAG_DELETING) != 0 {
                continue;
            }
            if snap.timestamp_ns <= target_ns {
                let replace = match best {
                    None => true,
                    Some(cur) => {
                        snap.timestamp_ns > cur.timestamp_ns
                            || (snap.timestamp_ns == cur.timestamp_ns && snap.txg > cur.txg)
                    }
                };
                if replace {
                    best = Some(snap);
                }
            }
        }
        let Some(meta) = best else {
            return Err(TimeTravelError::SnapshotAtTimeNotFound { target_ns });
        };
        Ok(ReadOnlySnapshot {
            driver: &self.driver,
            logical_blocks: self.superblock.logical_blocks,
            meta,
        })
    }

    /// Non-destructive O(1) rollback committing a NEW forward `txg` pointing to `snap_id.root_pba`.
    ///
    /// Existing snapshots remain completely intact so even a mistaken rollback can be rolled back!
    /// Returns the new committed `txg`.
    pub fn restore(&mut self, snap_id: SnapId, now_ns: u64) -> Result<u64, TimeTravelError> {
        self.restore_with_phase_hook(snap_id, now_ns, |_, _| Ok(()))
    }

    /// Non-destructive rollback with a phase hook for mid-commit crash testing.
    pub fn restore_with_phase_hook(
        &mut self,
        snap_id: SnapId,
        _now_ns: u64,
        on_phase: impl FnMut(&mut D, TimeTravelCommitPhase) -> Result<(), TimeTravelError>,
    ) -> Result<u64, TimeTravelError> {
        let Some(target) = self.snapshot_meta(snap_id).copied() else {
            return Err(TimeTravelError::SnapshotNotFound { snap_id });
        };
        if (target.flags & SNAP_FLAG_DELETING) != 0 {
            return Err(TimeTravelError::SnapshotNotFound { snap_id });
        }
        let next_txg = self.superblock.txg.checked_add(1).ok_or(TimeTravelError::OutOfSpace)?;

        let bm_dir = self.load_bitmap_dir()?;
        let bm_pages = self.bitmap_pages_usize()?;
        let mut tx = TxAllocSet::new();
        let mut alloc_hint = self.alloc_hint;
        let mut dead_appender = DeadListAppender::new(
            self.superblock.active_dead_list_pba,
            self.superblock.active_dead_list_blake3_64,
        );

        let old_root_pba = self.superblock.root_pba;
        let old_root_hash = self.superblock.root_blake3_64;
        let old_root_born = self.superblock.root_born_txg;

        // Collect physical blocks unique to `old_root` (not shared with `target.root_pba`),
        // freeing unreferenced ones and recording snapshot-referenced ones onto `active_dead_list`.
        if old_root_pba != 0 && old_root_pba != target.root_pba {
            let mut alloc = AllocCtx {
                bm_dir: &bm_dir.entries,
                bm_pages,
                physical_blocks: self.superblock.physical_blocks,
                alloc_hint: &mut alloc_hint,
                tx: &mut tx,
            };
            self.collect_unlinked_diff(
                3,
                0,
                old_root_pba,
                old_root_hash,
                old_root_born,
                target.root_pba,
                target.root_blake3_64,
                &mut alloc,
                &mut dead_appender,
            )?;
        }

        {
            let mut alloc = AllocCtx {
                bm_dir: &bm_dir.entries,
                bm_pages,
                physical_blocks: self.superblock.physical_blocks,
                alloc_hint: &mut alloc_hint,
                tx: &mut tx,
            };
            dead_appender.flush_page(&mut self.driver, &mut alloc)?;
        }

        let mut next_snaps = self.snapshots;
        let next_snap_count = self.snap_count;
        let mut snap_table_changed = false;

        // Maintain Invariant U (no block alive in `H` ever remains on any dead-list):
        // scrub any dead-list entry resurrected by `target.root_pba` from both `H.active_dead_list`
        // and every surviving snapshot's dead-list.
        if target.root_pba != 0 {
            let mut alloc = AllocCtx {
                bm_dir: &bm_dir.entries,
                bm_pages,
                physical_blocks: self.superblock.physical_blocks,
                alloc_hint: &mut alloc_hint,
                tx: &mut tx,
            };
            let (new_h_pba, new_h_hash, _) = self.scrub_dead_list_for_resurrected(
                dead_appender.head_pba,
                dead_appender.head_hash,
                target.root_pba,
                target.root_blake3_64,
                &mut alloc,
            )?;
            dead_appender.head_pba = new_h_pba;
            dead_appender.head_hash = new_h_hash;

            for i in 0..next_snap_count {
                let Some(snap) = next_snaps.get(i).copied() else {
                    continue;
                };
                if snap.dead_list_pba == 0 {
                    continue;
                }
                let (new_dl_pba, new_dl_hash, changed) = self.scrub_dead_list_for_resurrected(
                    snap.dead_list_pba,
                    snap.dead_list_blake3_64,
                    target.root_pba,
                    target.root_blake3_64,
                    &mut alloc,
                )?;
                if changed {
                    if let Some(dst) = next_snaps.get_mut(i) {
                        dst.dead_list_pba = new_dl_pba;
                        dst.dead_list_blake3_64 = new_dl_hash;
                    }
                    snap_table_changed = true;
                }
            }
        }

        let mut next_sb = self.superblock;
        next_sb.txg = next_txg;
        next_sb.root_pba = target.root_pba;
        next_sb.root_born_txg = target.root_born_txg;
        next_sb.root_blake3_64 = target.root_blake3_64;
        next_sb.root_max_born_txg = target.root_max_born_txg;
        next_sb.active_dead_list_pba = dead_appender.head_pba;
        next_sb.active_dead_list_blake3_64 = dead_appender.head_hash;
        next_sb.last_restore_txg = next_txg;
        next_sb.flags |= SB_FLAG_HAS_RESTORE_BRANCH;

        if snap_table_changed {
            let new_snap_pba = alloc_free_pba(
                &self.driver,
                &bm_dir.entries,
                bm_pages,
                self.superblock.physical_blocks,
                &mut alloc_hint,
                &mut tx,
            )?;
            let mut snap_blk = Block4K::ZERO;
            let snap_hash = VerifiedSnapTable::encode_into(
                &next_snaps,
                next_snap_count,
                new_snap_pba,
                &mut snap_blk,
            );
            write_single_block(&mut self.driver, Lba(new_snap_pba), &snap_blk)?;
            tx.push_free(self.superblock.snap_table_pba)?;
            next_sb.snap_table_pba = new_snap_pba;
            next_sb.snap_table_blake3_64 = snap_hash;
        }

        self.finalize_commit(
            bm_dir.entries,
            bm_pages,
            &mut alloc_hint,
            &mut tx,
            next_sb,
            next_snaps,
            next_snap_count,
            on_phase,
        )?;
        Ok(next_txg)
    }

    /// Deletes a single unlocked snapshot and reclaims every physical block it solely pinned.
    ///
    /// Returns [`TimeTravelError::RetentionLocked`] if `now_ns < snap.locked_until_ns`.
    pub fn delete_snapshot(
        &mut self,
        snap_id: SnapId,
        now_ns: u64,
    ) -> Result<PruneReport, TimeTravelError> {
        let Some(idx) = self.find_snapshot_idx(snap_id) else {
            return Err(TimeTravelError::SnapshotNotFound { snap_id });
        };
        let Some(&snap) = self.snapshots.get(idx) else {
            return Err(TimeTravelError::SnapshotNotFound { snap_id });
        };
        if snap.is_locked(now_ns) {
            return Err(TimeTravelError::RetentionLocked {
                snap_id: snap.id,
                locked_until_ns: snap.locked_until_ns,
                now_ns,
            });
        }
        let reclaimed = self.delete_snapshot_at_idx(idx)?;
        Ok(PruneReport { snapshots_deleted: 1, skipped_locked: 0, reclaimed_blocks: reclaimed })
    }

    /// Strict GFS pruning: computes snapshots to expire under `policy` at `now_ns`.
    ///
    /// If ANY expired snapshot is WORM-locked (`now_ns < locked_until_ns`), atomically refuses
    /// with [`TimeTravelError::RetentionLocked`] without deleting anything!
    pub fn prune(
        &mut self,
        policy: RetentionPolicy,
        now_ns: u64,
    ) -> Result<PruneReport, TimeTravelError> {
        self.prune_with_mode(policy, now_ns, PruneLockMode::RejectLocked)
    }

    /// Safe GFS pruning: preserves every WORM-locked snapshot (`skipped_locked`) and reclaims only
    /// expired unlocked snapshots.
    pub fn prune_unlocked(
        &mut self,
        policy: RetentionPolicy,
        now_ns: u64,
    ) -> Result<PruneReport, TimeTravelError> {
        self.prune_with_mode(policy, now_ns, PruneLockMode::SkipLocked)
    }

    fn prune_with_mode(
        &mut self,
        policy: RetentionPolicy,
        now_ns: u64,
        mode: PruneLockMode,
    ) -> Result<PruneReport, TimeTravelError> {
        let pre_keep_locked = match mode {
            PruneLockMode::RejectLocked => false,
            PruneLockMode::SkipLocked => true,
        };
        let keep = compute_gfs_keep_mask(self.list_snapshots(), policy, now_ns, pre_keep_locked);
        let mut to_delete = [SnapId(0); MAX_SNAPSHOTS];
        let mut delete_len = 0usize;
        let mut skipped_locked = 0u32;

        // Under `SkipLocked`, count how many locked snapshots would have been pruned without lock
        // protection so `PruneReport::skipped_locked` stays accurate.
        let unlocked_keep = if pre_keep_locked {
            compute_gfs_keep_mask(self.list_snapshots(), policy, now_ns, false)
        } else {
            keep
        };

        for (i, &snap) in self.list_snapshots().iter().enumerate() {
            if pre_keep_locked
                && snap.is_locked(now_ns)
                && !unlocked_keep.get(i).copied().unwrap_or(false)
            {
                skipped_locked = skipped_locked.saturating_add(1);
            }
            if !keep.get(i).copied().unwrap_or(false) {
                if snap.is_locked(now_ns) {
                    match mode {
                        PruneLockMode::RejectLocked => {
                            return Err(TimeTravelError::RetentionLocked {
                                snap_id: snap.id,
                                locked_until_ns: snap.locked_until_ns,
                                now_ns,
                            });
                        }
                        PruneLockMode::SkipLocked => {
                            skipped_locked = skipped_locked.saturating_add(1);
                        }
                    }
                } else if let Some(slot) = to_delete.get_mut(delete_len) {
                    *slot = snap.id;
                    delete_len += 1;
                }
            }
        }

        let mut deleted = 0u32;
        let mut reclaimed_total = 0u64;
        for &snap_id in to_delete.get(..delete_len).unwrap_or(&[]) {
            if let Some(idx) = self.find_snapshot_idx(snap_id) {
                let reclaimed = self.delete_snapshot_at_idx(idx)?;
                deleted = deleted.saturating_add(1);
                reclaimed_total = reclaimed_total.saturating_add(reclaimed);
            }
        }
        Ok(PruneReport {
            snapshots_deleted: deleted,
            skipped_locked,
            reclaimed_blocks: reclaimed_total,
        })
    }

    // ------------------------------------------------------------------------
    // O(changed blocks) Incremental Off-Box Delta Export & Verified Replay
    // ------------------------------------------------------------------------

    /// Streams a deterministic, 256-bit BLAKE3-verified `BZTD01` incremental delta covering
    /// `(from_txg, to_txg]` into `sink`.
    ///
    /// Walks ONLY Radix-128 subtrees whose `max_born_txg > from_txg` (unless a non-destructive
    /// `restore()` occurred after `from_txg`, in which case all live blocks in `to_txg` are
    /// emitted for exact consistency).
    pub fn export_delta<S: DeltaSink>(
        &self,
        from_txg: u64,
        to_txg: u64,
        sink: &mut S,
    ) -> Result<DeltaSummary, TimeTravelError> {
        if from_txg > to_txg || to_txg == 0 {
            return Err(TimeTravelError::InvalidArg { code: 10 });
        }

        let (root_pba, root_hash, root_max_born, is_snapshot_target) =
            if to_txg == self.superblock.txg {
                (
                    self.superblock.root_pba,
                    self.superblock.root_blake3_64,
                    self.superblock.root_max_born_txg,
                    false,
                )
            } else {
                let mut found = None;
                for &snap in self.list_snapshots() {
                    if snap.txg == to_txg {
                        found = Some((
                            snap.root_pba,
                            snap.root_blake3_64,
                            snap.root_max_born_txg,
                            true,
                        ));
                        break;
                    }
                }
                let Some(target) = found else {
                    return Err(TimeTravelError::SnapshotNotFound { snap_id: SnapId(to_txg) });
                };
                target
            };

        // If `from_txg == 0` or a rollback happened after `from_txg`, mark the delta as a full
        // replacement (`DELTA_FLAG_FULL_REPLACE`) so the replica clears stale post-restore blocks
        // before applying all live blocks at `to_txg`.
        let is_full_replace = from_txg == 0 || self.superblock.last_restore_txg > from_txg;
        let effective_from_txg = if is_full_replace { 0 } else { from_txg };

        let mut hasher = Blake3::new();
        hasher.update(DOMAIN_DELTA_STREAM);
        let mut bytes_written = 0usize;

        // 1. Emit 48-byte Header.
        let mut hdr = [0u8; DELTA_HEADER_BYTES];
        if let Some(m) = hdr.get_mut(0..8) {
            m.copy_from_slice(&DELTA_MAGIC);
        }
        let mut hdr_flags = 0u64;
        if is_snapshot_target {
            hdr_flags |= DELTA_FLAG_SNAPSHOT_TARGET;
        }
        if is_full_replace {
            hdr_flags |= DELTA_FLAG_FULL_REPLACE;
        }
        write_u64_le(&mut hdr, 8, from_txg);
        write_u64_le(&mut hdr, 16, to_txg);
        write_u64_le(&mut hdr, 24, self.superblock.logical_blocks);
        write_u64_le(&mut hdr, 32, root_max_born);
        write_u64_le(&mut hdr, 40, hdr_flags);
        emit_delta_chunk(sink, &mut hasher, &mut bytes_written, &hdr)?;

        let mut blocks_exported = 0u64;
        let mut holes_exported = 0u64;
        let mut subtrees_skipped = 0u64;

        // 2. Walk Radix-128 tree, skipping entire subtrees where `max_born_txg <= effective_from_txg`.
        if root_pba == 0 || root_max_born <= effective_from_txg {
            if root_pba != 0 {
                subtrees_skipped = subtrees_skipped.saturating_add(1);
            }
        } else {
            let mut l3_blk = Block4K::ZERO;
            self.driver.read_block(Lba(root_pba), &mut l3_blk)?;
            let l3 = VerifiedRadixNode::decode_verified(3, root_pba, root_hash, &l3_blk)?;

            let mut l2_blk = Block4K::ZERO;
            let mut l1_blk = Block4K::ZERO;
            let mut data_blk = Block4K::ZERO;
            let mut rec_hdr = [0u8; 32];

            for (i3, e3) in l3.entries.iter().enumerate() {
                if e3.physical_pba == 0 {
                    continue;
                }
                if e3.max_born_txg <= effective_from_txg {
                    subtrees_skipped = subtrees_skipped.saturating_add(1);
                    continue;
                }
                self.driver.read_block(Lba(e3.physical_pba), &mut l2_blk)?;
                let l2 =
                    VerifiedRadixNode::decode_verified(2, e3.physical_pba, e3.blake3_64, &l2_blk)?;

                for (i2, e2) in l2.entries.iter().enumerate() {
                    if e2.physical_pba == 0 {
                        continue;
                    }
                    if e2.max_born_txg <= effective_from_txg {
                        subtrees_skipped = subtrees_skipped.saturating_add(1);
                        continue;
                    }
                    self.driver.read_block(Lba(e2.physical_pba), &mut l1_blk)?;
                    let l1 = VerifiedRadixNode::decode_verified(
                        1,
                        e2.physical_pba,
                        e2.blake3_64,
                        &l1_blk,
                    )?;

                    for (i1, e1) in l1.entries.iter().enumerate() {
                        if e1.born_txg <= effective_from_txg {
                            continue;
                        }
                        let logical_lba = (i3.widen_to::<u64>() << 14)
                            | (i2.widen_to::<u64>() << 7)
                            | i1.widen_to::<u64>();
                        if logical_lba >= self.superblock.logical_blocks {
                            continue;
                        }
                        rec_hdr.fill(0);
                        if e1.physical_pba == 0 {
                            rec_hdr[0] = DELTA_TAG_ZERO_HOLE;
                            write_u64_le(&mut rec_hdr, 8, logical_lba);
                            write_u64_le(&mut rec_hdr, 16, e1.born_txg);
                            emit_delta_chunk(sink, &mut hasher, &mut bytes_written, &rec_hdr)?;
                            holes_exported = holes_exported.saturating_add(1);
                        } else {
                            self.driver.read_block(Lba(e1.physical_pba), &mut data_blk)?;
                            let actual_data_hash = compute_data_block_hash(
                                logical_lba,
                                e1.physical_pba,
                                e1.born_txg,
                                &data_blk,
                            );
                            if actual_data_hash != e1.blake3_64 {
                                return Err(TimeTravelError::CorruptBlock {
                                    pba: e1.physical_pba,
                                    expected_hash: e1.blake3_64,
                                    actual_hash: actual_data_hash,
                                });
                            }
                            let wire_data_hash =
                                compute_delta_data_hash(logical_lba, e1.born_txg, &data_blk);
                            rec_hdr[0] = DELTA_TAG_DATA_BLOCK;
                            write_u64_le(&mut rec_hdr, 8, logical_lba);
                            write_u64_le(&mut rec_hdr, 16, e1.born_txg);
                            write_u64_le(&mut rec_hdr, 24, wire_data_hash);
                            emit_delta_chunk(sink, &mut hasher, &mut bytes_written, &rec_hdr)?;
                            emit_delta_chunk(
                                sink,
                                &mut hasher,
                                &mut bytes_written,
                                data_blk.as_bytes(),
                            )?;
                            blocks_exported = blocks_exported.saturating_add(1);
                        }
                    }
                }
            }
        }

        // 3. Emit Snapshot Metadata records for snapshots in `(from_txg, to_txg]`.
        let mut snapshots_exported = 0u64;
        let mut snap_rec = [0u8; DELTA_SNAP_RECORD_BYTES];
        for &snap in self.list_snapshots() {
            if snap.txg > from_txg && snap.txg <= to_txg {
                snap_rec.fill(0);
                snap_rec[0] = DELTA_TAG_SNAPSHOT_META;
                snap_rec[1] = snap.label_len;
                snap_rec[2] = snap.flags;
                write_u64_le(&mut snap_rec, 8, snap.id.as_u64());
                write_u64_le(&mut snap_rec, 16, snap.txg);
                write_u64_le(&mut snap_rec, 24, snap.timestamp_ns);
                write_u64_le(&mut snap_rec, 32, snap.locked_until_ns);
                if let Some(ldst) = snap_rec.get_mut(40..40 + MAX_SNAP_LABEL_LEN) {
                    ldst.copy_from_slice(&snap.label);
                }
                emit_delta_chunk(sink, &mut hasher, &mut bytes_written, &snap_rec)?;
                snapshots_exported = snapshots_exported.saturating_add(1);
            }
        }

        // 4. Emit 64-byte Trailer with full 256-bit BLAKE3 over the entire stream.
        let mut trl_prefix = [0u8; 32];
        trl_prefix[0] = DELTA_TAG_TRAILER;
        write_u64_le(&mut trl_prefix, 8, blocks_exported);
        write_u64_le(&mut trl_prefix, 16, holes_exported);
        write_u64_le(&mut trl_prefix, 24, snapshots_exported);
        emit_delta_chunk(sink, &mut hasher, &mut bytes_written, &trl_prefix)?;
        let stream_blake3 = hasher.finalize();
        sink.write_bytes(&stream_blake3)?;
        bytes_written = bytes_written.saturating_add(BLAKE3_LEN);

        Ok(DeltaSummary {
            from_txg,
            to_txg,
            blocks_exported,
            holes_exported,
            snapshots_exported,
            subtrees_skipped,
            bytes_written,
            stream_blake3,
        })
    }

    /// Verifies a `BZTD01` incremental delta stream in full BEFORE applying any mutations, then
    /// replays all changed blocks, holes, and matching endpoint snapshot metadata onto `self`.
    pub fn apply_delta(&mut self, stream: &[u8]) -> Result<DeltaApplyReport, TimeTravelError> {
        let verified = verify_delta_stream(stream, self.superblock.logical_blocks)?;

        // Enforce monotonic backup cursor and base-txg continuity so stale or out-of-order
        // delta streams (including stale full-replace streams) can never regress a replica!
        if self.superblock.last_backup_txg != 0 && verified.to_txg <= self.superblock.last_backup_txg
        {
            return Err(TimeTravelError::InvalidArg { code: 13 });
        }
        if !verified.full_replace && verified.from_txg != self.superblock.last_backup_txg {
            return Err(TimeTravelError::InvalidArg { code: 11 });
        }
        if verified.has_endpoint_snap && self.snap_count >= MAX_SNAPSHOTS {
            return Err(TimeTravelError::SnapshotTableFull { max: MAX_SNAPSHOTS });
        }

        // For full-replacement deltas (initial sync or post-restore rollback), reset the live root
        // to empty and clear `last_backup_txg` first (CoW-preserving any replica snapshots!) so a
        // mid-replay crash never advertises the stale pre-replay cursor.
        if verified.full_replace && (self.superblock.root_pba != 0 || self.superblock.last_backup_txg != 0)
        {
            self.reset_live_root_to_empty()?;
        }

        let mut off = DELTA_HEADER_BYTES;
        let mut blocks_applied = 0u64;
        let mut holes_applied = 0u64;
        let mut snapshots_recorded = 0u64;

        let mut chunk = [LogicalMutation::Trim { lba: Lba(0) }; MAX_BATCH_CHUNK_OPS];
        let mut chunk_bufs = [Block4K::ZERO; MAX_BATCH_CHUNK_OPS];
        let mut chunk_len = 0usize;
        let mut endpoint_snap: Option<(u64, u64, [u8; MAX_SNAP_LABEL_LEN], u8)> = None;

        while off < verified.trailer_offset {
            let tag = stream.get(off).copied().unwrap_or(0);
            match tag {
                DELTA_TAG_DATA_BLOCK => {
                    let logical_lba = read_u64_le(stream, off + 8).unwrap_or(0);
                    if let Some(dst_blk) = chunk_bufs.get_mut(chunk_len) {
                        if let Some(src) = stream.get(off + 32..off + DELTA_DATA_RECORD_BYTES) {
                            dst_blk.as_bytes_mut().copy_from_slice(src);
                        }
                    }
                    if let Some(slot) = chunk.get_mut(chunk_len) {
                        *slot = LogicalMutation::Write { lba: Lba(logical_lba), slot: chunk_len };
                        chunk_len += 1;
                    }
                    blocks_applied = blocks_applied.saturating_add(1);
                    off += DELTA_DATA_RECORD_BYTES;
                }
                DELTA_TAG_ZERO_HOLE => {
                    let logical_lba = read_u64_le(stream, off + 8).unwrap_or(0);
                    if let Some(slot) = chunk.get_mut(chunk_len) {
                        *slot = LogicalMutation::Trim { lba: Lba(logical_lba) };
                        chunk_len += 1;
                    }
                    holes_applied = holes_applied.saturating_add(1);
                    off += DELTA_HOLE_RECORD_BYTES;
                }
                DELTA_TAG_SNAPSHOT_META => {
                    let label_len = stream.get(off + 1).copied().unwrap_or(0);
                    let snap_txg = read_u64_le(stream, off + 16).unwrap_or(0);
                    let ts_ns = read_u64_le(stream, off + 24).unwrap_or(0);
                    let lock_until = read_u64_le(stream, off + 32).unwrap_or(0);
                    let mut label = [0u8; MAX_SNAP_LABEL_LEN];
                    if let Some(src) = stream.get(off + 40..off + 40 + MAX_SNAP_LABEL_LEN) {
                        label.copy_from_slice(src);
                    }
                    if snap_txg == verified.to_txg {
                        endpoint_snap = Some((ts_ns, lock_until, label, label_len));
                    }
                    off += DELTA_SNAP_RECORD_BYTES;
                }
                _ => return Err(TimeTravelError::CorruptDelta { offset: off }),
            }

            if chunk_len >= MAX_BATCH_CHUNK_OPS {
                if let Some(slice) = chunk.get(..chunk_len) {
                    let _ = self.commit_mutations(slice, &chunk_bufs, |_, _| Ok(()))?;
                }
                chunk_len = 0;
            }
        }

        if chunk_len > 0 {
            if let Some(slice) = chunk.get(..chunk_len) {
                let _ = self.commit_mutations(slice, &chunk_bufs, |_, _| Ok(()))?;
            }
        }

        if let Some((ts_ns, lock_until, label, label_len)) = endpoint_snap {
            let extra_lock = lock_until.saturating_sub(ts_ns);
            let label_slice = label.get(..usize::from(label_len)).unwrap_or(&[]);
            let _ = self.checkpoint(label_slice, ts_ns, extra_lock)?;
            snapshots_recorded = 1;
        }

        if verified.to_txg != self.superblock.last_backup_txg {
            self.update_admin_superblock_fields(
                self.superblock.retention_floor_ns,
                self.superblock.auto_checkpoint_interval_ns,
                verified.to_txg,
                self.superblock.clock_watermark_ns,
            )?;
        }

        Ok(DeltaApplyReport {
            from_txg: verified.from_txg,
            to_txg: verified.to_txg,
            blocks_applied,
            holes_applied,
            snapshots_recorded,
            resulting_txg: self.superblock.txg,
        })
    }

    fn reset_live_root_to_empty(&mut self) -> Result<(), TimeTravelError> {
        let next_txg = self.superblock.txg.checked_add(1).ok_or(TimeTravelError::OutOfSpace)?;
        let bm_dir = self.load_bitmap_dir()?;
        let bm_pages = self.bitmap_pages_usize()?;
        let mut tx = TxAllocSet::new();
        let mut alloc_hint = self.alloc_hint;
        let mut dead_appender = DeadListAppender::new(
            self.superblock.active_dead_list_pba,
            self.superblock.active_dead_list_blake3_64,
        );
        {
            let mut alloc = AllocCtx {
                bm_dir: &bm_dir.entries,
                bm_pages,
                physical_blocks: self.superblock.physical_blocks,
                alloc_hint: &mut alloc_hint,
                tx: &mut tx,
            };
            self.collect_unlinked_diff(
                3,
                0,
                self.superblock.root_pba,
                self.superblock.root_blake3_64,
                self.superblock.root_born_txg,
                0,
                0,
                &mut alloc,
                &mut dead_appender,
            )?;
            dead_appender.flush_page(&mut self.driver, &mut alloc)?;
        }
        let mut next_sb = self.superblock;
        next_sb.txg = next_txg;
        next_sb.root_pba = 0;
        next_sb.root_born_txg = 0;
        next_sb.root_blake3_64 = 0;
        next_sb.root_max_born_txg = 0;
        next_sb.last_backup_txg = 0;
        next_sb.active_dead_list_pba = dead_appender.head_pba;
        next_sb.active_dead_list_blake3_64 = dead_appender.head_hash;
        let next_snaps = self.snapshots;
        let next_snap_count = self.snap_count;
        self.finalize_commit(
            bm_dir.entries,
            bm_pages,
            &mut alloc_hint,
            &mut tx,
            next_sb,
            next_snaps,
            next_snap_count,
            |_, _| Ok(()),
        )
    }

    // ------------------------------------------------------------------------
    // Internal CoW Engine, Dead-List Reclamation & Commit Pipeline
    // ------------------------------------------------------------------------

    fn bitmap_pages_usize(&self) -> Result<usize, TimeTravelError> {
        usize::try_from(self.superblock.bitmap_pages)
            .map_err(|_| TimeTravelError::InvalidArg { code: 5 })
    }

    fn load_bitmap_dir(&self) -> Result<VerifiedBitmapDir, TimeTravelError> {
        let mut blk = Block4K::ZERO;
        self.driver.read_block(Lba(self.superblock.free_bitmap_pba), &mut blk)?;
        VerifiedBitmapDir::decode_verified(
            self.superblock.free_bitmap_pba,
            self.superblock.free_bitmap_blake3_64,
            &blk,
        )
    }

    fn find_snapshot_idx(&self, snap_id: SnapId) -> Option<usize> {
        for (i, snap) in self.list_snapshots().iter().enumerate() {
            if snap.id == snap_id {
                return Some(i);
            }
        }
        None
    }

    fn latest_snap_txg(&self) -> u64 {
        if self.snap_count == 0 {
            return 0;
        }
        self.snapshots.get(self.snap_count - 1).map_or(0, |s| s.txg)
    }

    /// Determines whether an unlinked block `(pba, logical_lba, level, born_txg)` is still pinned
    /// by at least one surviving snapshot.
    fn is_pinned_by_any_snapshot(
        &self,
        pba: u64,
        logical_lba: u64,
        level: u8,
        born_txg: u64,
    ) -> Result<bool, TimeTravelError> {
        if self.snap_count == 0 {
            return Ok(false);
        }
        if !self.superblock.has_restore_branch() {
            return Ok(born_txg <= self.latest_snap_txg());
        }
        for &snap in self.list_snapshots() {
            if root_points_to(
                &self.driver,
                snap.root_pba,
                snap.root_blake3_64,
                logical_lba,
                level,
                pba,
            )? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn record_unlinked_block(
        &mut self,
        entry: DeadEntry,
        alloc: &mut AllocCtx<'_>,
        dead_appender: &mut DeadListAppender,
    ) -> Result<(), TimeTravelError> {
        if entry.pba < 2 {
            return Ok(());
        }
        let pinned = self.is_pinned_by_any_snapshot(
            entry.pba,
            entry.logical_lba,
            entry.level,
            entry.born_txg,
        )?;
        if pinned {
            match self.plant {
                TimeTravelPlant::ReclaimReferencedBlock => {
                    // Planted bug: immediately frees a snapshot-pinned block!
                    alloc.tx.push_free(entry.pba)?;
                }
                TimeTravelPlant::None | TimeTravelPlant::SkipPreSuperblockSync => {
                    dead_appender.push(&mut self.driver, alloc, entry)?;
                }
            }
        } else {
            alloc.tx.push_free(entry.pba)?;
        }
        Ok(())
    }

    fn commit_mutations(
        &mut self,
        mutations: &[LogicalMutation],
        write_slots: &[Block4K],
        on_phase: impl FnMut(&mut D, TimeTravelCommitPhase) -> Result<(), TimeTravelError>,
    ) -> Result<u64, TimeTravelError> {
        if mutations.is_empty() {
            return Ok(self.superblock.txg);
        }
        for m in mutations {
            let lba = match *m {
                LogicalMutation::Write { lba, .. } | LogicalMutation::Trim { lba } => lba,
            };
            if lba.as_u64() >= self.superblock.logical_blocks {
                return Err(TimeTravelError::OutOfBounds {
                    lba: lba.as_u64(),
                    limit: self.superblock.logical_blocks,
                });
            }
        }

        let next_txg = self.superblock.txg.checked_add(1).ok_or(TimeTravelError::OutOfSpace)?;
        let bm_dir = self.load_bitmap_dir()?;
        let bm_pages = self.bitmap_pages_usize()?;
        let mut tx = TxAllocSet::new();
        let mut alloc_hint = self.alloc_hint;
        let mut dead_appender = DeadListAppender::new(
            self.superblock.active_dead_list_pba,
            self.superblock.active_dead_list_blake3_64,
        );

        let mut cur_root_pba = self.superblock.root_pba;
        let mut cur_root_born = self.superblock.root_born_txg;
        let mut cur_root_hash = self.superblock.root_blake3_64;
        let mut cur_root_max_born = self.superblock.root_max_born_txg;

        {
            let mut alloc = AllocCtx {
                bm_dir: &bm_dir.entries,
                bm_pages,
                physical_blocks: self.superblock.physical_blocks,
                alloc_hint: &mut alloc_hint,
                tx: &mut tx,
            };

            for m in mutations {
                let (lba, write_data) = match *m {
                    LogicalMutation::Write { lba, slot } => {
                        let Some(data) = write_slots.get(slot) else {
                            return Err(TimeTravelError::InvalidArg { code: 12 });
                        };
                        (lba, Some(data))
                    }
                    LogicalMutation::Trim { lba } => (lba, None),
                };
                let raw_lba = lba.as_u64();
                let i3 = ((raw_lba >> (RADIX_BITS * 2)) & RADIX_MASK).saturate::<usize>();
                let i2 = ((raw_lba >> RADIX_BITS) & RADIX_MASK).saturate::<usize>();
                let i1 = (raw_lba & RADIX_MASK).saturate::<usize>();

                // Load L3 root (or start empty).
                let mut l3_entries = if cur_root_pba != 0 {
                    let mut blk = Block4K::ZERO;
                    self.driver.read_block(Lba(cur_root_pba), &mut blk)?;
                    VerifiedRadixNode::decode_verified(3, cur_root_pba, cur_root_hash, &blk)?
                        .entries
                } else {
                    [RadixEntry::EMPTY; RADIX_FANOUT]
                };

                let old_e3 = l3_entries.get(i3).copied().unwrap_or(RadixEntry::EMPTY);
                // Load L2 node (or start empty).
                let mut l2_entries = if old_e3.physical_pba != 0 {
                    let mut blk = Block4K::ZERO;
                    self.driver.read_block(Lba(old_e3.physical_pba), &mut blk)?;
                    VerifiedRadixNode::decode_verified(
                        2,
                        old_e3.physical_pba,
                        old_e3.blake3_64,
                        &blk,
                    )?
                    .entries
                } else {
                    [RadixEntry::EMPTY; RADIX_FANOUT]
                };

                let old_e2 = l2_entries.get(i2).copied().unwrap_or(RadixEntry::EMPTY);
                // Load L1 leaf node (or start empty).
                let mut l1_entries = if old_e2.physical_pba != 0 {
                    let mut blk = Block4K::ZERO;
                    self.driver.read_block(Lba(old_e2.physical_pba), &mut blk)?;
                    VerifiedRadixNode::decode_verified(
                        1,
                        old_e2.physical_pba,
                        old_e2.blake3_64,
                        &blk,
                    )?
                    .entries
                } else {
                    [RadixEntry::EMPTY; RADIX_FANOUT]
                };

                let old_e1 = l1_entries.get(i1).copied().unwrap_or(RadixEntry::EMPTY);

                // Step 1: Level-0 user data block (write or trim tombstone).
                let new_e1 = match write_data {
                    Some(data) => {
                        let data_pba = if old_e1.physical_pba != 0 && old_e1.born_txg == next_txg {
                            old_e1.physical_pba
                        } else {
                            if old_e1.physical_pba != 0 {
                                self.record_unlinked_block(
                                    DeadEntry {
                                        pba: old_e1.physical_pba,
                                        logical_lba: raw_lba,
                                        born_txg: old_e1.born_txg,
                                        level: 0,
                                    },
                                    &mut alloc,
                                    &mut dead_appender,
                                )?;
                            }
                            alloc_free_pba(
                                &self.driver,
                                alloc.bm_dir,
                                alloc.bm_pages,
                                alloc.physical_blocks,
                                alloc.alloc_hint,
                                alloc.tx,
                            )?
                        };
                        write_single_block(&mut self.driver, Lba(data_pba), data)?;
                        let data_hash = compute_data_block_hash(raw_lba, data_pba, next_txg, data);
                        RadixEntry {
                            physical_pba: data_pba,
                            born_txg: next_txg,
                            max_born_txg: next_txg,
                            blake3_64: data_hash,
                        }
                    }
                    None => {
                        if old_e1.physical_pba != 0 {
                            if old_e1.born_txg == next_txg {
                                // Written earlier in this same uncommitted transaction: clear its
                                // newly-set allocation bit back to 0 so it never leaks!
                                alloc.tx.push_free(old_e1.physical_pba)?;
                            } else {
                                self.record_unlinked_block(
                                    DeadEntry {
                                        pba: old_e1.physical_pba,
                                        logical_lba: raw_lba,
                                        born_txg: old_e1.born_txg,
                                        level: 0,
                                    },
                                    &mut alloc,
                                    &mut dead_appender,
                                )?;
                            }
                        }
                        // Tombstone records `born_txg = next_txg` so `export_delta` emits a hole!
                        RadixEntry {
                            physical_pba: 0,
                            born_txg: next_txg,
                            max_born_txg: next_txg,
                            blake3_64: 0,
                        }
                    }
                };
                if let Some(slot) = l1_entries.get_mut(i1) {
                    *slot = new_e1;
                }

                // Step 2: CoW Level-1 node.
                let new_l1_pba = if old_e2.physical_pba != 0 && old_e2.born_txg == next_txg {
                    old_e2.physical_pba
                } else {
                    if old_e2.physical_pba != 0 {
                        self.record_unlinked_block(
                            DeadEntry {
                                pba: old_e2.physical_pba,
                                logical_lba: raw_lba & !RADIX_MASK,
                                born_txg: old_e2.born_txg,
                                level: 1,
                            },
                            &mut alloc,
                            &mut dead_appender,
                        )?;
                    }
                    alloc_free_pba(
                        &self.driver,
                        alloc.bm_dir,
                        alloc.bm_pages,
                        alloc.physical_blocks,
                        alloc.alloc_hint,
                        alloc.tx,
                    )?
                };
                let mut node_blk = Block4K::ZERO;
                let new_l1_hash =
                    VerifiedRadixNode::encode_into(&l1_entries, 1, new_l1_pba, &mut node_blk);
                write_single_block(&mut self.driver, Lba(new_l1_pba), &node_blk)?;
                let new_l1_max = VerifiedRadixNode::max_born_txg(&l1_entries);
                if let Some(slot) = l2_entries.get_mut(i2) {
                    *slot = RadixEntry {
                        physical_pba: new_l1_pba,
                        born_txg: next_txg,
                        max_born_txg: new_l1_max,
                        blake3_64: new_l1_hash,
                    };
                }

                // Step 3: CoW Level-2 node.
                let new_l2_pba = if old_e3.physical_pba != 0 && old_e3.born_txg == next_txg {
                    old_e3.physical_pba
                } else {
                    if old_e3.physical_pba != 0 {
                        self.record_unlinked_block(
                            DeadEntry {
                                pba: old_e3.physical_pba,
                                logical_lba: raw_lba & !0x3FFF,
                                born_txg: old_e3.born_txg,
                                level: 2,
                            },
                            &mut alloc,
                            &mut dead_appender,
                        )?;
                    }
                    alloc_free_pba(
                        &self.driver,
                        alloc.bm_dir,
                        alloc.bm_pages,
                        alloc.physical_blocks,
                        alloc.alloc_hint,
                        alloc.tx,
                    )?
                };
                let new_l2_hash =
                    VerifiedRadixNode::encode_into(&l2_entries, 2, new_l2_pba, &mut node_blk);
                write_single_block(&mut self.driver, Lba(new_l2_pba), &node_blk)?;
                let new_l2_max = VerifiedRadixNode::max_born_txg(&l2_entries);
                if let Some(slot) = l3_entries.get_mut(i3) {
                    *slot = RadixEntry {
                        physical_pba: new_l2_pba,
                        born_txg: next_txg,
                        max_born_txg: new_l2_max,
                        blake3_64: new_l2_hash,
                    };
                }

                // Step 4: CoW Level-3 root node.
                let new_l3_pba = if cur_root_pba != 0 && cur_root_born == next_txg {
                    cur_root_pba
                } else {
                    if cur_root_pba != 0 {
                        self.record_unlinked_block(
                            DeadEntry {
                                pba: cur_root_pba,
                                logical_lba: 0,
                                born_txg: cur_root_born,
                                level: 3,
                            },
                            &mut alloc,
                            &mut dead_appender,
                        )?;
                    }
                    alloc_free_pba(
                        &self.driver,
                        alloc.bm_dir,
                        alloc.bm_pages,
                        alloc.physical_blocks,
                        alloc.alloc_hint,
                        alloc.tx,
                    )?
                };
                let new_l3_hash =
                    VerifiedRadixNode::encode_into(&l3_entries, 3, new_l3_pba, &mut node_blk);
                write_single_block(&mut self.driver, Lba(new_l3_pba), &node_blk)?;
                cur_root_pba = new_l3_pba;
                cur_root_born = next_txg;
                cur_root_hash = new_l3_hash;
                cur_root_max_born = VerifiedRadixNode::max_born_txg(&l3_entries);
            }

            dead_appender.flush_page(&mut self.driver, &mut alloc)?;
        }

        let mut next_sb = self.superblock;
        next_sb.txg = next_txg;
        next_sb.root_pba = cur_root_pba;
        next_sb.root_born_txg = cur_root_born;
        next_sb.root_blake3_64 = cur_root_hash;
        next_sb.root_max_born_txg = cur_root_max_born;
        next_sb.active_dead_list_pba = dead_appender.head_pba;
        next_sb.active_dead_list_blake3_64 = dead_appender.head_hash;

        let next_snaps = self.snapshots;
        let next_snap_count = self.snap_count;
        self.finalize_commit(
            bm_dir.entries,
            bm_pages,
            &mut alloc_hint,
            &mut tx,
            next_sb,
            next_snaps,
            next_snap_count,
            on_phase,
        )?;
        Ok(next_txg)
    }

    #[expect(clippy::too_many_arguments, reason = "internal recursive tree-diff helper for restore()")]
    fn collect_unlinked_diff(
        &mut self,
        level: u8,
        lba_prefix: u64,
        old_pba: u64,
        old_hash: u64,
        old_born: u64,
        new_pba: u64,
        new_hash: u64,
        alloc: &mut AllocCtx<'_>,
        dead_appender: &mut DeadListAppender,
    ) -> Result<(), TimeTravelError> {
        if old_pba == 0 || old_pba == new_pba {
            return Ok(());
        }

        let entry = DeadEntry { pba: old_pba, logical_lba: lba_prefix, born_txg: old_born, level };
        let pinned = self.is_pinned_by_any_snapshot(old_pba, lba_prefix, level, old_born)?;
        if pinned {
            match self.plant {
                TimeTravelPlant::ReclaimReferencedBlock => {
                    alloc.tx.push_free(old_pba)?;
                }
                TimeTravelPlant::None | TimeTravelPlant::SkipPreSuperblockSync => {
                    dead_appender.push(&mut self.driver, alloc, entry)?;
                }
            }
        } else if alloc.tx.free_len + BITMAP_FREE_RESERVE < MAX_TX_FREES {
            alloc.tx.push_free(old_pba)?;
        } else {
            // Bounded-progress overflow spill preserving BITMAP_FREE_RESERVE for finalize_commit!
            dead_appender.push(&mut self.driver, alloc, entry)?;
        }

        if level == 0 {
            return Ok(());
        }

        let mut old_blk = Block4K::ZERO;
        self.driver.read_block(Lba(old_pba), &mut old_blk)?;
        let old_node = VerifiedRadixNode::decode_verified(level, old_pba, old_hash, &old_blk)?;

        let new_entries = if new_pba != 0 {
            let mut new_blk = Block4K::ZERO;
            self.driver.read_block(Lba(new_pba), &mut new_blk)?;
            VerifiedRadixNode::decode_verified(level, new_pba, new_hash, &new_blk)?.entries
        } else {
            [RadixEntry::EMPTY; RADIX_FANOUT]
        };

        let shift = match level {
            3 => RADIX_BITS * 2,
            2 => RADIX_BITS,
            _ => 0,
        };
        let child_level = level - 1;

        for i in 0..RADIX_FANOUT {
            let old_c = old_node.entries.get(i).copied().unwrap_or(RadixEntry::EMPTY);
            let new_c = new_entries.get(i).copied().unwrap_or(RadixEntry::EMPTY);
            if old_c.physical_pba == 0 || old_c.physical_pba == new_c.physical_pba {
                continue;
            }
            let child_lba = lba_prefix | (i.widen_to::<u64>() << shift);
            self.collect_unlinked_diff(
                child_level,
                child_lba,
                old_c.physical_pba,
                old_c.blake3_64,
                old_c.born_txg,
                new_c.physical_pba,
                new_c.blake3_64,
                alloc,
                dead_appender,
            )?;
        }
        Ok(())
    }

    /// Atomically deletes `self.snapshots[del_idx]` using ZFS-style per-snapshot dead-list
    /// reclamation (zero full-disk scans!). Drains oversized dead-lists in bounded crash-safe
    /// commits so snapshots with thousands of dead blocks are always deletable.
    fn delete_snapshot_at_idx(&mut self, del_idx: usize) -> Result<u64, TimeTravelError> {
        let mut total_reclaimed = 0u64;
        let mut chunk_rounds = 0usize;

        loop {
            if chunk_rounds >= MAX_DEAD_LIST_PAGES {
                return Err(TimeTravelError::OutOfSpace);
            }
            chunk_rounds += 1;

            let Some(&del_snap) = self.snapshots.get(del_idx) else {
                return Err(TimeTravelError::InvalidArg { code: 20 });
            };

            let next_txg = self.superblock.txg.checked_add(1).ok_or(TimeTravelError::OutOfSpace)?;
            let bm_dir = self.load_bitmap_dir()?;
            let bm_pages = self.bitmap_pages_usize()?;
            let mut tx = TxAllocSet::new();
            let mut alloc_hint = self.alloc_hint;

            let prev_txg = if del_idx > 0 {
                self.snapshots.get(del_idx - 1).map_or(0, |s| s.txg)
            } else {
                0
            };
            let has_succ_snap = del_idx + 1 < self.snap_count;
            let (succ_dead_pba, succ_dead_hash) = if has_succ_snap {
                self.snapshots
                    .get(del_idx + 1)
                    .map_or((0, 0), |s| (s.dead_list_pba, s.dead_list_blake3_64))
            } else {
                (self.superblock.active_dead_list_pba, self.superblock.active_dead_list_blake3_64)
            };

            let mut reclaimed_data_and_radix = 0u64;
            let branched = self.superblock.has_restore_branch();

            let mut next_snaps = self.snapshots;
            let mut next_active_dead_pba = self.superblock.active_dead_list_pba;
            let mut next_active_dead_hash = self.superblock.active_dead_list_blake3_64;
            let mut more_chunks_needed = false;

            {
                let mut alloc = AllocCtx {
                    bm_dir: &bm_dir.entries,
                    bm_pages,
                    physical_blocks: self.superblock.physical_blocks,
                    alloc_hint: &mut alloc_hint,
                    tx: &mut tx,
                };

                if !branched {
                    // Linear history: pure O(dead blocks) ZFS dead-list merge (`succ` + `del_snap`),
                    // bounded per commit to stay strictly inside `MAX_TX_FREES - BITMAP_FREE_RESERVE`.
                    let mut new_succ_dead = DeadListAppender::new(0, 0);
                    let (f1, rem_succ_pba, rem_succ_hash) = self.process_dead_list_chain(
                        succ_dead_pba,
                        succ_dead_hash,
                        del_idx,
                        prev_txg,
                        false,
                        true,
                        &mut alloc,
                        &mut new_succ_dead,
                    )?;
                    reclaimed_data_and_radix = reclaimed_data_and_radix.saturating_add(f1);

                    let (rem_del_pba, rem_del_hash) = if rem_succ_pba != 0 {
                        more_chunks_needed = true;
                        (del_snap.dead_list_pba, del_snap.dead_list_blake3_64)
                    } else {
                        let (f2, r_pba, r_hash) = self.process_dead_list_chain(
                            del_snap.dead_list_pba,
                            del_snap.dead_list_blake3_64,
                            del_idx,
                            prev_txg,
                            false,
                            false,
                            &mut alloc,
                            &mut new_succ_dead,
                        )?;
                        reclaimed_data_and_radix = reclaimed_data_and_radix.saturating_add(f2);
                        if r_pba != 0 {
                            more_chunks_needed = true;
                        }
                        (r_pba, r_hash)
                    };

                    if more_chunks_needed {
                        // Link any newly preserved entries ahead of the remaining successor tail
                        // and keep the snapshot alive until the final chunk finishes!
                        if new_succ_dead.len > 0 {
                            new_succ_dead.flush_page(&mut self.driver, &mut alloc)?;
                        }
                        let (final_succ_pba, final_succ_hash) = if new_succ_dead.head_pba != 0 {
                            // Append remaining tail by relinking via a small chain link if needed,
                            // or keep `rem_succ` on successor when `new_succ_dead` is empty.
                            if rem_succ_pba == 0 {
                                (new_succ_dead.head_pba, new_succ_dead.head_hash)
                            } else {
                                // Park `new_succ_dead` entries on `del_snap` (only if `rem_del == 0`)
                                // or attach `rem_succ` after `new_succ_dead` in next pass:
                                // simplest: link `rem_succ` as `next_pba` of `new_succ_dead`'s head!
                                link_dead_tail(
                                    &mut self.driver,
                                    &mut alloc,
                                    new_succ_dead.head_pba,
                                    new_succ_dead.head_hash,
                                    rem_succ_pba,
                                    rem_succ_hash,
                                )?
                            }
                        } else {
                            (rem_succ_pba, rem_succ_hash)
                        };
                        if let Some(d) = next_snaps.get_mut(del_idx) {
                            d.dead_list_pba = rem_del_pba;
                            d.dead_list_blake3_64 = rem_del_hash;
                        }
                        if has_succ_snap {
                            if let Some(succ) = next_snaps.get_mut(del_idx + 1) {
                                succ.dead_list_pba = final_succ_pba;
                                succ.dead_list_blake3_64 = final_succ_hash;
                            }
                        } else {
                            next_active_dead_pba = final_succ_pba;
                            next_active_dead_hash = final_succ_hash;
                        }
                    } else {
                        new_succ_dead.flush_page(&mut self.driver, &mut alloc)?;
                        if has_succ_snap {
                            if let Some(succ) = next_snaps.get_mut(del_idx + 1) {
                                succ.dead_list_pba = new_succ_dead.head_pba;
                                succ.dead_list_blake3_64 = new_succ_dead.head_hash;
                            }
                        } else {
                            next_active_dead_pba = new_succ_dead.head_pba;
                            next_active_dead_hash = new_succ_dead.head_hash;
                        }
                    }
                } else {
                    // Branched restore history (Invariant U): sweep all non-empty dead-lists in
                    // bounded chunks into `H.active_dead_list`.
                    let mut merged_dead = DeadListAppender::new(0, 0);
                    for i in 0..self.snap_count {
                        let Some(s) = next_snaps.get(i).copied() else {
                            continue;
                        };
                        if s.dead_list_pba == 0 {
                            continue;
                        }
                        let (f, rem_pba, rem_hash) = self.process_dead_list_chain(
                            s.dead_list_pba,
                            s.dead_list_blake3_64,
                            del_idx,
                            prev_txg,
                            true,
                            false,
                            &mut alloc,
                            &mut merged_dead,
                        )?;
                        reclaimed_data_and_radix = reclaimed_data_and_radix.saturating_add(f);
                        if let Some(dst) = next_snaps.get_mut(i) {
                            dst.dead_list_pba = rem_pba;
                            dst.dead_list_blake3_64 = rem_hash;
                        }
                        if rem_pba != 0 {
                            more_chunks_needed = true;
                            break;
                        }
                    }
                    if !more_chunks_needed && next_active_dead_pba != 0 {
                        let (f, rem_pba, rem_hash) = self.process_dead_list_chain(
                            next_active_dead_pba,
                            next_active_dead_hash,
                            del_idx,
                            prev_txg,
                            true,
                            true,
                            &mut alloc,
                            &mut merged_dead,
                        )?;
                        reclaimed_data_and_radix = reclaimed_data_and_radix.saturating_add(f);
                        if rem_pba != 0 {
                            more_chunks_needed = true;
                            merged_dead.flush_page(&mut self.driver, &mut alloc)?;
                            if merged_dead.head_pba != 0 {
                                let (linked_pba, linked_hash) = link_dead_tail(
                                    &mut self.driver,
                                    &mut alloc,
                                    merged_dead.head_pba,
                                    merged_dead.head_hash,
                                    rem_pba,
                                    rem_hash,
                                )?;
                                next_active_dead_pba = linked_pba;
                                next_active_dead_hash = linked_hash;
                            } else {
                                next_active_dead_pba = rem_pba;
                                next_active_dead_hash = rem_hash;
                            }
                        } else {
                            merged_dead.flush_page(&mut self.driver, &mut alloc)?;
                            next_active_dead_pba = merged_dead.head_pba;
                            next_active_dead_hash = merged_dead.head_hash;
                        }
                    } else if more_chunks_needed {
                        merged_dead.flush_page(&mut self.driver, &mut alloc)?;
                        if merged_dead.head_pba != 0 {
                            if next_active_dead_pba != 0 {
                                let (linked_pba, linked_hash) = link_dead_tail(
                                    &mut self.driver,
                                    &mut alloc,
                                    merged_dead.head_pba,
                                    merged_dead.head_hash,
                                    next_active_dead_pba,
                                    next_active_dead_hash,
                                )?;
                                next_active_dead_pba = linked_pba;
                                next_active_dead_hash = linked_hash;
                            } else {
                                next_active_dead_pba = merged_dead.head_pba;
                                next_active_dead_hash = merged_dead.head_hash;
                            }
                        }
                    } else {
                        merged_dead.flush_page(&mut self.driver, &mut alloc)?;
                        next_active_dead_pba = merged_dead.head_pba;
                        next_active_dead_hash = merged_dead.head_hash;
                    }
                }
            }

            let next_snap_count = if more_chunks_needed {
                // Mark the snapshot being drained as `SNAP_FLAG_DELETING` and clear its root
                // pointer atomically so a mid-chunk crash never exposes a partially-freed snapshot.
                if let Some(d) = next_snaps.get_mut(del_idx) {
                    d.flags |= SNAP_FLAG_DELETING;
                    d.root_pba = 0;
                    d.root_born_txg = 0;
                    d.root_blake3_64 = 0;
                    d.root_max_born_txg = 0;
                }
                self.snap_count
            } else {
                let mut shift = del_idx;
                while shift + 1 < self.snap_count {
                    if let Some(next_s) = next_snaps.get(shift + 1).copied() {
                        if let Some(dst) = next_snaps.get_mut(shift) {
                            *dst = next_s;
                        }
                    }
                    shift += 1;
                }
                let new_count = self.snap_count - 1;
                if let Some(tail) = next_snaps.get_mut(new_count) {
                    *tail = SnapshotMeta::EMPTY;
                }
                new_count
            };

            let new_snap_pba = alloc_free_pba(
                &self.driver,
                &bm_dir.entries,
                bm_pages,
                self.superblock.physical_blocks,
                &mut alloc_hint,
                &mut tx,
            )?;
            let mut snap_blk = Block4K::ZERO;
            let snap_hash = VerifiedSnapTable::encode_into(
                &next_snaps,
                next_snap_count,
                new_snap_pba,
                &mut snap_blk,
            );
            write_single_block(&mut self.driver, Lba(new_snap_pba), &snap_blk)?;
            tx.push_free(self.superblock.snap_table_pba)?;

            let mut next_sb = self.superblock;
            next_sb.txg = next_txg;
            next_sb.snap_table_pba = new_snap_pba;
            next_sb.snap_table_blake3_64 = snap_hash;
            next_sb.snap_count = next_snap_count.saturate::<u32>();
            next_sb.active_dead_list_pba = next_active_dead_pba;
            next_sb.active_dead_list_blake3_64 = next_active_dead_hash;

            let live_before = self.superblock.live_physical_blocks;
            self.finalize_commit(
                bm_dir.entries,
                bm_pages,
                &mut alloc_hint,
                &mut tx,
                next_sb,
                next_snaps,
                next_snap_count,
                |_, _| Ok(()),
            )?;
            let live_after = self.superblock.live_physical_blocks;
            total_reclaimed = total_reclaimed
                .saturating_add(live_before.saturating_sub(live_after).max(reclaimed_data_and_radix));

            if !more_chunks_needed {
                return Ok(total_reclaimed);
            }
        }
    }

    #[expect(clippy::too_many_arguments, reason = "internal dead-list chain reclamation helper")]
    fn process_dead_list_chain(
        &mut self,
        mut cur_pba: u64,
        mut cur_hash: u64,
        del_idx: usize,
        prev_txg: u64,
        branched: bool,
        is_successor_list: bool,
        alloc: &mut AllocCtx<'_>,
        out_dead: &mut DeadListAppender,
    ) -> Result<(u64, u64, u64), TimeTravelError> {
        let mut pages_walked = 0usize;
        let mut freed_count = 0u64;
        let mut blk = Block4K::ZERO;

        while cur_pba != 0 {
            // Stop cleanly before exhausting `MAX_TX_FREES` (leaving headroom for 1 full dead-list
            // page of 127 entries + 1 page itself + BITMAP_FREE_RESERVE) so oversized dead-lists
            // drain across bounded commits!
            if pages_walked > 0
                && alloc.tx.free_len + BITMAP_FREE_RESERVE + DEAD_ENTRIES_PER_PAGE + 2
                    >= MAX_TX_FREES
            {
                return Ok((freed_count, cur_pba, cur_hash));
            }
            if pages_walked >= MAX_DEAD_LIST_PAGES {
                return Err(TimeTravelError::CorruptBlock {
                    pba: cur_pba,
                    expected_hash: cur_hash,
                    actual_hash: 0,
                });
            }
            pages_walked += 1;

            self.driver.read_block(Lba(cur_pba), &mut blk)?;
            let page = VerifiedDeadListPage::decode_verified(cur_pba, cur_hash, &blk)?;
            // Old dead-list page itself is always reclaimed when replaced.
            alloc.tx.push_free(cur_pba)?;

            for &entry in page.entries.get(..page.count).unwrap_or(&[]) {
                if entry.pba < 2 {
                    continue;
                }
                if !branched {
                    // Linear ZFS dead-list rule (O(1) per entry, zero tree lookups!):
                    if is_successor_list {
                        if entry.born_txg > prev_txg {
                            alloc.tx.push_free(entry.pba)?;
                            freed_count = freed_count.saturating_add(1);
                        } else {
                            out_dead.push(&mut self.driver, alloc, entry)?;
                        }
                    } else if del_idx > 0 {
                        // Alive in `prev`, dead in `del_snap` (hence dead in `succ`): carry forward.
                        out_dead.push(&mut self.driver, alloc, entry)?;
                    } else {
                        alloc.tx.push_free(entry.pba)?;
                        freed_count = freed_count.saturating_add(1);
                    }
                } else {
                    // Branched history (after non-destructive `restore`): exact O(S) root probe!
                    let live_head_uses = root_points_to(
                        &self.driver,
                        self.superblock.root_pba,
                        self.superblock.root_blake3_64,
                        entry.logical_lba,
                        entry.level,
                        entry.pba,
                    )?;
                    if live_head_uses {
                        continue;
                    }
                    let mut snap_uses = false;
                    for (j, &snap) in self.list_snapshots().iter().enumerate() {
                        if j == del_idx {
                            continue;
                        }
                        if root_points_to(
                            &self.driver,
                            snap.root_pba,
                            snap.root_blake3_64,
                            entry.logical_lba,
                            entry.level,
                            entry.pba,
                        )? {
                            snap_uses = true;
                            break;
                        }
                    }
                    if snap_uses {
                        out_dead.push(&mut self.driver, alloc, entry)?;
                    } else if is_pba_allocated_in_bitmap(
                        &self.driver,
                        alloc.bm_dir,
                        alloc.bm_pages,
                        entry.pba,
                    )? {
                        alloc.tx.push_free(entry.pba)?;
                        freed_count = freed_count.saturating_add(1);
                    }
                }
            }

            cur_pba = page.next_pba;
            cur_hash = page.next_blake3_64;
        }

        Ok((freed_count, 0, 0))
    }

    /// Removes any dead-list entry resurrected into `target_root_pba` so Invariant U holds after
    /// `restore()`. Leaves the chain untouched (zero writes) if no entry was resurrected.
    fn scrub_dead_list_for_resurrected(
        &mut self,
        head_pba: u64,
        head_hash: u64,
        target_root_pba: u64,
        target_root_hash: u64,
        alloc: &mut AllocCtx<'_>,
    ) -> Result<(u64, u64, bool), TimeTravelError> {
        if head_pba == 0 {
            return Ok((0, 0, false));
        }

        // First read-only pass: check if ANY entry in this chain is resurrected by `target_root`.
        let mut cur_pba = head_pba;
        let mut cur_hash = head_hash;
        let mut any_resurrected = false;
        let mut pages_walked = 0usize;
        let mut blk = Block4K::ZERO;

        while cur_pba != 0 {
            if pages_walked >= MAX_DEAD_LIST_PAGES {
                return Err(TimeTravelError::CorruptBlock {
                    pba: cur_pba,
                    expected_hash: cur_hash,
                    actual_hash: 0,
                });
            }
            pages_walked += 1;
            self.driver.read_block(Lba(cur_pba), &mut blk)?;
            let page = VerifiedDeadListPage::decode_verified(cur_pba, cur_hash, &blk)?;
            for &entry in page.entries.get(..page.count).unwrap_or(&[]) {
                if root_points_to(
                    &self.driver,
                    target_root_pba,
                    target_root_hash,
                    entry.logical_lba,
                    entry.level,
                    entry.pba,
                )? {
                    any_resurrected = true;
                    break;
                }
            }
            if any_resurrected {
                break;
            }
            cur_pba = page.next_pba;
            cur_hash = page.next_blake3_64;
        }

        if !any_resurrected {
            return Ok((head_pba, head_hash, false));
        }

        // Second pass: rebuild chain without resurrected entries, freeing old dead-list pages.
        let mut rebuilt = DeadListAppender::new(0, 0);
        cur_pba = head_pba;
        cur_hash = head_hash;
        pages_walked = 0;
        while cur_pba != 0 {
            if pages_walked >= MAX_DEAD_LIST_PAGES {
                return Err(TimeTravelError::CorruptBlock {
                    pba: cur_pba,
                    expected_hash: cur_hash,
                    actual_hash: 0,
                });
            }
            pages_walked += 1;
            self.driver.read_block(Lba(cur_pba), &mut blk)?;
            let page = VerifiedDeadListPage::decode_verified(cur_pba, cur_hash, &blk)?;
            alloc.tx.push_free(cur_pba)?;
            for &entry in page.entries.get(..page.count).unwrap_or(&[]) {
                let resurrected = root_points_to(
                    &self.driver,
                    target_root_pba,
                    target_root_hash,
                    entry.logical_lba,
                    entry.level,
                    entry.pba,
                )?;
                if !resurrected {
                    rebuilt.push(&mut self.driver, alloc, entry)?;
                }
            }
            cur_pba = page.next_pba;
            cur_hash = page.next_blake3_64;
        }
        rebuilt.flush_page(&mut self.driver, alloc)?;
        Ok((rebuilt.head_pba, rebuilt.head_hash, true))
    }

    fn update_admin_superblock_fields(
        &mut self,
        retention_floor_ns: u64,
        auto_checkpoint_interval_ns: u64,
        last_backup_txg: u64,
        clock_watermark_ns: u64,
    ) -> Result<(), TimeTravelError> {
        let next_txg = self.superblock.txg.checked_add(1).ok_or(TimeTravelError::OutOfSpace)?;
        let bm_dir = self.load_bitmap_dir()?;
        let bm_pages = self.bitmap_pages_usize()?;
        let mut tx = TxAllocSet::new();
        let mut alloc_hint = self.alloc_hint;

        let mut next_sb = self.superblock;
        next_sb.txg = next_txg;
        next_sb.retention_floor_ns = retention_floor_ns;
        next_sb.auto_checkpoint_interval_ns = auto_checkpoint_interval_ns;
        next_sb.last_backup_txg = last_backup_txg;
        next_sb.clock_watermark_ns = self.superblock.clock_watermark_ns.max(clock_watermark_ns);

        let next_snaps = self.snapshots;
        let next_snap_count = self.snap_count;
        self.finalize_commit(
            bm_dir.entries,
            bm_pages,
            &mut alloc_hint,
            &mut tx,
            next_sb,
            next_snaps,
            next_snap_count,
            |_, _| Ok(()),
        )
    }

    fn admin_unlock_snapshot_inner(&mut self, snap_id: SnapId) -> Result<(), TimeTravelError> {
        let Some(idx) = self.find_snapshot_idx(snap_id) else {
            return Err(TimeTravelError::SnapshotNotFound { snap_id });
        };
        let next_txg = self.superblock.txg.checked_add(1).ok_or(TimeTravelError::OutOfSpace)?;
        let bm_dir = self.load_bitmap_dir()?;
        let bm_pages = self.bitmap_pages_usize()?;
        let mut tx = TxAllocSet::new();
        let mut alloc_hint = self.alloc_hint;

        let mut next_snaps = self.snapshots;
        if let Some(s) = next_snaps.get_mut(idx) {
            s.locked_until_ns = 0;
        }
        let next_snap_count = self.snap_count;

        let new_snap_pba = alloc_free_pba(
            &self.driver,
            &bm_dir.entries,
            bm_pages,
            self.superblock.physical_blocks,
            &mut alloc_hint,
            &mut tx,
        )?;
        let mut snap_blk = Block4K::ZERO;
        let snap_hash =
            VerifiedSnapTable::encode_into(&next_snaps, next_snap_count, new_snap_pba, &mut snap_blk);
        write_single_block(&mut self.driver, Lba(new_snap_pba), &snap_blk)?;
        tx.push_free(self.superblock.snap_table_pba)?;

        let mut next_sb = self.superblock;
        next_sb.txg = next_txg;
        next_sb.snap_table_pba = new_snap_pba;
        next_sb.snap_table_blake3_64 = snap_hash;

        self.finalize_commit(
            bm_dir.entries,
            bm_pages,
            &mut alloc_hint,
            &mut tx,
            next_sb,
            next_snaps,
            next_snap_count,
            |_, _| Ok(()),
        )
    }

    /// CoW-persists the updated multi-page free-block bitmap, executes the pre-superblock barrier,
    /// flips the rotating superblock, syncs, updates in-memory state, and trims freed physical
    /// blocks.
    #[expect(clippy::too_many_arguments, reason = "single canonical 5-phase atomic commit pipeline")]
    fn finalize_commit(
        &mut self,
        mut bm_dir: [BitmapDirEntry; MAX_BITMAP_PAGES],
        bm_pages: usize,
        alloc_hint: &mut u64,
        tx: &mut TxAllocSet,
        mut next_sb: TimeTravelSuperblock,
        next_snaps: [SnapshotMeta; MAX_SNAPSHOTS],
        next_snap_count: usize,
        mut on_phase: impl FnMut(&mut D, TimeTravelCommitPhase) -> Result<(), TimeTravelError>,
    ) -> Result<(), TimeTravelError> {
        let physical_blocks = self.superblock.physical_blocks;

        // 1. Fixed-point bitmap shard CoW allocation (converges in <= bm_pages rounds, usually 1).
        let mut dirty_shards = [false; MAX_BITMAP_PAGES];
        let mut new_leaf_pba = [0u64; MAX_BITMAP_PAGES];

        for &pba in tx.allocs_slice() {
            if let Some(d) = dirty_shards.get_mut(shard_of(pba)) {
                *d = true;
            }
        }
        for &pba in tx.frees_slice() {
            if let Some(d) = dirty_shards.get_mut(shard_of(pba)) {
                *d = true;
            }
        }

        // Only rewrite bitmap directory + touched leaves if any allocation/free occurred.
        let any_bm_change = tx.alloc_len > 0 || tx.free_len > 0;
        if any_bm_change {
            let old_bm_dir_pba = self.superblock.free_bitmap_pba;
            tx.push_free(old_bm_dir_pba)?;
            if let Some(d) = dirty_shards.get_mut(shard_of(old_bm_dir_pba)) {
                *d = true;
            }
            let new_bm_dir_pba = alloc_free_pba(
                &self.driver,
                &bm_dir,
                bm_pages,
                physical_blocks,
                alloc_hint,
                tx,
            )?;
            if let Some(d) = dirty_shards.get_mut(shard_of(new_bm_dir_pba)) {
                *d = true;
            }

            let mut rounds = 0usize;
            while rounds <= bm_pages {
                rounds += 1;
                let mut added = false;
                for s in 0..bm_pages {
                    let is_dirty = dirty_shards.get(s).copied().unwrap_or(false);
                    let cur_new = new_leaf_pba.get(s).copied().unwrap_or(0);
                    if is_dirty && cur_new == 0 {
                        let pba = alloc_free_pba(
                            &self.driver,
                            &bm_dir,
                            bm_pages,
                            physical_blocks,
                            alloc_hint,
                            tx,
                        )?;
                        if let Some(slot) = new_leaf_pba.get_mut(s) {
                            *slot = pba;
                        }
                        let old_leaf = bm_dir.get(s).map_or(0, |e| e.pba);
                        tx.push_free(old_leaf)?;
                        if let Some(d) = dirty_shards.get_mut(shard_of(pba)) {
                            *d = true;
                        }
                        if let Some(d) = dirty_shards.get_mut(shard_of(old_leaf)) {
                            *d = true;
                        }
                        added = true;
                    }
                }
                if !added {
                    break;
                }
            }

            // Encode & write every dirty bitmap leaf page to its fresh CoW PBA.
            let mut leaf_blk = Block4K::ZERO;
            for s in 0..bm_pages {
                if !dirty_shards.get(s).copied().unwrap_or(false) {
                    continue;
                }
                let Some(entry) = bm_dir.get(s).copied() else {
                    continue;
                };
                self.driver.read_block(Lba(entry.pba), &mut leaf_blk)?;
                let old_hash = compute_bitmap_leaf_hash(s, entry.pba, &leaf_blk);
                if old_hash != entry.blake3_64 {
                    return Err(TimeTravelError::CorruptBlock {
                        pba: entry.pba,
                        expected_hash: entry.blake3_64,
                        actual_hash: old_hash,
                    });
                }

                for &pba in tx.allocs_slice() {
                    if shard_of(pba) == s {
                        leaf_bitmap_set(&mut leaf_blk, pba);
                    }
                }
                for &pba in tx.frees_slice() {
                    if shard_of(pba) == s {
                        leaf_bitmap_clear(&mut leaf_blk, pba);
                    }
                }

                let target_pba = new_leaf_pba.get(s).copied().unwrap_or(0);
                let valid_bits = shard_valid_bits(s, physical_blocks);
                let alloc_ones = leaf_count_ones_in_range(&leaf_blk, valid_bits);
                let free_count = valid_bits.saturating_sub(alloc_ones);
                let leaf_hash = compute_bitmap_leaf_hash(s, target_pba, &leaf_blk);
                write_single_block(&mut self.driver, Lba(target_pba), &leaf_blk)?;

                if let Some(dst) = bm_dir.get_mut(s) {
                    *dst = BitmapDirEntry {
                        pba: target_pba,
                        born_txg: next_sb.txg,
                        free_count,
                        blake3_64: leaf_hash,
                    };
                }
            }

            // Encode & write new Bitmap Directory page.
            let mut dir_blk = Block4K::ZERO;
            let dir_hash = VerifiedBitmapDir::encode_into(&bm_dir, new_bm_dir_pba, &mut dir_blk);
            write_single_block(&mut self.driver, Lba(new_bm_dir_pba), &dir_blk)?;

            let mut total_free = 0u64;
            for entry in bm_dir.get(..bm_pages).unwrap_or(&[]) {
                total_free = total_free.saturating_add(entry.free_count);
            }
            next_sb.free_bitmap_pba = new_bm_dir_pba;
            next_sb.free_bitmap_blake3_64 = dir_hash;
            next_sb.live_physical_blocks = physical_blocks.saturating_sub(total_free);
        }

        on_phase(&mut self.driver, TimeTravelCommitPhase::DataWritten)?;

        // Phase 2: Pre-superblock durability barrier (skipped ONLY by SkipPreSuperblockSync plant).
        match self.plant {
            TimeTravelPlant::SkipPreSuperblockSync => {}
            TimeTravelPlant::None | TimeTravelPlant::ReclaimReferencedBlock => {
                sync_driver(&mut self.driver)?;
                on_phase(&mut self.driver, TimeTravelCommitPhase::DataSynced)?;
            }
        }

        // Phase 3: Write alternating rotating superblock at `Lba(next_sb.txg & 1)`.
        let mut sb_blk = Block4K::ZERO;
        next_sb.encode_into(&mut sb_blk);
        write_single_block(&mut self.driver, next_sb.slot_lba(), &sb_blk)?;
        on_phase(&mut self.driver, TimeTravelCommitPhase::SuperblockWritten)?;

        // Phase 4: Superblock durability barrier (atomic commit point!).
        sync_driver(&mut self.driver)?;
        self.superblock = next_sb;
        self.snapshots = next_snaps;
        self.snap_count = next_snap_count;
        self.alloc_hint = *alloc_hint;
        on_phase(&mut self.driver, TimeTravelCommitPhase::SuperblockSynced)?;

        // Phase 5: Advisory space reclamation of superseded unreferenced physical blocks.
        // Because Phase 4 `sync()` has already committed `next_sb` durably and updated in-memory
        // state, an advisory trim failure MUST NOT report commit failure back to the caller.
        let vol = BlockVol::<1>::grant_for_host();
        for &old_pba in tx.frees_slice() {
            let _ = self.driver.execute_trim(vol.trim(Lba(old_pba), 1));
        }
        on_phase(&mut self.driver, TimeTravelCommitPhase::Trimmed)?;
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum LogicalMutation {
    Write { lba: Lba, slot: usize },
    Trim { lba: Lba },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PruneLockMode {
    RejectLocked,
    SkipLocked,
}

// ============================================================================
// Direct `BlockDriver` Implementation on `TimeTravelVolume<D>`
// ============================================================================

impl<D: BlockDriver> BlockDriver for TimeTravelVolume<D> {
    #[inline]
    fn capacity_blocks(&self) -> u64 {
        self.superblock.logical_blocks
    }

    fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError> {
        self.read_logical(lba, dst).map_err(time_travel_err_to_storage)
    }

    fn execute_batch<const CAP: usize>(
        &mut self,
        req: BlockBatchReq<CAP>,
        slots: &mut [Block4K],
    ) -> Result<BatchDone, StorageError> {
        let batch = req.into_batch();
        let mut completed = 0u16;
        let mut pending = [LogicalMutation::Trim { lba: Lba(0) }; MAX_BATCH_CHUNK_OPS];
        let mut pending_len = 0usize;

        for &op in batch.as_slice() {
            match op {
                IoOp::Read { lba, slot } => {
                    // Flush any staged mutations first so read-your-writes within a batch is exact.
                    if pending_len > 0 {
                        if let Some(slice) = pending.get(..pending_len) {
                            let _ = self
                                .commit_mutations(slice, slots, |_, _| Ok(()))
                                .map_err(time_travel_err_to_storage)?;
                        }
                        pending_len = 0;
                    }
                    let slot_idx = usize::from(slot);
                    let Some(buf) = slots.get_mut(slot_idx) else {
                        return Err(StorageError::InvalidSlot { slot, slots: slots.len() });
                    };
                    self.read_block(lba, buf)?;
                }
                IoOp::Write { lba, slot } => {
                    let slot_idx = usize::from(slot);
                    if slot_idx >= slots.len() {
                        return Err(StorageError::InvalidSlot { slot, slots: slots.len() });
                    }
                    if let Some(dst) = pending.get_mut(pending_len) {
                        *dst = LogicalMutation::Write { lba, slot: slot_idx };
                        pending_len += 1;
                    }
                    if pending_len >= MAX_BATCH_CHUNK_OPS {
                        if let Some(slice) = pending.get(..pending_len) {
                            let _ = self
                                .commit_mutations(slice, slots, |_, _| Ok(()))
                                .map_err(time_travel_err_to_storage)?;
                        }
                        pending_len = 0;
                    }
                }
                IoOp::Trim { start, count } => {
                    if pending_len > 0 {
                        if let Some(slice) = pending.get(..pending_len) {
                            let _ = self
                                .commit_mutations(slice, slots, |_, _| Ok(()))
                                .map_err(time_travel_err_to_storage)?;
                        }
                        pending_len = 0;
                    }
                    let _ = self.trim_logical(start, count).map_err(time_travel_err_to_storage)?;
                }
            }
            completed = completed.saturating_add(1);
        }

        if pending_len > 0 {
            if let Some(slice) = pending.get(..pending_len) {
                let _ = self
                    .commit_mutations(slice, slots, |_, _| Ok(()))
                    .map_err(time_travel_err_to_storage)?;
            }
        }

        Ok(BatchDone { completed })
    }

    fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError> {
        self.driver.execute_sync(req)
    }

    fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError> {
        let (start, count) = req.into_parts();
        self.trim_logical(start, count).map_err(time_travel_err_to_storage)
    }
}

// ============================================================================
// Capability-Separated Handles (ReadOnlySnapshot, Writer, SnapshotControl, Admin)
// ============================================================================

/// O(1) read-only [`BlockDriver`] view pinned to a historical snapshot.
///
/// Reads walk the snapshot's immutable CoW Radix-128 root and verify every BLAKE3 Merkle pointer.
/// Writes and trims are refused loudly with [`StorageError::ReadOnly`].
pub struct ReadOnlySnapshot<'a, D> {
    driver: &'a D,
    logical_blocks: u64,
    meta: SnapshotMeta,
}

impl<D: BlockDriver> ReadOnlySnapshot<'_, D> {
    /// Metadata of the pinned snapshot.
    #[inline]
    #[must_use]
    pub const fn meta(&self) -> &SnapshotMeta {
        &self.meta
    }

    /// Reads and BLAKE3-verifies logical 4 KiB block `lba` as it existed at this snapshot.
    pub fn read_logical(&self, lba: Lba, dst: &mut Block4K) -> Result<(), TimeTravelError> {
        read_logical_from_root(
            self.driver,
            self.logical_blocks,
            self.meta.root_pba,
            self.meta.root_blake3_64,
            lba,
            dst,
        )
    }
}

impl<D: BlockDriver> BlockDriver for ReadOnlySnapshot<'_, D> {
    #[inline]
    fn capacity_blocks(&self) -> u64 {
        self.logical_blocks
    }

    fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError> {
        self.read_logical(lba, dst).map_err(time_travel_err_to_storage)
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
                    completed = completed.saturating_add(1);
                }
                IoOp::Write { .. } | IoOp::Trim { .. } => return Err(StorageError::ReadOnly),
            }
        }
        Ok(BatchDone { completed })
    }

    fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError> {
        req.consume();
        Ok(())
    }

    fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError> {
        let _ = req.into_parts();
        Err(StorageError::ReadOnly)
    }
}

/// Narrowed data-plane capability exposing ONLY [`BlockDriver`] read/write/sync/trim.
///
/// Cannot create, inspect, rollback, or delete snapshots, and cannot modify WORM retention policy.
pub struct VolumeWriter<'a, D> {
    vol: &'a mut TimeTravelVolume<D>,
}

impl<D: BlockDriver> VolumeWriter<'_, D> {
    /// Atomically CoW-writes `block` to logical `lba`.
    #[inline]
    pub fn write_block(&mut self, lba: Lba, block: &Block4K) -> Result<u64, TimeTravelError> {
        self.vol.write_block(lba, block)
    }

    /// Reads and verifies logical `lba`.
    #[inline]
    pub fn read_logical(&self, lba: Lba, dst: &mut Block4K) -> Result<(), TimeTravelError> {
        self.vol.read_logical(lba, dst)
    }
}

impl<D: BlockDriver> BlockDriver for VolumeWriter<'_, D> {
    #[inline]
    fn capacity_blocks(&self) -> u64 {
        self.vol.capacity_blocks()
    }

    #[inline]
    fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError> {
        self.vol.read_block(lba, dst)
    }

    #[inline]
    fn execute_batch<const CAP: usize>(
        &mut self,
        req: BlockBatchReq<CAP>,
        slots: &mut [Block4K],
    ) -> Result<BatchDone, StorageError> {
        self.vol.execute_batch(req, slots)
    }

    #[inline]
    fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError> {
        self.vol.execute_sync(req)
    }

    #[inline]
    fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError> {
        self.vol.execute_trim(req)
    }
}

/// Application time-travel & delta capability.
///
/// Can create checkpoints, open past views, restore non-destructively, export deltas, and prune
/// unlocked snapshots, but CANNOT shorten `retention_floor_ns` or delete any snapshot with
/// `now_ns < locked_until_ns`.
pub struct SnapshotControl<'a, D> {
    vol: &'a mut TimeTravelVolume<D>,
}

impl<D: BlockDriver> SnapshotControl<'_, D> {
    #[inline]
    pub fn checkpoint(
        &mut self,
        label: &[u8],
        now_ns: u64,
        extra_lock_ns: u64,
    ) -> Result<SnapId, TimeTravelError> {
        self.vol.checkpoint(label, now_ns, extra_lock_ns)
    }

    #[inline]
    pub fn open_at(&self, snap_id: SnapId) -> Result<ReadOnlySnapshot<'_, D>, TimeTravelError> {
        self.vol.open_at(snap_id)
    }

    #[inline]
    pub fn open_at_time(&self, target_ns: u64) -> Result<ReadOnlySnapshot<'_, D>, TimeTravelError> {
        self.vol.open_at_time(target_ns)
    }

    #[inline]
    pub fn restore(&mut self, snap_id: SnapId, now_ns: u64) -> Result<u64, TimeTravelError> {
        self.vol.restore(snap_id, now_ns)
    }

    #[inline]
    #[must_use]
    pub fn list_snapshots(&self) -> &[SnapshotMeta] {
        self.vol.list_snapshots()
    }

    #[inline]
    #[must_use]
    pub fn snapshot_meta(&self, snap_id: SnapId) -> Option<&SnapshotMeta> {
        self.vol.snapshot_meta(snap_id)
    }

    #[inline]
    pub fn delete_snapshot(
        &mut self,
        snap_id: SnapId,
        now_ns: u64,
    ) -> Result<PruneReport, TimeTravelError> {
        self.vol.delete_snapshot(snap_id, now_ns)
    }

    #[inline]
    pub fn prune(
        &mut self,
        policy: RetentionPolicy,
        now_ns: u64,
    ) -> Result<PruneReport, TimeTravelError> {
        self.vol.prune(policy, now_ns)
    }

    #[inline]
    pub fn prune_unlocked(
        &mut self,
        policy: RetentionPolicy,
        now_ns: u64,
    ) -> Result<PruneReport, TimeTravelError> {
        self.vol.prune_unlocked(policy, now_ns)
    }

    #[inline]
    pub fn export_delta<S: DeltaSink>(
        &self,
        from_txg: u64,
        to_txg: u64,
        sink: &mut S,
    ) -> Result<DeltaSummary, TimeTravelError> {
        self.vol.export_delta(from_txg, to_txg, sink)
    }
}

/// Host/platform-only WORM retention administration handle (requires [`HostAdminGrant`]).
pub struct HostRetentionAdmin<'a, D> {
    vol: &'a mut TimeTravelVolume<D>,
}

impl<D: BlockDriver> HostRetentionAdmin<'_, D> {
    /// Persists the minimum WORM retention floor (`retention_floor_ns`) enforced on all future
    /// checkpoints.
    pub fn set_retention_floor_ns(&mut self, floor_ns: u64) -> Result<(), TimeTravelError> {
        self.vol.update_admin_superblock_fields(
            floor_ns,
            self.vol.superblock.auto_checkpoint_interval_ns,
            self.vol.superblock.last_backup_txg,
            self.vol.superblock.clock_watermark_ns,
        )
    }

    /// Persists the host-enforced automatic checkpoint interval (`0` disables auto-checkpoints).
    pub fn set_auto_checkpoint_interval_ns(
        &mut self,
        interval_ns: u64,
    ) -> Result<(), TimeTravelError> {
        self.vol.update_admin_superblock_fields(
            self.vol.superblock.retention_floor_ns,
            interval_ns,
            self.vol.superblock.last_backup_txg,
            self.vol.superblock.clock_watermark_ns,
        )
    }

    /// Advances the host's trusted monotonic WORM clock watermark (preventing backdated locks).
    pub fn advance_clock_ns(&mut self, now_ns: u64) -> Result<(), TimeTravelError> {
        self.vol.update_admin_superblock_fields(
            self.vol.superblock.retention_floor_ns,
            self.vol.superblock.auto_checkpoint_interval_ns,
            self.vol.superblock.last_backup_txg,
            now_ns,
        )
    }

    /// Creates an automatic host checkpoint if `auto_checkpoint_interval_ns > 0` and at least that
    /// interval has elapsed since `last_checkpoint_ns`.
    pub fn maybe_auto_checkpoint(&mut self, now_ns: u64) -> Result<Option<SnapId>, TimeTravelError> {
        let interval = self.vol.superblock.auto_checkpoint_interval_ns;
        if interval == 0 {
            return Ok(None);
        }
        let elapsed = now_ns.saturating_sub(self.vol.superblock.last_checkpoint_ns);
        if self.vol.superblock.last_checkpoint_ns == 0 || elapsed >= interval {
            let id = self.vol.checkpoint(b"auto-host-checkpoint", now_ns, 0)?;
            return Ok(Some(id));
        }
        Ok(None)
    }

    /// Administratively clears `locked_until_ns` on `snap_id` so it may be reclaimed.
    pub fn admin_unlock_snapshot(&mut self, snap_id: SnapId) -> Result<(), TimeTravelError> {
        self.vol.admin_unlock_snapshot_inner(snap_id)
    }

    /// Reclaims expired unlocked snapshots under `policy` at `now_ns`.
    pub fn admin_reclaim_expired(
        &mut self,
        policy: RetentionPolicy,
        now_ns: u64,
    ) -> Result<PruneReport, TimeTravelError> {
        self.vol.prune_unlocked(policy, now_ns)
    }

    /// Administratively unlocks and deletes `snap_id`, reclaiming its unreferenced blocks.
    pub fn admin_force_delete_snapshot(
        &mut self,
        snap_id: SnapId,
    ) -> Result<PruneReport, TimeTravelError> {
        let Some(idx) = self.vol.find_snapshot_idx(snap_id) else {
            return Err(TimeTravelError::SnapshotNotFound { snap_id });
        };
        let reclaimed = self.vol.delete_snapshot_at_idx(idx)?;
        Ok(PruneReport { snapshots_deleted: 1, skipped_locked: 0, reclaimed_blocks: reclaimed })
    }

    /// Persists `last_backup_txg` after an off-box delta backup completes.
    pub fn mark_backed_up(&mut self, backup_txg: u64) -> Result<(), TimeTravelError> {
        let next_backup = self.vol.superblock.last_backup_txg.max(backup_txg);
        self.vol.update_admin_superblock_fields(
            self.vol.superblock.retention_floor_ns,
            self.vol.superblock.auto_checkpoint_interval_ns,
            next_backup,
            self.vol.superblock.clock_watermark_ns,
        )
    }
}

// ============================================================================
// Pure Functional Helpers (Radix Lookup, GFS Bucketing, Bitmap, BLAKE3, Delta)
// ============================================================================

fn read_logical_from_root<D: BlockDriver>(
    driver: &D,
    logical_blocks: u64,
    root_pba: u64,
    root_hash: u64,
    lba: Lba,
    dst: &mut Block4K,
) -> Result<(), TimeTravelError> {
    let raw_lba = lba.as_u64();
    if raw_lba >= logical_blocks {
        return Err(TimeTravelError::OutOfBounds { lba: raw_lba, limit: logical_blocks });
    }
    if root_pba == 0 {
        *dst = Block4K::ZERO;
        return Ok(());
    }

    let i3 = ((raw_lba >> (RADIX_BITS * 2)) & RADIX_MASK).saturate::<usize>();
    let i2 = ((raw_lba >> RADIX_BITS) & RADIX_MASK).saturate::<usize>();
    let i1 = (raw_lba & RADIX_MASK).saturate::<usize>();

    let mut blk = Block4K::ZERO;
    driver.read_block(Lba(root_pba), &mut blk)?;
    let l3 = VerifiedRadixNode::decode_verified(3, root_pba, root_hash, &blk)?;
    let e3 = l3.entries.get(i3).copied().unwrap_or(RadixEntry::EMPTY);
    if e3.physical_pba == 0 {
        *dst = Block4K::ZERO;
        return Ok(());
    }

    driver.read_block(Lba(e3.physical_pba), &mut blk)?;
    let l2 = VerifiedRadixNode::decode_verified(2, e3.physical_pba, e3.blake3_64, &blk)?;
    let e2 = l2.entries.get(i2).copied().unwrap_or(RadixEntry::EMPTY);
    if e2.physical_pba == 0 {
        *dst = Block4K::ZERO;
        return Ok(());
    }

    driver.read_block(Lba(e2.physical_pba), &mut blk)?;
    let l1 = VerifiedRadixNode::decode_verified(1, e2.physical_pba, e2.blake3_64, &blk)?;
    let e1 = l1.entries.get(i1).copied().unwrap_or(RadixEntry::EMPTY);
    if e1.physical_pba == 0 {
        *dst = Block4K::ZERO;
        return Ok(());
    }

    driver.read_block(Lba(e1.physical_pba), dst)?;
    let actual = compute_data_block_hash(raw_lba, e1.physical_pba, e1.born_txg, dst);
    if actual != e1.blake3_64 {
        return Err(TimeTravelError::CorruptBlock {
            pba: e1.physical_pba,
            expected_hash: e1.blake3_64,
            actual_hash: actual,
        });
    }
    Ok(())
}

/// O(1) radix probe checking whether `root_pba` points to `target_pba` at `(logical_lba, level)`.
fn root_points_to<D: BlockDriver>(
    driver: &D,
    root_pba: u64,
    root_hash: u64,
    logical_lba: u64,
    level: u8,
    target_pba: u64,
) -> Result<bool, TimeTravelError> {
    if root_pba == 0 || target_pba == 0 {
        return Ok(false);
    }
    if level == 3 {
        return Ok(root_pba == target_pba);
    }

    let i3 = ((logical_lba >> (RADIX_BITS * 2)) & RADIX_MASK).saturate::<usize>();
    let mut blk = Block4K::ZERO;
    driver.read_block(Lba(root_pba), &mut blk)?;
    let l3 = VerifiedRadixNode::decode_verified(3, root_pba, root_hash, &blk)?;
    let e3 = l3.entries.get(i3).copied().unwrap_or(RadixEntry::EMPTY);
    if e3.physical_pba == 0 {
        return Ok(false);
    }
    if level == 2 {
        return Ok(e3.physical_pba == target_pba);
    }

    let i2 = ((logical_lba >> RADIX_BITS) & RADIX_MASK).saturate::<usize>();
    driver.read_block(Lba(e3.physical_pba), &mut blk)?;
    let l2 = VerifiedRadixNode::decode_verified(2, e3.physical_pba, e3.blake3_64, &blk)?;
    let e2 = l2.entries.get(i2).copied().unwrap_or(RadixEntry::EMPTY);
    if e2.physical_pba == 0 {
        return Ok(false);
    }
    if level == 1 {
        return Ok(e2.physical_pba == target_pba);
    }

    let i1 = (logical_lba & RADIX_MASK).saturate::<usize>();
    driver.read_block(Lba(e2.physical_pba), &mut blk)?;
    let l1 = VerifiedRadixNode::decode_verified(1, e2.physical_pba, e2.blake3_64, &blk)?;
    let e1 = l1.entries.get(i1).copied().unwrap_or(RadixEntry::EMPTY);
    Ok(e1.physical_pba == target_pba)
}

/// Rewrites the tail link of a dead-list chain so `head_pba -> ... -> tail_pba` forms one valid
/// Merkle-authenticated chain (used only when draining oversized dead-lists across bounded commits).
fn link_dead_tail<D: BlockDriver>(
    driver: &mut D,
    alloc: &mut AllocCtx<'_>,
    head_pba: u64,
    head_hash: u64,
    tail_pba: u64,
    tail_hash: u64,
) -> Result<(u64, u64), TimeTravelError> {
    if head_pba == 0 {
        return Ok((tail_pba, tail_hash));
    }
    if tail_pba == 0 {
        return Ok((head_pba, head_hash));
    }
    let mut blk = Block4K::ZERO;
    driver.read_block(Lba(head_pba), &mut blk)?;
    let page = VerifiedDeadListPage::decode_verified(head_pba, head_hash, &blk)?;
    let (new_next_pba, new_next_hash) = if page.next_pba == 0 {
        (tail_pba, tail_hash)
    } else {
        link_dead_tail(driver, alloc, page.next_pba, page.next_blake3_64, tail_pba, tail_hash)?
    };
    let new_pba = alloc_free_pba(
        driver,
        alloc.bm_dir,
        alloc.bm_pages,
        alloc.physical_blocks,
        alloc.alloc_hint,
        alloc.tx,
    )?;
    let new_hash = VerifiedDeadListPage::encode_into(
        new_next_pba,
        new_next_hash,
        &page.entries,
        page.count,
        new_pba,
        &mut blk,
    );
    write_single_block(driver, Lba(new_pba), &blk)?;
    alloc.tx.push_free(head_pba)?;
    Ok((new_pba, new_hash))
}

/// Pure functional GFS exponential tier selector (timestamp-sorted newest-first, zero heap).
///
/// When `pre_keep_locked` is `true` (`prune_unlocked`), WORM-locked snapshots are reserved first
/// and count against `policy.max_snapshots` and GFS buckets so unlocked snapshots cannot exceed
/// `max_snapshots` when locked snapshots already fill the budget.
fn compute_gfs_keep_mask(
    snapshots: &[SnapshotMeta],
    policy: RetentionPolicy,
    now_ns: u64,
    pre_keep_locked: bool,
) -> [bool; MAX_SNAPSHOTS] {
    let mut keep = [false; MAX_SNAPSHOTS];
    let mut kept_count = 0u32;

    let mut hour_buckets = [0u64; MAX_SNAPSHOTS];
    let mut hour_len = 0usize;
    let mut day_buckets = [0u64; MAX_SNAPSHOTS];
    let mut day_len = 0usize;
    let mut week_buckets = [0u64; MAX_SNAPSHOTS];
    let mut week_len = 0usize;

    // Sort snapshot indices by `(timestamp_ns, txg)` descending so out-of-order timestamps still
    // pick the newest snapshot in every GFS bucket.
    let count = snapshots.len().min(MAX_SNAPSHOTS);
    let mut order = [0usize; MAX_SNAPSHOTS];
    for (pos, slot) in order.get_mut(..count).unwrap_or(&mut []).iter_mut().enumerate() {
        *slot = pos;
    }
    for i in 1..count {
        let key_idx = order.get(i).copied().unwrap_or(0);
        let key_snap = snapshots.get(key_idx).copied().unwrap_or(SnapshotMeta::EMPTY);
        let mut j = i;
        while j > 0 {
            let prev_idx = order.get(j - 1).copied().unwrap_or(0);
            let prev_snap = snapshots.get(prev_idx).copied().unwrap_or(SnapshotMeta::EMPTY);
            let key_is_newer = key_snap.timestamp_ns > prev_snap.timestamp_ns
                || (key_snap.timestamp_ns == prev_snap.timestamp_ns && key_snap.txg > prev_snap.txg);
            if !key_is_newer {
                break;
            }
            if let Some(dst) = order.get_mut(j) {
                *dst = prev_idx;
            }
            j -= 1;
        }
        if let Some(dst) = order.get_mut(j) {
            *dst = key_idx;
        }
    }

    if pre_keep_locked {
        for &idx in order.get(..count).unwrap_or(&[]) {
            let Some(&snap) = snapshots.get(idx) else {
                continue;
            };
            if snap.is_locked(now_ns) {
                if let Some(slot) = keep.get_mut(idx) {
                    *slot = true;
                }
                kept_count = kept_count.saturating_add(1);
                push_unique_u64(&mut hour_buckets, &mut hour_len, snap.timestamp_ns / NANOS_PER_HOUR);
                push_unique_u64(&mut day_buckets, &mut day_len, snap.timestamp_ns / NANOS_PER_DAY);
                push_unique_u64(&mut week_buckets, &mut week_len, snap.timestamp_ns / NANOS_PER_WEEK);
            }
        }
    }

    for &idx in order.get(..count).unwrap_or(&[]) {
        if keep.get(idx).copied().unwrap_or(false) {
            continue;
        }
        if kept_count >= policy.max_snapshots {
            break;
        }
        let Some(&snap) = snapshots.get(idx) else {
            continue;
        };
        let age = now_ns.saturating_sub(snap.timestamp_ns);
        let h_bucket = snap.timestamp_ns / NANOS_PER_HOUR;
        let d_bucket = snap.timestamp_ns / NANOS_PER_DAY;
        let w_bucket = snap.timestamp_ns / NANOS_PER_WEEK;

        let mut qualifies = false;
        if age <= policy.keep_all_for_ns {
            qualifies = true;
        }
        if !qualifies
            && policy.keep_hourly_for_ns > 0
            && age <= policy.keep_hourly_for_ns
            && !hour_buckets.get(..hour_len).unwrap_or(&[]).contains(&h_bucket)
        {
            qualifies = true;
        }
        if !qualifies
            && policy.keep_daily_for_ns > 0
            && age <= policy.keep_daily_for_ns
            && !day_buckets.get(..day_len).unwrap_or(&[]).contains(&d_bucket)
        {
            qualifies = true;
        }
        if !qualifies
            && policy.keep_weekly_for_ns > 0
            && age <= policy.keep_weekly_for_ns
            && !week_buckets.get(..week_len).unwrap_or(&[]).contains(&w_bucket)
        {
            qualifies = true;
        }

        if qualifies {
            if let Some(slot) = keep.get_mut(idx) {
                *slot = true;
            }
            kept_count = kept_count.saturating_add(1);
            push_unique_u64(&mut hour_buckets, &mut hour_len, h_bucket);
            push_unique_u64(&mut day_buckets, &mut day_len, d_bucket);
            push_unique_u64(&mut week_buckets, &mut week_len, w_bucket);
        }
    }

    keep
}

fn push_unique_u64(buf: &mut [u64; MAX_SNAPSHOTS], len: &mut usize, val: u64) {
    if buf.get(..*len).unwrap_or(&[]).contains(&val) {
        return;
    }
    if let Some(slot) = buf.get_mut(*len) {
        *slot = val;
        *len += 1;
    }
}

fn bitmap_pages_for_physical(physical_blocks: u64) -> Result<u64, TimeTravelError> {
    if physical_blocks < 4 + 1 + MIN_SPARE_BLOCKS {
        return Err(TimeTravelError::OutOfSpace);
    }
    let pages = physical_blocks
        .checked_add(BITS_PER_BITMAP_PAGE - 1)
        .ok_or(TimeTravelError::InvalidArg { code: 6 })?
        / BITS_PER_BITMAP_PAGE;
    if pages == 0 || pages > MAX_BITMAP_PAGES.widen_to::<u64>() {
        return Err(TimeTravelError::InvalidArg { code: 7 });
    }
    Ok(pages)
}

#[inline]
fn shard_of(pba: u64) -> usize {
    (pba / BITS_PER_BITMAP_PAGE).saturate::<usize>()
}

#[inline]
fn shard_valid_bits(shard: usize, physical_blocks: u64) -> u64 {
    let start = shard.widen_to::<u64>().saturating_mul(BITS_PER_BITMAP_PAGE);
    let rem = physical_blocks.saturating_sub(start);
    if rem > BITS_PER_BITMAP_PAGE { BITS_PER_BITMAP_PAGE } else { rem }
}

#[inline]
fn leaf_bitmap_set(leaf: &mut Block4K, pba: u64) {
    let bit_in_leaf = (pba % BITS_PER_BITMAP_PAGE).saturate::<usize>();
    let byte_idx = bit_in_leaf / 8;
    let bit = (bit_in_leaf % 8).saturate::<u32>();
    if let Some(slot) = leaf.as_bytes_mut().get_mut(byte_idx) {
        *slot |= 1u8 << bit;
    }
}

#[inline]
fn leaf_bitmap_clear(leaf: &mut Block4K, pba: u64) {
    let bit_in_leaf = (pba % BITS_PER_BITMAP_PAGE).saturate::<usize>();
    let byte_idx = bit_in_leaf / 8;
    let bit = (bit_in_leaf % 8).saturate::<u32>();
    if let Some(slot) = leaf.as_bytes_mut().get_mut(byte_idx) {
        *slot &= !(1u8 << bit);
    }
}

#[inline]
fn leaf_bitmap_is_set(leaf: &Block4K, pba: u64) -> bool {
    let bit_in_leaf = (pba % BITS_PER_BITMAP_PAGE).saturate::<usize>();
    let byte_idx = bit_in_leaf / 8;
    let bit = (bit_in_leaf % 8).saturate::<u32>();
    leaf.as_bytes().get(byte_idx).is_some_and(|&b| (b & (1u8 << bit)) != 0)
}

fn leaf_count_ones_in_range(leaf: &Block4K, valid_bits: u64) -> u64 {
    let full_bytes = (valid_bits / 8).saturate::<usize>();
    let rem_bits = (valid_bits % 8).saturate::<u32>();
    let raw = leaf.as_bytes();
    let mut ones = 0u64;
    for &b in raw.get(..full_bytes).unwrap_or(&[]) {
        ones += u64::from(b.count_ones());
    }
    if rem_bits > 0 {
        if let Some(&last) = raw.get(full_bytes) {
            let mask = (1u8 << rem_bits).wrapping_sub(1);
            ones += u64::from((last & mask).count_ones());
        }
    }
    ones
}

fn is_pba_allocated_in_bitmap<D: BlockDriver>(
    driver: &D,
    bm_dir: &[BitmapDirEntry; MAX_BITMAP_PAGES],
    bm_pages: usize,
    pba: u64,
) -> Result<bool, TimeTravelError> {
    let shard = shard_of(pba);
    if shard >= bm_pages {
        return Ok(false);
    }
    let Some(&entry) = bm_dir.get(shard) else {
        return Ok(false);
    };
    let mut leaf = Block4K::ZERO;
    driver.read_block(Lba(entry.pba), &mut leaf)?;
    let hash = compute_bitmap_leaf_hash(shard, entry.pba, &leaf);
    if hash != entry.blake3_64 {
        return Err(TimeTravelError::CorruptBlock {
            pba: entry.pba,
            expected_hash: entry.blake3_64,
            actual_hash: hash,
        });
    }
    Ok(leaf_bitmap_is_set(&leaf, pba))
}

/// Allocates one physical block guaranteed to be `0` in `T`'s committed bitmap AND not yet in
/// `tx.allocs`. Never overwrites any block live in `T` or referenced by any snapshot.
fn alloc_free_pba<D: BlockDriver>(
    driver: &D,
    bm_dir: &[BitmapDirEntry; MAX_BITMAP_PAGES],
    bm_pages: usize,
    physical_blocks: u64,
    alloc_hint: &mut u64,
    tx: &mut TxAllocSet,
) -> Result<u64, TimeTravelError> {
    if bm_pages == 0 {
        return Err(TimeTravelError::OutOfSpace);
    }
    let start_pba = if *alloc_hint >= 2 && *alloc_hint < physical_blocks { *alloc_hint } else { 2 };
    let start_shard = shard_of(start_pba) % bm_pages;
    let mut leaf_blk = Block4K::ZERO;

    for offset_shard in 0..bm_pages {
        let s = (start_shard + offset_shard) % bm_pages;
        let Some(&entry) = bm_dir.get(s) else {
            continue;
        };
        if entry.free_count == 0 {
            continue;
        }
        driver.read_block(Lba(entry.pba), &mut leaf_blk)?;
        let hash = compute_bitmap_leaf_hash(s, entry.pba, &leaf_blk);
        if hash != entry.blake3_64 {
            return Err(TimeTravelError::CorruptBlock {
                pba: entry.pba,
                expected_hash: entry.blake3_64,
                actual_hash: hash,
            });
        }

        let shard_base = s.widen_to::<u64>() * BITS_PER_BITMAP_PAGE;
        let valid_bits = shard_valid_bits(s, physical_blocks);
        let first_bit = if offset_shard == 0 {
            start_pba.saturating_sub(shard_base)
        } else if s == 0 {
            2
        } else {
            0
        };

        // Two-pass scan within shard: [first_bit..valid_bits) then [min_bit..first_bit).
        let min_bit = if s == 0 { 2u64 } else { 0u64 };
        if let Some(found) = scan_leaf_range(&leaf_blk, shard_base, first_bit.max(min_bit), valid_bits, tx) {
            tx.push_alloc(found)?;
            *alloc_hint = if found + 1 < physical_blocks { found + 1 } else { 2 };
            return Ok(found);
        }
        if first_bit > min_bit {
            if let Some(found) = scan_leaf_range(&leaf_blk, shard_base, min_bit, first_bit.min(valid_bits), tx) {
                tx.push_alloc(found)?;
                *alloc_hint = if found + 1 < physical_blocks { found + 1 } else { 2 };
                return Ok(found);
            }
        }
    }

    Err(TimeTravelError::OutOfSpace)
}

fn scan_leaf_range(
    leaf: &Block4K,
    shard_base: u64,
    start_bit: u64,
    end_bit: u64,
    tx: &TxAllocSet,
) -> Option<u64> {
    let raw = leaf.as_bytes();
    let mut bit = start_bit;
    while bit < end_bit {
        let byte_idx = (bit / 8).saturate::<usize>();
        let byte = raw.get(byte_idx).copied().unwrap_or(0xFF);
        if byte == 0xFF {
            bit = ((bit / 8) + 1) * 8;
            continue;
        }
        let bit_in_byte = (bit % 8).saturate::<u32>();
        if (byte & (1u8 << bit_in_byte)) == 0 {
            let pba = shard_base + bit;
            if !tx.contains_alloc(pba) {
                return Some(pba);
            }
        }
        bit += 1;
    }
    None
}

fn write_single_block<D: BlockDriver>(
    driver: &mut D,
    lba: Lba,
    blk: &Block4K,
) -> Result<(), TimeTravelError> {
    let vol = BlockVol::<1>::grant_for_host();
    let mut batch = IoBatch::<1>::new();
    batch.writer().push_write(lba, 0).map_err(StorageError::from)?;
    let mut slots = [*blk];
    let _ = driver.execute_batch(vol.submit_batch(&batch), &mut slots)?;
    Ok(())
}

fn sync_driver<D: BlockDriver>(driver: &mut D) -> Result<(), TimeTravelError> {
    let vol = BlockVol::<1>::grant_for_host();
    driver.execute_sync(vol.sync())?;
    Ok(())
}

// ============================================================================
// Domain-Separated BLAKE3 Hash Functions & Delta Stream Verifier
// ============================================================================

fn compute_superblock_checksum(slot_pba: u64, raw: &[u8; BLOCK_SIZE]) -> [u8; BLAKE3_LEN] {
    let mut h = Blake3::new();
    h.update(DOMAIN_SUPERBLOCK);
    h.update(&slot_pba.to_le_bytes());
    h.update(raw.get(0..SB_CHECKSUM_OFFSET).unwrap_or(&[]));
    h.update(raw.get(SB_CHECKSUM_OFFSET + BLAKE3_LEN..SB_TRAILER_OFFSET).unwrap_or(&[]));
    h.finalize()
}

fn compute_radix_node_hash(level: u8, pba: u64, blk: &Block4K) -> u64 {
    let mut h = Blake3::new();
    h.update(DOMAIN_RADIX_NODE);
    h.update(&[level]);
    h.update(&pba.to_le_bytes());
    h.update(blk.as_bytes());
    let digest = h.finalize();
    read_u64_le(&digest, 0).unwrap_or(0)
}

fn compute_data_block_hash(logical_lba: u64, pba: u64, born_txg: u64, blk: &Block4K) -> u64 {
    let mut h = Blake3::new();
    h.update(DOMAIN_DATA_BLOCK);
    h.update(&logical_lba.to_le_bytes());
    h.update(&pba.to_le_bytes());
    h.update(&born_txg.to_le_bytes());
    h.update(blk.as_bytes());
    let digest = h.finalize();
    read_u64_le(&digest, 0).unwrap_or(0)
}

fn compute_delta_data_hash(logical_lba: u64, born_txg: u64, blk: &Block4K) -> u64 {
    let mut h = Blake3::new();
    h.update(DOMAIN_DELTA_STREAM);
    h.update(&logical_lba.to_le_bytes());
    h.update(&born_txg.to_le_bytes());
    h.update(blk.as_bytes());
    let digest = h.finalize();
    read_u64_le(&digest, 0).unwrap_or(0)
}

fn compute_bitmap_dir_hash(pba: u64, blk: &Block4K) -> u64 {
    let mut h = Blake3::new();
    h.update(DOMAIN_BITMAP_DIR);
    h.update(&pba.to_le_bytes());
    h.update(blk.as_bytes());
    let digest = h.finalize();
    read_u64_le(&digest, 0).unwrap_or(0)
}

fn compute_bitmap_leaf_hash(shard: usize, pba: u64, blk: &Block4K) -> u64 {
    let mut h = Blake3::new();
    h.update(DOMAIN_BITMAP_LEAF);
    h.update(&shard.widen_to::<u64>().to_le_bytes());
    h.update(&pba.to_le_bytes());
    h.update(blk.as_bytes());
    let digest = h.finalize();
    read_u64_le(&digest, 0).unwrap_or(0)
}

fn compute_snap_table_hash(pba: u64, blk: &Block4K) -> u64 {
    let mut h = Blake3::new();
    h.update(DOMAIN_SNAP_TABLE);
    h.update(&pba.to_le_bytes());
    h.update(blk.as_bytes());
    let digest = h.finalize();
    read_u64_le(&digest, 0).unwrap_or(0)
}

fn compute_dead_list_hash(pba: u64, blk: &Block4K) -> u64 {
    let mut h = Blake3::new();
    h.update(DOMAIN_DEAD_LIST);
    h.update(&pba.to_le_bytes());
    h.update(blk.as_bytes());
    let digest = h.finalize();
    read_u64_le(&digest, 0).unwrap_or(0)
}

fn emit_delta_chunk<S: DeltaSink>(
    sink: &mut S,
    hasher: &mut Blake3,
    bytes_written: &mut usize,
    chunk: &[u8],
) -> Result<(), TimeTravelError> {
    sink.write_bytes(chunk)?;
    hasher.update(chunk);
    *bytes_written = bytes_written.saturating_add(chunk.len());
    Ok(())
}

struct VerifiedDeltaStream {
    from_txg: u64,
    to_txg: u64,
    full_replace: bool,
    has_endpoint_snap: bool,
    trailer_offset: usize,
}

fn verify_delta_stream(
    stream: &[u8],
    expected_logical_blocks: u64,
) -> Result<VerifiedDeltaStream, TimeTravelError> {
    if stream.len() < DELTA_HEADER_BYTES + DELTA_TRAILER_BYTES {
        return Err(TimeTravelError::CorruptDelta { offset: 0 });
    }
    if stream.get(0..8) != Some(DELTA_MAGIC.as_slice()) {
        return Err(TimeTravelError::CorruptDelta { offset: 0 });
    }
    let from_txg = read_u64_le(stream, 8).unwrap_or(0);
    let to_txg = read_u64_le(stream, 16).unwrap_or(0);
    let logical_blocks = read_u64_le(stream, 24).unwrap_or(0);
    let hdr_flags = read_u64_le(stream, 40).unwrap_or(0);
    let full_replace = from_txg == 0 || (hdr_flags & DELTA_FLAG_FULL_REPLACE) != 0;
    if from_txg > to_txg || to_txg == 0 || logical_blocks != expected_logical_blocks {
        return Err(TimeTravelError::CorruptDelta { offset: 8 });
    }

    let mut hasher = Blake3::new();
    hasher.update(DOMAIN_DELTA_STREAM);
    hasher.update(stream.get(0..DELTA_HEADER_BYTES).unwrap_or(&[]));

    let mut off = DELTA_HEADER_BYTES;
    let mut data_count = 0u64;
    let mut hole_count = 0u64;
    let mut snap_count = 0u64;
    let mut has_endpoint_snap = false;
    let mut data_blk = Block4K::ZERO;

    loop {
        let Some(&tag) = stream.get(off) else {
            return Err(TimeTravelError::CorruptDelta { offset: off });
        };
        match tag {
            DELTA_TAG_DATA_BLOCK => {
                let Some(end) = off.checked_add(DELTA_DATA_RECORD_BYTES) else {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                };
                let Some(rec) = stream.get(off..end) else {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                };
                let lba = read_u64_le(rec, 8).unwrap_or(u64::MAX);
                let born_txg = read_u64_le(rec, 16).unwrap_or(0);
                let expected_hash = read_u64_le(rec, 24).unwrap_or(0);
                if lba >= expected_logical_blocks {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                }
                if let Some(payload) = rec.get(32..DELTA_DATA_RECORD_BYTES) {
                    data_blk.as_bytes_mut().copy_from_slice(payload);
                }
                let actual_hash = compute_delta_data_hash(lba, born_txg, &data_blk);
                if actual_hash != expected_hash {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                }
                hasher.update(rec);
                data_count = data_count.saturating_add(1);
                off = end;
            }
            DELTA_TAG_ZERO_HOLE => {
                let Some(end) = off.checked_add(DELTA_HOLE_RECORD_BYTES) else {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                };
                let Some(rec) = stream.get(off..end) else {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                };
                let lba = read_u64_le(rec, 8).unwrap_or(u64::MAX);
                if lba >= expected_logical_blocks {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                }
                hasher.update(rec);
                hole_count = hole_count.saturating_add(1);
                off = end;
            }
            DELTA_TAG_SNAPSHOT_META => {
                let Some(end) = off.checked_add(DELTA_SNAP_RECORD_BYTES) else {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                };
                let Some(rec) = stream.get(off..end) else {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                };
                let label_len = rec.get(1).copied().unwrap_or(u8::MAX);
                if usize::from(label_len) > MAX_SNAP_LABEL_LEN {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                }
                let snap_txg = read_u64_le(rec, 16).unwrap_or(0);
                if snap_txg == to_txg {
                    has_endpoint_snap = true;
                }
                hasher.update(rec);
                snap_count = snap_count.saturating_add(1);
                off = end;
            }
            DELTA_TAG_TRAILER => {
                let Some(end) = off.checked_add(DELTA_TRAILER_BYTES) else {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                };
                if end != stream.len() {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                }
                let Some(trl) = stream.get(off..end) else {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                };
                let trl_data = read_u64_le(trl, 8).unwrap_or(u64::MAX);
                let trl_holes = read_u64_le(trl, 16).unwrap_or(u64::MAX);
                let trl_snaps = read_u64_le(trl, 24).unwrap_or(u64::MAX);
                if trl_data != data_count || trl_holes != hole_count || trl_snaps != snap_count {
                    return Err(TimeTravelError::CorruptDelta { offset: off });
                }
                hasher.update(trl.get(0..32).unwrap_or(&[]));
                let actual_digest = hasher.finalize();
                if trl.get(32..64) != Some(actual_digest.as_slice()) {
                    return Err(TimeTravelError::CorruptDelta { offset: off + 32 });
                }
                return Ok(VerifiedDeltaStream {
                    from_txg,
                    to_txg,
                    full_replace,
                    has_endpoint_snap,
                    trailer_offset: off,
                });
            }
            _ => return Err(TimeTravelError::CorruptDelta { offset: off }),
        }
    }
}

// ============================================================================
// Rule-43 Deterministic Simulation Tests (`blaze-sim` + Planted-Bug Controls)
// ============================================================================

#[cfg(test)]
mod tests {
    use core::fmt;
    use std::alloc::System;
    use std::vec::Vec;

    use blaze_sim::{Broken, Config, Point, Tape, check, controls};

    use super::{
        BLOCK_SIZE, Block4K, BlockDriver, BlockVol, DeltaSink, HostAdminGrant, Lba,
        MAX_BITMAP_PAGES, MAX_LOGICAL_BLOCKS, MAX_SNAPSHOTS, NANOS_PER_DAY, NANOS_PER_HOUR,
        NANOS_PER_WEEK, RADIX_FANOUT, RetentionPolicy, SnapId, StorageError,
        TimeTravelCommitPhase, TimeTravelError, TimeTravelPlant, TimeTravelVolume,
        VerifiedBitmapDir, VerifiedDeadListPage, VerifiedRadixNode, compute_bitmap_leaf_hash,
        leaf_bitmap_is_set,
    };
    use crate::block::{Blocks, SimBlockIo};
    use crate::storage::{BlockIoDriver, CowKv, SimBlockVol};

    impl fmt::Debug for SnapId {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_tuple("SnapId").field(&self.0).finish()
        }
    }

    impl fmt::Debug for TimeTravelPlant {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                TimeTravelPlant::None => f.write_str("None"),
                TimeTravelPlant::SkipPreSuperblockSync => f.write_str("SkipPreSuperblockSync"),
                TimeTravelPlant::ReclaimReferencedBlock => f.write_str("ReclaimReferencedBlock"),
            }
        }
    }

    impl fmt::Debug for TimeTravelError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                TimeTravelError::Storage(e) => f.debug_tuple("Storage").field(e).finish(),
                TimeTravelError::OutOfSpace => f.write_str("OutOfSpace"),
                TimeTravelError::OutOfBounds { lba, limit } => {
                    f.debug_struct("OutOfBounds").field("lba", lba).field("limit", limit).finish()
                }
                TimeTravelError::NoValidSuperblock => f.write_str("NoValidSuperblock"),
                TimeTravelError::TornSuperblock { slot } => {
                    f.debug_struct("TornSuperblock").field("slot", slot).finish()
                }
                TimeTravelError::CorruptBlock { pba, expected_hash, actual_hash } => f
                    .debug_struct("CorruptBlock")
                    .field("pba", pba)
                    .field("expected_hash", expected_hash)
                    .field("actual_hash", actual_hash)
                    .finish(),
                TimeTravelError::SnapshotNotFound { snap_id } => {
                    f.debug_struct("SnapshotNotFound").field("snap_id", snap_id).finish()
                }
                TimeTravelError::SnapshotAtTimeNotFound { target_ns } => {
                    f.debug_struct("SnapshotAtTimeNotFound").field("target_ns", target_ns).finish()
                }
                TimeTravelError::SnapshotTableFull { max } => {
                    f.debug_struct("SnapshotTableFull").field("max", max).finish()
                }
                TimeTravelError::LabelTooLong { len, max } => {
                    f.debug_struct("LabelTooLong").field("len", len).field("max", max).finish()
                }
                TimeTravelError::RetentionLocked { snap_id, locked_until_ns, now_ns } => f
                    .debug_struct("RetentionLocked")
                    .field("snap_id", snap_id)
                    .field("locked_until_ns", locked_until_ns)
                    .field("now_ns", now_ns)
                    .finish(),
                TimeTravelError::InvalidArg { code } => {
                    f.debug_struct("InvalidArg").field("code", code).finish()
                }
                TimeTravelError::CorruptDelta { offset } => {
                    f.debug_struct("CorruptDelta").field("offset", offset).finish()
                }
                TimeTravelError::DeltaBufferFull => f.write_str("DeltaBufferFull"),
                TimeTravelError::ReadOnly => f.write_str("ReadOnly"),
                TimeTravelError::SimulatedCrash => f.write_str("SimulatedCrash"),
            }
        }
    }

    struct VecDeltaSink(Vec<u8>);

    impl DeltaSink for VecDeltaSink {
        fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), TimeTravelError> {
            self.0.extend_from_slice(bytes);
            Ok(())
        }
    }

    /// Invariant violations checked by the Time-Travel DST oracle.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum TimeTravelBroken {
        /// Crash recovery failed with a corrupt/torn root or superblock after a power cut.
        CrashRecoveryCorrupt,
        /// Recovered live state matched neither pre-commit `txg` nor post-commit `txg + 1`.
        LiveStateDiverged { lba: u64 },
        /// A surviving snapshot returned corrupted bytes or failed Merkle verification after
        /// subsequent overwrites or pruning.
        SnapshotCorrupted { snap_id: SnapId, lba: u64 },
        /// WORM-locked snapshot was illegally deleted before `locked_until_ns`.
        WormLockViolated { snap_id: SnapId },
        /// Persistent free-block bitmap disagreed with the exact reachable physical block set
        /// (space leak or premature reclamation).
        BitmapAccountingDrift { expected_live: u64, actual_live: u64 },
        /// `export_delta` -> `apply_delta` replica diverged from source volume.
        DeltaReplicaDiverged { lba: u64 },
    }

    impl fmt::Display for TimeTravelBroken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                Self::CrashRecoveryCorrupt => {
                    f.write_str("crash recovery failed due to corrupt/torn metadata or root")
                }
                Self::LiveStateDiverged { lba } => {
                    write!(f, "live logical block {lba} diverged from reference model")
                }
                Self::SnapshotCorrupted { snap_id, lba } => {
                    write!(
                        f,
                        "snapshot {} logical block {lba} corrupted or failed BLAKE3 verification",
                        snap_id.0
                    )
                }
                Self::WormLockViolated { snap_id } => {
                    write!(f, "WORM-locked snapshot {} was deleted before expiry", snap_id.0)
                }
                Self::BitmapAccountingDrift { expected_live, actual_live } => write!(
                    f,
                    "free-block bitmap live count {actual_live} diverged from exact reachable {expected_live}"
                ),
                Self::DeltaReplicaDiverged { lba } => {
                    write!(f, "delta replica logical block {lba} diverged from source")
                }
            }
        }
    }

    blaze_sim::plants! {
        impl TimeTravelPlant breaks TimeTravelBroken {
            None,
            SkipPreSuperblockSync => TimeTravelBroken::CrashRecoveryCorrupt,
            ReclaimReferencedBlock => TimeTravelBroken::SnapshotCorrupted { .. },
        }
    }

    blaze_sim::points! {
        enum TimeTravelPoint {
            WriteCommit,
            Checkpoint,
            MidCommitCrash,
            RogueWipeRecovered,
            RetentionLockRejected,
            GfsPruneReclaimed,
            DeltaRoundTrip,
        }
    }

    fn make_pattern_block(tag: u64, lba: u64) -> Block4K {
        let mut blk = Block4K::ZERO;
        let mut x = tag
            .wrapping_mul(0x9E37_79B9_7F4A_7C15)
            .wrapping_add(lba.wrapping_mul(0xD1B5_4A32_D192_ED03))
            .wrapping_add(1);
        for chunk in blk.as_bytes_mut().chunks_exact_mut(8) {
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            let v = x.wrapping_mul(0x2545_F491_4F6C_DD1D);
            chunk.copy_from_slice(&v.to_le_bytes());
        }
        blk
    }

    /// Reference model for `TimeTravelVolume` tracking exact logical state and all snapshots.
    #[derive(Clone)]
    struct VolumeModel {
        logical_blocks: usize,
        live: Vec<Block4K>,
        snaps: Vec<(SnapId, u64, u64, Vec<Block4K>)>, // (id, ts_ns, locked_until_ns, blocks)
    }

    impl VolumeModel {
        fn new(logical_blocks: usize) -> Self {
            Self {
                logical_blocks,
                live: std::vec![Block4K::ZERO; logical_blocks],
                snaps: Vec::new(),
            }
        }

        fn verify_live<D: BlockDriver>(
            &self,
            vol: &TimeTravelVolume<D>,
        ) -> Result<(), Broken<TimeTravelBroken>> {
            let mut got = Block4K::ZERO;
            for lba in 0..self.logical_blocks {
                let lba_u64 = u64::try_from(lba).unwrap_or(0);
                vol.read_logical(Lba(lba_u64), &mut got).map_err(|e| match e {
                    TimeTravelError::CorruptBlock { .. }
                    | TimeTravelError::TornSuperblock { .. }
                    | TimeTravelError::NoValidSuperblock => {
                        Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt)
                    }
                    other => Broken::Harness(std::format!("read_logical({lba}): {other:?}")),
                })?;
                if got != self.live[lba] {
                    return Err(Broken::Oracle(TimeTravelBroken::LiveStateDiverged {
                        lba: lba_u64,
                    }));
                }
            }
            Ok(())
        }

        fn verify_all_snapshots<D: BlockDriver>(
            &self,
            vol: &TimeTravelVolume<D>,
        ) -> Result<(), Broken<TimeTravelBroken>> {
            let mut got = Block4K::ZERO;
            for (snap_id, _ts, _lock, expected_blocks) in &self.snaps {
                let view = vol.open_at(*snap_id).map_err(|_| {
                    Broken::Oracle(TimeTravelBroken::SnapshotCorrupted {
                        snap_id: *snap_id,
                        lba: 0,
                    })
                })?;
                for lba in 0..self.logical_blocks {
                    let lba_u64 = u64::try_from(lba).unwrap_or(0);
                    view.read_logical(Lba(lba_u64), &mut got).map_err(|_| {
                        Broken::Oracle(TimeTravelBroken::SnapshotCorrupted {
                            snap_id: *snap_id,
                            lba: lba_u64,
                        })
                    })?;
                    if got != expected_blocks[lba] {
                        return Err(Broken::Oracle(TimeTravelBroken::SnapshotCorrupted {
                            snap_id: *snap_id,
                            lba: lba_u64,
                        }));
                    }
                }
            }
            Ok(())
        }
    }

    /// Exact physical-block reachability oracle: walks every root, bitmap, snap table, and
    /// dead-list chain and verifies bit-for-bit equality with the persistent free-block bitmap.
    fn verify_exact_bitmap_accounting<D: BlockDriver>(
        vol: &TimeTravelVolume<D>,
    ) -> Result<(), Broken<TimeTravelBroken>> {
        let phys = usize::try_from(vol.physical_blocks()).unwrap_or(0);
        let mut reachable = std::vec![false; phys];
        reachable[0] = true;
        reachable[1] = true;
        let sb = vol.superblock();
        mark_pba(&mut reachable, sb.snap_table_pba);
        mark_pba(&mut reachable, sb.free_bitmap_pba);

        let driver = vol.driver();
        let mut blk = Block4K::ZERO;
        driver
            .read_block(Lba(sb.free_bitmap_pba), &mut blk)
            .map_err(|_| Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt))?;
        let bm_dir = VerifiedBitmapDir::decode_verified(
            sb.free_bitmap_pba,
            sb.free_bitmap_blake3_64,
            &blk,
        )
        .map_err(|_| Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt))?;
        let bm_pages = usize::try_from(sb.bitmap_pages).unwrap_or(0);
        for s in 0..bm_pages {
            mark_pba(&mut reachable, bm_dir.entries[s].pba);
        }

        mark_dead_chain(driver, sb.active_dead_list_pba, sb.active_dead_list_blake3_64, &mut reachable)?;
        mark_radix_tree(driver, 3, sb.root_pba, sb.root_blake3_64, &mut reachable)?;
        for snap in vol.list_snapshots() {
            mark_dead_chain(driver, snap.dead_list_pba, snap.dead_list_blake3_64, &mut reachable)?;
            mark_radix_tree(driver, 3, snap.root_pba, snap.root_blake3_64, &mut reachable)?;
        }

        let expected_live = u64::try_from(reachable.iter().filter(|&&r| r).count()).unwrap_or(0);
        if expected_live != sb.live_physical_blocks {
            return Err(Broken::Oracle(TimeTravelBroken::BitmapAccountingDrift {
                expected_live,
                actual_live: sb.live_physical_blocks,
            }));
        }

        // Verify every single bitmap bit matches `reachable[pba]`.
        for s in 0..bm_pages {
            let entry = bm_dir.entries[s];
            driver
                .read_block(Lba(entry.pba), &mut blk)
                .map_err(|_| Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt))?;
            let h = compute_bitmap_leaf_hash(s, entry.pba, &blk);
            if h != entry.blake3_64 {
                return Err(Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt));
            }
            let base = u64::try_from(s).unwrap_or(0) * 32_768;
            for pba_idx in 0..phys {
                let pba = u64::try_from(pba_idx).unwrap_or(0);
                if pba >= base && pba < base + 32_768 {
                    let bit_set = leaf_bitmap_is_set(&blk, pba);
                    if bit_set != reachable[pba_idx] {
                        return Err(Broken::Oracle(TimeTravelBroken::BitmapAccountingDrift {
                            expected_live,
                            actual_live: sb.live_physical_blocks,
                        }));
                    }
                }
            }
        }
        Ok(())
    }

    fn mark_pba(reachable: &mut [bool], pba: u64) {
        if let Ok(idx) = usize::try_from(pba) {
            if let Some(slot) = reachable.get_mut(idx) {
                *slot = true;
            }
        }
    }

    fn mark_dead_chain<D: BlockDriver>(
        driver: &D,
        mut pba: u64,
        mut hash: u64,
        reachable: &mut [bool],
    ) -> Result<(), Broken<TimeTravelBroken>> {
        let mut blk = Block4K::ZERO;
        let mut steps = 0usize;
        while pba != 0 {
            steps += 1;
            if steps > 512 {
                return Err(Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt));
            }
            mark_pba(reachable, pba);
            driver
                .read_block(Lba(pba), &mut blk)
                .map_err(|_| Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt))?;
            let page = VerifiedDeadListPage::decode_verified(pba, hash, &blk)
                .map_err(|_| Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt))?;
            pba = page.next_pba;
            hash = page.next_blake3_64;
        }
        Ok(())
    }

    fn mark_radix_tree<D: BlockDriver>(
        driver: &D,
        level: u8,
        pba: u64,
        hash: u64,
        reachable: &mut [bool],
    ) -> Result<(), Broken<TimeTravelBroken>> {
        if pba == 0 {
            return Ok(());
        }
        mark_pba(reachable, pba);
        if level == 0 {
            return Ok(());
        }
        let mut blk = Block4K::ZERO;
        driver
            .read_block(Lba(pba), &mut blk)
            .map_err(|_| Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt))?;
        let node = VerifiedRadixNode::decode_verified(level, pba, hash, &blk)
            .map_err(|_| Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt))?;
        for i in 0..RADIX_FANOUT {
            let e = node.entries[i];
            if e.physical_pba != 0 {
                if level == 1 {
                    mark_pba(reachable, e.physical_pba);
                } else {
                    mark_radix_tree(driver, level - 1, e.physical_pba, e.blake3_64, reachable)?;
                }
            }
        }
        Ok(())
    }

    /// Core Rule-43 DST driver exercising hostile tiny caps, writes, mid-commit power cuts,
    /// rogue agent wipes + non-destructive restore, WORM lock rejection, GFS pruning, and delta
    /// round-trip replication.
    fn run_time_travel_dst(
        tape: &Tape,
        plant: TimeTravelPlant,
    ) -> Result<(), Broken<TimeTravelBroken>> {
        // Hostile tiny logical capacity (2..=6 logical blocks) over tight 96-block physical vol!
        let logical_blocks = tape.tiny_cap(2usize, 6usize, "logical blocks");
        let logical_u64 = u64::try_from(logical_blocks).unwrap_or(2);
        let max_snaps_cap = tape.tiny_cap(1u32, 4u32, "gfs max snapshots");
        let steps = tape.int_in(4usize..=12usize, "steps");

        let sim = SimBlockVol::<112, 32>::new();
        let mut vol = TimeTravelVolume::format_with_plant(sim, logical_u64, plant)
            .map_err(|e| Broken::Harness(std::format!("format: {e:?}")))?;
        let mut model = VolumeModel::new(logical_blocks);
        let mut clock_ns = NANOS_PER_WEEK;
        let mut tag_seq = 1u64;

        // Host sets a 1-hour WORM retention floor so checkpoints are protected against rogue prunes.
        vol.host_admin(HostAdminGrant::grant_for_host())
            .set_retention_floor_ns(NANOS_PER_HOUR)
            .map_err(|e| Broken::Harness(std::format!("set floor: {e:?}")))?;

        for _ in 0..steps {
            let op = tape.below(6, "op");
            clock_ns = clock_ns.saturating_add(NANOS_PER_HOUR / 2);

            match op {
                0 | 1 => {
                    // Normal CoW write (or overwrite) on a logical block.
                    let lba = tape.index(logical_blocks, "write lba");
                    let lba_u64 = u64::try_from(lba).unwrap_or(0);
                    let blk = make_pattern_block(tag_seq, lba_u64);
                    tag_seq += 1;
                    match vol.write_block(Lba(lba_u64), &blk) {
                        Ok(_) => {
                            model.live[lba] = blk;
                            tape.reach(TimeTravelPoint::WriteCommit);
                        }
                        Err(TimeTravelError::OutOfSpace) => continue,
                        Err(e) => return Err(Broken::Harness(std::format!("write_block: {e:?}"))),
                    }
                    model.verify_live(&vol)?;
                    model.verify_all_snapshots(&vol)?;
                }
                2 => {
                    // O(1) instant checkpoint pinned with WORM floor.
                    if vol.list_snapshots().len() < MAX_SNAPSHOTS {
                        let extra_lock = if tape.coin("extra worm lock") { NANOS_PER_DAY } else { 0 };
                        match vol.snapshot_control().checkpoint(b"dst-snap", clock_ns, extra_lock) {
                            Ok(snap_id) => {
                                let locked_until = clock_ns.saturating_add(NANOS_PER_HOUR.max(extra_lock));
                                model.snaps.push((snap_id, clock_ns, locked_until, model.live.clone()));
                                tape.reach(TimeTravelPoint::Checkpoint);
                            }
                            Err(TimeTravelError::OutOfSpace) => continue,
                            Err(e) => return Err(Broken::Harness(std::format!("checkpoint: {e:?}"))),
                        }
                    }
                }
                3 => {
                    // Mid-commit power-loss crash injection at DataWritten / SuperblockWritten / SuperblockSynced!
                    let lba = tape.index(logical_blocks, "crash write lba");
                    let lba_u64 = u64::try_from(lba).unwrap_or(0);
                    let blk = make_pattern_block(tag_seq, lba_u64);
                    tag_seq += 1;
                    let phase_choice = tape.below(3, "crash phase");
                    let target_phase = match phase_choice {
                        0 => TimeTravelCommitPhase::DataWritten,
                        1 => TimeTravelCommitPhase::SuperblockWritten,
                        _ => TimeTravelCommitPhase::SuperblockSynced,
                    };
                    let crash_seed = tape.next_u64("crash seed");

                    let mut next_live = model.live.clone();
                    next_live[lba] = blk;
                    let mut crashed = false;
                    let res = vol.write_block_with_phase_hook(Lba(lba_u64), &blk, |drv, phase| {
                        if phase == target_phase {
                            let _ = drv.crash(crash_seed);
                            crashed = true;
                            return Err(TimeTravelError::SimulatedCrash);
                        }
                        Ok(())
                    });
                    if matches!(res, Err(TimeTravelError::OutOfSpace)) {
                        continue;
                    }
                    if crashed {
                        tape.reach(TimeTravelPoint::MidCommitCrash);
                        let raw_drv = vol.into_driver();
                        vol = TimeTravelVolume::recover_with_plant(raw_drv, plant)
                            .map_err(|_| Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt))?;

                        let matches_prev = model.verify_live(&vol).is_ok();
                        let mut next_model = model.clone();
                        next_model.live = next_live;
                        let matches_next = next_model.verify_live(&vol).is_ok();

                        match target_phase {
                            TimeTravelCommitPhase::DataWritten => {
                                if !matches_prev {
                                    return Err(Broken::Oracle(
                                        TimeTravelBroken::CrashRecoveryCorrupt,
                                    ));
                                }
                            }
                            TimeTravelCommitPhase::SuperblockWritten => {
                                if matches_next {
                                    model = next_model;
                                } else if !matches_prev {
                                    return Err(Broken::Oracle(
                                        TimeTravelBroken::CrashRecoveryCorrupt,
                                    ));
                                }
                            }
                            TimeTravelCommitPhase::SuperblockSynced => {
                                if !matches_next {
                                    return Err(Broken::Oracle(
                                        TimeTravelBroken::CrashRecoveryCorrupt,
                                    ));
                                }
                                model = next_model;
                            }
                            TimeTravelCommitPhase::DataSynced | TimeTravelCommitPhase::Trimmed => {}
                        }
                        model.verify_all_snapshots(&vol)?;
                    }
                }
                4 => {
                    // Rogue agent zeroes every logical block + tries hostile prune -> MUST be
                    // rejected with RetentionLocked, then instant open_at + non-destructive restore!
                    if !model.snaps.is_empty() {
                        let snap_idx = tape.index(model.snaps.len(), "restore snap idx");
                        let (snap_id, snap_ts, snap_lock, snap_blocks) = model.snaps[snap_idx].clone();

                        // Hostile prune attempt while locked MUST fail with RetentionLocked.
                        if clock_ns < snap_lock {
                            let hostile_policy = RetentionPolicy {
                                keep_all_for_ns: 0,
                                keep_hourly_for_ns: 0,
                                keep_daily_for_ns: 0,
                                keep_weekly_for_ns: 0,
                                max_snapshots: 0,
                            };
                            match vol.snapshot_control().prune(hostile_policy, clock_ns) {
                                Err(TimeTravelError::RetentionLocked { .. }) => {
                                    tape.reach(TimeTravelPoint::RetentionLockRejected);
                                }
                                Ok(_) => {
                                    return Err(Broken::Oracle(
                                        TimeTravelBroken::WormLockViolated { snap_id },
                                    ));
                                }
                                Err(e) => {
                                    return Err(Broken::Harness(std::format!(
                                        "hostile prune err: {e:?}"
                                    )));
                                }
                            }
                        }

                        // Rogue writer overwrites a logical block with all zeros through VolumeWriter.
                        let target_lba = tape.index(logical_blocks, "rogue zero lba");
                        let target_u64 = u64::try_from(target_lba).unwrap_or(0);
                        if vol.writer().write_block(Lba(target_u64), &Block4K::ZERO).is_ok() {
                            model.live[target_lba] = Block4K::ZERO;
                        }

                        // Verify historical snapshot via open_at AND open_at_time!
                        model.verify_all_snapshots(&vol)?;
                        let _ = vol.snapshot_control().open_at_time(snap_ts).map_err(|_| {
                            Broken::Oracle(TimeTravelBroken::SnapshotCorrupted {
                                snap_id,
                                lba: 0,
                            })
                        })?;

                        // Non-destructive O(1) restore back to `snap_id`!
                        if vol.snapshot_control().restore(snap_id, clock_ns).is_ok() {
                            model.live = snap_blocks;
                            model.verify_live(&vol)?;
                            model.verify_all_snapshots(&vol)?;
                            tape.reach(TimeTravelPoint::RogueWipeRecovered);
                        }
                    }
                }
                _ => {
                    // Advance virtual clock past WORM lock expiry and run GFS pruning!
                    clock_ns = clock_ns.saturating_add(NANOS_PER_DAY * 2);
                    let policy = RetentionPolicy {
                        keep_all_for_ns: NANOS_PER_HOUR,
                        keep_hourly_for_ns: NANOS_PER_DAY,
                        keep_daily_for_ns: NANOS_PER_WEEK,
                        keep_weekly_for_ns: NANOS_PER_WEEK * 4,
                        max_snapshots: max_snaps_cap,
                    };
                    if let Ok(report) = vol.snapshot_control().prune_unlocked(policy, clock_ns) {
                        if report.snapshots_deleted > 0 {
                            tape.reach(TimeTravelPoint::GfsPruneReclaimed);
                        }
                        // Sync model's surviving snapshot list with volume's surviving IDs.
                        let surviving: Vec<SnapId> =
                            vol.list_snapshots().iter().map(|s| s.id).collect();
                        for (id, _ts, lock_until, _) in &model.snaps {
                            if clock_ns < *lock_until && !surviving.contains(id) {
                                return Err(Broken::Oracle(TimeTravelBroken::WormLockViolated {
                                    snap_id: *id,
                                }));
                            }
                        }
                        model.snaps.retain(|(id, _, _, _)| surviving.contains(id));
                        model.verify_live(&vol)?;
                        model.verify_all_snapshots(&vol)?;
                    }
                }
            }

            // Under clean runs, enforce exact bitmap accounting after every single step!
            if plant == TimeTravelPlant::None {
                verify_exact_bitmap_accounting(&vol)?;
            }
        }

        // End-of-case incremental delta backup -> fresh replica byte-for-byte identity check!
        let mut sink = VecDeltaSink(Vec::new());
        let to_txg = vol.txg();
        let summary = vol
            .snapshot_control()
            .export_delta(0, to_txg, &mut sink)
            .map_err(|e| match e {
                TimeTravelError::CorruptBlock { .. } => {
                    Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt)
                }
                other => Broken::Harness(std::format!("export_delta: {other:?}")),
            })?;
        assert!(summary.bytes_written == sink.0.len());

        let replica_sim = SimBlockVol::<112, 32>::new();
        let mut replica = TimeTravelVolume::format(replica_sim, logical_u64)
            .map_err(|e| Broken::Harness(std::format!("format replica: {e:?}")))?;
        let _ = replica
            .apply_delta(&sink.0)
            .map_err(|e| Broken::Harness(std::format!("apply_delta: {e:?}")))?;

        let mut src_blk = Block4K::ZERO;
        let mut rep_blk = Block4K::ZERO;
        for lba in 0..logical_blocks {
            let lba_u64 = u64::try_from(lba).unwrap_or(0);
            vol.read_logical(Lba(lba_u64), &mut src_blk)
                .map_err(|_| Broken::Oracle(TimeTravelBroken::CrashRecoveryCorrupt))?;
            replica
                .read_logical(Lba(lba_u64), &mut rep_blk)
                .map_err(|_| Broken::Oracle(TimeTravelBroken::DeltaReplicaDiverged { lba: lba_u64 }))?;
            if src_blk != rep_blk {
                return Err(Broken::Oracle(TimeTravelBroken::DeltaReplicaDiverged {
                    lba: lba_u64,
                }));
            }
        }
        tape.reach(TimeTravelPoint::DeltaRoundTrip);

        if plant == TimeTravelPlant::None {
            verify_exact_bitmap_accounting(&vol)?;
            verify_exact_bitmap_accounting(&replica)?;
        }
        Ok(())
    }

    blaze_sim::kind_test! {
        /// The invariant: under arbitrary sequences of CoW writes, O(1) snapshots, mid-commit
        /// power-loss crashes with torn/reordered NVMe writes, rogue agent zeroing + non-destructive
        /// restore, hostile WORM-locked pruning, GFS dead-list reclamation, and `BZTD01` delta
        /// replication, live state and all surviving snapshots remain bit-for-bit intact, WORM
        /// locks are never violated, and the persistent free-block bitmap matches exact reachability.
        simulation fn time_travel_dst_survives_crashes_rogue_wipe_gfs_and_delta() {
            check(
                Config::cases(128).must_reach_points(<TimeTravelPoint as Point>::IDS),
                |tape: &Tape| run_time_travel_dst(tape, TimeTravelPlant::None),
            );
        }
    }

    blaze_sim::kind_test! {
        /// The oracle catches BOTH planted bugs (`SkipPreSuperblockSync` and `ReclaimReferencedBlock`).
        simulation fn the_oracle_catches_all_time_travel_plants() {
            controls(Config::cases(128), run_time_travel_dst);
        }
    }

    #[test]
    fn cow_kv_runs_unmodified_on_time_travel_volume_and_time_travels() {
        // Prove `TimeTravelVolume<D>` implements `BlockDriver` directly by stacking `CowKv` on top!
        let backing = SimBlockVol::<128, 32>::new();
        let mut ttv = TimeTravelVolume::format(backing, 32).expect("format time-travel volume");
        let vol_cap = BlockVol::<32>::grant_for_host();

        let mut kv = CowKv::format(vol_cap, &mut ttv).expect("format CowKv over TimeTravelVolume");
        kv.put(b"account:alice", b"balance=1000").expect("put alice");
        kv.put(b"account:bob", b"balance=500").expect("put bob");
        let _ = kv.commit(vol_cap, &mut ttv).expect("commit v1");

        // O(1) checkpoint before destructive mutation.
        let t1 = NANOS_PER_DAY;
        let snap1 = ttv
            .snapshot_control()
            .checkpoint(b"pre-migration", t1, NANOS_PER_HOUR)
            .expect("checkpoint v1");

        // Mutate & delete keys on live volume.
        kv.put(b"account:alice", b"balance=0").expect("wipe alice");
        kv.delete(b"account:bob").expect("delete bob");
        let _ = kv.commit(vol_cap, &mut ttv).expect("commit v2");

        // Live CowKv sees wiped state.
        assert_eq!(kv.get(&ttv, b"account:alice").expect("live alice").as_slice(), b"balance=0");
        assert_eq!(kv.get(&ttv, b"account:bob").err(), Some(StorageError::KeyNotFound));

        // Open ReadOnlySnapshot directly as a `BlockDriver` and boot `CowKv::recover` on it!
        {
            let ctrl = ttv.snapshot_control();
            let ro_view = ctrl.open_at(snap1).expect("open_at snap1");
            let hist_kv = CowKv::recover(&ro_view).expect("recover historical CowKv from snapshot");
            assert_eq!(
                hist_kv.get(&ro_view, b"account:alice").expect("hist alice").as_slice(),
                b"balance=1000"
            );
            assert_eq!(
                hist_kv.get(&ro_view, b"account:bob").expect("hist bob").as_slice(),
                b"balance=500"
            );
        }

        // Non-destructive O(1) restore brings live CowKv back to `snap1`!
        let _ = ttv.snapshot_control().restore(snap1, t1 + 1000).expect("restore snap1");
        let restored_kv = CowKv::recover(&ttv).expect("recover restored CowKv");
        assert_eq!(
            restored_kv.get(&ttv, b"account:alice").expect("restored alice").as_slice(),
            b"balance=1000"
        );
        assert_eq!(
            restored_kv.get(&ttv, b"account:bob").expect("restored bob").as_slice(),
            b"balance=500"
        );
        verify_exact_bitmap_accounting(&ttv).expect("exact bitmap accounting");
    }

    #[test]
    fn sparse_8gib_radix128_and_block_io_driver_bridge() {
        // Prove NO 512-block cap: address full 3-level 8 GiB logical space (`2_097_152` blocks)
        // over `BlockIoDriver<SimBlockIo>` (real `bstd::block::BlockIo` 512B-sector bridge!).
        let sim_io = SimBlockIo::new_4k(Blocks(128), 777, System).expect("sim_io");
        let drv = BlockIoDriver::from_ext(sim_io);
        let mut ttv = TimeTravelVolume::format(drv, MAX_LOGICAL_BLOCKS).expect("format 8 GiB logical");
        assert_eq!(ttv.logical_blocks(), MAX_LOGICAL_BLOCKS);
        assert_eq!(ttv.capacity_blocks(), MAX_LOGICAL_BLOCKS);

        let far_lbas = [Lba(0), Lba(127), Lba(128), Lba(16_384), Lba(MAX_LOGICAL_BLOCKS - 1)];
        for (i, &lba) in far_lbas.iter().enumerate() {
            let blk = make_pattern_block(100 + u64::try_from(i).unwrap_or(0), lba.as_u64());
            ttv.write_block(lba, &blk).expect("write far lba");
        }
        let txg_after_initial = ttv.txg();

        // Write ONLY one block at LBA 16_384 and export incremental delta `(txg_after_initial, now]`.
        let updated = make_pattern_block(999, 16_384);
        ttv.write_block(Lba(16_384), &updated).expect("update single far lba");

        let mut delta = VecDeltaSink(Vec::new());
        let summary = ttv
            .export_delta(txg_after_initial, ttv.txg(), &mut delta)
            .expect("incremental delta");
        assert_eq!(summary.blocks_exported, 1, "delta must export ONLY the 1 changed block");
        assert!(
            summary.subtrees_skipped > 0,
            "O(changed blocks) delta walk must skip unchanged Radix-128 subtrees"
        );

        // Verify full delta stream replay onto a fresh 8 GiB sparse replica over `BlockIoDriver`.
        let mut full_delta = VecDeltaSink(Vec::new());
        let full_sum = ttv.export_delta(0, ttv.txg(), &mut full_delta).expect("full delta");
        assert_eq!(full_sum.blocks_exported, 5);

        let rep_io = SimBlockIo::new_4k(Blocks(128), 888, System).expect("rep_io");
        let rep_drv = BlockIoDriver::from_ext(rep_io);
        let mut replica =
            TimeTravelVolume::format(rep_drv, MAX_LOGICAL_BLOCKS).expect("format replica");
        let apply_rep = replica.apply_delta(&full_delta.0).expect("apply full delta");
        assert_eq!(apply_rep.blocks_applied, 5);

        // Tampering with 1 byte of the delta stream MUST be refused with CorruptDelta!
        let mut bad_stream = full_delta.0.clone();
        bad_stream[DELTA_HEADER_BYTES_FOR_TEST] ^= 0xFF;
        assert!(matches!(
            replica.apply_delta(&bad_stream),
            Err(TimeTravelError::CorruptDelta { .. })
        ));

        let mut got = Block4K::ZERO;
        for &lba in &far_lbas {
            let mut expected = Block4K::ZERO;
            ttv.read_logical(lba, &mut expected).expect("src read");
            replica.read_logical(lba, &mut got).expect("replica read");
            assert!(got == expected, "replica LBA {} diverged from source", lba.as_u64());
        }

        // Unwritten sparse hole reads as zero in O(1).
        replica.read_logical(Lba(1_000_000), &mut got).expect("sparse read");
        assert!(got == Block4K::ZERO, "sparse hole must read as all zeros");

        // Stale / replayed delta streams (incremental or full-replace) MUST be rejected loudly!
        assert!(matches!(
            replica.apply_delta(&delta.0),
            Err(TimeTravelError::InvalidArg { code: 13 })
        ));
        assert!(matches!(
            replica.apply_delta(&full_delta.0),
            Err(TimeTravelError::InvalidArg { code: 13 })
        ));

        // Prove post-restore delta clears stale blocks written AFTER the restore snapshot!
        let pre_extra_snap = ttv.checkpoint(b"8gib-snap", NANOS_PER_DAY, 0).expect("snap");
        let txg_before_extra = ttv.txg();
        let extra_lba = Lba(500_000);
        let extra_blk = make_pattern_block(7777, extra_lba.as_u64());
        ttv.write_block(extra_lba, &extra_blk).expect("write extra block");

        // Sync replica up to include `extra_lba`.
        let mut inc_delta = VecDeltaSink(Vec::new());
        let _ = ttv
            .export_delta(full_sum.to_txg, ttv.txg(), &mut inc_delta)
            .expect("export inc with extra");
        let _ = replica.apply_delta(&inc_delta.0).expect("apply inc with extra");
        replica.read_logical(extra_lba, &mut got).expect("read extra on replica");
        assert!(got == extra_blk, "replica must have extra block before restore");

        // Now restore source back to `pre_extra_snap`, export post-restore delta, and apply onto
        // the already-populated replica: `extra_lba` MUST revert to zero!
        let _ = ttv.restore(pre_extra_snap, NANOS_PER_DAY + 1000).expect("restore");
        let mut post_restore_delta = VecDeltaSink(Vec::new());
        let _ = ttv
            .export_delta(txg_before_extra, ttv.txg(), &mut post_restore_delta)
            .expect("export post-restore delta");
        let _ = replica.apply_delta(&post_restore_delta.0).expect("apply post-restore delta");
        replica.read_logical(extra_lba, &mut got).expect("read extra after restore delta");
        assert!(got == Block4K::ZERO, "stale post-restore block must be zeroed on replica");

        // Verify ReadOnlySnapshot refuses writes and trims with StorageError::ReadOnly.
        let mut ro = ttv.open_at(pre_extra_snap).expect("open_at");
        let mut write_batch = super::super::IoBatch::<1>::new();
        write_batch.writer().push_write(Lba(0), 0).expect("push");
        let mut slots = [Block4K::ZERO; 1];
        let vcap = BlockVol::<1>::grant_for_host();
        assert!(matches!(
            ro.execute_batch(vcap.submit_batch(&write_batch), &mut slots),
            Err(StorageError::ReadOnly)
        ));
        assert_eq!(ro.execute_trim(vcap.trim(Lba(0), 1)), Err(StorageError::ReadOnly));

        verify_exact_bitmap_accounting(&ttv).expect("exact bitmap accounting src");
        verify_exact_bitmap_accounting(&replica).expect("exact bitmap accounting replica");
    }

    const DELTA_HEADER_BYTES_FOR_TEST: usize = 48;

    #[test]
    fn gfs_retention_tiers_and_worm_host_admin_separation() {
        let sim = SimBlockVol::<128, 32>::new();
        let mut vol = TimeTravelVolume::format(sim, 8).expect("format");
        let grant = HostAdminGrant::grant_for_host();

        // Host configures 1-day WORM retention floor and 1-hour auto-checkpoint interval.
        {
            let mut admin = vol.host_admin(grant);
            admin.set_retention_floor_ns(NANOS_PER_DAY).expect("set floor");
            admin.set_auto_checkpoint_interval_ns(NANOS_PER_HOUR).expect("set auto interval");
        }

        // Write blocks and take 6 snapshots spanning several hours and days.
        let base_t = NANOS_PER_WEEK * 2;
        let timestamps = [
            base_t,
            base_t + 10 * 60 * 1_000_000_000, // +10 min (same hour bucket as 0)
            base_t + NANOS_PER_HOUR,           // +1 hour
            base_t + NANOS_PER_HOUR * 2,       // +2 hours
            base_t + NANOS_PER_DAY,            // +1 day
            base_t + NANOS_PER_DAY + NANOS_PER_HOUR, // +1 day 1 hour
        ];
        let mut ids = Vec::new();
        for (idx, &ts) in timestamps.iter().enumerate() {
            let blk = make_pattern_block(500 + u64::try_from(idx).unwrap_or(0), 0);
            vol.writer().write_block(Lba(0), &blk).expect("write");
            let id = vol.snapshot_control().checkpoint(b"gfs", ts, 0).expect("ckpt");
            ids.push(id);
        }

        // At `base_t + NANOS_PER_DAY + NANOS_PER_HOUR`, the newest snapshots are STILL WORM-locked!
        let mid_now = base_t + NANOS_PER_DAY + NANOS_PER_HOUR;
        let strict_wipe = RetentionPolicy {
            keep_all_for_ns: 0,
            keep_hourly_for_ns: 0,
            keep_daily_for_ns: 0,
            keep_weekly_for_ns: 0,
            max_snapshots: 0,
        };
        assert!(matches!(
            vol.snapshot_control().prune(strict_wipe, mid_now),
            Err(TimeTravelError::RetentionLocked { .. })
        ));
        // `delete_snapshot` on a locked snapshot also refuses with RetentionLocked.
        let newest_id = *ids.last().expect("newest");
        assert!(matches!(
            vol.snapshot_control().delete_snapshot(newest_id, mid_now),
            Err(TimeTravelError::RetentionLocked { .. })
        ));

        // Safe `prune_unlocked` skips locked snapshots and only prunes expired unlocked ones.
        let live_before_prune = vol.live_physical_blocks();
        let safe_rep = vol
            .snapshot_control()
            .prune_unlocked(strict_wipe, mid_now)
            .expect("prune_unlocked");
        assert!(safe_rep.skipped_locked > 0, "locked snapshots must be skipped, never deleted");

        // Test real GFS exponential bucket selection once WORM locks expire:
        // Create 4 unlocked snapshots: two in hour 0, one in hour 1, one in day 1.
        let gfs_base = mid_now + NANOS_PER_DAY * 3;
        vol.host_admin(grant).set_retention_floor_ns(0).expect("clear floor for GFS bucket test");
        let _ = vol.snapshot_control().prune(strict_wipe, gfs_base).expect("clear prior snaps");
        assert_eq!(vol.list_snapshots().len(), 0);

        let gfs_ts = [
            gfs_base,
            gfs_base + 5 * 60 * 1_000_000_000, // same hour bucket as 0 (should win hour 0!)
            gfs_base + NANOS_PER_HOUR,         // hour 1 (should win hour 1!)
            gfs_base + NANOS_PER_DAY,          // day 1 (newest, within keep_all!)
        ];
        let mut gfs_ids = Vec::new();
        for (i, &ts) in gfs_ts.iter().enumerate() {
            let blk = make_pattern_block(900 + u64::try_from(i).unwrap_or(0), 1);
            vol.writer().write_block(Lba(1), &blk).expect("write gfs");
            gfs_ids.push(vol.snapshot_control().checkpoint(b"bucket", ts, 0).expect("gfs ckpt"));
        }
        let gfs_now = gfs_base + NANOS_PER_DAY + 60 * 1_000_000_000;
        let tiered_policy = RetentionPolicy {
            keep_all_for_ns: NANOS_PER_HOUR / 2,
            keep_hourly_for_ns: NANOS_PER_DAY * 2,
            keep_daily_for_ns: NANOS_PER_WEEK,
            keep_weekly_for_ns: NANOS_PER_WEEK * 4,
            max_snapshots: 8,
        };
        let tier_rep = vol.snapshot_control().prune(tiered_policy, gfs_now).expect("tiered GFS prune");
        // Snapshot 0 (older duplicate in hour 0) must be pruned while 1, 2, 3 survive!
        assert_eq!(tier_rep.snapshots_deleted, 1);
        let surviving_ids: Vec<SnapId> = vol.list_snapshots().iter().map(|s| s.id).collect();
        assert_eq!(surviving_ids, std::vec![gfs_ids[1], gfs_ids[2], gfs_ids[3]]);

        // Host admin can trigger auto-checkpoint.
        let later = gfs_now + NANOS_PER_DAY * 2;
        let auto_snap = vol
            .host_admin(grant)
            .maybe_auto_checkpoint(later)
            .expect("auto checkpoint");
        assert!(auto_snap.is_some());

        // Pruning everything reclaims all historical blocks cleanly.
        let far_future = later + NANOS_PER_DAY * 10;
        let final_rep = vol
            .snapshot_control()
            .prune(strict_wipe, far_future)
            .expect("prune expired unlocked snapshots");
        assert!(final_rep.snapshots_deleted > 0);
        assert_eq!(vol.list_snapshots().len(), 0);
        assert!(
            vol.live_physical_blocks() <= live_before_prune,
            "pruning all snapshots must reclaim historical physical blocks"
        );
        verify_exact_bitmap_accounting(&vol).expect("exact bitmap accounting after full prune");

        let _ = (BLOCK_SIZE, MAX_BITMAP_PAGES);
    }
}
