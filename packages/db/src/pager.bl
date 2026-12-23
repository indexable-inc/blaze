//! Power-loss-safe Copy-on-Write (CoW) 4 KiB block pager directly over [`bstd::storage::BlockDriver`].
//!
//! - **Dual-slot alternating superblocks** at LBA 0 and LBA 1 (`slot = txg & 1`), magic
//!   `BZDB02\0\0`, self-identifying LBA, full 32-byte BLAKE3 header digest, and end-of-page
//!   trailer mirror (`20BDZB\0\0` + `txg` + 28-byte digest prefix) catching 1..=4095 byte tears.
//! - **Copy-on-Write allocation & 2-phase atomic commit**: pages live in the committed superblock
//!   are never overwritten in place; retired pages are freed only in the new bitmap and trimmed
//!   after the alternating superblock is durable (`sync()` before superblock flip, `sync()` after).
//! - **Bounded clock page cache**: single-owner `&mut` actor-native cache (zero `Arc<Mutex>`).
//! - **Adapters**:
//!   - [`DriverRef`]: borrows `&mut D` as a `BlockDriver` for reopen tests.
//!   - [`BlockIoDriver`] (canonical from [`bstd::storage`]): adapts any [`bstd::block::BlockIo`]
//!     (`MappedFileIo`, `DirectIo`, `SimBlockIo`) into a [`BlockDriver`].
//!   - [`TimeTravelVolume`] / [`ReadOnlySnapshot`] / [`SnapId`] (canonical from [`bstd::storage`]):
//!     power-loss-safe CoW snapshot block driver unlocking read-only SQL time-travel queries at
//!     any historical committed snapshot.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_int::Int;
use blaze_own::{Alloc, Erased, cap::{SmallVec, Vec}};
use blaze_own::planted::{NoPlant, Planted, Plants};
use bstd::digest::Blake3;
use bstd::storage::{
    BLOCK_SIZE, BatchDone, Block4K, BlockBatchReq, BlockDriver, BlockSyncReq, BlockTrimReq,
    BlockVol, IoBatch, Lba, StorageError,
};
pub use bstd::storage::{BlockIoDriver, ReadOnlySnapshot, SnapId, TimeTravelVolume};

use crate::error::DbError;

/// Superblock header magic (`"BZDB02\0\0"`).
pub const SUPERBLOCK_MAGIC: [u8; 8] = *b"BZDB02\0\0";

/// Superblock end-of-page trailer magic (`"20BDZB\0\0"`).
const SUPERBLOCK_TRAILER_MAGIC: [u8; 8] = *b"20BDZB\0\0";

/// Superblock format version.
pub const SUPERBLOCK_VERSION: u64 = 2;

/// Free-bitmap page header magic (`"BZBM02\0\0"`).
const BITMAP_MAGIC: [u8; 8] = *b"BZBM02\0\0";

/// Free-bitmap page end-of-page trailer magic (`"20MBZB\0\0"`).
const BITMAP_TRAILER_MAGIC: [u8; 8] = *b"20MBZB\0\0";

/// Minimum 4 KiB blocks required on a volume (2 superblocks + bitmap + catalog + data/index).
pub const MIN_VOLUME_BLOCKS: u64 = 8;

/// Usable bitmap bytes per 4 KiB bitmap page (`32..4080` = 4048 bytes = 32,384 blocks).
const BITMAP_HEADER_LEN: usize = 32;
const BITMAP_TRAILER_LEN: usize = 16;
pub(crate) const BITMAP_DATA_BYTES: usize = BLOCK_SIZE - BITMAP_HEADER_LEN - BITMAP_TRAILER_LEN;

/// Maximum blocks addressable by one 4 KiB bitmap page (`32,384` blocks = ~129.5 MiB).
pub const MAX_BITMAP_BLOCKS: u64 = 32_384;

// Each active PBA maps directly to a dirty_pages index or one of these states.
// Even a full single-bitmap volume leaves the top three u16 values unused.
const TX_UNUSED: u16 = u16::MAX;
const TX_RESERVED: u16 = u16::MAX - 1;
const TX_RETIRED: u16 = u16::MAX - 2;

/// Default bounded clock page cache slots (64 pages = 256 KiB).
pub const DEFAULT_CACHE_SLOTS: usize = 64;

/// Maximum dirty pages submitted per hardware IO batch.
const COMMIT_BATCH_CAP: usize = 16;

const SB_HASH_DOMAIN: &[u8; 32] = b"blaze-db.superblock.v2\0\0\0\0\0\0\0\0\0\0";
const BM_HASH_DOMAIN: &[u8; 32] = b"blaze-db.free_bitmap.v2\0\0\0\0\0\0\0\0\0";

/// Planted-bug seam for Rule-43 negative controls proving our crash DST catches durability bugs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PagerPlant {
    /// Production behavior: strict `sync()` durability barrier before alternating superblock write.
    None,
    /// Unit-test control that allows the superblock to reach storage before its data.
    /// Production commits always execute the barrier.
    SkipPreSuperblockSync,
}

impl Plants for PagerPlant {}

/// The parent covers the full reference with its own checksum. An aborted publication can
/// leave a different image at the same PBA and successor txg, so bind its BLAKE3 tag too.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PageRef {
    pub pba: u64,
    pub txg: u64,
    pub tag: u64,
}

impl PageRef {
    pub const EMPTY: Self = Self { pba: 0, txg: 0, tag: 0 };
    pub const LEN: usize = 24;

    #[must_use]
    pub fn to_le_bytes(self) -> [u8; Self::LEN] {
        let mut bytes = [0; Self::LEN];
        write_u64_le(&mut bytes, 0, self.pba);
        write_u64_le(&mut bytes, 8, self.txg);
        write_u64_le(&mut bytes, 16, self.tag);
        bytes
    }

    /// Decode the first reference in a stream. Only an all-zero reference denotes absence.
    pub fn decode(bytes: &[u8]) -> Result<Self, DbError> {
        if bytes.len() < Self::LEN {
            return Err(DbError::CorruptPage { page: 0, reason: "truncated page reference" });
        }
        let reference = Self {
            pba: read_u64_le(bytes, 0),
            txg: read_u64_le(bytes, 8),
            tag: read_u64_le(bytes, 16),
        };
        if reference != Self::EMPTY && (reference.pba < 2 || reference.txg == 0) {
            return Err(DbError::CorruptPage {
                page: reference.pba,
                reason: "invalid page reference",
            });
        }
        Ok(reference)
    }

    /// All v2 pages share this header. The kind-specific decoder must also recompute the tag.
    fn verify_header(self, block: &Block4K) -> Result<(), DbError> {
        let raw = block.as_bytes();
        let page = self.pba;
        if page < 2 || read_u64_le(raw, 8) != page {
            return Err(DbError::CorruptPage { page, reason: "misdirected page LBA" });
        }
        let actual = read_u64_le(raw, 16);
        if actual != self.txg {
            return Err(DbError::CorruptGeneration { page, expected: self.txg, actual });
        }
        if read_u64_le(raw, 24) != self.tag {
            return Err(DbError::CorruptPage { page, reason: "parent BLAKE3 tag mismatch" });
        }
        Ok(())
    }
}

struct CompleteFrame<'a> {
    lba: u64,
    txg: u64,
    block: &'a Block4K,
}

#[must_use]
struct VerifiedSuperblock(Superblock);

/// Superblock metadata. Public fields alone do not certify a persisted image.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Superblock {
    pub version: u64,
    pub txg: u64,
    pub catalog_root_pba: PageRef,
    pub free_bitmap_pba: PageRef,
    pub next_page: u64,
    pub schema_hash: [u8; 32],
    pub page_count: u64,
}

impl Superblock {
    /// Encodes this superblock for its ping-pong LBA slot (`txg & 1`) with full BLAKE3 + trailer.
    #[must_use]
    pub fn encode(&self) -> Block4K {
        let mut block = Block4K::ZERO;
        let raw = block.as_bytes_mut();
        let lba_self = self.txg & 1;

        copy_into(raw, 0, &SUPERBLOCK_MAGIC);
        write_u64_le(raw, 8, self.version);
        write_u64_le(raw, 16, self.txg);
        copy_into(raw, 24, &self.catalog_root_pba.to_le_bytes());
        copy_into(raw, 48, &self.free_bitmap_pba.to_le_bytes());
        write_u64_le(raw, 72, self.next_page);
        copy_into(raw, 80, &self.schema_hash);
        write_u64_le(raw, 112, self.page_count);
        write_u64_le(raw, 120, lba_self);

        let digest = superblock_digest(raw.get(0..128).unwrap_or(&[]));
        copy_into(raw, 128, &digest);

        // End-of-page trailer (bytes 4052..4096) for tear detection across byte 4095.
        copy_into(raw, 4052, &SUPERBLOCK_TRAILER_MAGIC);
        write_u64_le(raw, 4060, self.txg);
        copy_into(raw, 4068, digest.get(0..28).unwrap_or(&[]));
        block
    }

    /// Verifies and decodes a superblock read from `expected_lba` (`0` or `1`).
    pub fn verify_and_decode(expected_lba: u64, block: &Block4K) -> Result<Self, DbError> {
        Ok(CompleteFrame::read(expected_lba, block)?.verify()?.0)
    }
}

impl<'a> CompleteFrame<'a> {
    // Only an incomplete frame can be dropped as a torn write during slot selection.
    fn read(expected_lba: u64, block: &'a Block4K) -> Result<Self, DbError> {
        let raw = block.as_bytes();
        let txg = read_u64_le(raw, 16);
        let trailer_txg = read_u64_le(raw, 4060);
        if txg != trailer_txg {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "torn superblock txg",
            });
        }

        let stored_digest = raw.get(128..160).unwrap_or(&[]);
        let trailer_digest = raw.get(4068..4096).unwrap_or(&[]);
        if stored_digest.get(0..28) != Some(trailer_digest) {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "torn superblock digest mirror",
            });
        }
        // Slot zero starts blank. Its first prefix write may stop before
        // reaching the generation, leaving both mirrors entirely zero.
        if txg == 0 && raw.get(16..).is_some_and(|tail| tail.iter().all(|&byte| byte == 0)) {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "unwritten superblock frame",
            });
        }
        Ok(Self { lba: expected_lba, txg, block })
    }

    fn verify(self) -> Result<VerifiedSuperblock, DbError> {
        let Self { lba: expected_lba, txg, block } = self;
        let raw = block.as_bytes();
        // Matching mirrors alone cannot authenticate the header. A bad
        // checksum here must stop recovery even if the other slot is valid.
        let prefix = raw.get(..128).ok_or(DbError::CorruptSuperblock {
            lba: expected_lba,
            reason: "truncated superblock header",
        })?;
        if raw.get(128..160) != Some(superblock_digest(prefix).as_slice()) {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "superblock BLAKE3 checksum mismatch",
            });
        }
        if raw.get(..8) != Some(SUPERBLOCK_MAGIC.as_slice()) {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "invalid superblock magic",
            });
        }
        if raw.get(4052..4060) != Some(SUPERBLOCK_TRAILER_MAGIC.as_slice()) {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "invalid superblock trailer magic",
            });
        }
        // The v2 digest ends before this reserved gap. Encoders always zero it.
        if !raw.get(160..4052).is_some_and(|gap| gap.iter().all(|&byte| byte == 0)) {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "nonzero superblock padding",
            });
        }
        let version = read_u64_le(raw, 8);
        if version != SUPERBLOCK_VERSION {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "unsupported superblock version",
            });
        }
        let lba_self = read_u64_le(raw, 120);
        if txg == 0 || lba_self != expected_lba || (txg & 1) != expected_lba {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "zero txg or misdirected superblock LBA slot",
            });
        }

        let catalog_root_pba = PageRef::decode(raw.get(24..48).unwrap_or(&[]))?;
        let free_bitmap_pba = PageRef::decode(raw.get(48..72).unwrap_or(&[]))?;
        let next_page = read_u64_le(raw, 72);
        let page_count = read_u64_le(raw, 112);
        let mut schema_hash = [0u8; 32];
        if let Some(src) = raw.get(80..112) {
            schema_hash.copy_from_slice(src);
        }

        if !(MIN_VOLUME_BLOCKS..=MAX_BITMAP_BLOCKS).contains(&page_count)
            || next_page > page_count
            || free_bitmap_pba.txg != txg
            || free_bitmap_pba.pba >= next_page
        {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "invalid volume bounds or bitmap location",
            });
        }
        if catalog_root_pba.txg > txg
            || catalog_root_pba.pba >= next_page
            || catalog_root_pba.pba == free_bitmap_pba.pba
        {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "catalog_root_pba out of range",
            });
        }

        Ok(VerifiedSuperblock(Superblock {
            version,
            txg,
            catalog_root_pba,
            free_bitmap_pba,
            next_page,
            schema_hash,
            page_count,
        }))
    }
}

fn superblock_digest(prefix: &[u8]) -> [u8; 32] {
    let mut hasher = Blake3::new();
    hasher.update(SB_HASH_DOMAIN);
    hasher.update(prefix);
    hasher.finalize()
}

fn bitmap_tag(header_prefix: &[u8], body: &[u8]) -> u64 {
    let mut hasher = Blake3::new();
    hasher.update(BM_HASH_DOMAIN);
    hasher.update(header_prefix);
    hasher.update(body);
    let digest = hasher.finalize();
    read_u64_le(&digest, 0)
}

fn encode_bitmap_page(pba: u64, txg: u64, bits: &[u8]) -> (PageRef, Block4K) {
    let mut block = Block4K::ZERO;
    let raw = block.as_bytes_mut();
    copy_into(raw, 0, &BITMAP_MAGIC);
    write_u64_le(raw, 8, pba);
    write_u64_le(raw, 16, txg);
    let copy_len = bits.len().min(BITMAP_DATA_BYTES);
    if let (Some(dst), Some(src)) =
        (raw.get_mut(BITMAP_HEADER_LEN..BITMAP_HEADER_LEN + copy_len), bits.get(..copy_len))
    {
        dst.copy_from_slice(src);
    }
    let tag = bitmap_tag(
        raw.get(0..24).unwrap_or(&[]),
        raw.get(BITMAP_HEADER_LEN..BITMAP_HEADER_LEN + BITMAP_DATA_BYTES).unwrap_or(&[]),
    );
    write_u64_le(raw, 24, tag);
    copy_into(raw, 4080, &BITMAP_TRAILER_MAGIC);
    write_u64_le(raw, 4088, tag);
    (PageRef { pba, txg, tag }, block)
}

fn decode_bitmap_page(expected: PageRef, block: &Block4K) -> Result<&[u8], DbError> {
    expected.verify_header(block)?;
    let expected_pba = expected.pba;
    let raw = block.as_bytes();
    if raw.get(0..8).unwrap_or(&[]) != BITMAP_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "invalid bitmap magic" });
    }
    if raw.get(4080..4088).unwrap_or(&[]) != BITMAP_TRAILER_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "torn bitmap trailer" });
    }
    let stored_tag = read_u64_le(raw, 24);
    let trailer_tag = read_u64_le(raw, 4088);
    if stored_tag != trailer_tag {
        return Err(DbError::CorruptPage {
            page: expected_pba,
            reason: "torn bitmap checksum mirror",
        });
    }
    let actual_tag = bitmap_tag(
        raw.get(0..24).unwrap_or(&[]),
        raw.get(BITMAP_HEADER_LEN..BITMAP_HEADER_LEN + BITMAP_DATA_BYTES).unwrap_or(&[]),
    );
    if stored_tag != actual_tag {
        return Err(DbError::CorruptPage {
            page: expected_pba,
            reason: "bitmap BLAKE3 checksum mismatch",
        });
    }
    raw.get(BITMAP_HEADER_LEN..BITMAP_HEADER_LEN + BITMAP_DATA_BYTES)
        .ok_or(DbError::CorruptPage { page: expected_pba, reason: "truncated bitmap" })
}

/// Only bitmap and data pages (2..MAX_BITMAP_BLOCKS) enter the cache.
/// Zero is vacant. The high bit gives a resident page a second chance.
#[derive(Clone)]
struct CacheSlot(u16);

const _: () = assert!(MAX_BITMAP_BLOCKS <= 1 << 15);
const _: () = assert!(core::mem::size_of::<CacheSlot>() == 2);

impl CacheSlot {
    const EMPTY: Self = Self(0);
    const REFERENCED: u16 = 1 << 15;

    fn matches(&self, pba: u64) -> bool {
        self.0 != 0 && u64::from(self.0 & !Self::REFERENCED) == pba
    }
}

/// Single-owner bounded clock-replacement page cache (zero `Arc<Mutex>`).
struct ClockCache {
    hand: usize,
    hits: u64,
    misses: u64,
    // Fixed, equal lengths. Interleaving metadata with 4 KiB-aligned images
    // would double their stride and touch a different page for every probe.
    slots: SmallVec<CacheSlot>,
    blocks: SmallVec<Block4K>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ClockCache>() == 48);

impl ClockCache {
    fn new(capacity: usize) -> Result<Self, DbError> using alloc: Alloc<'_> {
        // The cache cannot contain more distinct pages than the volume bitmap.
        let max_pages = usize::try_from(MAX_BITMAP_BLOCKS)?;
        let cap = capacity.clamp(1, max_pages);
        let mut slots = SmallVec::try_from_elem(CacheSlot::EMPTY, cap)?;
        let blocks = match SmallVec::try_from_elem(Block4K::ZERO, cap) {
            Ok(blocks) => blocks,
            Err(err) => {
                slots.clear_and_free();
                return Err(err.into());
            }
        };
        Ok(Self { slots, blocks, hand: 0, hits: 0, misses: 0 })
    }

    fn get(&mut self, pba: u64) -> Option<Block4K> {
        for (slot, block) in self.slots.iter_mut().zip(self.blocks.iter()) {
            if slot.matches(pba) {
                slot.0 |= CacheSlot::REFERENCED;
                self.hits = self.hits.saturating_add(1);
                return Some(*block);
            }
        }
        self.misses = self.misses.saturating_add(1);
        None
    }

    fn insert(&mut self, pba: u64, block: Block4K) {
        for (slot, image) in self.slots.iter_mut().zip(self.blocks.iter_mut()) {
            if slot.matches(pba) {
                *image = block;
                slot.0 |= CacheSlot::REFERENCED;
                return;
            }
        }
        let len = self.slots.len();
        if len == 0 {
            return;
        }
        loop {
            let idx = self.hand % len;
            self.hand = (idx + 1) % len;
            let Some(slot) = self.slots.get_mut(idx) else {
                return;
            };
            if slot.0 & CacheSlot::REFERENCED == 0 {
                let Some(image) = self.blocks.get_mut(idx) else {
                    return;
                };
                *image = block;
                // Every insertion uses a validated PBA below MAX_BITMAP_BLOCKS.
                slot.0 = pba.truncate_to::<u16>() | CacheSlot::REFERENCED;
                return;
            }
            slot.0 &= !CacheSlot::REFERENCED;
        }
    }

    fn invalidate(&mut self, pba: u64) {
        for slot in self.slots.as_mut_slice() {
            if slot.matches(pba) {
                *slot = CacheSlot::EMPTY;
                return;
            }
        }
    }
}

/// Phase of the step-by-step 2-phase atomic CoW commit state machine (exposed for crash DST).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PagerCommitPhase {
    /// Phase 1: write all dirty CoW data/index/catalog/bitmap pages to volatile device cache.
    WriteDataPages,
    /// Phase 2: strict durability barrier `sync()` before superblock flip.
    SyncDataBarrier,
    /// Phase 3: write alternating superblock at `Lba(new_txg & 1)`.
    WriteSuperblock,
    /// Phase 4: strict durability barrier `sync()` making the new superblock durable.
    SyncSuperblock,
    /// Phase 5: reclaim superseded pages after installing the durable generation.
    TrimRetired,
    /// Commit completed cleanly.
    Done,
}

// Driver contract: successful sync makes every prior completed write durable.
// Before that barrier a crash may persist any subset in any order, including
// torn writes. Only this module submits batches. Each non-copy receipt owns
// the exact candidate header authorized by the preceding operation.
mod durability {
    use super::{
        Allocator, Block4K, BlockDriver, BlockVol, COMMIT_BATCH_CAP, DbError, Int, IoBatch,
        Lba, MAX_BITMAP_BLOCKS, PagerPlant, Planted, PreparedPagerCommit, StorageError, Superblock,
    };

    #[must_use]
    pub(super) struct WrittenDataPages(Superblock);
    #[must_use]
    pub(super) struct SyncedDataPages(Superblock);
    #[must_use]
    pub(super) struct WrittenSuperblock(Superblock);
    #[must_use]
    pub(super) struct CommittedGeneration(Superblock);

    pub(super) fn initialize(
        driver: &mut impl BlockDriver,
        bitmap: Block4K,
        initial: Superblock,
        count: &mut u64,
    ) -> Result<WrittenDataPages, DbError> {
        write_commit_pages::<2>(driver, &[(2, bitmap), (0, Block4K::ZERO)], count)?;
        Ok(WrittenDataPages(initial))
    }

    pub(super) fn write_data<A: Allocator>(
        driver: &mut impl BlockDriver,
        plan: &PreparedPagerCommit<A>,
        count: &mut u64,
    ) -> Result<WrittenDataPages, DbError> {
        write_commit_pages::<COMMIT_BATCH_CAP>(driver, plan.pages_to_write(), count)?;
        Ok(WrittenDataPages(plan.next_sb))
    }

    impl WrittenDataPages {
        pub(super) fn sync(
            self,
            driver: &mut impl BlockDriver,
            _plant: impl Planted<PagerPlant>,
        ) -> Result<SyncedDataPages, DbError> {
            #[cfg(test)]
            if _plant.has(PagerPlant::SkipPreSuperblockSync) {
                return Ok(SyncedDataPages(self.0));
            }
            driver.execute_sync(BlockVol::<MAX_BITMAP_BLOCKS>::grant_for_host().sync())?;
            Ok(SyncedDataPages(self.0))
        }
    }

    impl SyncedDataPages {
        pub(super) fn publish(
            self,
            driver: &mut impl BlockDriver,
            count: &mut u64,
        ) -> Result<WrittenSuperblock, DbError> {
            let sb = self.0;
            write_commit_pages::<1>(driver, &[(sb.txg & 1, sb.encode())], count)?;
            Ok(WrittenSuperblock(sb))
        }
    }

    impl WrittenSuperblock {
        pub(super) fn sync(
            self,
            driver: &mut impl BlockDriver,
        ) -> Result<CommittedGeneration, DbError> {
            driver.execute_sync(BlockVol::<MAX_BITMAP_BLOCKS>::grant_for_host().sync())?;
            Ok(CommittedGeneration(self.0))
        }
    }

    impl CommittedGeneration {
        pub(super) fn install(self) -> Superblock {
            self.0
        }
    }

    // Only the plan is consumed on failure. A fresh preparation always starts at the first
    // page, even if some batches already reached storage before a data write failed.
    fn write_commit_pages<const CAP: usize>(
        driver: &mut impl BlockDriver,
        pages: &[(u64, Block4K)],
        pages_written: &mut u64,
    ) -> Result<(), DbError> {
        let vol = BlockVol::<MAX_BITMAP_BLOCKS>::grant_for_host();
        for chunk in pages.chunks(CAP) {
            let mut slots = [Block4K::ZERO; CAP];
            let mut batch = IoBatch::<CAP>::new();
            {
                let mut writer = batch.writer();
                for (i, (slot, &(pba, blk))) in slots.iter_mut().zip(chunk).enumerate() {
                    *slot = blk;
                    let index = u16::try_from(i)?;
                    writer.push_write(Lba(pba), index).map_err(StorageError::from)?;
                }
            }
            let done = driver.execute_batch(vol.submit_batch(&batch), &mut slots)?;
            if usize::from(done.completed) != chunk.len() {
                return Err(DbError::ShortBatchWrite {
                    expected: chunk.len(),
                    completed: done.completed,
                });
            }
            *pages_written = pages_written.saturating_add(chunk.len().widen_to::<u64>());
        }
        Ok(())
    }
}

enum Publication {
    DirtyDataPages,
    Written(durability::WrittenDataPages),
    Synced(durability::SyncedDataPages),
    Published(durability::WrittenSuperblock),
    Installed,
}

/// In-flight prepared CoW commit for deterministic step-by-step crash injection in DST.
pub struct PreparedPagerCommit<A: Allocator> {
    next_sb: Superblock,
    alloc: A,
    next_bitmap: Vec<u8>,
    pages_to_write: Vec<(u64, Block4K)>,
    retired_to_trim: Vec<u64>,
    progress: Publication,
}

impl<A: Allocator> Drop for PreparedPagerCommit<A> {
    fn drop(&mut self) {
        let heap = Erased::new(&self.alloc);
        with (alloc = heap.handle()) {
            self.pages_to_write.clear_and_free();
            self.retired_to_trim.clear_and_free();
            self.next_bitmap.clear_and_free();
        }
    }
}

/// The pager owns the only commit plan. Frozen or published changes cannot be rolled back.
pub enum TxState<A: Allocator> {
    /// No transaction is open.
    Idle,
    /// Tentative pages can be changed or discarded.
    Active,
    /// A failed tree or catalog edit may have retired a still-referenced child.
    RollbackOnly(DbError),
    /// The frozen commit is being driven through its durability and reclamation phases.
    Publishing(PreparedPagerCommit<A>),
    /// The generation is durable and installed, but reclamation failed.
    Published { txg: u64 },
    /// Publication is uncertain or the committed catalog could not be restored.
    ReopenRequired,
}

impl<A: Allocator> TxState<A> {
    fn prepared_mut(&mut self) -> Result<&mut PreparedPagerCommit<A>, DbError> {
        match self {
            Self::Publishing(prepared) => Ok(prepared),
            Self::Active => Err(DbError::CommitNotPrepared),
            Self::RollbackOnly(err) => Err(*err),
            Self::Idle | Self::Published { .. } => Err(DbError::NoActiveTransaction),
            Self::ReopenRequired => Err(DbError::ReopenRequired),
        }
    }
}

impl<A: Allocator> PreparedPagerCommit<A> {
    /// Current commit phase awaiting execution.
    #[inline]
    #[must_use]
    pub const fn phase(&self) -> PagerCommitPhase {
        match &self.progress {
            Publication::DirtyDataPages => PagerCommitPhase::WriteDataPages,
            Publication::Written(_) => PagerCommitPhase::SyncDataBarrier,
            Publication::Synced(_) => PagerCommitPhase::WriteSuperblock,
            Publication::Published(_) => PagerCommitPhase::SyncSuperblock,
            Publication::Installed => PagerCommitPhase::TrimRetired,
        }
    }

    /// Pending dirty `(pba, Block4K)` pages scheduled for Phase 1.
    #[inline]
    #[must_use]
    pub fn pages_to_write(&self) -> &[(u64, Block4K)] {
        self.pages_to_write.as_slice()
    }

    /// Target superblock that will be published in Phase 3.
    #[inline]
    #[must_use]
    pub const fn next_superblock(&self) -> Superblock {
        self.next_sb
    }
}

/// Pager I/O counters for causal query/cache assertions (Rule 23).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PagerStats {
    pub disk_reads: u64,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub pages_written: u64,
    pub commits: u64,
    pub rollbacks: u64,
}

// Keep the driver outside this owner so into_driver can move it out normally.
struct PagerBuffers<A: Allocator + Copy> {
    alloc: A,
    committed_bitmap: Vec<u8>,
    working_bitmap: Vec<u8>,
    cache: ClockCache,
    dirty_pages: Vec<(u64, Block4K)>,
    tx_slots: Vec<u16>,
    tx_retired: Vec<u64>,
}

impl<A: Allocator + Copy> PagerBuffers<A> {
    fn new(alloc: A, cache_slots: usize, bitmap: &[u8]) -> Result<Self, DbError> {
        let heap = Erased::new(alloc);
        let cache = with (alloc = heap.handle()) { ClockCache::new(cache_slots)? };
        let mut buffers = Self {
            alloc,
            committed_bitmap: Vec::new(),
            working_bitmap: Vec::new(),
            cache,
            dirty_pages: Vec::new(),
            tx_slots: Vec::new(),
            tx_retired: Vec::new(),
        };
        with (alloc = heap.handle()) {
            buffers.committed_bitmap.try_extend_from_slice(bitmap)?;
            buffers.working_bitmap.try_extend_from_slice(bitmap)?;
        }
        Ok(buffers)
    }
}

impl<A: Allocator + Copy> Drop for PagerBuffers<A> {
    fn drop(&mut self) {
        let heap = Erased::new(self.alloc);
        with (alloc = heap.handle()) {
            self.tx_retired.clear_and_free();
            self.dirty_pages.clear_and_free();
            self.tx_slots.clear_and_free();
            self.working_bitmap.clear_and_free();
            self.committed_bitmap.clear_and_free();
            self.cache.slots.clear_and_free();
            self.cache.blocks.clear_and_free();
        }
    }
}

/// Single-owner Copy-on-Write 4 KiB block pager over `D: BlockDriver`.
pub struct Pager<D: BlockDriver, A: Allocator + Copy> {
    driver: D,
    buffers: PagerBuffers<A>,
    capacity: u64,
    read_only: bool,
    committed_sb: Superblock,
    tx_state: TxState<A>,
    tx_catalog_root: PageRef,
    tx_schema_hash: [u8; 32],
    tx_next_page: u64,
    tx_first_free: u64,
    disk_reads: u64,
    pages_written: u64,
    commits: u64,
    rollbacks: u64,
}

impl<D: BlockDriver, A: Allocator + Copy> Pager<D, A> {
    /// Formats a fresh volume with an initial empty catalog and superblock at `txg = 1`.
    pub fn format(driver: D, alloc: A) -> Result<Self, DbError> {
        Self::format_with_cache(driver, DEFAULT_CACHE_SLOTS, alloc)
    }

    /// Formats a fresh volume with a custom bounded clock cache slot count.
    pub fn format_with_cache(mut driver: D, cache_slots: usize, alloc: A) -> Result<Self, DbError> {
        let capacity = driver.capacity_blocks();
        if capacity < MIN_VOLUME_BLOCKS {
            return Err(DbError::VolumeTooSmall { capacity, min_blocks: MIN_VOLUME_BLOCKS });
        }
        let usable_cap = capacity.min(MAX_BITMAP_BLOCKS);
        let mut bitmap = [0u8; BITMAP_DATA_BYTES];
        // Reserve LBA 0 (SB A), LBA 1 (SB B), and LBA 2 (initial free bitmap).
        set_bitmap_bit(&mut bitmap, 0);
        set_bitmap_bit(&mut bitmap, 1);
        set_bitmap_bit(&mut bitmap, 2);

        let (free_bitmap_pba, bm_block) = encode_bitmap_page(2, 1, &bitmap);
        let initial_sb = Superblock {
            version: SUPERBLOCK_VERSION,
            txg: 1,
            catalog_root_pba: PageRef::EMPTY,
            free_bitmap_pba,
            next_page: 3,
            schema_hash: [0u8; 32],
            page_count: usable_cap,
        };

        let mut buffers = PagerBuffers::new(alloc, cache_slots, &bitmap)?;
        let mut pages_written = 0u64;
        let committed = durability::initialize(&mut driver, bm_block, initial_sb, &mut pages_written)?
            .sync(&mut driver, NoPlant)?
            .publish(&mut driver, &mut pages_written)?
            .sync(&mut driver)?;
        buffers.cache.insert(2, bm_block);

        Ok(Self {
            driver,
            buffers,
            capacity: usable_cap,
            read_only: false,
            committed_sb: committed.install(),
            tx_state: TxState::Idle,
            tx_catalog_root: initial_sb.catalog_root_pba,
            tx_schema_hash: initial_sb.schema_hash,
            tx_next_page: initial_sb.next_page,
            tx_first_free: 2,
            disk_reads: 0,
            pages_written,
            commits: 1,
            rollbacks: 0,
        })
    }

    /// Opens an existing volume by verifying both alternating superblocks (LBA 0 & LBA 1) and
    /// selecting the highest valid `txg`, then verifying its durable free-bitmap page.
    pub fn open(driver: D, read_only: bool, alloc: A) -> Result<Self, DbError> {
        Self::open_with_cache(driver, read_only, DEFAULT_CACHE_SLOTS, alloc)
    }

    /// Opens an existing volume with a custom bounded clock cache size.
    pub fn open_with_cache(
        mut driver: D,
        read_only: bool,
        cache_slots: usize,
        alloc: A,
    ) -> Result<Self, DbError> {
        let capacity = driver.capacity_blocks();
        if capacity < MIN_VOLUME_BLOCKS {
            return Err(DbError::VolumeTooSmall { capacity, min_blocks: MIN_VOLUME_BLOCKS });
        }
        let usable_cap = capacity.min(MAX_BITMAP_BLOCKS);
        // Flush any volatile device writes on writable reopen so recovery never adopts an
        // unsynced superblock from a prior failed sync that a later power loss could drop.
        if !read_only {
            let vol = BlockVol::<MAX_BITMAP_BLOCKS>::grant_for_host();
            driver.execute_sync(vol.sync())?;
        }

        let mut sb0_blk = Block4K::ZERO;
        let mut sb1_blk = Block4K::ZERO;
        // A failed read may hide the newest generation. Only a successfully read,
        // structurally invalid slot can be discarded as torn.
        driver.read_block(Lba(0), &mut sb0_blk)?;
        driver.read_block(Lba(1), &mut sb1_blk)?;
        // Never roll back to an older database on a complete but invalid commit.
        // Its predecessor's live pages may already have been trimmed or reused.
        let sb0 = CompleteFrame::read(0, &sb0_blk);
        let sb1 = CompleteFrame::read(1, &sb1_blk);

        let (VerifiedSuperblock(chosen), retired_bitmap) = match (sb0, sb1) {
            (Ok(first), Ok(second)) => {
                let a = first.verify()?;
                let b = second.verify()?;
                // Every publication replaces the older slot with the immediate
                // successor. A wider gap indicates a stale or misplaced frame.
                let (older, selected) = if a.0.txg < b.0.txg { (a.0, b) } else { (b.0, a) };
                let newer = selected.0;
                if newer.txg - older.txg != 1 {
                    return Err(DbError::CorruptSuperblock {
                        lba: newer.txg & 1,
                        reason: "nonconsecutive superblock generations",
                    });
                }
                // Neither the recorded volume nor the allocation high-water
                // mark can shrink across a CoW publication.
                if newer.page_count < older.page_count || newer.next_page < older.next_page {
                    return Err(DbError::CorruptSuperblock {
                        lba: newer.txg & 1,
                        reason: "regressing volume bounds",
                    });
                }
                (selected, Some(older.free_bitmap_pba.pba))
            }
            (Ok(frame), Err(_)) | (Err(_), Ok(frame)) => (frame.verify()?, None),
            (Err(err_a), Err(_)) => return Err(err_a),
        };

        if chosen.page_count > usable_cap {
            return Err(DbError::PageOutOfRange { page: chosen.page_count, capacity: usable_cap });
        }

        let mut bm_blk = Block4K::ZERO;
        driver.read_block(Lba(chosen.free_bitmap_pba.pba), &mut bm_blk)?;
        let committed_bitmap = decode_bitmap_page(chosen.free_bitmap_pba, &bm_blk)?;
        // The previous bitmap stays pinned until publication and is then
        // trimmed. No allocation in this generation can own its address.
        if let Some(page) = retired_bitmap {
            if bitmap_is_set(committed_bitmap, page) {
                return Err(DbError::CorruptPage { page, reason: "previous bitmap still allocated" });
            }
        }
        // Growth must not make previously out-of-range bitmap bits live.
        let first = (chosen.next_page / 8).truncate_to::<usize>();
        for (i, &byte) in committed_bitmap.iter().enumerate().skip(first) {
            let base = i.widen_to::<u64>() * 8;
            let excess = byte & (u8::MAX << chosen.next_page.saturating_sub(base));
            if excess != 0 {
                return Err(DbError::CorruptPage {
                    page: base + u64::from(excess.trailing_zeros()),
                    reason: "allocation beyond committed high-water mark",
                });
            }
        }
        for pba in [0, 1, chosen.free_bitmap_pba.pba, chosen.catalog_root_pba.pba] {
            if !bitmap_is_set(committed_bitmap, pba) {
                return Err(DbError::CorruptPage {
                    page: pba,
                    reason: "committed metadata marked free",
                });
            }
        }
        let mut buffers = PagerBuffers::new(alloc, cache_slots, committed_bitmap)?;
        buffers.cache.insert(chosen.free_bitmap_pba.pba, bm_blk);

        Ok(Self {
            driver,
            buffers,
            capacity: usable_cap,
            read_only,
            committed_sb: chosen,
            tx_state: TxState::Idle,
            tx_catalog_root: chosen.catalog_root_pba,
            tx_schema_hash: chosen.schema_hash,
            tx_next_page: chosen.next_page,
            tx_first_free: 2,
            disk_reads: 3,
            pages_written: 0,
            commits: 0,
            rollbacks: 0,
        })
    }

    /// Returns `true` if either superblock slot holds a valid formatted superblock.
    #[must_use]
    pub fn has_valid_superblock(driver: &D) -> bool {
        if driver.capacity_blocks() < MIN_VOLUME_BLOCKS {
            return false;
        }
        let mut blk = Block4K::ZERO;
        if driver.read_block(Lba(0), &mut blk).is_ok()
            && Superblock::verify_and_decode(0, &blk).is_ok()
        {
            return true;
        }
        if driver.read_block(Lba(1), &mut blk).is_ok()
            && Superblock::verify_and_decode(1, &blk).is_ok()
        {
            return true;
        }
        false
    }

    /// Only an entirely zero volume may be formatted automatically. Missing superblocks
    /// alone do not rule out a damaged database or data from another format.
    pub fn is_uninitialized(driver: &D) -> Result<bool, DbError> {
        if driver.capacity_blocks() < MIN_VOLUME_BLOCKS {
            return Err(DbError::VolumeTooSmall {
                capacity: driver.capacity_blocks(),
                min_blocks: MIN_VOLUME_BLOCKS,
            });
        }
        let mut block = Block4K::ZERO;
        for pba in 0..driver.capacity_blocks() {
            driver.read_block(Lba(pba), &mut block)?;
            if block.as_bytes().iter().any(|&b| b != 0) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Current committed transaction generation (`txg`).
    #[inline]
    #[must_use]
    pub const fn committed_txg(&self) -> u64 {
        self.committed_sb.txg
    }

    /// Effective transaction generation for pages being written now (`committed_txg + 1` inside a tx).
    #[inline]
    #[must_use]
    pub const fn active_txg(&self) -> u64 {
        if self.is_in_tx() {
            self.committed_sb.txg + 1
        } else {
            self.committed_sb.txg
        }
    }

    /// Effective usable blocks, including newly available space on a grown volume.
    #[must_use]
    pub(crate) const fn capacity(&self) -> u64 {
        self.capacity
    }

    /// Current committed superblock snapshot.
    #[inline]
    #[must_use]
    pub const fn committed_superblock(&self) -> Superblock {
        self.committed_sb
    }

    /// Effective catalog root reference (tentative inside an active transaction, committed otherwise).
    #[inline]
    #[must_use]
    pub const fn catalog_root_pba(&self) -> PageRef {
        if self.is_in_tx() {
            self.tx_catalog_root
        } else {
            self.committed_sb.catalog_root_pba
        }
    }

    /// Effective schema hash (tentative inside an active transaction, committed otherwise).
    #[inline]
    #[must_use]
    pub const fn schema_hash(&self) -> [u8; 32] {
        if self.is_in_tx() {
            self.tx_schema_hash
        } else {
            self.committed_sb.schema_hash
        }
    }

    /// Read-only view of the transaction and any frozen commit plan.
    #[inline]
    #[must_use]
    pub const fn tx_state(&self) -> &TxState<A> {
        &self.tx_state
    }

    /// Returns `true` only while tentative changes are allowed.
    #[inline]
    #[must_use]
    pub const fn is_in_tx(&self) -> bool {
        match &self.tx_state {
            TxState::Active => true,
            TxState::Idle
            | TxState::RollbackOnly(_)
            | TxState::Publishing(_)
            | TxState::Published { .. }
            | TxState::ReopenRequired => false,
        }
    }

    /// A frozen or already published generation must never be rolled back.
    #[must_use]
    pub const fn can_rollback(&self) -> bool {
        matches!(&self.tx_state, TxState::Active | TxState::RollbackOnly(_))
    }

    pub(crate) fn mark_rollback_only(&mut self, err: DbError) {
        if self.is_in_tx() {
            self.tx_state = TxState::RollbackOnly(err);
        }
    }

    pub(crate) fn require_reopen(&mut self) {
        self.tx_state = TxState::ReopenRequired;
    }

    /// Whether the durable generation and catalog must be recovered by reopening.
    #[must_use]
    pub const fn requires_reopen(&self) -> bool {
        match &self.tx_state {
            TxState::ReopenRequired => true,
            TxState::Idle
            | TxState::Active
            | TxState::RollbackOnly(_)
            | TxState::Publishing(_)
            | TxState::Published { .. } => false,
        }
    }

    pub(crate) fn require_active(&self) -> Result<(), DbError> {
        match &self.tx_state {
            TxState::Active => Ok(()),
            TxState::RollbackOnly(err) => Err(*err),
            TxState::Idle | TxState::Published { .. } => Err(DbError::NoActiveTransaction),
            TxState::Publishing(_) => Err(DbError::CommitInProgress),
            TxState::ReopenRequired => Err(DbError::ReopenRequired),
        }
    }

    pub(crate) fn require_readable(&self) -> Result<(), DbError> {
        match &self.tx_state {
            TxState::Idle | TxState::Active | TxState::Published { .. } => Ok(()),
            TxState::RollbackOnly(err) => Err(*err),
            TxState::Publishing(prepared) => match prepared.phase() {
                PagerCommitPhase::WriteDataPages
                | PagerCommitPhase::SyncDataBarrier
                | PagerCommitPhase::WriteSuperblock
                | PagerCommitPhase::SyncSuperblock => Err(DbError::CommitInProgress),
                PagerCommitPhase::TrimRetired | PagerCommitPhase::Done => Ok(()),
            },
            TxState::ReopenRequired => Err(DbError::ReopenRequired),
        }
    }

    /// Returns `true` if opened read-only.
    #[inline]
    #[must_use]
    pub const fn is_read_only(&self) -> bool {
        self.read_only
    }

    /// Returns pager I/O and cache statistics.
    #[inline]
    #[must_use]
    pub const fn stats(&self) -> PagerStats {
        PagerStats {
            disk_reads: self.disk_reads,
            cache_hits: self.buffers.cache.hits,
            cache_misses: self.buffers.cache.misses,
            pages_written: self.pages_written,
            commits: self.commits,
            rollbacks: self.rollbacks,
        }
    }

    /// Borrows the underlying block driver.
    #[inline]
    #[must_use]
    pub const fn driver(&self) -> &D {
        &self.driver
    }

    /// Mutably borrows the underlying block driver (primarily for DST fault injection).
    /// During a prepared commit this invalidates all durability receipts and requires reopening.
    #[inline]
    pub fn driver_mut(&mut self) -> &mut D {
        if matches!(&self.tx_state, TxState::Publishing(_)) {
            self.require_reopen();
        }
        // The borrower can change any physical block, including ones already cached.
        for slot in self.buffers.cache.slots.as_mut_slice() {
            *slot = CacheSlot::EMPTY;
        }
        &mut self.driver
    }

    /// Consumes the pager and returns the underlying block driver.
    #[inline]
    pub fn into_driver(self) -> D {
        self.driver
    }

    /// Allocator handle used by this pager.
    #[inline]
    #[must_use]
    pub const fn allocator(&self) -> A {
        self.buffers.alloc
    }

    /// Begins a new CoW transaction.
    pub fn begin_tx(&mut self) -> Result<(), DbError> {
        if self.read_only {
            return Err(DbError::ReadOnlyVolume);
        }
        match &self.tx_state {
            TxState::Idle | TxState::Published { .. } => {}
            TxState::Active => return Err(DbError::TransactionAlreadyActive),
            TxState::RollbackOnly(err) => return Err(*err),
            TxState::Publishing(_) => return Err(DbError::CommitInProgress),
            TxState::ReopenRequired => return Err(DbError::ReopenRequired),
        }
        // All active page encoders use the successor generation.
        if self.committed_sb.txg == u64::MAX {
            return Err(DbError::IntegerOverflow);
        }
        // Allocate only for writers, before entering Active. Capacity is at most
        // MAX_BITMAP_BLOCKS, so every in-range PBA fits both usize and this slice.
        if self.buffers.tx_slots.is_empty() {
            let len = self.capacity.truncate_to::<usize>();
            let heap = Erased::new(self.buffers.alloc);
            with (alloc = heap.handle()) { self.buffers.tx_slots.try_resize(len, TX_UNUSED)?; }
        } else {
            self.buffers.tx_slots.as_mut_slice().fill(TX_UNUSED);
        }
        self.tx_first_free = 2;
        self.tx_state = TxState::Active;
        self.tx_catalog_root = self.committed_sb.catalog_root_pba;
        self.tx_schema_hash = self.committed_sb.schema_hash;
        self.tx_next_page = self.committed_sb.next_page;
        self.buffers.dirty_pages.clear();
        self.buffers.tx_retired.clear();
        // Reset working bitmap to exact committed bitmap so committed pages are never overwritten.
        self.buffers.working_bitmap.as_mut_slice().copy_from_slice(self.buffers.committed_bitmap.as_slice());
        Ok(())
    }

    /// Updates the tentative catalog root reference and schema hash inside an active transaction.
    pub(crate) fn set_catalog_root(
        &mut self,
        root_pba: PageRef,
        schema_hash: [u8; 32],
    ) -> Result<(), DbError> {
        self.require_active()?;
        self.tx_catalog_root = root_pba;
        self.tx_schema_hash = schema_hash;
        Ok(())
    }

    /// Allocates a fresh CoW page PBA that is free in both the committed and working bitmaps.
    pub(crate) fn alloc_page(&mut self) -> Result<u64, DbError> {
        if self.read_only {
            return Err(DbError::ReadOnlyVolume);
        }
        self.require_active()?;
        let pba = find_free_pba(self.buffers.working_bitmap.as_slice(), self.tx_first_free, self.capacity)
            .ok_or(DbError::OutOfSpace { needed: 1, capacity: self.capacity })?;
        *self.buffers.tx_slots.get_mut(pba.truncate_to::<usize>())
            .ok_or(DbError::PageOutOfRange { page: pba, capacity: self.capacity })? = TX_RESERVED;
        self.tx_first_free = pba + 1;
        set_bitmap_bit(&mut self.buffers.working_bitmap, pba);
        if pba + 1 > self.tx_next_page {
            self.tx_next_page = pba + 1;
        }
        Ok(pba)
    }

    /// Marks `pba` as superseded by CoW.
    ///
    /// - If `pba` was allocated in the *current* uncommitted transaction, it is immediately returned
    ///   to `working_bitmap` and dropped from `dirty_pages`.
    /// - If `pba` is live in the committed superblock, it stays pinned in `working_bitmap` until
    ///   commit so power loss before superblock flip never corrupts the committed state.
    pub(crate) fn retire_page(&mut self, pba: u64) -> Result<(), DbError> {
        if self.read_only {
            return Err(DbError::ReadOnlyVolume);
        }
        self.require_active()?;
        if pba < 2 || pba >= self.capacity {
            return Err(DbError::PageOutOfRange { page: pba, capacity: self.capacity });
        }
        // A free PBA could be allocated again in this transaction. Queuing it for
        // trim would then clear a live bit and discard the newly published page.
        if pba == self.committed_sb.free_bitmap_pba.pba
            || !bitmap_is_set(self.buffers.working_bitmap.as_slice(), pba)
        {
            return Err(DbError::CorruptPage { page: pba, reason: "retiring bitmap or free page" });
        }
        let idx = pba.truncate_to::<usize>();
        let current = self.buffers.tx_slots.get_mut(idx)
            .ok_or(DbError::PageOutOfRange { page: pba, capacity: self.capacity })?;
        match *current {
            TX_RETIRED => {
                return Err(DbError::CorruptPage { page: pba, reason: "page already retired" });
            }
            TX_UNUSED => {
                let heap = Erased::new(self.buffers.alloc);
                with (alloc = heap.handle()) { self.buffers.tx_retired.try_push(pba)?; }
                *current = TX_RETIRED;
                return Ok(());
            }
            TX_RESERVED => {}
            slot => {
                let pos = usize::from(slot);
                if self.buffers.dirty_pages.get(pos).map(|entry| entry.0) != Some(pba) {
                    return Err(DbError::CorruptPage { page: pba, reason: "wrong dirty slot" });
                }
                self.buffers.dirty_pages.remove_swap(pos);
                if let Some((moved, _)) = self.buffers.dirty_pages.get(pos) {
                    *self.buffers.tx_slots.get_mut((*moved).truncate_to::<usize>())
                        .ok_or(DbError::PageOutOfRange { page: *moved, capacity: self.capacity })? = slot;
                }
            }
        }
        *self.buffers.tx_slots.get_mut(idx)
            .ok_or(DbError::PageOutOfRange { page: pba, capacity: self.capacity })? = TX_UNUSED;
        clear_bitmap_bit(&mut self.buffers.working_bitmap, pba);
        self.tx_first_free = self.tx_first_free.min(pba);
        Ok(())
    }

    /// Stages one immutable image per allocation. Recycling requires retirement first.
    pub(crate) fn write_page(&mut self, page: PageRef, block: Block4K) -> Result<(), DbError> {
        if self.read_only {
            return Err(DbError::ReadOnlyVolume);
        }
        self.require_active()?;
        let pba = page.pba;
        if pba < 2 || pba >= self.capacity {
            return Err(DbError::PageOutOfRange { page: pba, capacity: self.capacity });
        }
        // CoW invariant: only pages freshly allocated in the current transaction may be written.
        if bitmap_is_set(self.buffers.committed_bitmap.as_slice(), pba)
            || !bitmap_is_set(self.buffers.working_bitmap.as_slice(), pba)
        {
            return Err(DbError::CorruptPage {
                page: pba,
                reason: "CoW violation: attempted write to non-allocated or committed PBA",
            });
        }
        page.verify_header(&block)?;
        if page.txg != self.active_txg() {
            return Err(DbError::CorruptGeneration {
                page: pba,
                expected: self.active_txg(),
                actual: page.txg,
            });
        }
        let idx = pba.truncate_to::<usize>();
        let current = self.buffers.tx_slots.get_mut(idx)
            .ok_or(DbError::PageOutOfRange { page: pba, capacity: self.capacity })?;
        if *current != TX_RESERVED {
            return Err(DbError::CorruptPage { page: pba, reason: "page already staged" });
        }
        let slot = u16::try_from(self.buffers.dirty_pages.len())?;
        let heap = Erased::new(self.buffers.alloc);
        with (alloc = heap.handle()) { self.buffers.dirty_pages.try_push((pba, block))?; }
        *current = slot;
        Ok(())
    }

    /// Check allocation without fetching a committed page. A tentative reference
    /// must resolve to a staged image, never just a reservation.
    fn resolve_live(&self, expected: PageRef) -> Result<Option<&Block4K>, DbError> {
        self.require_readable()?;
        let pba = expected.pba;
        if pba < 2 || pba >= self.capacity() {
            return Err(DbError::PageOutOfRange { page: pba, capacity: self.capacity() });
        }
        // CoW keeps committed blocks pinned, so they never require a dirty-page search.
        let committed = bitmap_is_set(self.buffers.committed_bitmap.as_slice(), pba);
        // Retired committed pages stay allocated until publication for rollback,
        // but may no longer be copied into a new path in this transaction.
        let slot = if self.is_in_tx() {
            Some(*self.buffers.tx_slots.get(pba.truncate_to::<usize>())
                .ok_or(DbError::PageOutOfRange { page: pba, capacity: self.capacity })?)
        } else {
            None
        };
        if slot == Some(TX_RETIRED) {
            return Err(DbError::CorruptPage { page: pba, reason: "retired page" });
        }
        if !committed {
            let slot = slot.ok_or(DbError::CorruptPage { page: pba, reason: "free page" })?;
            let (_, image) = self.buffers.dirty_pages.get(usize::from(slot))
                .ok_or(DbError::CorruptPage { page: pba, reason: "free or unstaged page" })?;
            expected.verify_header(image)?;
            return Ok(Some(image));
        }
        if expected.txg == 0 || expected.txg > self.committed_txg() {
            return Err(DbError::CorruptPage { page: pba, reason: "invalid page generation" });
        }
        Ok(None)
    }

    pub(crate) fn require_live(&self, page: PageRef) -> Result<(), DbError> {
        if page.pba == self.committed_sb.free_bitmap_pba.pba || page.pba == self.catalog_root_pba().pba {
            return Err(DbError::CorruptPage { page: page.pba, reason: "tree page aliases metadata" });
        }
        self.resolve_live(page).map(|_| ())
    }

    /// Check every edge before decoding a page, including dirty-page and cache hits.
    pub(crate) fn read_ref(&mut self, expected: PageRef) -> Result<Block4K, DbError> {
        if let Some(image) = self.resolve_live(expected)? {
            return Ok(*image);
        }
        let pba = expected.pba;
        let block = if let Some(cached) = self.buffers.cache.get(pba) {
            cached
        } else {
            let mut image = Block4K::ZERO;
            self.driver.read_block(Lba(pba), &mut image)?;
            self.disk_reads = self.disk_reads.saturating_add(1);
            self.buffers.cache.insert(pba, image);
            image
        };
        expected.verify_header(&block)?;
        Ok(block)
    }

    /// Discards all uncommitted writes and allocations in O(dirty_pages).
    pub fn rollback_tx(&mut self) -> Result<(), DbError> {
        if self.rollback_if_possible() {
            Ok(())
        } else {
            self.require_active()
        }
    }

    pub(crate) fn rollback_if_possible(&mut self) -> bool {
        if !self.can_rollback() {
            return false;
        }
        // Dirty images never enter the clock cache before durable publication.
        // begin_tx resets the slot map and working bitmap before they can be read again.
        self.buffers.dirty_pages.clear();
        self.buffers.tx_retired.clear();
        self.tx_catalog_root = self.committed_sb.catalog_root_pba;
        self.tx_schema_hash = self.committed_sb.schema_hash;
        self.tx_next_page = self.committed_sb.next_page;
        self.tx_state = TxState::Idle;
        self.rollbacks = self.rollbacks.saturating_add(1);
        true
    }

    /// Prepares the 2-phase atomic CoW commit plan without touching the underlying [`BlockDriver`].
    pub fn prepare_commit(&mut self) -> Result<&PreparedPagerCommit<A>, DbError> {
        if self.read_only {
            return Err(DbError::ReadOnlyVolume);
        }
        self.require_active()?;
        let new_txg = self.committed_sb.txg.checked_add(1).ok_or(DbError::IntegerOverflow)?;
        let heap = Erased::new(self.buffers.alloc);
        with (alloc = heap.handle()) {
            // Install the allocation owner before any fallible growth. Early errors
            // release all scratch vectors and leave the active transaction untouched.
            let mut plan = PreparedPagerCommit {
                next_sb: self.committed_sb,
                alloc: self.buffers.alloc,
                next_bitmap: Vec::new(),
                pages_to_write: Vec::new(),
                retired_to_trim: Vec::new(),
                progress: Publication::DirtyDataPages,
            };
            // A reservation alone must never expose bytes left by a previous owner.
            let next_bitmap = &mut plan.next_bitmap;
            next_bitmap.try_extend_from_slice(self.buffers.committed_bitmap.as_slice())?;
            for (pba, _) in self.buffers.dirty_pages.as_slice() {
                set_bitmap_bit(next_bitmap, *pba);
            }
            let bytes = self.buffers.working_bitmap.iter().zip(next_bitmap.iter());
            for (i, (&working, &staged)) in bytes.enumerate() {
                if working != staged {
                    let page = i.widen_to::<u64>() * 8 + u64::from((working ^ staged).trailing_zeros());
                    return Err(DbError::CorruptPage { page, reason: "unwritten allocation" });
                }
            }

            // Allocate fresh PBA for the new durable free bitmap (never overwriting the committed one).
            let new_bm_pba = find_free_pba(next_bitmap.as_slice(), self.tx_first_free, self.capacity)
                .ok_or(DbError::OutOfSpace { needed: 1, capacity: self.capacity })?;

            // Compute retired pages list (including previous durable free bitmap).
            let retired = &mut plan.retired_to_trim;
            let old_bm_pba = self.committed_sb.free_bitmap_pba.pba;
            // retire_page excludes the current bitmap from tx_retired.
            retired.try_reserve_exact(self.buffers.tx_retired.len() + 1)?;
            retired.try_extend_from_slice(self.buffers.tx_retired.as_slice())?;
            retired.try_push(old_bm_pba)?;
            for &pba in retired.as_slice() {
                clear_bitmap_bit(next_bitmap, pba);
            }
            let root = self.tx_catalog_root;
            if root != PageRef::EMPTY {
                if root.pba < 2
                    || root.pba >= self.capacity
                    || !bitmap_is_set(next_bitmap.as_slice(), root.pba)
                {
                    return Err(DbError::CorruptCatalog { reason: "catalog root is not a live page" });
                }
                if root != self.committed_sb.catalog_root_pba {
                    // A changed root must be staged. Its live bit and this check imply
                    // read_ref resolves from dirty_pages without issuing device I/O.
                    if bitmap_is_set(self.buffers.committed_bitmap.as_slice(), root.pba) {
                        return Err(DbError::CorruptCatalog { reason: "unstaged catalog root" });
                    }
                    self.read_ref(root)?;
                }
            }
            set_bitmap_bit(next_bitmap, new_bm_pba);

            let (free_bitmap_pba, bm_block) =
                encode_bitmap_page(new_bm_pba, new_txg, next_bitmap.as_slice());

            let pages_to_write = &mut plan.pages_to_write;
            pages_to_write.try_reserve_exact(self.buffers.dirty_pages.len() + 1)?;
            pages_to_write.try_extend_from_slice(self.buffers.dirty_pages.as_slice())?;
            pages_to_write.try_push((new_bm_pba, bm_block))?;

            let next_page = self.tx_next_page.max(new_bm_pba + 1);
            plan.next_sb = Superblock {
                version: SUPERBLOCK_VERSION,
                txg: new_txg,
                catalog_root_pba: self.tx_catalog_root,
                free_bitmap_pba,
                next_page,
                schema_hash: self.tx_schema_hash,
                page_count: self.capacity,
            };
            self.tx_state = TxState::Publishing(plan);
        }
        Ok(self.tx_state.prepared_mut()?)
    }

    /// Executes one phase of a [`PreparedPagerCommit`], returning the next phase.
    pub fn step_commit_phase<P: Planted<PagerPlant>>(
        &mut self,
        plant: P,
    ) -> Result<PagerCommitPhase, DbError> {
        self.tx_state.prepared_mut()?;
        // Park the pager in a fail-closed state while moving the receipt out.
        // A failed data phase leaves only disposable CoW images. Once publication
        // starts, even a failed write may have installed a complete new slot.
        let TxState::Publishing(mut prepared) =
            core::mem::replace(&mut self.tx_state, TxState::ReopenRequired)
        else {
            return Err(DbError::ReopenRequired);
        };
        let progress = core::mem::replace(&mut prepared.progress, Publication::DirtyDataPages);
        prepared.progress = match progress {
            Publication::DirtyDataPages => {
                match durability::write_data(&mut self.driver, &prepared, &mut self.pages_written) {
                    Ok(receipt) => Publication::Written(receipt),
                    Err(err) => {
                        self.tx_state = TxState::Active;
                        return Err(err);
                    }
                }
            }
            Publication::Written(receipt) => match receipt.sync(&mut self.driver, plant) {
                Ok(synced) => Publication::Synced(synced),
                Err(err) => {
                    self.tx_state = TxState::Active;
                    return Err(err);
                }
            },
            Publication::Synced(receipt) => {
                Publication::Published(receipt.publish(&mut self.driver, &mut self.pages_written)?)
            }
            Publication::Published(receipt) => {
                let committed = receipt.sync(&mut self.driver)?;
                // Durable commit point. Install the complete generation before any fallible
                // reclamation so the next allocator can never reuse its live pages.
                self.buffers.cache.invalidate(prepared.next_sb.txg & 1);
                for &pba in prepared.retired_to_trim.as_slice() {
                    self.buffers.cache.invalidate(pba);
                }
                for &(pba, blk) in prepared.pages_to_write.as_slice() {
                    self.buffers.cache.insert(pba, blk);
                }
                self.committed_sb = committed.install();
                self.buffers.committed_bitmap
                    .as_mut_slice()
                    .copy_from_slice(prepared.next_bitmap.as_slice());
                self.buffers.working_bitmap
                    .as_mut_slice()
                    .copy_from_slice(prepared.next_bitmap.as_slice());
                self.buffers.dirty_pages.clear();
                self.buffers.tx_retired.clear();
                self.tx_catalog_root = self.committed_sb.catalog_root_pba;
                self.tx_schema_hash = self.committed_sb.schema_hash;
                self.tx_next_page = self.committed_sb.next_page;
                self.commits = self.commits.saturating_add(1);
                Publication::Installed
            }
            Publication::Installed => {
                let vol = BlockVol::<MAX_BITMAP_BLOCKS>::grant_for_host();
                let txg = prepared.next_sb.txg;
                let mut first_error = None;
                for &pba in prepared.retired_to_trim.as_slice() {
                    if let Err(source) = self.driver.execute_trim(vol.trim(Lba(pba), 1)) {
                        first_error.get_or_insert(source);
                    }
                }
                if let Some(source) = first_error {
                    self.tx_state = TxState::Published { txg };
                    return Err(DbError::CommittedWithTrimError { txg, source });
                }
                self.tx_state = TxState::Idle;
                return Ok(PagerCommitPhase::Done);
            }
        };
        let phase = prepared.phase();
        self.tx_state = TxState::Publishing(prepared);
        Ok(phase)
    }

    /// Atomically commits the active transaction with full durability barriers (`NoPlant`).
    pub fn commit_tx(&mut self) -> Result<u64, DbError> {
        self.commit_tx_planted(NoPlant)
    }

    /// Atomically commits the active transaction through the [`Planted<PagerPlant>`] seam.
    pub fn commit_tx_planted<P: Planted<PagerPlant>>(&mut self, plant: P) -> Result<u64, DbError> {
        self.prepare_commit()?;
        while self.step_commit_phase(plant)? != PagerCommitPhase::Done {}
        Ok(self.committed_sb.txg)
    }
}

// ============================================================================
// BlockDriver Adapters (`DriverRef`; `BlockIoDriver` & `TimeTravelVolume` re-exported from `bstd::storage`)
// ============================================================================

/// Non-owning `&mut D` adapter implementing [`BlockDriver`] so a database can be closed and
/// reopened against the exact same underlying volume (e.g., `SimBlockVol` in DST tests).
pub struct DriverRef<'a, D: BlockDriver>(pub &'a mut D);

impl<D: BlockDriver> BlockDriver for DriverRef<'_, D> {
    #[inline]
    fn capacity_blocks(&self) -> u64 {
        self.0.capacity_blocks()
    }

    #[inline]
    fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError> {
        self.0.read_block(lba, dst)
    }

    #[inline]
    fn execute_batch<const CAP: usize>(
        &mut self,
        req: BlockBatchReq<CAP>,
        slots: &mut [Block4K],
    ) -> Result<BatchDone, StorageError> {
        self.0.execute_batch(req, slots)
    }

    #[inline]
    fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError> {
        self.0.execute_sync(req)
    }

    #[inline]
    fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError> {
        self.0.execute_trim(req)
    }
}

// ============================================================================
// Bitmap & Little-Endian Helpers (Zero `as` Casts)
// ============================================================================

fn find_free_pba(bitmap: &[u8], first: u64, capacity: u64) -> Option<u64> {
    // All addresses below first are pinned or staged. Skip full bytes on dense volumes.
    let mut i = (first / 8).truncate_to::<usize>();
    while i.widen_to::<u64>() * 8 < capacity {
        let byte = *bitmap.get(i)?;
        if byte != u8::MAX {
            let pba = i.widen_to::<u64>() * 8 + u64::from(byte.trailing_ones());
            return (pba < capacity).then_some(pba);
        }
        i += 1;
    }
    None
}

pub(crate) fn bitmap_is_set(bitmap: &[u8], pba: u64) -> bool {
    let Ok(idx) = usize::try_from(pba) else {
        return false;
    };
    bitmap.get(idx / 8).is_some_and(|&byte| byte & (1u8 << (idx % 8)) != 0)
}

pub(crate) fn set_bitmap_bit(bitmap: &mut [u8], pba: u64) {
    if let Ok(idx) = usize::try_from(pba) {
        let byte_idx = idx / 8;
        if let Some(slot) = bitmap.get_mut(byte_idx) {
            *slot |= 1u8 << (idx % 8);
        }
    }
}

fn clear_bitmap_bit(bitmap: &mut [u8], pba: u64) {
    if let Ok(idx) = usize::try_from(pba) {
        let byte_idx = idx / 8;
        if let Some(slot) = bitmap.get_mut(byte_idx) {
            *slot &= !(1u8 << (idx % 8));
        }
    }
}

fn copy_into(dst: &mut [u8], off: usize, src: &[u8]) {
    if let Some(target) = dst.get_mut(off..off + src.len()) {
        target.copy_from_slice(src);
    }
}

fn write_u64_le(dst: &mut [u8], off: usize, v: u64) {
    copy_into(dst, off, &v.to_le_bytes());
}

fn read_u64_le(src: &[u8], off: usize) -> u64 {
    let Some(slice) = src.get(off..off + 8) else {
        return 0;
    };
    let Ok(arr) = <[u8; 8]>::try_from(slice) else {
        return 0;
    };
    u64::from_le_bytes(arr)
}

#[cfg(test)]
mod tests {
    use super::{
        BITMAP_DATA_BYTES, DriverRef, MAX_BITMAP_BLOCKS, PageRef, Pager, Superblock,
        encode_bitmap_page, set_bitmap_bit,
    };
    use blaze_own::testing::TestHeap;
    use bstd::storage::{BLOCK_SIZE, Block4K, Lba, SimBlockVol};
    use crate::{DbError, must_ok};

    #[test]
    fn clock_tags_track_images_through_replacement_and_invalidation() {
        let mut disk = SimBlockVol::<8, 4>::new();
        let mut pager =
            must_ok(Pager::format_with_cache(DriverRef(&mut disk), 2, TestHeap), "format");
        let cache = &mut pager.buffers.cache;
        let high = MAX_BITMAP_BLOCKS - 1;
        let a = Block4K([1; BLOCK_SIZE]);
        let b = Block4K([2; BLOCK_SIZE]);
        cache.insert(high, a);
        assert!(cache.get(high) == Some(a));
        cache.insert(3, b);
        assert!(cache.get(2).is_none());
        assert!(cache.get(3) == Some(b));
        assert!(cache.get(high) == Some(a));
        cache.insert(high, b);
        assert!(cache.get(high) == Some(b));
        cache.invalidate(high);
        assert!(cache.get(high).is_none());
        assert!(cache.get(0).is_none());
        let _ = pager.driver_mut();
        assert!(pager.buffers.cache.get(3).is_none());
    }

    #[test]
    fn committed_page_cannot_be_retired_twice() {
        let mut disk = SimBlockVol::<8, 4>::new();
        let mut pager =
            must_ok(Pager::format_with_cache(DriverRef(&mut disk), 1, TestHeap), "format");
        must_ok(pager.begin_tx(), "begin");
        let root =
            must_ok(crate::btree::insert(&mut pager, PageRef::EMPTY, b"a", b"b"), "insert").root_pba;
        must_ok(pager.commit_tx(), "commit");
        must_ok(pager.begin_tx(), "begin");
        must_ok(pager.retire_page(root.pba), "retire");
        assert_eq!(
            pager.retire_page(root.pba),
            Err(DbError::CorruptPage { page: root.pba, reason: "page already retired" })
        );
        must_ok(pager.rollback_tx(), "rollback");
        must_ok(pager.require_live(root), "still live");
    }

    #[test]
    fn authenticated_successor_cannot_shrink_volume_or_high_water_mark() {
        let mut disk = SimBlockVol::<8, 4>::new();
        let mut pager =
            must_ok(Pager::format_with_cache(DriverRef(&mut disk), 1, TestHeap), "format");
        let first = pager.committed_superblock();
        must_ok(pager.begin_tx(), "begin");
        must_ok(pager.commit_tx(), "commit");
        let second = pager.committed_superblock();
        drop(pager);
        for older in [
            Superblock { page_count: second.page_count + 1, ..first },
            Superblock { next_page: second.next_page + 1, ..first },
        ] {
            must_ok(disk.write_unsynced(Lba(1), &older.encode()).map_err(DbError::from), "write");
            must_ok(disk.sync_platter().map_err(DbError::from), "sync");
            assert!(matches!(
                Pager::open_with_cache(DriverRef(&mut disk), false, 1, TestHeap),
                Err(DbError::CorruptSuperblock { lba: 0, reason: "regressing volume bounds" })
            ));
        }
    }

    #[test]
    fn authenticated_successor_cannot_keep_trimmed_bitmap_live() {
        let mut disk = SimBlockVol::<8, 4>::new();
        let mut pager =
            must_ok(Pager::format_with_cache(DriverRef(&mut disk), 1, TestHeap), "format");
        let retired = pager.committed_superblock().free_bitmap_pba.pba;
        must_ok(pager.begin_tx(), "begin");
        must_ok(pager.commit_tx(), "commit");
        let mut sb = pager.committed_superblock();
        let mut bits = [0u8; BITMAP_DATA_BYTES];
        bits.copy_from_slice(pager.buffers.committed_bitmap.as_slice());
        drop(pager);
        set_bitmap_bit(&mut bits, retired);
        let (bitmap, block) = encode_bitmap_page(sb.free_bitmap_pba.pba, sb.txg, &bits);
        sb.free_bitmap_pba = bitmap;
        must_ok(disk.write_unsynced(Lba(bitmap.pba), &block).map_err(DbError::from), "bitmap");
        must_ok(disk.write_unsynced(Lba(0), &sb.encode()).map_err(DbError::from), "slot");
        must_ok(disk.sync_platter().map_err(DbError::from), "sync");
        assert!(matches!(
            Pager::open_with_cache(DriverRef(&mut disk), false, 1, TestHeap),
            Err(DbError::CorruptPage { page, reason: "previous bitmap still allocated" })
                if page == retired
        ));
    }

    #[test]
    fn lazy_tree_roots_must_own_a_live_page() {
        let mut disk = SimBlockVol::<8, 4>::new();
        let mut pager =
            must_ok(Pager::format_with_cache(DriverRef(&mut disk), 1, TestHeap), "format");
        assert!(pager.require_live(pager.committed_superblock().free_bitmap_pba).is_err());
        must_ok(pager.begin_tx(), "begin");
        let (catalog, _) =
            must_ok(crate::Catalog::empty(TestHeap).save(&mut pager, PageRef::EMPTY), "catalog");
        assert_ne!(catalog, PageRef::EMPTY);
        assert!(pager.require_live(catalog).is_err());
        let root =
            must_ok(crate::btree::insert(&mut pager, PageRef::EMPTY, b"a", b"b"), "insert").root_pba;
        must_ok(pager.require_live(root), "staged");
        must_ok(pager.commit_tx(), "commit");
        must_ok(pager.begin_tx(), "begin");
        assert!(pager.require_live(catalog).is_err());
        must_ok(pager.require_live(root), "committed");
        must_ok(pager.retire_page(root.pba), "retire");
        assert!(pager.require_live(root).is_err());
        must_ok(pager.commit_tx(), "commit");
        assert!(pager.require_live(root).is_err());
        assert_eq!(pager.stats().disk_reads, 0);
    }

    #[test]
    fn superblock_rejects_unhashed_padding() {
        let mut disk = SimBlockVol::<8, 4>::new();
        let pager =
            must_ok(Pager::format_with_cache(DriverRef(&mut disk), 1, TestHeap), "format");
        let sb = pager.committed_superblock();
        for offset in [160, 4051] {
            let mut block = sb.encode();
            block.as_bytes_mut()[offset] = 1;
            assert!(matches!(
                Superblock::verify_and_decode(1, &block),
                Err(DbError::CorruptSuperblock { reason: "nonzero superblock padding", .. })
            ));
        }
    }

    #[test]
    fn reject_nonconsecutive_authenticated_slots() {
        let mut disk = SimBlockVol::<8, 4>::new();
        let pager =
            must_ok(Pager::format_with_cache(DriverRef(&mut disk), 1, TestHeap), "format");
        let mut stale_pair = pager.committed_superblock();
        drop(pager);
        stale_pair.txg = 4;
        stale_pair.free_bitmap_pba.txg = 4;
        must_ok(disk.write_unsynced(Lba(0), &stale_pair.encode()).map_err(DbError::from), "write");
        must_ok(disk.sync_platter().map_err(DbError::from), "sync");
        assert!(matches!(
            Pager::open_with_cache(DriverRef(&mut disk), false, 1, TestHeap),
            Err(DbError::CorruptSuperblock { reason: "nonconsecutive superblock generations", .. })
        ));
    }

    #[test]
    fn only_torn_frames_allow_previous_generation_recovery() {
        let mut disk = SimBlockVol::<8, 4>::new();
        let pager =
            must_ok(Pager::format_with_cache(DriverRef(&mut disk), 1, TestHeap), "format");
        let mut bad = pager.committed_superblock();
        drop(pager);
        bad.txg = 2; // Checksummed successor still points at the generation-one bitmap.
        let mut block = bad.encode();
        must_ok(disk.write_unsynced(Lba(0), &block).map_err(DbError::from), "write");
        must_ok(disk.sync_platter().map_err(DbError::from), "sync");
        assert!(matches!(
            Pager::open_with_cache(DriverRef(&mut disk), false, 1, TestHeap),
            Err(DbError::CorruptSuperblock { lba: 0, .. })
        ));

        block.as_bytes_mut()[80] ^= 1;
        must_ok(disk.write_unsynced(Lba(0), &block).map_err(DbError::from), "corrupt");
        must_ok(disk.sync_platter().map_err(DbError::from), "sync");
        assert!(matches!(
            Pager::open_with_cache(DriverRef(&mut disk), false, 1, TestHeap),
            Err(DbError::CorruptSuperblock { lba: 0, reason: "superblock BLAKE3 checksum mismatch" })
        ));

        block.as_bytes_mut()[80] ^= 1;
        block.as_bytes_mut()[4095] ^= 1;
        must_ok(disk.write_unsynced(Lba(0), &block).map_err(DbError::from), "tear");
        must_ok(disk.sync_platter().map_err(DbError::from), "sync");
        let old =
            must_ok(Pager::open_with_cache(DriverRef(&mut disk), false, 1, TestHeap), "recover");
        assert_eq!(old.committed_txg(), 1);
    }
}
