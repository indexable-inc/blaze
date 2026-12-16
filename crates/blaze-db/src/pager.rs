//! Power-loss-safe Copy-on-Write (CoW) 4 KiB block pager directly over [`bstd::storage::BlockDriver`].
//!
//! - **Dual-slot alternating superblocks** at LBA 0 and LBA 1 (`slot = txg & 1`), magic
//!   `BZDB01\0\0`, self-identifying LBA, full 32-byte BLAKE3 header digest, and end-of-page
//!   trailer mirror (`10BDZB\0\0` + `txg` + 28-byte digest prefix) catching 1..=4095 byte tears.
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
use blaze_own::Vec;
use blaze_own::planted::{NoPlant, Planted, Plants};
use bstd::digest::Blake3;
use bstd::storage::{
    BLOCK_SIZE, BatchDone, Block4K, BlockBatchReq, BlockDriver, BlockSyncReq, BlockTrimReq,
    BlockVol, IoBatch, Lba, StorageError,
};
pub use bstd::storage::{BlockIoDriver, ReadOnlySnapshot, SnapId, TimeTravelVolume};

use crate::error::DbError;

/// Superblock header magic (`"BZDB01\0\0"`).
pub const SUPERBLOCK_MAGIC: [u8; 8] = *b"BZDB01\0\0";

/// Superblock end-of-page trailer magic (`"10BDZB\0\0"`).
const SUPERBLOCK_TRAILER_MAGIC: [u8; 8] = *b"10BDZB\0\0";

/// Superblock format version.
pub const SUPERBLOCK_VERSION: u64 = 1;

/// Free-bitmap page header magic (`"BZBM01\0\0"`).
const BITMAP_MAGIC: [u8; 8] = *b"BZBM01\0\0";

/// Free-bitmap page end-of-page trailer magic (`"10MBZB\0\0"`).
const BITMAP_TRAILER_MAGIC: [u8; 8] = *b"10MBZB\0\0";

/// Minimum 4 KiB blocks required on a volume (2 superblocks + bitmap + catalog + data/index).
pub const MIN_VOLUME_BLOCKS: u64 = 8;

/// Usable bitmap bytes per 4 KiB bitmap page (`32..4080` = 4048 bytes = 32,384 blocks).
const BITMAP_HEADER_LEN: usize = 32;
const BITMAP_TRAILER_LEN: usize = 16;
const BITMAP_DATA_BYTES: usize = BLOCK_SIZE - BITMAP_HEADER_LEN - BITMAP_TRAILER_LEN;

/// Maximum blocks addressable by one 4 KiB bitmap page (`32,384` blocks = ~129.5 MiB).
pub const MAX_BITMAP_BLOCKS: u64 = 32_384;

/// Default bounded clock page cache slots (64 pages = 256 KiB).
pub const DEFAULT_CACHE_SLOTS: usize = 64;

/// Maximum dirty pages submitted per hardware IO batch.
const COMMIT_BATCH_CAP: usize = 16;

const SB_HASH_DOMAIN: &[u8; 32] = b"blaze-db.superblock.v1\0\0\0\0\0\0\0\0\0\0";
const BM_HASH_DOMAIN: &[u8; 32] = b"blaze-db.free_bitmap.v1\0\0\0\0\0\0\0\0\0";

/// Planted-bug seam for Rule-43 negative controls proving our crash DST catches durability bugs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PagerPlant {
    /// Production behavior: strict `sync()` durability barrier before alternating superblock write.
    None,
    /// Planted bug: skips the pre-superblock `sync()` barrier, allowing NVMe write reordering to
    /// persist the new superblock before its referenced bitmap/catalog/B+Tree pages reach platter.
    SkipPreSuperblockSync,
}

impl Plants for PagerPlant {}

/// Decoded, BLAKE3-verified superblock metadata.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Superblock {
    pub version: u64,
    pub txg: u64,
    pub catalog_root_pba: u64,
    pub free_bitmap_pba: u64,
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
        write_u64_le(raw, 24, self.catalog_root_pba);
        write_u64_le(raw, 32, self.free_bitmap_pba);
        write_u64_le(raw, 40, self.next_page);
        copy_into(raw, 48, &self.schema_hash);
        write_u64_le(raw, 80, self.page_count);
        write_u64_le(raw, 88, lba_self);

        let digest = superblock_digest(raw.get(0..96).unwrap_or(&[]));
        copy_into(raw, 96, &digest);

        // End-of-page trailer (bytes 4052..4096) for tear detection across byte 4095.
        copy_into(raw, 4052, &SUPERBLOCK_TRAILER_MAGIC);
        write_u64_le(raw, 4060, self.txg);
        copy_into(raw, 4068, digest.get(0..28).unwrap_or(&[]));
        block
    }

    /// Verifies and decodes a superblock read from `expected_lba` (`0` or `1`).
    pub fn verify_and_decode(expected_lba: u64, block: &Block4K) -> Result<Self, DbError> {
        let raw = block.as_bytes();
        let magic = raw.get(0..8).unwrap_or(&[]);
        if magic != SUPERBLOCK_MAGIC {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "invalid superblock magic",
            });
        }
        let trailer_magic = raw.get(4052..4060).unwrap_or(&[]);
        if trailer_magic != SUPERBLOCK_TRAILER_MAGIC {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "torn superblock trailer magic",
            });
        }

        let version = read_u64_le(raw, 8);
        if version != SUPERBLOCK_VERSION {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "unsupported superblock version",
            });
        }
        let txg = read_u64_le(raw, 16);
        let trailer_txg = read_u64_le(raw, 4060);
        if txg == 0 || txg != trailer_txg {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "torn or zero superblock txg",
            });
        }
        let lba_self = read_u64_le(raw, 88);
        if lba_self != expected_lba || (txg & 1) != expected_lba {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "misdirected superblock LBA slot",
            });
        }

        let stored_digest = raw.get(96..128).unwrap_or(&[]);
        let trailer_digest = raw.get(4068..4096).unwrap_or(&[]);
        if stored_digest.get(0..28) != Some(trailer_digest) {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "torn superblock digest mirror",
            });
        }
        let actual_digest = superblock_digest(raw.get(0..96).unwrap_or(&[]));
        if stored_digest != actual_digest {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "superblock BLAKE3 checksum mismatch",
            });
        }

        let catalog_root_pba = read_u64_le(raw, 24);
        let free_bitmap_pba = read_u64_le(raw, 32);
        let next_page = read_u64_le(raw, 40);
        let page_count = read_u64_le(raw, 80);
        let mut schema_hash = [0u8; 32];
        if let Some(src) = raw.get(48..80) {
            schema_hash.copy_from_slice(src);
        }

        if !(MIN_VOLUME_BLOCKS..=MAX_BITMAP_BLOCKS).contains(&page_count)
            || next_page > page_count
            || free_bitmap_pba < 2
            || free_bitmap_pba >= next_page
        {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "invalid volume bounds or bitmap location",
            });
        }
        if catalog_root_pba != 0
            && (catalog_root_pba < 2 || catalog_root_pba >= next_page || catalog_root_pba == free_bitmap_pba)
        {
            return Err(DbError::CorruptSuperblock {
                lba: expected_lba,
                reason: "catalog_root_pba out of range",
            });
        }

        Ok(Superblock {
            version,
            txg,
            catalog_root_pba,
            free_bitmap_pba,
            next_page,
            schema_hash,
            page_count,
        })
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

fn encode_bitmap_page(pba: u64, txg: u64, bits: &[u8]) -> Block4K {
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
    block
}

fn decode_bitmap_page<A: Allocator + Copy>(
    expected_pba: u64,
    expected_txg: u64,
    block: &Block4K,
    alloc: A,
) -> Result<Vec<u8, A>, DbError> {
    let raw = block.as_bytes();
    if raw.get(0..8).unwrap_or(&[]) != BITMAP_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "invalid bitmap magic" });
    }
    if raw.get(4080..4088).unwrap_or(&[]) != BITMAP_TRAILER_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "torn bitmap trailer" });
    }
    let page_pba = read_u64_le(raw, 8);
    let page_txg = read_u64_le(raw, 16);
    if page_pba != expected_pba {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "misdirected bitmap LBA" });
    }
    if page_txg != expected_txg {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "stale bitmap txg" });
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
    let mut out = Vec::try_with_capacity_in(BITMAP_DATA_BYTES, alloc)?;
    let body = raw.get(BITMAP_HEADER_LEN..BITMAP_HEADER_LEN + BITMAP_DATA_BYTES).unwrap_or(&[]);
    out.try_extend_from_slice(body)?;
    Ok(out)
}

/// One slot of the single-owner bounded clock page cache.
struct CacheSlot {
    pba: u64,
    block: Block4K,
    referenced: bool,
    occupied: bool,
}

impl CacheSlot {
    const EMPTY: Self =
        Self { pba: 0, block: Block4K::ZERO, referenced: false, occupied: false };
}

/// Single-owner bounded clock-replacement page cache (zero `Arc<Mutex>`).
struct ClockCache<A: Allocator> {
    slots: Vec<CacheSlot, A>,
    hand: usize,
    hits: u64,
    misses: u64,
}

impl<A: Allocator + Copy> ClockCache<A> {
    fn new(capacity: usize, alloc: A) -> Result<Self, DbError> {
        let cap = capacity.max(1);
        let mut slots = Vec::try_with_capacity_in(cap, alloc)?;
        for _ in 0..cap {
            slots.try_push(CacheSlot::EMPTY).map_err(|_| DbError::AllocFailed)?;
        }
        Ok(Self { slots, hand: 0, hits: 0, misses: 0 })
    }

    fn get(&mut self, pba: u64) -> Option<Block4K> {
        for slot in self.slots.as_mut_slice() {
            if slot.occupied && slot.pba == pba {
                slot.referenced = true;
                self.hits = self.hits.saturating_add(1);
                return Some(slot.block);
            }
        }
        self.misses = self.misses.saturating_add(1);
        None
    }

    fn insert(&mut self, pba: u64, block: Block4K) {
        for slot in self.slots.as_mut_slice() {
            if slot.occupied && slot.pba == pba {
                slot.block = block;
                slot.referenced = true;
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
            if !slot.occupied || !slot.referenced {
                slot.pba = pba;
                slot.block = block;
                slot.referenced = true;
                slot.occupied = true;
                return;
            }
            slot.referenced = false;
        }
    }

    fn invalidate(&mut self, pba: u64) {
        for slot in self.slots.as_mut_slice() {
            if slot.occupied && slot.pba == pba {
                slot.occupied = false;
                slot.referenced = false;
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

/// In-flight prepared CoW commit for deterministic step-by-step crash injection in DST.
pub struct PreparedPagerCommit<A: Allocator> {
    next_sb: Superblock,
    next_bitmap: Vec<u8, A>,
    pages_to_write: Vec<(u64, Block4K), A>,
    retired_to_trim: Vec<u64, A>,
    phase: PagerCommitPhase,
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
    /// A superblock may have reached storage. Reopen to determine the live generation.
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
        self.phase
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

/// Single-owner Copy-on-Write 4 KiB block pager over `D: BlockDriver`.
pub struct Pager<D: BlockDriver, A: Allocator + Copy> {
    driver: D,
    alloc: A,
    capacity: u64,
    read_only: bool,
    committed_sb: Superblock,
    committed_bitmap: Vec<u8, A>,
    working_bitmap: Vec<u8, A>,
    cache: ClockCache<A>,
    tx_state: TxState<A>,
    tx_catalog_root: u64,
    tx_schema_hash: [u8; 32],
    tx_next_page: u64,
    dirty_pages: Vec<(u64, Block4K), A>,
    tx_allocated: Vec<u64, A>,
    tx_retired: Vec<u64, A>,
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
        let mut bitmap = Vec::try_with_capacity_in(BITMAP_DATA_BYTES, alloc)?;
        bitmap.resize(BITMAP_DATA_BYTES, 0u8);
        // Reserve LBA 0 (SB A), LBA 1 (SB B), and LBA 2 (initial free bitmap).
        set_bitmap_bit(&mut bitmap, 0);
        set_bitmap_bit(&mut bitmap, 1);
        set_bitmap_bit(&mut bitmap, 2);

        let initial_sb = Superblock {
            version: SUPERBLOCK_VERSION,
            txg: 1,
            catalog_root_pba: 0,
            free_bitmap_pba: 2,
            next_page: 3,
            schema_hash: [0u8; 32],
            page_count: usable_cap,
        };

        let bm_block = encode_bitmap_page(2, 1, bitmap.as_slice());
        let sb_block = initial_sb.encode();
        let mut working_bitmap = Vec::try_with_capacity_in(BITMAP_DATA_BYTES, alloc)?;
        working_bitmap.try_extend_from_slice(bitmap.as_slice())?;
        let mut cache = ClockCache::new(cache_slots, alloc)?;
        let vol = BlockVol::<MAX_BITMAP_BLOCKS>::grant_for_host();
        let mut pages_written = 0u64;

        // Phase 1: write initial bitmap at LBA 2 and zero unused superblock slot 0.
        Self::write_commit_pages::<2>(
            &mut driver,
            &[(2, bm_block), (0, Block4K::ZERO)],
            &mut pages_written,
        )?;
        driver.execute_sync(vol.sync())?;

        // Phase 2: write superblock at LBA 1 (`txg = 1 -> slot 1`) and sync.
        Self::write_commit_pages::<1>(&mut driver, &[(1, sb_block)], &mut pages_written)?;
        driver.execute_sync(vol.sync())?;

        cache.insert(2, bm_block);

        Ok(Self {
            driver,
            alloc,
            capacity: usable_cap,
            read_only: false,
            committed_sb: initial_sb,
            committed_bitmap: bitmap,
            working_bitmap,
            cache,
            tx_state: TxState::Idle,
            tx_catalog_root: initial_sb.catalog_root_pba,
            tx_schema_hash: initial_sb.schema_hash,
            tx_next_page: initial_sb.next_page,
            dirty_pages: Vec::new_in(alloc),
            tx_allocated: Vec::new_in(alloc),
            tx_retired: Vec::new_in(alloc),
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
        let sb0 = Superblock::verify_and_decode(0, &sb0_blk);
        let sb1 = Superblock::verify_and_decode(1, &sb1_blk);

        let chosen = match (sb0, sb1) {
            (Ok(a), Ok(b)) => {
                if a.txg >= b.txg {
                    a
                } else {
                    b
                }
            }
            (Ok(a), Err(_)) => a,
            (Err(_), Ok(b)) => b,
            (Err(err_a), Err(_)) => return Err(err_a),
        };

        if chosen.page_count > usable_cap {
            return Err(DbError::PageOutOfRange { page: chosen.page_count, capacity: usable_cap });
        }

        let mut bm_blk = Block4K::ZERO;
        driver.read_block(Lba(chosen.free_bitmap_pba), &mut bm_blk)?;
        let committed_bitmap =
            decode_bitmap_page(chosen.free_bitmap_pba, chosen.txg, &bm_blk, alloc)?;
        for pba in [0, 1, chosen.free_bitmap_pba, chosen.catalog_root_pba] {
            if !bitmap_is_set(committed_bitmap.as_slice(), pba) {
                return Err(DbError::CorruptPage {
                    page: pba,
                    reason: "committed metadata marked free",
                });
            }
        }
        let mut working_bitmap = Vec::try_with_capacity_in(BITMAP_DATA_BYTES, alloc)?;
        working_bitmap.try_extend_from_slice(committed_bitmap.as_slice())?;
        let mut cache = ClockCache::new(cache_slots, alloc)?;
        cache.insert(chosen.free_bitmap_pba, bm_blk);

        Ok(Self {
            driver,
            alloc,
            capacity: usable_cap,
            read_only,
            committed_sb: chosen,
            committed_bitmap,
            working_bitmap,
            cache,
            tx_state: TxState::Idle,
            tx_catalog_root: chosen.catalog_root_pba,
            tx_schema_hash: chosen.schema_hash,
            tx_next_page: chosen.next_page,
            dirty_pages: Vec::new_in(alloc),
            tx_allocated: Vec::new_in(alloc),
            tx_retired: Vec::new_in(alloc),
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

    /// Only newly staged pages may belong to the successor generation.
    pub(crate) fn page_txg_limit(&self, pba: u64) -> u64 {
        if bitmap_is_set(self.committed_bitmap.as_slice(), pba) {
            self.committed_txg()
        } else {
            self.active_txg()
        }
    }

    /// Current committed superblock snapshot.
    #[inline]
    #[must_use]
    pub const fn committed_superblock(&self) -> Superblock {
        self.committed_sb
    }

    /// Effective catalog root PBA (tentative inside an active transaction, committed otherwise).
    #[inline]
    #[must_use]
    pub const fn catalog_root_pba(&self) -> u64 {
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

    /// Whether the durable generation can only be determined by reopening the volume.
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
            TxState::Publishing(prepared) => match prepared.phase {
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
            cache_hits: self.cache.hits,
            cache_misses: self.cache.misses,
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
    #[inline]
    pub fn driver_mut(&mut self) -> &mut D {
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
        self.alloc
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
        self.tx_state = TxState::Active;
        self.tx_catalog_root = self.committed_sb.catalog_root_pba;
        self.tx_schema_hash = self.committed_sb.schema_hash;
        self.tx_next_page = self.committed_sb.next_page;
        self.dirty_pages.clear();
        self.tx_allocated.clear();
        self.tx_retired.clear();
        // Reset working bitmap to exact committed bitmap so committed pages are never overwritten.
        self.working_bitmap.as_mut_slice().copy_from_slice(self.committed_bitmap.as_slice());
        Ok(())
    }

    /// Updates the tentative catalog root PBA and schema hash inside an active transaction.
    pub fn set_catalog_root(&mut self, root_pba: u64, schema_hash: [u8; 32]) -> Result<(), DbError> {
        self.require_active()?;
        self.tx_catalog_root = root_pba;
        self.tx_schema_hash = schema_hash;
        Ok(())
    }

    /// Allocates a fresh CoW page PBA that is free in both the committed and working bitmaps.
    pub fn alloc_page(&mut self) -> Result<u64, DbError> {
        if self.read_only {
            return Err(DbError::ReadOnlyVolume);
        }
        self.require_active()?;
        let pba = find_free_pba(self.working_bitmap.as_slice(), self.capacity)
            .ok_or(DbError::OutOfSpace { needed: 1, capacity: self.capacity })?;
        // Push before setting the bitmap bit so an allocation failure never leaks a page bit.
        self.tx_allocated.try_push(pba).map_err(|_| DbError::AllocFailed)?;
        set_bitmap_bit(&mut self.working_bitmap, pba);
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
    pub fn retire_page(&mut self, pba: u64) -> Result<(), DbError> {
        if self.read_only {
            return Err(DbError::ReadOnlyVolume);
        }
        self.require_active()?;
        if pba < 2 || pba >= self.capacity {
            return Err(DbError::PageOutOfRange { page: pba, capacity: self.capacity });
        }
        // A free PBA could be allocated again in this transaction. Queuing it for
        // trim would then clear a live bit and discard the newly published page.
        if pba == self.committed_sb.free_bitmap_pba
            || !bitmap_is_set(self.working_bitmap.as_slice(), pba)
        {
            return Err(DbError::CorruptPage { page: pba, reason: "retiring bitmap or free page" });
        }
        if let Some(pos) = self.tx_allocated.iter().position(|&x| x == pba) {
            let _ = self.tx_allocated.remove_swap(pos);
            clear_bitmap_bit(&mut self.working_bitmap, pba);
            if let Some(dpos) = self.dirty_pages.iter().position(|(k, _)| *k == pba) {
                let _ = self.dirty_pages.remove_swap(dpos);
            }
            return Ok(());
        }
        if !self.tx_retired.contains(&pba) {
            self.tx_retired.try_push(pba).map_err(|_| DbError::AllocFailed)?;
        }
        Ok(())
    }

    /// Stages a newly written 4 KiB page for `pba` inside the active transaction.
    pub fn write_page(&mut self, pba: u64, block: Block4K) -> Result<(), DbError> {
        if self.read_only {
            return Err(DbError::ReadOnlyVolume);
        }
        self.require_active()?;
        if pba < 2 || pba >= self.capacity {
            return Err(DbError::PageOutOfRange { page: pba, capacity: self.capacity });
        }
        // CoW invariant: only pages freshly allocated in the current transaction may be written.
        if !self.tx_allocated.contains(&pba) {
            return Err(DbError::CorruptPage {
                page: pba,
                reason: "CoW violation: attempted write to non-allocated or committed PBA",
            });
        }
        for (k, existing) in self.dirty_pages.as_mut_slice() {
            if *k == pba {
                *existing = block;
                return Ok(());
            }
        }
        self.dirty_pages.try_push((pba, block)).map_err(|_| DbError::AllocFailed)?;
        Ok(())
    }

    /// Reads 4 KiB page `pba`, consulting transaction dirty pages first, then the bounded clock
    /// cache, then the underlying [`BlockDriver`].
    pub fn read_page(&mut self, pba: u64) -> Result<Block4K, DbError> {
        self.require_readable()?;
        if pba >= self.capacity {
            return Err(DbError::PageOutOfRange { page: pba, capacity: self.capacity });
        }
        if self.is_in_tx() {
            for &(k, ref blk) in self.dirty_pages.as_slice() {
                if k == pba {
                    return Ok(*blk);
                }
            }
        }
        if !bitmap_is_set(self.committed_bitmap.as_slice(), pba) {
            return Err(DbError::CorruptPage { page: pba, reason: "free or unstaged page" });
        }
        if let Some(cached) = self.cache.get(pba) {
            return Ok(cached);
        }
        let mut block = Block4K::ZERO;
        self.driver.read_block(Lba(pba), &mut block)?;
        self.disk_reads = self.disk_reads.saturating_add(1);
        self.cache.insert(pba, block);
        Ok(block)
    }

    /// Discards all uncommitted writes and allocations in O(dirty_pages).
    pub fn rollback_tx(&mut self) -> Result<(), DbError> {
        if !self.can_rollback() {
            self.require_active()?;
        }
        for &pba in self.tx_allocated.as_slice() {
            clear_bitmap_bit(&mut self.working_bitmap, pba);
            self.cache.invalidate(pba);
        }
        self.dirty_pages.clear();
        self.tx_allocated.clear();
        self.tx_retired.clear();
        self.tx_catalog_root = self.committed_sb.catalog_root_pba;
        self.tx_schema_hash = self.committed_sb.schema_hash;
        self.tx_next_page = self.committed_sb.next_page;
        self.tx_state = TxState::Idle;
        self.rollbacks = self.rollbacks.saturating_add(1);
        Ok(())
    }

    /// Prepares the 2-phase atomic CoW commit plan without touching the underlying [`BlockDriver`].
    pub fn prepare_commit(&mut self) -> Result<&PreparedPagerCommit<A>, DbError> {
        if self.read_only {
            return Err(DbError::ReadOnlyVolume);
        }
        self.require_active()?;
        let new_txg = self.committed_sb.txg.checked_add(1).ok_or(DbError::IntegerOverflow)?;
        let mut next_bitmap = Vec::try_with_capacity_in(BITMAP_DATA_BYTES, self.alloc)?;
        // Publish only newly staged pages. A reservation alone must never expose
        // bytes left by a rolled-back write or a previous owner of the block.
        next_bitmap.try_extend_from_slice(self.committed_bitmap.as_slice())?;
        for (pba, _) in self.dirty_pages.as_slice() {
            set_bitmap_bit(&mut next_bitmap, *pba);
        }
        for &page in self.tx_allocated.as_slice() {
            if !bitmap_is_set(next_bitmap.as_slice(), page) {
                return Err(DbError::CorruptPage { page, reason: "unwritten allocation" });
            }
        }

        // Allocate fresh PBA for the new durable free bitmap (never overwriting the committed one).
        let new_bm_pba = find_free_pba(next_bitmap.as_slice(), self.capacity)
            .ok_or(DbError::OutOfSpace { needed: 1, capacity: self.capacity })?;

        // Compute retired pages list (including previous durable free bitmap).
        let mut retired = Vec::try_with_capacity_in(self.tx_retired.len() + 1, self.alloc)?;
        retired.try_extend_from_slice(self.tx_retired.as_slice())?;
        let old_bm_pba = self.committed_sb.free_bitmap_pba;
        if old_bm_pba >= 2 && !retired.contains(&old_bm_pba) {
            retired.try_push(old_bm_pba).map_err(|_| DbError::AllocFailed)?;
        }
        for &pba in retired.as_slice() {
            clear_bitmap_bit(&mut next_bitmap, pba);
        }
        if self.tx_catalog_root != 0
            && (self.tx_catalog_root < 2
                || self.tx_catalog_root >= self.capacity
                || !bitmap_is_set(next_bitmap.as_slice(), self.tx_catalog_root))
        {
            return Err(DbError::CorruptCatalog { reason: "catalog root is not a live page" });
        }
        set_bitmap_bit(&mut next_bitmap, new_bm_pba);

        let bm_block = encode_bitmap_page(new_bm_pba, new_txg, next_bitmap.as_slice());

        let mut pages_to_write = Vec::try_with_capacity_in(self.dirty_pages.len() + 1, self.alloc)?;
        for &(pba, blk) in self.dirty_pages.as_slice() {
            pages_to_write.try_push((pba, blk)).map_err(|_| DbError::AllocFailed)?;
        }
        pages_to_write.try_push((new_bm_pba, bm_block)).map_err(|_| DbError::AllocFailed)?;

        let next_page = self.tx_next_page.max(new_bm_pba + 1);
        let next_sb = Superblock {
            version: SUPERBLOCK_VERSION,
            txg: new_txg,
            catalog_root_pba: self.tx_catalog_root,
            free_bitmap_pba: new_bm_pba,
            next_page,
            schema_hash: self.tx_schema_hash,
            page_count: self.capacity,
        };
        self.tx_state = TxState::Publishing(PreparedPagerCommit {
            next_sb,
            next_bitmap,
            pages_to_write,
            retired_to_trim: retired,
            phase: PagerCommitPhase::WriteDataPages,
        });
        Ok(self.tx_state.prepared_mut()?)
    }

    // Only the plan is consumed on failure. A fresh preparation always starts at the first
    // page, even if some batches already reached storage before a data write failed.
    fn write_commit_pages<const CAP: usize>(
        driver: &mut D,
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
                    let index = u16::try_from(i).map_err(|_| DbError::IntegerOverflow)?;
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

    /// Executes one phase of a [`PreparedPagerCommit`], returning the next phase.
    pub fn step_commit_phase<P: Planted<PagerPlant>>(
        &mut self,
        plant: P,
    ) -> Result<PagerCommitPhase, DbError> {
        let prepared = self.tx_state.prepared_mut()?;
        let vol = BlockVol::<MAX_BITMAP_BLOCKS>::grant_for_host();
        match prepared.phase {
            PagerCommitPhase::WriteDataPages => {
                if let Err(err) = Self::write_commit_pages::<COMMIT_BATCH_CAP>(
                    &mut self.driver,
                    prepared.pages_to_write(),
                    &mut self.pages_written,
                ) {
                    self.tx_state = TxState::Active;
                    return Err(err);
                }
                prepared.phase = PagerCommitPhase::SyncDataBarrier;
                Ok(prepared.phase)
            }
            PagerCommitPhase::SyncDataBarrier => {
                if !plant.has(PagerPlant::SkipPreSuperblockSync) {
                    if let Err(err) = self.driver.execute_sync(vol.sync()) {
                        self.tx_state = TxState::Active;
                        return Err(err.into());
                    }
                }
                prepared.phase = PagerCommitPhase::WriteSuperblock;
                Ok(prepared.phase)
            }
            PagerCommitPhase::WriteSuperblock => {
                let sb = prepared.next_sb;
                if let Err(err) = Self::write_commit_pages::<1>(
                    &mut self.driver,
                    &[(sb.txg & 1, sb.encode())],
                    &mut self.pages_written,
                ) {
                    self.tx_state = TxState::ReopenRequired;
                    return Err(err);
                }
                prepared.phase = PagerCommitPhase::SyncSuperblock;
                Ok(prepared.phase)
            }
            PagerCommitPhase::SyncSuperblock => {
                if let Err(err) = self.driver.execute_sync(vol.sync()) {
                    self.tx_state = TxState::ReopenRequired;
                    return Err(err.into());
                }
                // Durable commit point. Install the complete generation before any fallible
                // reclamation so the next allocator can never reuse its live pages.
                self.cache.invalidate(prepared.next_sb.txg & 1);
                for &pba in prepared.retired_to_trim.as_slice() {
                    self.cache.invalidate(pba);
                }
                for &(pba, blk) in prepared.pages_to_write.as_slice() {
                    self.cache.insert(pba, blk);
                }
                self.committed_sb = prepared.next_sb;
                self.committed_bitmap
                    .as_mut_slice()
                    .copy_from_slice(prepared.next_bitmap.as_slice());
                self.working_bitmap
                    .as_mut_slice()
                    .copy_from_slice(prepared.next_bitmap.as_slice());
                self.dirty_pages.clear();
                self.tx_allocated.clear();
                self.tx_retired.clear();
                self.tx_catalog_root = self.committed_sb.catalog_root_pba;
                self.tx_schema_hash = self.committed_sb.schema_hash;
                self.tx_next_page = self.committed_sb.next_page;
                self.commits = self.commits.saturating_add(1);
                prepared.phase = PagerCommitPhase::TrimRetired;
                Ok(prepared.phase)
            }
            PagerCommitPhase::TrimRetired => {
                let txg = prepared.next_sb.txg;
                let mut first_error = None;
                for &pba in prepared.retired_to_trim.as_slice() {
                    if let Err(source) = self.driver.execute_trim(vol.trim(Lba(pba), 1)) {
                        let _ = first_error.get_or_insert(source);
                    }
                }
                if let Some(source) = first_error {
                    self.tx_state = TxState::Published { txg };
                    return Err(DbError::CommittedWithTrimError { txg, source });
                }
                self.tx_state = TxState::Idle;
                Ok(PagerCommitPhase::Done)
            }
            PagerCommitPhase::Done => {
                self.tx_state = TxState::Idle;
                Ok(PagerCommitPhase::Done)
            }
        }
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

fn find_free_pba(bitmap: &[u8], capacity: u64) -> Option<u64> {
    let limit = capacity.min(MAX_BITMAP_BLOCKS);
    let mut pba = 2u64;
    while pba < limit {
        let idx = usize::try_from(pba).ok()?;
        let byte_idx = idx / 8;
        let bit_idx = u32::try_from(idx % 8).ok()?;
        let byte = *bitmap.get(byte_idx)?;
        if (byte & (1u8 << bit_idx)) == 0 {
            return Some(pba);
        }
        pba += 1;
    }
    None
}

fn bitmap_is_set(bitmap: &[u8], pba: u64) -> bool {
    let Ok(idx) = usize::try_from(pba) else {
        return false;
    };
    bitmap.get(idx / 8).is_some_and(|&byte| byte & (1u8 << (idx % 8)) != 0)
}

fn set_bitmap_bit<A: Allocator>(bitmap: &mut Vec<u8, A>, pba: u64) {
    if let Ok(idx) = usize::try_from(pba) {
        let byte_idx = idx / 8;
        if let Some(slot) = bitmap.get_mut(byte_idx) {
            *slot |= 1u8 << (idx % 8);
        }
    }
}

fn clear_bitmap_bit<A: Allocator>(bitmap: &mut Vec<u8, A>, pba: u64) {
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
