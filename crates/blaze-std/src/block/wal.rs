//! Block-aligned ring Write-Ahead Log (WAL) over [`BlockIo`], `#![no_std]` and `#![blaze::sans_io]`.
//!
//! # Layout (`LBA base_lba .. base_lba + wal_blocks`, default `LBA 2..4098` = 16 MiB)
//!
//! Logical offsets form a monotonic 8-byte-aligned byte stream mapped modulo
//! `ring_bytes = wal_blocks * 4096` onto 4 KiB pages. Each framed record is:
//!
//! | Offset | Size | Field |
//! |---|---|---|
//! | `0..4` | 4 | `magic`: `b"BZWR"` |
//! | `4..8` | 4 | `flags`: `u32` (0) |
//! | `8..16` | 8 | `seq`: `u64` (strictly monotonic, starting at `1`) |
//! | `16..20` | 4 | `len`: `u32` (payload length in bytes) |
//! | `20..24` | 4 | `crc32`: `u32` (IEEE CRC-32 via `blaze_deflate::Crc32` over `hdr[0..20] \|\| payload`) |
//! | `24..24+align8(len)` | `align8(len)` | `payload` followed by 0..7 zero padding bytes |
//!
//! # Recovery & compaction
//!
//! The [`WalWatermark`] (`head_seq`, `head_offset`, `valid_bytes`) is persisted inside the
//! alternating superblock. On reopen, [`RingWal::recover`] replays strictly from
//! `(watermark.head_seq, watermark.head_offset)`, verifying magic, flags, sequential `seq`,
//! bounds, and CRC-32, stopping at the first torn or mismatched record (truncating torn tail
//! residue cleanly without ever corrupting the committed prefix).
//!
//! [`RingWal::compact_to_slab`] drains verified records directly into [`super::slab::AppendSlab`]
//! with zero re-hashing, returning the advanced [`WalWatermark`] for the next superblock flip.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_core::planted::{NoPlant, Planted};
use blaze_deflate::Crc32;
use blaze_own::Vec;

use super::io::{BlockIo, PAGE_BYTES, PageBuf, StoragePlant, core_error};
use super::slab::{AppendSlab, SlabOffset};
use super::{BlockError, BlockKind, BlockOp, Blocks, Lba, Range};

/// Magic tag of a framed ring-WAL record.
pub const WAL_MAGIC: [u8; 4] = *b"BZWR";

/// Fixed 8-byte-aligned header length of every WAL record (`24` bytes).
pub const WAL_RECORD_HEADER_LEN: usize = 24;

/// Default WAL region start LBA (immediately after the two 4 KiB superblock slots).
pub const DEFAULT_WAL_BASE_LBA: Lba = Lba(2);

/// Default WAL ring size: 4,096 blocks = 16 MiB.
pub const DEFAULT_WAL_BLOCKS: Blocks = Blocks(4096);

#[inline]
const fn align8(n: u64) -> Option<u64> {
    blaze_mem::align::checked_align_up_u64(n, 8)
}

#[inline]
fn record_crc32(header_prefix: &[u8; 20], payload: &[u8]) -> u32 {
    let mut crc = Crc32::new();
    crc.update(header_prefix);
    crc.update(payload);
    crc.finish()
}

/// Geometry of a ring WAL region on a [`BlockIo`] device.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WalConfig {
    /// First 4 KiB LBA of the ring (typically `Lba(2)`).
    pub base_lba: Lba,
    /// Number of 4 KiB blocks in the ring (must be `>= 1`).
    pub wal_blocks: Blocks,
}

impl WalConfig {
    /// Default 16 MiB ring starting at `Lba(2)`.
    pub const DEFAULT: Self = Self { base_lba: DEFAULT_WAL_BASE_LBA, wal_blocks: DEFAULT_WAL_BLOCKS };

    /// Total ring capacity in bytes (`wal_blocks * 4096`), checked.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn ring_bytes(self) -> Option<u64> {
        self.wal_blocks.0.checked_mul(PAGE_BYTES as u64)
    }

    fn validate(self, op: BlockOp) -> Result<u64, BlockError> {
        if self.wal_blocks.0 == 0 {
            return Err(core_error(op, None, BlockKind::InvalidArg { what: "wal_blocks must be >= 1" }));
        }
        let Some(ring_bytes) = self.ring_bytes() else {
            return Err(core_error(op, None, BlockKind::InvalidArg { what: "wal ring_bytes overflow" }));
        };
        if self.base_lba.plus(self.wal_blocks).is_none() {
            return Err(core_error(op, None, BlockKind::InvalidArg { what: "wal LBA range overflow" }));
        }
        Ok(ring_bytes)
    }
}

/// Superblock-persisted WAL watermark (`24` bytes little-endian).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WalWatermark {
    /// First uncompacted sequence number (`1` on a fresh device).
    pub head_seq: u64,
    /// Logical 8-byte-aligned byte offset corresponding to `head_seq`.
    pub head_offset: u64,
    /// Number of committed bytes from `head_offset` known at the last superblock flip.
    pub valid_bytes: u64,
}

impl WalWatermark {
    /// Fresh watermark for an empty device (`head_seq = 1, head_offset = 0, valid_bytes = 0`).
    pub const FRESH: Self = Self { head_seq: 1, head_offset: 0, valid_bytes: 0 };

    /// Serialized wire size in bytes (`24`).
    pub const WIRE_LEN: usize = 24;

    /// Physical LBA of the committed WAL tail (`head_offset + valid_bytes`) inside `config`.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn tail_lba(self, config: WalConfig) -> Lba {
        const _: () = assert!(PAGE_BYTES == 1 << 12);
        let Some(ring_bytes) = config.ring_bytes() else {
            return config.base_lba;
        };
        let Some(tail_phys) = self.head_offset.wrapping_add(self.valid_bytes).checked_rem(ring_bytes) else {
            return config.base_lba;
        };
        Lba(config.base_lba.0.wrapping_add(tail_phys >> 12))
    }

    /// Encode watermark into 24 little-endian bytes.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn to_le_bytes(self) -> [u8; Self::WIRE_LEN] {
        let [a0, a1, a2, a3, a4, a5, a6, a7] = self.head_seq.to_le_bytes();
        let [b0, b1, b2, b3, b4, b5, b6, b7] = self.head_offset.to_le_bytes();
        let [c0, c1, c2, c3, c4, c5, c6, c7] = self.valid_bytes.to_le_bytes();
        [
            a0, a1, a2, a3, a4, a5, a6, a7,
            b0, b1, b2, b3, b4, b5, b6, b7,
            c0, c1, c2, c3, c4, c5, c6, c7,
        ]
    }

    /// Decode watermark from 24 little-endian bytes.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn from_le_bytes(bytes: &[u8; Self::WIRE_LEN]) -> Self {
        let &[
            a0, a1, a2, a3, a4, a5, a6, a7,
            b0, b1, b2, b3, b4, b5, b6, b7,
            c0, c1, c2, c3, c4, c5, c6, c7,
        ] = bytes;
        let head_seq = u64::from_le_bytes([a0, a1, a2, a3, a4, a5, a6, a7]);
        let head_offset = u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]);
        let valid_bytes = u64::from_le_bytes([c0, c1, c2, c3, c4, c5, c6, c7]);
        Self { head_seq, head_offset, valid_bytes }
    }
}

/// One decoded WAL record yielded during replay.
pub struct WalRecord<A: Allocator> {
    pub seq: u64,
    pub logical_offset: u64,
    pub payload: Vec<u8, A>,
}

/// Summary of one compacted record moved from WAL to [`AppendSlab`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CompactedEntry {
    pub seq: u64,
    pub slab_offset: SlabOffset,
    pub len: u32,
}

/// Block-aligned ring WAL engine over [`BlockIo`].
pub struct RingWal<P: Planted<StoragePlant> = NoPlant> {
    config: WalConfig,
    ring_bytes: u64,
    head_seq: u64,
    head_offset: u64,
    next_seq: u64,
    write_offset: u64,
    /// Cached 4 KiB page containing `write_offset` when `write_offset % 4096 != 0`.
    tail_page: PageBuf,
    tail_ring_page: u64,
    tail_loaded: bool,
    plant: P,
}

impl RingWal<NoPlant> {
    /// Opens a fresh or existing WAL at `watermark` and recovers all valid records past
    /// `watermark.head_offset`, invoking `on_record(seq, payload)` for each verified record.
    pub fn recover<B: BlockIo, A: Allocator + Copy>(
        io: &mut B,
        config: WalConfig,
        watermark: WalWatermark,
        alloc: A,
        on_record: impl FnMut(u64, &[u8]),
    ) -> Result<Self, BlockError> {
        Self::recover_planted(io, config, watermark, alloc, NoPlant, on_record)
    }
}

impl<P: Planted<StoragePlant>> RingWal<P> {
    /// Opens and recovers the ring WAL with a planted-bug control `plant`.
    pub fn recover_planted<B: BlockIo, A: Allocator + Copy>(
        io: &mut B,
        config: WalConfig,
        watermark: WalWatermark,
        alloc: A,
        plant: P,
        mut on_record: impl FnMut(u64, &[u8]),
    ) -> Result<Self, BlockError> {
        let ring_bytes = config.validate(BlockOp::Open)?;
        if watermark.head_seq == 0 || !watermark.head_offset.is_multiple_of(8) {
            return Err(core_error(
                BlockOp::Open,
                None,
                BlockKind::InvalidArg { what: "WAL watermark head_seq must be >= 1 and head_offset 8-byte aligned" },
            ));
        }
        if watermark.valid_bytes > ring_bytes
            || !watermark.valid_bytes.is_multiple_of(8)
            || watermark.head_offset.checked_add(watermark.valid_bytes).is_none()
        {
            return Err(core_error(
                BlockOp::Open,
                None,
                BlockKind::InvalidArg { what: "WAL watermark valid_bytes out of bounds or unaligned" },
            ));
        }

        let mut wal = Self {
            config,
            ring_bytes,
            head_seq: watermark.head_seq,
            head_offset: watermark.head_offset,
            next_seq: watermark.head_seq,
            write_offset: watermark.head_offset,
            tail_page: PageBuf::zeroed(),
            tail_ring_page: 0,
            tail_loaded: false,
            plant,
        };

        let mut scratch = Vec::<u8, A>::new_in(alloc);
        let mut cursor = watermark.head_offset;
        let mut expected_seq = watermark.head_seq;
        let mut page_cache = PageBuf::zeroed();
        let mut cached_ring_page: Option<u64> = None;
        let mut saw_torn_tail = false;

        // Bounded progress (Rule 18): each valid record advances `cursor` by at least
        // `WAL_RECORD_HEADER_LEN` (24 bytes), so loop executes at most `ring_bytes / 24` times.
        loop {
            let consumed = cursor.saturating_sub(watermark.head_offset);
            if consumed.saturating_add(WAL_RECORD_HEADER_LEN as u64) > ring_bytes {
                break;
            }
            let Some(payload_start) = cursor.checked_add(WAL_RECORD_HEADER_LEN as u64) else {
                break;
            };

            let mut hdr = [0u8; WAL_RECORD_HEADER_LEN];
            wal.read_ring_bytes_cached(io, cursor, &mut hdr, &mut page_cache, &mut cached_ring_page)?;

            if hdr[0..4] != WAL_MAGIC {
                if hdr.iter().any(|&b| b != 0) {
                    saw_torn_tail = true;
                }
                break;
            }
            let flags = u32::from_le_bytes([hdr[4], hdr[5], hdr[6], hdr[7]]);
            if flags != 0 {
                saw_torn_tail = true;
                break;
            }
            let seq = u64::from_le_bytes([hdr[8], hdr[9], hdr[10], hdr[11], hdr[12], hdr[13], hdr[14], hdr[15]]);
            if seq != expected_seq {
                if seq > expected_seq {
                    saw_torn_tail = true;
                }
                break;
            }
            let len = u32::from_le_bytes([hdr[16], hdr[17], hdr[18], hdr[19]]);
            let stored_crc = u32::from_le_bytes([hdr[20], hdr[21], hdr[22], hdr[23]]);

            let Some(aligned_payload) = align8(u64::from(len)) else {
                saw_torn_tail = true;
                break;
            };
            let Some(total_len) = (WAL_RECORD_HEADER_LEN as u64).checked_add(aligned_payload) else {
                saw_torn_tail = true;
                break;
            };
            if consumed.saturating_add(total_len) > ring_bytes {
                saw_torn_tail = true;
                break;
            }

            let next_cursor = cursor.checked_add(total_len).ok_or_else(|| {
                core_error(BlockOp::Read, None, BlockKind::Corrupt { what: "WAL replay offset overflow" })
            })?;
            let payload_len = usize::try_from(len).map_err(|_| {
                core_error(BlockOp::Read, None, BlockKind::Corrupt { what: "WAL replay length exceeds usize" })
            })?;
            scratch.clear();
            scratch
                .try_reserve(payload_len)
                .map_err(|_| core_error(BlockOp::Read, None, BlockKind::InvalidArg { what: "WAL replay alloc failed" }))?;
            scratch.resize(payload_len, 0);

            if payload_len > 0 {
                wal.read_ring_bytes_cached(
                    io,
                    payload_start,
                    scratch.as_mut_slice(),
                    &mut page_cache,
                    &mut cached_ring_page,
                )?;
            }

            if !wal.plant.has(StoragePlant::SkipWalCrc) {
                let mut hdr_prefix = [0u8; 20];
                hdr_prefix.copy_from_slice(&hdr[0..20]);
                let computed = record_crc32(&hdr_prefix, scratch.as_slice());
                if computed != stored_crc {
                    // Torn or corrupt record tail: stop cleanly and scrub on disk so a later
                    // retry at the same `(cursor, seq)` can never resurrect a half-written record.
                    saw_torn_tail = true;
                    break;
                }
            }

            expected_seq = seq.checked_add(1).ok_or_else(|| {
                core_error(BlockOp::Read, None, BlockKind::Corrupt { what: "WAL replay sequence overflow" })
            })?;
            on_record(seq, scratch.as_slice());
            cursor = next_cursor;
        }

        wal.write_offset = cursor;
        wal.next_seq = expected_seq;
        wal.load_tail_page_clean(io, saw_torn_tail)?;
        Ok(wal)
    }

    /// Current WAL geometry.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn config(&self) -> WalConfig {
        self.config
    }

    /// Watermark representing the current active WAL state (ready to embed in superblock payload).
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn watermark(&self) -> WalWatermark {
        WalWatermark {
            head_seq: self.head_seq,
            head_offset: self.head_offset,
            valid_bytes: self.write_offset.saturating_sub(self.head_offset),
        }
    }

    /// Number of live uncompacted records currently in the WAL.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn pending_records(&self) -> u64 {
        self.next_seq.saturating_sub(self.head_seq)
    }

    /// Number of bytes currently occupied in the ring.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn used_bytes(&self) -> u64 {
        self.write_offset.saturating_sub(self.head_offset)
    }

    /// Remaining free bytes in the ring before compaction is required.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn free_bytes(&self) -> u64 {
        self.ring_bytes.saturating_sub(self.used_bytes())
    }

    /// Next sequence number to be assigned by [`RingWal::append`].
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn next_seq(&self) -> u64 {
        self.next_seq
    }

    /// Appends one CRC-32-framed record to the ring WAL and writes all touched 4 KiB pages to
    /// `io` (without calling `io.sync_all()`; the caller batches syncs or flips the superblock).
    ///
    /// Returns the assigned sequence number, or [`BlockKind::WalFull`] if the ring has no space.
    pub fn append<B: BlockIo>(&mut self, io: &mut B, payload: &[u8]) -> Result<u64, BlockError> {
        let Ok(payload_len_u32) = u32::try_from(payload.len()) else {
            return Err(core_error(BlockOp::Write, None, BlockKind::WalFull));
        };
        let Some(aligned_payload) = align8(u64::from(payload_len_u32)) else {
            return Err(core_error(BlockOp::Write, None, BlockKind::WalFull));
        };
        let Some(total_len) = (WAL_RECORD_HEADER_LEN as u64).checked_add(aligned_payload) else {
            return Err(core_error(BlockOp::Write, None, BlockKind::WalFull));
        };
        if self.used_bytes().saturating_add(total_len) > self.ring_bytes
            || self.write_offset.checked_add(total_len).is_none()
        {
            return Err(core_error(
                BlockOp::Write,
                Some(Range { at: self.config.base_lba, len: self.config.wal_blocks }),
                BlockKind::WalFull,
            ));
        }

        let seq = self.next_seq;
        let next_seq = seq.checked_add(1).ok_or_else(|| core_error(BlockOp::Write, None, BlockKind::WalFull))?;
        let mut hdr_prefix = [0u8; 20];
        hdr_prefix[0..4].copy_from_slice(&WAL_MAGIC);
        hdr_prefix[4..8].copy_from_slice(&0u32.to_le_bytes());
        hdr_prefix[8..16].copy_from_slice(&seq.to_le_bytes());
        hdr_prefix[16..20].copy_from_slice(&payload_len_u32.to_le_bytes());
        let crc = record_crc32(&hdr_prefix, payload);

        let mut hdr = [0u8; WAL_RECORD_HEADER_LEN];
        hdr[0..20].copy_from_slice(&hdr_prefix);
        hdr[20..24].copy_from_slice(&crc.to_le_bytes());

        let pad_len = (aligned_payload - u64::from(payload_len_u32)) as usize;
        let pad = [0u8; 8];

        let mut cursor = self.write_offset;
        self.write_stream_chunk(io, &mut cursor, &hdr)?;
        if !payload.is_empty() {
            self.write_stream_chunk(io, &mut cursor, payload)?;
        }
        if pad_len > 0 {
            self.write_stream_chunk(io, &mut cursor, &pad[..pad_len])?;
        }
        // Flush the active partial tail page so it reaches the block device's write path.
        if !cursor.is_multiple_of(PAGE_BYTES as u64) && self.tail_loaded {
            let lba = Lba(self.config.base_lba.0 + self.tail_ring_page);
            io.write_blocks(lba, self.tail_page.as_aligned())?;
        }

        self.write_offset = cursor;
        self.next_seq = next_seq;
        Ok(seq)
    }

    /// Drains all verified live records `[head_offset .. write_offset]` straight into `slab`
    /// without re-hashing their contents, returning `(entries, next_watermark)`.
    ///
    /// **Crash safety:** Does NOT mutate `self.head_seq`/`self.head_offset` yet! The caller must
    /// flush the slab (`slab.flush_tail(io)`), commit the superblock flip containing
    /// `next_watermark`, and only THEN call [`RingWal::commit_compaction(next_watermark)`].
    pub fn compact_to_slab<B: BlockIo, SP: Planted<StoragePlant>, A: Allocator + Copy>(
        &self,
        io: &mut B,
        slab: &mut AppendSlab<SP>,
        alloc: A,
    ) -> Result<(Vec<CompactedEntry, A>, WalWatermark), BlockError> {
        let mut entries = Vec::<CompactedEntry, A>::new_in(alloc);
        let mut scratch = Vec::<u8, A>::new_in(alloc);
        let mut page_cache = PageBuf::zeroed();
        let mut cached_ring_page: Option<u64> = None;

        let mut cursor = self.head_offset;
        let mut expected_seq = self.head_seq;

        while cursor < self.write_offset {
            let remaining = self.write_offset - cursor;
            let Some(payload_start) = cursor.checked_add(WAL_RECORD_HEADER_LEN as u64).filter(|&end| end <= self.write_offset) else {
                return Err(core_error(BlockOp::Read, None, BlockKind::Corrupt { what: "truncated WAL header" }));
            };
            let mut hdr = [0u8; WAL_RECORD_HEADER_LEN];
            self.read_ring_bytes_cached(io, cursor, &mut hdr, &mut page_cache, &mut cached_ring_page)?;

            if hdr[0..4] != WAL_MAGIC {
                return Err(core_error(BlockOp::Read, None, BlockKind::Corrupt { what: "WAL compaction magic mismatch" }));
            }
            let seq = u64::from_le_bytes([hdr[8], hdr[9], hdr[10], hdr[11], hdr[12], hdr[13], hdr[14], hdr[15]]);
            if seq != expected_seq {
                return Err(core_error(BlockOp::Read, None, BlockKind::Corrupt { what: "WAL compaction seq mismatch" }));
            }
            let len = u32::from_le_bytes([hdr[16], hdr[17], hdr[18], hdr[19]]);
            let Some(aligned_payload) = align8(u64::from(len)) else {
                return Err(core_error(BlockOp::Read, None, BlockKind::Corrupt { what: "WAL compaction len overflow" }));
            };
            let total_len = (WAL_RECORD_HEADER_LEN as u64).saturating_add(aligned_payload);

            if total_len > remaining {
                return Err(core_error(BlockOp::Read, None, BlockKind::Corrupt { what: "truncated WAL record" }));
            }
            expected_seq = seq.checked_add(1).ok_or_else(|| {
                core_error(BlockOp::Read, None, BlockKind::Corrupt { what: "WAL compaction sequence overflow" })
            })?;
            let payload_len = usize::try_from(len).map_err(|_| {
                core_error(BlockOp::Read, None, BlockKind::Corrupt { what: "WAL compaction length exceeds usize" })
            })?;
            scratch.clear();
            scratch
                .try_reserve(payload_len)
                .map_err(|_| core_error(BlockOp::Read, None, BlockKind::InvalidArg { what: "WAL compaction alloc failed" }))?;
            scratch.resize(payload_len, 0);
            if payload_len > 0 {
                self.read_ring_bytes_cached(
                    io,
                    payload_start,
                    scratch.as_mut_slice(),
                    &mut page_cache,
                    &mut cached_ring_page,
                )?;
            }

            let slab_offset = slab.append(io, scratch.as_slice())?;
            entries
                .try_push(CompactedEntry { seq, slab_offset, len })
                .map_err(|_| core_error(BlockOp::Write, None, BlockKind::InvalidArg { what: "WAL compaction vec alloc failed" }))?;

            cursor += total_len;
        }

        let next_watermark = WalWatermark {
            head_seq: self.next_seq,
            head_offset: self.write_offset,
            valid_bytes: 0,
        };
        Ok((entries, next_watermark))
    }

    /// Advances the in-memory WAL head watermark AFTER a durable superblock flip has committed
    /// the compacted slab cursor and `next_watermark`.
    pub fn commit_compaction(&mut self, next_watermark: WalWatermark) -> Result<(), BlockError> {
        if next_watermark.head_offset < self.head_offset || next_watermark.head_offset > self.write_offset {
            return Err(core_error(
                BlockOp::Write,
                None,
                BlockKind::InvalidArg { what: "compaction watermark outside live WAL range" },
            ));
        }
        self.head_seq = next_watermark.head_seq;
        self.head_offset = next_watermark.head_offset;
        Ok(())
    }

    fn load_tail_page_clean<B: BlockIo>(&mut self, io: &mut B, scrub_torn_tail: bool) -> Result<(), BlockError> {
        let in_page = (self.write_offset % PAGE_BYTES as u64) as usize;
        let ring_page = (self.write_offset % self.ring_bytes) / PAGE_BYTES as u64;
        self.tail_ring_page = ring_page;
        if in_page == 0 {
            self.tail_page.clear();
            self.tail_loaded = false;
            if scrub_torn_tail {
                let lba = Lba(self.config.base_lba.0 + ring_page);
                io.write_blocks(lba, self.tail_page.as_aligned())?;
                io.sync_all()?;
            }
            return Ok(());
        }
        let lba = Lba(self.config.base_lba.0 + ring_page);
        io.read_blocks(lba, self.tail_page.as_aligned_mut())?;
        // Zero uncommitted tail bytes past the recovered valid prefix so stale/torn residue is
        // cleanly overwritten and can never combine with a future torn write to resurrect an
        // aborted record.
        self.tail_page.as_mut_slice()[in_page..].fill(0);
        self.tail_loaded = true;
        if scrub_torn_tail {
            io.write_blocks(lba, self.tail_page.as_aligned())?;
            io.sync_all()?;
        }
        Ok(())
    }

    fn write_stream_chunk<B: BlockIo>(
        &mut self,
        io: &mut B,
        cursor: &mut u64,
        mut data: &[u8],
    ) -> Result<(), BlockError> {
        while !data.is_empty() {
            let phys = *cursor % self.ring_bytes;
            let ring_page = phys / PAGE_BYTES as u64;
            let in_page = (phys % PAGE_BYTES as u64) as usize;

            if !self.tail_loaded || self.tail_ring_page != ring_page {
                self.tail_page.clear();
                self.tail_ring_page = ring_page;
                self.tail_loaded = true;
            }

            let space = PAGE_BYTES - in_page;
            let take = data.len().min(space);
            self.tail_page.as_mut_slice()[in_page..in_page + take].copy_from_slice(&data[..take]);
            data = &data[take..];
            *cursor = cursor.saturating_add(take as u64);

            if in_page + take == PAGE_BYTES {
                let lba = Lba(self.config.base_lba.0 + ring_page);
                io.write_blocks(lba, self.tail_page.as_aligned())?;
                self.tail_page.clear();
                self.tail_loaded = false;
            }
        }
        Ok(())
    }

    fn read_ring_bytes_cached<B: BlockIo>(
        &self,
        io: &mut B,
        mut logical_off: u64,
        mut dst: &mut [u8],
        page_cache: &mut PageBuf,
        cached_ring_page: &mut Option<u64>,
    ) -> Result<(), BlockError> {
        while !dst.is_empty() {
            let phys = logical_off % self.ring_bytes;
            let ring_page = phys / PAGE_BYTES as u64;
            let in_page = (phys % PAGE_BYTES as u64) as usize;

            if *cached_ring_page != Some(ring_page) {
                let lba = Lba(self.config.base_lba.0 + ring_page);
                io.read_blocks(lba, page_cache.as_aligned_mut())?;
                *cached_ring_page = Some(ring_page);
            }

            let avail = PAGE_BYTES - in_page;
            let take = dst.len().min(avail);
            dst[..take].copy_from_slice(&page_cache.as_slice()[in_page..in_page + take]);
            dst = &mut dst[take..];
            logical_off = logical_off.saturating_add(take as u64);
        }
        Ok(())
    }
}
