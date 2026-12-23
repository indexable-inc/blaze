//! Append-only 8-byte-aligned content slab over [`BlockIo`], `#![no_std]` and `#![blaze::sans_io]`.
//!
//! # Layout (`LBA base_lba .. base_lba + max_blocks`, default `LBA 2 + wal_blocks ..`)
//!
//! - Every appended slice starts at an 8-byte-aligned [`SlabOffset`] relative to `base_lba` and
//!   is zero-padded to the next 8-byte boundary.
//! - Partial 4 KiB tail writes are buffered in an in-memory [`PageBuf`] so bursts of small
//!   appends coalesce into full 4 KiB page writes; [`AppendSlab::flush_tail`] writes any dirty
//!   partial tail page before `sync_all()` / superblock flip.
//! - Reads support both zero-copy slices through [`BlockIoExt::mapped_slice`] (when the range
//!   lies in already-flushed pages of a memory-mapped file) and [`Frame`]-allocated
//!   [`AlignedMut::in_frame`] reads for `O_DIRECT` / simulated devices.

#![blaze::sans_io]

use blaze_core::planted::{NoPlant, Planted};
use blaze_mem::Frame;

use super::io::{BlockIo, BlockIoExt, PAGE_BYTES, PageBuf, StoragePlant, core_error};
use super::{AlignedMut, BlockError, BlockKind, BlockOp, BlockSize, Blocks, Lba, Range};
use crate::int::Int;

/// Byte offset relative to the start of the content slab (always 8-byte aligned).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SlabOffset(pub u64);

impl SlabOffset {
    /// Absolute byte offset on the backing device given `config`.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn device_byte_offset(self, config: SlabConfig) -> Option<u64> {
        match config.base_lba.offset(BlockSize::PAGE) {
            Some(base) => base.checked_add(self.0),
            None => None,
        }
    }
}

/// Geometry of the append-only slab region on a [`BlockIo`] device.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlabConfig {
    /// First 4 KiB LBA of the slab (typically `Lba(2 + wal_blocks)`).
    pub base_lba: Lba,
    /// Maximum addressable 4 KiB blocks in this slab region.
    pub max_blocks: Blocks,
}

impl SlabConfig {
    /// Maximum byte length of the slab region.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn max_bytes(self) -> Option<u64> {
        self.max_blocks.0.checked_mul(BlockSize::PAGE.bytes())
    }

    fn validate(self, op: BlockOp) -> Result<u64, BlockError> {
        let Some(max_bytes) = self.max_bytes() else {
            return Err(core_error(op, None, BlockKind::InvalidArg { what: "slab max_bytes overflow" }));
        };
        if self.base_lba.plus(self.max_blocks).is_none() {
            return Err(core_error(op, None, BlockKind::InvalidArg { what: "slab LBA range overflow" }));
        }
        Ok(max_bytes)
    }
}

#[inline]
const fn align8(n: u64) -> Option<u64> {
    blaze_mem::align::checked_align_up_u64(n, 8)
}

/// Append-only 8-byte-aligned content slab with 4 KiB page-tail buffering.
pub struct AppendSlab<P: Planted<StoragePlant> = NoPlant> {
    config: SlabConfig,
    max_bytes: u64,
    write_cursor: u64,
    tail_page: PageBuf,
    tail_page_idx: u64,
    tail_loaded: bool,
    tail_dirty: bool,
    _plant: P,
}

impl AppendSlab<NoPlant> {
    /// Opens the slab at the durable `committed_cursor` (from the alternating superblock).
    pub fn open<B: BlockIo>(
        io: &mut B,
        config: SlabConfig,
        committed_cursor: u64,
    ) -> Result<Self, BlockError> {
        Self::open_planted(io, config, committed_cursor, NoPlant)
    }
}

impl<P: Planted<StoragePlant>> AppendSlab<P> {
    /// Opens the slab at `committed_cursor` with a planted-bug control `plant`.
    pub fn open_planted<B: BlockIo>(
        io: &mut B,
        config: SlabConfig,
        committed_cursor: u64,
        plant: P,
    ) -> Result<Self, BlockError> {
        let max_bytes = config.validate(BlockOp::Open)?;
        if committed_cursor % 8 != 0 || committed_cursor > max_bytes {
            return Err(core_error(
                BlockOp::Open,
                None,
                BlockKind::InvalidArg { what: "slab cursor unaligned or past end" },
            ));
        }

        let mut slab = Self {
            config,
            max_bytes,
            write_cursor: committed_cursor,
            tail_page: PageBuf::zeroed(),
            tail_page_idx: committed_cursor / BlockSize::PAGE.bytes(),
            tail_loaded: false,
            tail_dirty: false,
            _plant: plant,
        };

        let in_page = (committed_cursor % BlockSize::PAGE.bytes()).truncate_to::<usize>();
        if in_page != 0 {
            let lba = Lba(config.base_lba.0 + slab.tail_page_idx);
            io.read_blocks(lba, slab.tail_page.as_aligned_mut())?;
            // Zero any uncommitted bytes past `committed_cursor` left by a prior crash.
            slab.tail_page.as_mut_slice()[in_page..].fill(0);
            slab.tail_loaded = true;
        }

        Ok(slab)
    }

    /// Slab geometry.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn config(&self) -> SlabConfig {
        self.config
    }

    /// Current monotonic 8-byte-aligned write cursor (bytes from `base_lba`).
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn cursor(&self) -> u64 {
        self.write_cursor
    }

    /// Whether the buffered 4 KiB tail page has unflushed bytes.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn has_dirty_tail(&self) -> bool {
        self.tail_dirty
    }

    /// Appends `data` (zero-padded to 8-byte alignment) and returns its [`SlabOffset`].
    ///
    /// Full 4 KiB pages are written immediately via [`BlockIo::write_blocks`]; any partial tail
    /// page stays buffered until filled or flushed with [`AppendSlab::flush_tail`].
    pub fn append<B: BlockIo>(&mut self, io: &mut B, data: &[u8]) -> Result<SlabOffset, BlockError> {
        let Some(aligned_len) = align8(data.len().widen_to::<u64>()) else {
            return Err(core_error(BlockOp::Write, None, BlockKind::Past { size: self.config.max_blocks }));
        };
        let Some(new_cursor) = self.write_cursor.checked_add(aligned_len) else {
            return Err(core_error(BlockOp::Write, None, BlockKind::Past { size: self.config.max_blocks }));
        };
        if new_cursor > self.max_bytes {
            return Err(core_error(
                BlockOp::Write,
                Some(Range {
                    at: Lba(self.config.base_lba.0 + self.write_cursor / BlockSize::PAGE.bytes()),
                    len: Blocks(
                        aligned_len / BlockSize::PAGE.bytes() + u64::from(aligned_len % BlockSize::PAGE.bytes() != 0),
                    ),
                }),
                BlockKind::Past { size: self.config.max_blocks },
            ));
        }

        let offset = SlabOffset(self.write_cursor);
        let pad_len = (aligned_len - data.len().widen_to::<u64>()).truncate_to::<usize>();
        let pad = [0u8; 8];

        let mut cursor = self.write_cursor;
        if !data.is_empty() {
            self.write_chunk(io, &mut cursor, data)?;
        }
        if pad_len > 0 {
            self.write_chunk(io, &mut cursor, &pad[..pad_len])?;
        }
        self.write_cursor = cursor;
        Ok(offset)
    }

    /// Writes the dirty partial 4 KiB tail page (if any) via [`BlockIo::write_blocks`].
    ///
    /// Does not call `io.sync_all()`; call before [`super::AlternatingSuperblock::commit_flip`].
    pub fn flush_tail<B: BlockIo>(&mut self, io: &mut B) -> Result<(), BlockError> {
        if self.tail_dirty && self.tail_loaded {
            let lba = Lba(self.config.base_lba.0 + self.tail_page_idx);
            io.write_blocks(lba, self.tail_page.as_aligned())?;
            self.tail_dirty = false;
        }
        Ok(())
    }

    /// Zero-copy read slice from `io.mapped_slice` when the requested range is already flushed to
    /// the backing file and `io` provides a read-only memory mapping.
    #[inline]
    pub fn read_mapped<'a, B: BlockIoExt>(
        &self,
        io: &'a B,
        offset: SlabOffset,
        len: usize,
    ) -> Option<&'a [u8]> {
        let end = offset.0.checked_add(len.widen_to::<u64>())?;
        if end > self.write_cursor {
            return None;
        }
        if self.tail_dirty {
            let dirty_start = self.tail_page_idx.checked_mul(BlockSize::PAGE.bytes())?;
            if end > dirty_start {
                return None;
            }
        }
        let dev_off = offset.device_byte_offset(self.config)?;
        io.mapped_slice(dev_off, len)
    }

    /// Reads `len` bytes starting at `offset` into a freshly allocated 4 KiB-aligned buffer inside
    /// `frame` (`AlignedMut::in_frame`), returning the exact subslice `&'a [u8]`.
    pub fn read_in_frame<'a, B: BlockIo>(
        &self,
        io: &mut B,
        frame: &'a Frame,
        offset: SlabOffset,
        len: usize,
    ) -> Result<&'a [u8], BlockError> {
        let Some(end) = offset.0.checked_add(len.widen_to::<u64>()) else {
            return Err(core_error(BlockOp::Read, None, BlockKind::Past { size: self.config.max_blocks }));
        };
        if end > self.write_cursor {
            return Err(core_error(BlockOp::Read, None, BlockKind::Past { size: self.config.max_blocks }));
        }
        if len == 0 {
            return Ok(&[]);
        }

        let first_page = offset.0 / BlockSize::PAGE.bytes();
        let last_page = (end - 1) / BlockSize::PAGE.bytes();
        let page_count = last_page - first_page + 1;
        let in_first_page = (offset.0 % BlockSize::PAGE.bytes()).truncate_to::<usize>();

        let mut buf = AlignedMut::in_frame(frame, Blocks(page_count), BlockSize::PAGE, "bstd::block::slab")
            .map_err(|stopped| core_error(BlockOp::Read, None, BlockKind::Stopped(stopped)))?;

        // Read every page from `io` except a dirty in-memory tail page (copied directly below).
        let dirty_tail = self.tail_dirty && self.tail_loaded && self.tail_page_idx >= first_page && self.tail_page_idx <= last_page;
        if !dirty_tail {
            let lba = Lba(self.config.base_lba.0 + first_page);
            io.read_blocks(lba, buf.as_aligned_mut_reborrow())?;
        } else {
            // Read prefix pages before the dirty tail page, then copy the dirty tail page.
            let prefix_pages = self.tail_page_idx - first_page;
            // The frame already holds all page_count pages, including this tail.
            let prefix_bytes = prefix_pages.truncate_to::<usize>() * PAGE_BYTES;
            if prefix_bytes > 0 {
                let prefix_aligned = AlignedMut {
                    bytes: &mut buf.bytes_mut()[..prefix_bytes],
                    size: BlockSize::PAGE,
                };
                io.read_blocks(Lba(self.config.base_lba.0 + first_page), prefix_aligned)?;
            }
            buf.bytes_mut()[prefix_bytes..prefix_bytes + PAGE_BYTES].copy_from_slice(self.tail_page.as_slice());
        }

        let slice = buf.into_bytes();
        Ok(&slice[in_first_page..in_first_page + len])
    }

    /// Reads `out.len()` bytes starting at `offset` directly into `out`, using zero-copy
    /// `mapped_slice` when available and falling back to page reads otherwise.
    pub fn read_into<B: BlockIoExt>(
        &self,
        io: &mut B,
        offset: SlabOffset,
        mut out: &mut [u8],
    ) -> Result<(), BlockError> {
        let Some(end) = offset.0.checked_add(out.len().widen_to::<u64>()) else {
            return Err(core_error(BlockOp::Read, None, BlockKind::Past { size: self.config.max_blocks }));
        };
        if end > self.write_cursor {
            return Err(core_error(BlockOp::Read, None, BlockKind::Past { size: self.config.max_blocks }));
        }
        if out.is_empty() {
            return Ok(());
        }
        if let Some(mapped) = self.read_mapped(io, offset, out.len()) {
            out.copy_from_slice(mapped);
            return Ok(());
        }

        let mut page_buf = PageBuf::zeroed();
        let mut cursor = offset.0;
        while !out.is_empty() {
            let page_idx = cursor / BlockSize::PAGE.bytes();
            let in_page = (cursor % BlockSize::PAGE.bytes()).truncate_to::<usize>();
            let take = out.len().min(PAGE_BYTES - in_page);

            if self.tail_dirty && self.tail_loaded && page_idx == self.tail_page_idx {
                out[..take].copy_from_slice(&self.tail_page.as_slice()[in_page..in_page + take]);
            } else {
                let lba = Lba(self.config.base_lba.0 + page_idx);
                io.read_blocks(lba, page_buf.as_aligned_mut())?;
                out[..take].copy_from_slice(&page_buf.as_slice()[in_page..in_page + take]);
            }

            out = &mut out[take..];
            cursor = cursor.saturating_add(take.widen_to::<u64>());
        }
        Ok(())
    }

    fn write_chunk<B: BlockIo>(
        &mut self,
        io: &mut B,
        cursor: &mut u64,
        mut data: &[u8],
    ) -> Result<(), BlockError> {
        while !data.is_empty() {
            let page_idx = *cursor / BlockSize::PAGE.bytes();
            let in_page = (*cursor % BlockSize::PAGE.bytes()).truncate_to::<usize>();

            if !self.tail_loaded || self.tail_page_idx != page_idx {
                self.tail_page.clear();
                self.tail_page_idx = page_idx;
                self.tail_loaded = true;
                self.tail_dirty = false;
            }

            let space = PAGE_BYTES - in_page;
            let take = data.len().min(space);
            self.tail_page.as_mut_slice()[in_page..in_page + take].copy_from_slice(&data[..take]);
            self.tail_dirty = true;
            data = &data[take..];
            *cursor = cursor.saturating_add(take.widen_to::<u64>());

            if in_page + take == PAGE_BYTES {
                let lba = Lba(self.config.base_lba.0 + page_idx);
                io.write_blocks(lba, self.tail_page.as_aligned())?;
                self.tail_page.clear();
                self.tail_page_idx = page_idx + 1;
                self.tail_loaded = false;
                self.tail_dirty = false;
            }
        }
        Ok(())
    }
}
