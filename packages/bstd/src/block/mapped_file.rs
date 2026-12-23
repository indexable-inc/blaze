//! Default local CLI [`BlockIo`] driver: single preallocated file with read-only `mmap` window,
//! `pwrite`, and `F_FULLFSYNC` (macOS) / `fdatasync` (Linux), built exclusively on `blaze-sys`
//! (zero `libc`, `#![no_std]`).
//!
//! - **Page-cache-only reads (Rule 51):** maintains a read-only `MAP_SHARED` mapping over the
//!   container file so [`BlockIoExt::mapped_slice`] returns zero-copy slices directly from the
//!   kernel page cache without any userspace cache.
//! - **Coherent writes:** `write_blocks` uses positional `pwrite` on the same file descriptor
//!   (unified page cache on macOS and Linux).
//! - **Preallocation:** uses `fcntl(F_PREALLOCATE | F_ALLOCATEALL)` + `ftruncate` on macOS and
//!   `fallocate` + `ftruncate` on Linux so writes do not trigger lazy block allocation during
//!   hot commits.
//! - **Durability:** `sync_all` calls `F_FULLFSYNC` on macOS (flushing the NVMe drive cache) and
//!   `fdatasync` on Linux.

#![expect(
    unsafe_code,
    reason = "read-only mmap/munmap window over a single owned file descriptor via blaze-sys, each with its SAFETY"
)]

use core::ptr::NonNull;

use blaze_core::DirName;
use blaze_sys::posix::io::{MapFlags, OpenFlags, OwnedFd, Prot, ftruncate, mmap, munmap, open, pread, pwrite};
use blaze_sys::posix::proc::stat_fd;
use blaze_sys::{Errno, Fd, Path as SysPath};

use super::io::{BlockIo, BlockIoExt, check_page_buffer};
use super::{Aligned, AlignedMut, BlockError, BlockKind, BlockOp, BlockSize, Blocks, Lba, Range};
use crate::int::Int;
use blaze_runtime::retry_intr;

/// Maximum syscall retries on `EINTR` or partial `pread`/`pwrite` per call (bounded progress, Rule 18).
const MAX_IO_ITERS: usize = 64;

/// Default local CLI block-storage driver over one preallocated file via `blaze-sys`.
pub struct MappedFileIo {
    fd: OwnedFd,
    map_ptr: Option<NonNull<u8>>,
    map_len: usize,
    total_pages: Blocks,
    device: DirName,
}

impl MappedFileIo {
    /// Opens or creates the container file at `path`, ensuring it is at least `min_blocks` 4 KiB
    /// pages long (preallocated and synced on creation/growth) and mapped read-only.
    ///
    /// The container requires exclusive write access. Other handles, including copies of
    /// the raw descriptor, must not truncate the file or modify borrowed mapped bytes.
    pub fn open_or_create(path: SysPath<'_>, min_blocks: Blocks) -> Result<Self, BlockError> {
        if min_blocks.0 < 2 {
            return Err(errno_err(
                &DirName::Root,
                BlockOp::Open,
                None,
                BlockKind::InvalidArg { what: "MappedFileIo requires at least 2 blocks (for alternating superblocks)" },
            ));
        }

        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::CLOSE_ON_EXEC;
        let fd = retry_intr(|| open(path, flags, 0o644))
            .map_err(|e| sys_err(&DirName::Root, BlockOp::Open, None, "open", e))?;

        let stat = retry_intr(|| stat_fd(fd.fd()))
            .map_err(|e| sys_err(&DirName::Root, BlockOp::Open, None, "fstat", e))?;
        let current_bytes = u64::try_from(stat.st_size).map_err(|_| {
            errno_err(&DirName::Root, BlockOp::Open, None, BlockKind::InvalidArg { what: "negative file size" })
        })?;
        if current_bytes % BlockSize::PAGE.bytes() != 0 {
            return Err(errno_err(
                &DirName::Root,
                BlockOp::Open,
                None,
                BlockKind::Short { moved: current_bytes },
            ));
        }

        let min_bytes = min_blocks.0.checked_mul(BlockSize::PAGE.bytes()).ok_or_else(|| {
            errno_err(
                &DirName::Root,
                BlockOp::Open,
                None,
                BlockKind::InvalidArg { what: "min_blocks byte size overflow" },
            )
        })?;
        let target_bytes = current_bytes.max(min_bytes);
        if target_bytes > current_bytes {
            preallocate_and_extend(fd.fd(), current_bytes, target_bytes, &DirName::Root, BlockOp::Open)?;
            sync_fd(fd.fd(), &DirName::Root, BlockOp::Open)?;
        }

        let total_pages = Blocks(target_bytes / BlockSize::PAGE.bytes());
        let mut io = Self {
            fd,
            map_ptr: None,
            map_len: 0,
            total_pages,
            device: DirName::Root,
        };
        io.remap_read_only(target_bytes, BlockOp::Open)?;
        Ok(io)
    }

    /// Grows the backing container file to at least `new_total_blocks` 4 KiB pages, preallocates
    /// the added range, syncs, and refreshes the read-only `mmap` window.
    pub fn grow(&mut self, new_total_blocks: Blocks) -> Result<(), BlockError> {
        let old_bytes = self.total_pages.0 * BlockSize::PAGE.bytes();
        if new_total_blocks.0 <= self.total_pages.0 {
            // A previous extension may have synced successfully but failed to map.
            // Retry just the mapping, without allocating the same space again.
            if self.map_ptr.is_none() {
                return self.remap_read_only(old_bytes, BlockOp::Write);
            }
            return Ok(());
        }
        let new_bytes = new_total_blocks.0.checked_mul(BlockSize::PAGE.bytes()).ok_or_else(|| {
            errno_err(
                &self.device,
                BlockOp::Write,
                None,
                BlockKind::InvalidArg { what: "grow new_total_blocks overflow" },
            )
        })?;

        preallocate_and_extend(self.fd.fd(), old_bytes, new_bytes, &self.device, BlockOp::Write)?;
        sync_fd(self.fd.fd(), &self.device, BlockOp::Write)?;
        self.total_pages = new_total_blocks;
        self.remap_read_only(new_bytes, BlockOp::Write)
    }

    /// Raw file descriptor borrowed for diagnostics or kernel queries.
    #[inline]
    pub const fn fd(&self) -> Fd {
        self.fd.fd()
    }

    fn unmap(&mut self) {
        if let Some(ptr) = self.map_ptr.take() {
            let len = self.map_len;
            self.map_len = 0;
            if len > 0 {
                // SAFETY: `ptr..ptr+len` is exclusively owned by `self` and no `&[u8]` borrow can
                // live across `&mut self`.
                let _ = unsafe { munmap(ptr, len) };
            }
        }
    }

    fn remap_read_only(&mut self, file_bytes: u64, op: BlockOp) -> Result<(), BlockError> {
        self.unmap();
        let len = usize::try_from(file_bytes).map_err(|_| {
            errno_err(&self.device, op, None, BlockKind::InvalidArg { what: "file exceeds usize address space" })
        })?;
        if len == 0 {
            return Ok(());
        }
        // SAFETY: `None` hint lets the kernel choose a fresh read-only mapping for `self.fd`.
        let ptr = unsafe { mmap(None, len, Prot::READ, MapFlags::SHARED, Some(self.fd.fd()), 0) }
            .map_err(|e| sys_err(&self.device, op, None, "mmap", e))?;
        self.map_ptr = Some(ptr);
        self.map_len = len;
        Ok(())
    }

    fn check_range(&self, op: BlockOp, at: Lba, pages: Blocks) -> Result<u64, BlockError> {
        match at.plus(pages) {
            Some(end) if end.0 <= self.total_pages.0 => {
                at.0.checked_mul(BlockSize::PAGE.bytes()).ok_or_else(|| {
                    errno_err(
                        &self.device,
                        op,
                        Some(Range { at, len: pages }),
                        BlockKind::Past { size: self.total_pages },
                    )
                })
            }
            Some(_) | None => Err(errno_err(
                &self.device,
                op,
                Some(Range { at, len: pages }),
                BlockKind::Past { size: self.total_pages },
            )),
        }
    }
}

impl Drop for MappedFileIo {
    fn drop(&mut self) {
        self.unmap();
    }
}

impl BlockIo for MappedFileIo {
    fn read_blocks(&mut self, at: Lba, mut into: AlignedMut<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&self.device, BlockOp::Read, at, into.size(), into.bytes().len())?;
        let offset = self.check_range(BlockOp::Read, at, pages)?;
        let len = into.bytes().len();

        if let Some(mapped) = self.mapped_slice(offset, len) {
            into.bytes_mut().copy_from_slice(mapped);
            return Ok(());
        }

        let buf = into.bytes_mut();
        let mut done = 0usize;
        for _ in 0..MAX_IO_ITERS {
            if done == buf.len() {
                return Ok(());
            }
            match pread(self.fd.fd(), &mut buf[done..], offset + done.widen_to::<u64>()) {
                Ok(0) => break,
                Ok(n) => done += n,
                Err(Errno::Intr) => continue,
                Err(e) => return Err(sys_err(&self.device, BlockOp::Read, Some(Range { at, len: pages }), "pread", e)),
            }
        }
        if done == len {
            return Ok(());
        }
        Err(errno_err(
            &self.device,
            BlockOp::Read,
            Some(Range { at, len: pages }),
            BlockKind::Short { moved: done.widen_to::<u64>() },
        ))
    }

    fn write_blocks(&mut self, at: Lba, from: Aligned<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&self.device, BlockOp::Write, at, from.size(), from.bytes().len())?;
        let offset = self.check_range(BlockOp::Write, at, pages)?;
        let bytes = from.bytes();

        let mut done = 0usize;
        for _ in 0..MAX_IO_ITERS {
            if done == bytes.len() {
                return Ok(());
            }
            match pwrite(self.fd.fd(), &bytes[done..], offset + done.widen_to::<u64>()) {
                Ok(0) => break,
                Ok(n) => done += n,
                Err(Errno::Intr) => continue,
                Err(e) => return Err(sys_err(&self.device, BlockOp::Write, Some(Range { at, len: pages }), "pwrite", e)),
            }
        }
        if done == bytes.len() {
            return Ok(());
        }
        Err(errno_err(
            &self.device,
            BlockOp::Write,
            Some(Range { at, len: pages }),
            BlockKind::Short { moved: done.widen_to::<u64>() },
        ))
    }

    fn sync_all(&mut self) -> Result<(), BlockError> {
        sync_fd(self.fd.fd(), &self.device, BlockOp::Flush)
    }
}

impl BlockIoExt for MappedFileIo {
    fn total_blocks(&self) -> Blocks {
        self.total_pages
    }

    fn mapped_slice(&self, byte_offset: u64, len: usize) -> Option<&[u8]> {
        let ptr = self.map_ptr?;
        let start = usize::try_from(byte_offset).ok()?;
        let end = start.checked_add(len)?;
        if end > self.map_len || isize::try_from(len).is_err() {
            return None;
        }
        // SAFETY: the requested range fits the live mapping and the slice size limit.
        // Writes and unmapping require &mut self. As documented on open_or_create,
        // external handles must neither truncate the file nor write the borrowed bytes.
        Some(unsafe { core::slice::from_raw_parts(ptr.as_ptr().wrapping_add(start), len) })
    }
}

fn preallocate_and_extend(
    fd: Fd,
    current_bytes: u64,
    target_bytes: u64,
    device: &DirName,
    op: BlockOp,
) -> Result<(), BlockError> {
    let delta = target_bytes.saturating_sub(current_bytes);
    if delta > 0 {
        #[cfg(target_os = "macos")]
        {
            blaze_sys::macos_block::preallocate(fd, delta)
                .map_err(|e| sys_err(device, op, None, "F_PREALLOCATE", e))?;
        }
        #[cfg(target_os = "linux")]
        {
            use blaze_sys::posix::io::{FallocateFlags, fallocate};
            retry_intr(|| fallocate(fd, FallocateFlags::NONE, current_bytes, delta))
                .map_err(|e| sys_err(device, op, None, "fallocate", e))?;
        }
    }
    retry_intr(|| ftruncate(fd, target_bytes)).map_err(|e| sys_err(device, op, None, "ftruncate", e))
}

fn sync_fd(fd: Fd, device: &DirName, op: BlockOp) -> Result<(), BlockError> {
    #[cfg(target_os = "macos")]
    {
        retry_intr(|| blaze_sys::posix::io::full_fsync(fd)).map_err(|e| sys_err(device, op, None, "F_FULLFSYNC", e))
    }
    #[cfg(target_os = "linux")]
    {
        retry_intr(|| blaze_sys::linux::fdatasync(fd)).map_err(|e| sys_err(device, op, None, "fdatasync", e))
    }
}

fn sys_err(
    device: &DirName,
    op: BlockOp,
    range: Option<Range>,
    call: &'static str,
    errno: Errno,
) -> BlockError {
    errno_err(device, op, range, BlockKind::Errno { call, code: errno.raw() })
}

fn errno_err(device: &DirName, op: BlockOp, range: Option<Range>, kind: BlockKind) -> BlockError {
    BlockError { device: device.clone(), range, op, kind }
}
