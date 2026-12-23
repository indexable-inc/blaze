//! Linux 128-core server [`BlockIo`] driver: `O_DIRECT` + `io_uring` (`IORING_OP_READ`,
//! `IORING_OP_WRITE`, `IORING_OP_FSYNC`) with `RWF_DSYNC` / `RWF_ATOMIC` support over a
//! preallocated file or raw `/dev/nvme*` block device, built exclusively on `blaze-sys` (zero
//! `libc`, `#![no_std]`).

#![cfg(target_os = "linux")]
#![expect(
    unsafe_code,
    reason = "io_uring ring mmap and SQE/CQE ring protocol over raw Linux syscalls via blaze-sys, each with its SAFETY"
)]

use core::ptr::NonNull;
use core::sync::atomic::{AtomicU32, Ordering};

use blaze_core::DirName;
use blaze_sys::linux::{
    self, EnterFlags, MapFlags, OpenFlags, OwnedFd, Prot, QueueFact, RWF_ATOMIC, RWF_DSYNC, SetupFlags, UringParams,
    atomic_write_bounds, block_logical, block_numbers, block_physical, block_size, ftruncate, io_uring_enter,
    io_uring_setup, mmap, munmap, openat, sysfs_queue,
};
use blaze_sys::posix::io::{FallocateFlags, fallocate};
use blaze_sys::{Errno, Fd, Path as SysPath};

use super::io::{BlockIo, BlockIoExt, check_page_buffer};
use super::raw::{Cache, RawFacts};
use super::{Aligned, AlignedMut, BlockError, BlockKind, BlockOp, BlockSize, Blocks, DeviceFacts, Lba, Range};
use crate::int::{Int, idx};
use blaze_runtime::retry_intr;

/// `IORING_OP_FSYNC` (linux/io_uring.h).
const IORING_OP_FSYNC: u8 = 3;
/// `IORING_OP_READ` (linux/io_uring.h).
const IORING_OP_READ: u8 = 22;
/// `IORING_OP_WRITE` (linux/io_uring.h).
const IORING_OP_WRITE: u8 = 23;
/// `IORING_FSYNC_DATASYNC` (linux/io_uring.h).
const IORING_FSYNC_DATASYNC: u32 = 1 << 0;

/// `IORING_OFF_SQ_RING` (linux/io_uring.h).
const IORING_OFF_SQ_RING: u64 = 0;
/// `IORING_OFF_SQES` (linux/io_uring.h).
const IORING_OFF_SQES: u64 = 0x1000_0000;

/// Default ring depth for batched direct-IO submissions.
const RING_ENTRIES: u32 = 64;

/// Maximum retries on `EINTR` when waiting for io_uring completions (Rule 18).
const MAX_ENTER_RETRIES: usize = 64;

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Sqe {
    opcode: u8,
    flags: u8,
    ioprio: u16,
    fd: i32,
    off: u64,
    addr: u64,
    len: u32,
    op_flags: u32,
    user_data: u64,
    buf_index: u16,
    personality: u16,
    file_index: u32,
    addr3: u64,
    pad: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Cqe {
    user_data: u64,
    res: i32,
    flags: u32,
}

struct RingMap {
    ptr: NonNull<u8>,
    len: usize,
}

impl RingMap {
    fn map(fd: Fd, len: usize, offset: u64, device: &DirName) -> Result<Self, BlockError> {
        // SAFETY: `None` hint lets the kernel choose a fresh shared mapping of the io_uring fd.
        let ptr = unsafe {
            mmap(
                None,
                len,
                Prot::READ | Prot::WRITE,
                MapFlags::SHARED | MapFlags::POPULATE,
                Some(fd),
                offset,
            )
        }
        .map_err(|e| sys_err(device, BlockOp::Open, None, "io_uring mmap", e))?;
        Ok(Self { ptr, len })
    }

    fn ptr_at<T>(&self, offset: usize) -> *mut T {
        self.ptr.as_ptr().wrapping_add(offset).cast()
    }
}

impl Drop for RingMap {
    fn drop(&mut self) {
        // SAFETY: `self` owns this mapping exclusively and unmaps it once after the ring fd closes.
        let _ = unsafe { munmap(self.ptr, self.len) };
    }
}

/// Thin single-issuer Linux `O_DIRECT` + `io_uring` [`BlockIo`] driver.
pub struct DirectIo {
    // Field drop order matters: ring fd closes BEFORE ring mappings unmap.
    ring_fd: OwnedFd,
    data_fd: OwnedFd,
    sq_head: *const AtomicU32,
    sq_tail: *const AtomicU32,
    sq_mask: u32,
    sqes: *mut Sqe,
    cq_head: *const AtomicU32,
    cq_tail: *const AtomicU32,
    cq_mask: u32,
    cqes: *const Cqe,
    local_sq_tail: u32,
    _rings_map: RingMap,
    _sqes_map: RingMap,
    facts: DeviceFacts,
    total_pages: Blocks,
    atomic_4k: bool,
    device: DirName,
}

/// Non-unwinding abort when an `io_uring` DMA operation referencing a borrowed caller buffer is
/// already in flight and `io_uring_enter` fails with an unrecoverable non-transient errno.
/// Unwinding would free/reuse the borrowed buffer while the kernel still holds its DMA address.
#[inline(never)]
extern "C" fn abort_dma_inflight(raw_errno: u16) -> ! {
    panic!(
        "bstd::block::DirectIo: unrecoverable io_uring_enter error (errno={raw_errno}) while DMA SQE is still in flight"
    );
}

/// Probes optional kernel `STATX_WRITE_ATOMIC` bounds without swallowing unexpected I/O errors.
fn probe_atomic_bounds(fd: Fd, device: &DirName) -> Result<Option<(u32, u32)>, BlockError> {
    match retry_intr(|| atomic_write_bounds(fd)) {
        Ok(bounds) => Ok(bounds),
        Err(Errno::NoSys | Errno::OpNotSupp | Errno::Perm) => Ok(None),
        Err(e) => Err(sys_err(device, BlockOp::Open, None, "statx(STATX_WRITE_ATOMIC)", e)),
    }
}

/// Returns `true` iff the kernel explicitly advertised atomic-write bounds covering one 4 KiB page.
///
/// Crucially, `RawFacts::facts` defaults `atomic_write` to `Blocks(1)` (1 logical block) even when
/// `STATX_WRITE_ATOMIC` is unsupported (`None`), so `DirectIo` must never infer `RWF_ATOMIC` from
/// `facts.atomic_write` alone.
const fn supports_atomic_4k_bounds(bounds: Option<(u32, u32)>) -> bool {
    match bounds {
        Some((min, max)) => min > 0 && min <= BlockSize::PAGE.get() && max >= BlockSize::PAGE.get(),
        None => false,
    }
}

impl DirectIo {
    /// Opens a preallocated file with `O_DIRECT` and attaches an `io_uring` submission ring.
    pub fn open_file(path: SysPath<'_>, min_blocks: Blocks) -> Result<Self, BlockError> {
        if min_blocks.0 < 2 {
            return Err(BlockError {
                device: DirName::Root,
                range: None,
                op: BlockOp::Open,
                kind: BlockKind::InvalidArg { what: "DirectIo requires at least 2 blocks" },
            });
        }
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::DIRECT | OpenFlags::CLOSE_ON_EXEC;
        let data_fd = retry_intr(|| openat(linux::CWD, path, flags, 0o644))
            .map_err(|e| sys_err(&DirName::Root, BlockOp::Open, None, "openat(O_DIRECT)", e))?;

        let st = retry_intr(|| linux::task::fstat(data_fd.fd()))
            .map_err(|e| sys_err(&DirName::Root, BlockOp::Open, None, "fstat", e))?;
        let current_bytes = u64::try_from(st.st_size).map_err(|_| BlockError {
            device: DirName::Root,
            range: None,
            op: BlockOp::Open,
            kind: BlockKind::InvalidArg { what: "negative file size" },
        })?;
        let min_bytes = min_blocks.0.checked_mul(BlockSize::PAGE.bytes()).ok_or_else(|| BlockError {
            device: DirName::Root,
            range: None,
            op: BlockOp::Open,
            kind: BlockKind::InvalidArg { what: "DirectIo min_blocks overflow" },
        })?;
        let target_bytes = current_bytes.max(min_bytes);
        if target_bytes > current_bytes {
            retry_intr(|| fallocate(data_fd.fd(), FallocateFlags::NONE, current_bytes, target_bytes - current_bytes))
                .map_err(|e| sys_err(&DirName::Root, BlockOp::Open, None, "fallocate", e))?;
            retry_intr(|| ftruncate(data_fd.fd(), target_bytes))
                .map_err(|e| sys_err(&DirName::Root, BlockOp::Open, None, "ftruncate", e))?;
            retry_intr(|| linux::fdatasync(data_fd.fd()))
                .map_err(|e| sys_err(&DirName::Root, BlockOp::Open, None, "fdatasync", e))?;
        }

        let atomic_bounds: Option<(u32, u32)> = probe_atomic_bounds(data_fd.fd(), &DirName::Root)?;
        let atomic_max: Option<u32> = atomic_bounds.map(|(_, max)| max);
        let raw_facts = RawFacts {
            logical: BlockSize::PAGE.get(),
            physical: Some(BlockSize::PAGE.get()),
            bytes: target_bytes,
            atomic_max,
            queue: Some(RING_ENTRIES),
            write_back: None,
        };
        let facts = raw_facts.facts(Cache::Direct).map_err(|kind| BlockError {
            device: DirName::Root,
            range: None,
            op: BlockOp::Open,
            kind,
        })?;
        Self::attach_ring(data_fd, facts, atomic_bounds, DirName::Root)
    }

    /// Opens a raw Linux block device (`/dev/nvme*`) with `O_DIRECT`, queries its [`RawFacts`]
    /// via `BLKSSZGET`/`BLKPBSZGET`/`BLKGETSIZE64`/`statx`/`sysfs`, and attaches an `io_uring`.
    pub fn open_block_device(path: SysPath<'_>) -> Result<Self, BlockError> {
        let flags = OpenFlags::READ_WRITE | OpenFlags::DIRECT | OpenFlags::CLOSE_ON_EXEC;
        let data_fd = retry_intr(|| openat(linux::CWD, path, flags, 0))
            .map_err(|e| sys_err(&DirName::Root, BlockOp::Open, None, "openat(O_DIRECT raw)", e))?;
        let (raw_facts, atomic_bounds): (RawFacts, Option<(u32, u32)>) = query_raw_facts(data_fd.fd())?;
        let facts = raw_facts.facts(Cache::Direct).map_err(|kind| BlockError {
            device: DirName::Root,
            range: None,
            op: BlockOp::Open,
            kind,
        })?;
        Self::attach_ring(data_fd, facts, atomic_bounds, DirName::Root)
    }

    /// Device facts queried at open time.
    #[inline]
    pub const fn facts(&self) -> DeviceFacts {
        self.facts
    }

    /// Whether the backing device/filesystem advertises `>= 4 KiB` atomic writes (`RWF_ATOMIC`).
    #[inline]
    pub const fn supports_atomic_4k(&self) -> bool {
        self.atomic_4k
    }

    /// Writes a single 4 KiB page directly with `RWF_DSYNC` (and `RWF_ATOMIC` if supported by
    /// the device facts) in one `IORING_OP_WRITE` submission.
    pub fn write_page_dsync(&mut self, at: Lba, from: Aligned<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&self.device, BlockOp::Write, at, from.size(), from.bytes().len())?;
        let off = self.check_range(BlockOp::Write, at, pages)?;
        let mut rw_flags = RWF_DSYNC;
        if self.atomic_4k && pages.0 == 1 {
            rw_flags |= RWF_ATOMIC;
        }
        let len: u32 = u32::try_from(from.bytes().len()).map_err(|_| BlockError {
            device: self.device.clone(),
            range: Some(Range { at, len: pages }),
            op: BlockOp::Write,
            kind: BlockKind::InvalidArg { what: "write length exceeds u32::MAX" },
        })?;
        let sqe = Sqe {
            opcode: IORING_OP_WRITE,
            fd: self.data_fd.fd().raw(),
            off,
            addr: from.bytes().as_ptr().expose_provenance().widen_to::<u64>(),
            len,
            op_flags: rw_flags,
            user_data: 1,
            ..Sqe::default()
        };
        let res = self.submit_one(sqe, BlockOp::Write, Some(Range { at, len: pages }))?;
        if res != len {
            return Err(BlockError {
                device: self.device.clone(),
                range: Some(Range { at, len: pages }),
                op: BlockOp::Write,
                kind: BlockKind::Short { moved: u64::from(res) },
            });
        }
        Ok(())
    }

    fn attach_ring(
        data_fd: OwnedFd,
        facts: DeviceFacts,
        atomic_bounds: Option<(u32, u32)>,
        device: DirName,
    ) -> Result<Self, BlockError> {
        if facts.bytes() % BlockSize::PAGE.bytes() != 0 || facts.bytes() < 2 * BlockSize::PAGE.bytes() {
            return Err(BlockError {
                device,
                range: None,
                op: BlockOp::Open,
                kind: BlockKind::InvalidArg { what: "DirectIo device size must be >= 8 KiB and 4 KiB aligned" },
            });
        }

        let setup_flags = SetupFlags::SINGLE_ISSUER | SetupFlags::DEFER_TASKRUN | SetupFlags::SUBMIT_ALL;
        let mut params = UringParams { flags: setup_flags.bits(), ..UringParams::default() };
        let ring_fd = io_uring_setup(RING_ENTRIES, &mut params)
            .map_err(|e| sys_err(&device, BlockOp::Open, None, "io_uring_setup", e))?;

        let sq_len = idx(params.sq_off.array) + idx(params.sq_entries) * size_of::<u32>();
        let cq_len = idx(params.cq_off.cqes) + idx(params.cq_entries) * size_of::<Cqe>();
        let rings_map = RingMap::map(ring_fd.fd(), sq_len.max(cq_len), IORING_OFF_SQ_RING, &device)?;
        let sqes_map = RingMap::map(
            ring_fd.fd(),
            idx(params.sq_entries) * size_of::<Sqe>(),
            IORING_OFF_SQES,
            &device,
        )?;

        let array: *mut u32 = rings_map.ptr_at(idx(params.sq_off.array));
        for i in 0..params.sq_entries {
            // SAFETY: kernel-allocated SQ index array has `params.sq_entries` slots.
            unsafe { array.add(idx(i)).write(i) };
        }

        let sq_head: *const AtomicU32 = rings_map.ptr_at(idx(params.sq_off.head));
        let sq_tail: *const AtomicU32 = rings_map.ptr_at(idx(params.sq_off.tail));
        let sq_mask_ptr: *const u32 = rings_map.ptr_at(idx(params.sq_off.ring_mask));
        let cq_head: *const AtomicU32 = rings_map.ptr_at(idx(params.cq_off.head));
        let cq_tail: *const AtomicU32 = rings_map.ptr_at(idx(params.cq_off.tail));
        let cq_mask_ptr: *const u32 = rings_map.ptr_at(idx(params.cq_off.ring_mask));
        // SAFETY: ring mask words are initialized by `io_uring_setup` inside `rings_map`.
        let (sq_mask, cq_mask) = unsafe { (*sq_mask_ptr, *cq_mask_ptr) };

        let sqes: *mut Sqe = sqes_map.ptr_at(0);
        let cqes: *const Cqe = rings_map.ptr_at(idx(params.cq_off.cqes));

        let atomic_4k: bool = supports_atomic_4k_bounds(atomic_bounds);
        let total_pages = Blocks(facts.bytes() / BlockSize::PAGE.bytes());

        Ok(Self {
            ring_fd,
            data_fd,
            sq_head,
            sq_tail,
            sq_mask,
            sqes,
            cq_head,
            cq_tail,
            cq_mask,
            cqes,
            local_sq_tail: 0,
            _rings_map: rings_map,
            _sqes_map: sqes_map,
            facts,
            total_pages,
            atomic_4k,
            device,
        })
    }

    fn check_range(&self, op: BlockOp, at: Lba, pages: Blocks) -> Result<u64, BlockError> {
        match at.plus(pages) {
            Some(end) if end.0 <= self.total_pages.0 => {
                at.0.checked_mul(BlockSize::PAGE.bytes()).ok_or_else(|| BlockError {
                    device: self.device.clone(),
                    range: Some(Range { at, len: pages }),
                    op,
                    kind: BlockKind::Past { size: self.total_pages },
                })
            }
            Some(_) | None => Err(BlockError {
                device: self.device.clone(),
                range: Some(Range { at, len: pages }),
                op,
                kind: BlockKind::Past { size: self.total_pages },
            }),
        }
    }

    fn submit_one(&mut self, sqe: Sqe, op: BlockOp, range: Option<Range>) -> Result<u32, BlockError> {
        let slot = idx(self.local_sq_tail & self.sq_mask);
        // SAFETY: `slot` is masked within `sq_entries` and no prior SQE is in flight.
        unsafe { self.sqes.add(slot).write(sqe) };
        let prev_sq_tail: u32 = self.local_sq_tail;
        self.local_sq_tail = self.local_sq_tail.wrapping_add(1);
        // SAFETY: `sq_tail` points into the live `rings_map`.
        unsafe { (*self.sq_tail).store(self.local_sq_tail, Ordering::Release) };

        // Loop until the CQE actually lands: on Linux, `io_uring_enter(fd, 1, 1, GET_EVENTS)`
        // returns `Ok(1)` (not `EINTR`) if interrupted after consuming the SQE and before the
        // CQE arrives. Returning while the kernel still holds the borrowed buffer address would
        // cause DMA use-after-free and permanently desync subsequent CQEs.
        let mut unsubmitted_retries: usize = 0;
        loop {
            // SAFETY: `cq_head` and `cq_tail` point into `rings_map`, synchronized via Acquire/Release.
            let head: u32 = unsafe { (*self.cq_head).load(Ordering::Relaxed) };
            // SAFETY: the mapped tail's acquire load makes the kernel's CQE writes visible.
            let tail: u32 = unsafe { (*self.cq_tail).load(Ordering::Acquire) };
            if head != tail {
                // SAFETY: the mask bounds the slot and the kernel has published this entry.
                let cqe: Cqe = unsafe { *self.cqes.add(idx(head & self.cq_mask)) };
                // SAFETY: this sole consumer has copied the entry and can release its slot.
                unsafe { (*self.cq_head).store(head.wrapping_add(1), Ordering::Release) };
                if cqe.res < 0 {
                    let raw = u16::try_from(cqe.res.unsigned_abs()).map_err(|_| BlockError {
                        device: self.device.clone(),
                        range,
                        op,
                        kind: BlockKind::InvalidArg { what: "io_uring CQE errno exceeds u16" },
                    })?;
                    let errno = Errno::from_raw(raw);
                    return Err(sys_err(&self.device, op, range, "io_uring cqe", errno));
                }
                return Ok(cqe.res.unsigned_abs());
            }

            // SAFETY: `sq_head` points into `rings_map`; Acquire pairs with kernel's SQ head update.
            let sq_head: u32 = unsafe { (*self.sq_head).load(Ordering::Acquire) };
            let to_submit: u32 = self.local_sq_tail.wrapping_sub(sq_head);
            // SAFETY: the buffer referenced by `sqe` stays alive until this function reaps its CQE.
            match unsafe { io_uring_enter(self.ring_fd.fd(), to_submit, 1, EnterFlags::GET_EVENTS, None) } {
                Ok(_) => {}
                Err(e @ (Errno::Intr | Errno::Again | Errno::Busy)) => {
                    if to_submit > 0 {
                        unsubmitted_retries = unsubmitted_retries.saturating_add(1);
                        if unsubmitted_retries >= MAX_ENTER_RETRIES {
                            // SAFETY: the live SQ head reports whether the kernel consumed our SQE.
                            let now_head: u32 = unsafe { (*self.sq_head).load(Ordering::Acquire) };
                            if now_head == prev_sq_tail {
                                self.local_sq_tail = prev_sq_tail;
                                // SAFETY: single issuer without SQPOLL, so no concurrent submission.
                                unsafe { (*self.sq_tail).store(prev_sq_tail, Ordering::Release) };
                                return Err(sys_err(&self.device, op, range, "io_uring_enter", e));
                            }
                        }
                    }
                }
                Err(e) => {
                    // SAFETY: the SQ head stays mapped for the entire submission.
                    let now_head: u32 = unsafe { (*self.sq_head).load(Ordering::Acquire) };
                    if now_head == prev_sq_tail {
                        // SQE was never consumed by the kernel; safe to roll back and return error.
                        self.local_sq_tail = prev_sq_tail;
                        // SAFETY: single issuer without SQPOLL, so no concurrent submission.
                        unsafe { (*self.sq_tail).store(prev_sq_tail, Ordering::Release) };
                        return Err(sys_err(&self.device, op, range, "io_uring_enter", e));
                    }
                    // SQE is already in flight referencing the caller's borrowed DMA buffer: we
                    // cannot unwind or return the buffer without risking DMA use-after-free.
                    abort_dma_inflight(e.raw());
                }
            }
        }
    }
}

impl BlockIo for DirectIo {
    fn read_blocks(&mut self, at: Lba, mut into: AlignedMut<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&self.device, BlockOp::Read, at, into.size(), into.bytes().len())?;
        let off = self.check_range(BlockOp::Read, at, pages)?;
        let expected: usize = into.bytes().len();
        let len: u32 = u32::try_from(expected).map_err(|_| BlockError {
            device: self.device.clone(),
            range: Some(Range { at, len: pages }),
            op: BlockOp::Read,
            kind: BlockKind::InvalidArg { what: "read length exceeds u32::MAX" },
        })?;
        let sqe = Sqe {
            opcode: IORING_OP_READ,
            fd: self.data_fd.fd().raw(),
            off,
            addr: into.bytes_mut().as_mut_ptr().expose_provenance().widen_to::<u64>(),
            len,
            user_data: 1,
            ..Sqe::default()
        };
        let res = self.submit_one(sqe, BlockOp::Read, Some(Range { at, len: pages }))?;
        if res != len {
            return Err(BlockError {
                device: self.device.clone(),
                range: Some(Range { at, len: pages }),
                op: BlockOp::Read,
                kind: BlockKind::Short { moved: u64::from(res) },
            });
        }
        Ok(())
    }

    fn write_blocks(&mut self, at: Lba, from: Aligned<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&self.device, BlockOp::Write, at, from.size(), from.bytes().len())?;
        let off = self.check_range(BlockOp::Write, at, pages)?;
        let expected: usize = from.bytes().len();
        let len: u32 = u32::try_from(expected).map_err(|_| BlockError {
            device: self.device.clone(),
            range: Some(Range { at, len: pages }),
            op: BlockOp::Write,
            kind: BlockKind::InvalidArg { what: "write length exceeds u32::MAX" },
        })?;
        let rw_flags = if self.atomic_4k && pages.0 == 1 { RWF_ATOMIC } else { 0 };
        let sqe = Sqe {
            opcode: IORING_OP_WRITE,
            fd: self.data_fd.fd().raw(),
            off,
            addr: from.bytes().as_ptr().expose_provenance().widen_to::<u64>(),
            len,
            op_flags: rw_flags,
            user_data: 1,
            ..Sqe::default()
        };
        let res = self.submit_one(sqe, BlockOp::Write, Some(Range { at, len: pages }))?;
        if res != len {
            return Err(BlockError {
                device: self.device.clone(),
                range: Some(Range { at, len: pages }),
                op: BlockOp::Write,
                kind: BlockKind::Short { moved: u64::from(res) },
            });
        }
        Ok(())
    }

    fn sync_all(&mut self) -> Result<(), BlockError> {
        let sqe = Sqe {
            opcode: IORING_OP_FSYNC,
            fd: self.data_fd.fd().raw(),
            op_flags: IORING_FSYNC_DATASYNC,
            user_data: 1,
            ..Sqe::default()
        };
        self.submit_one(sqe, BlockOp::Flush, None)?;
        Ok(())
    }
}

impl BlockIoExt for DirectIo {
    fn total_blocks(&self) -> Blocks {
        self.total_pages
    }
}

fn query_raw_facts(fd: Fd) -> Result<(RawFacts, Option<(u32, u32)>), BlockError> {
    let logical = retry_intr(|| block_logical(fd))
        .map_err(|e| sys_err(&DirName::Root, BlockOp::Open, None, "BLKSSZGET", e))?;
    let physical = retry_intr(|| block_physical(fd)).ok();
    let bytes = retry_intr(|| block_size(fd))
        .map_err(|e| sys_err(&DirName::Root, BlockOp::Open, None, "BLKGETSIZE64", e))?;
    let atomic_bounds: Option<(u32, u32)> = probe_atomic_bounds(fd, &DirName::Root)?;
    let atomic_max: Option<u32> = atomic_bounds.map(|(_, max)| max);

    let mut queue = None;
    let mut write_back = None;
    if let Ok(nums) = retry_intr(|| block_numbers(fd)) {
        let mut buf = [0u8; 64];
        if let Ok(n) = retry_intr(|| sysfs_queue(nums, QueueFact::Requests, &mut buf)) {
            queue = parse_ascii_u32(&buf[..n]);
        }
        if let Ok(n) = retry_intr(|| sysfs_queue(nums, QueueFact::WriteCache, &mut buf)) {
            let line = &buf[..n];
            if line == b"write through" {
                write_back = Some(false);
            } else if line == b"write back" {
                write_back = Some(true);
            }
        }
    }

    Ok((RawFacts { logical, physical, bytes, atomic_max, queue, write_back }, atomic_bounds))
}

fn parse_ascii_u32(bytes: &[u8]) -> Option<u32> {
    let mut val = 0u32;
    let mut any = false;
    for &b in bytes {
        if !b.is_ascii_digit() {
            break;
        }
        any = true;
        val = val.checked_mul(10)?.checked_add(u32::from(b - b'0'))?;
    }
    any.then_some(val)
}

fn sys_err(
    device: &DirName,
    op: BlockOp,
    range: Option<Range>,
    call: &'static str,
    errno: Errno,
) -> BlockError {
    BlockError {
        device: device.clone(),
        range,
        op,
        kind: BlockKind::Errno { call, code: errno.raw() },
    }
}

#[cfg(test)]
mod tests {
    use super::supports_atomic_4k_bounds;

    #[test]
    fn supports_atomic_4k_bounds_requires_explicit_kernel_range_covering_4k() {
        assert!(!supports_atomic_4k_bounds(None));
        assert!(!supports_atomic_4k_bounds(Some((0, 4096))));
        assert!(!supports_atomic_4k_bounds(Some((8192, 65536))));
        assert!(!supports_atomic_4k_bounds(Some((512, 2048))));
        assert!(supports_atomic_4k_bounds(Some((4096, 4096))));
        assert!(supports_atomic_4k_bounds(Some((512, 16384))));
    }
}
