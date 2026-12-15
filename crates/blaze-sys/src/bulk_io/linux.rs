//! Linux per-core `io_uring` fixed-buffer bulk I/O (`IORING_REGISTER_BUFFERS` +
//! `IORING_REGISTER_FILES` + linked `OPENAT -> READ_FIXED -> CLOSE` + parallel `WRITE_FIXED`).

use core::{
    mem::{offset_of, size_of},
    ptr::NonNull,
    sync::atomic::{AtomicU32, Ordering},
};

use crate::{
    Errno, Fd, Timespec,
    linux::{
        CWD, ETIME, EnterFlags, EnterWait, MapFlags, OpenFlags, OwnedFd, Prot,
        RSRC_REGISTER_SPARSE, Register, RsrcRegister, RsrcUpdate2, SetupFlags, UringParams,
        fdatasync, fdctl::{FallocateFlags, fallocate}, fsync, ftruncate, io_uring_enter,
        io_uring_register, io_uring_setup, mmap, munmap, openat, pread, signal::abort,
    },
};

use super::host::{Stats, read_chunks};
use super::{
    BatchReadOutcome, BatchReadReq, BulkError, BulkIo, BulkOp, BulkReader, BulkStats, BulkWriter,
    DisjointWrite, FixedSlabPool, FixedSliceWrite, MAX_RING_BATCH, MAX_SHORT_IO_RETRIES,
    SealedRoMap, SliceWriter, UNIX_PATH_BYTES, unix_path, validate_disjoint_fixed_writes,
    validate_disjoint_writes,
};

const OFF_SQ_RING: u64 = 0;
const OFF_CQ_RING: u64 = 0x0800_0000;
const OFF_SQES: u64 = 0x1000_0000;
const FEAT_SINGLE_MMAP: u32 = 1;
const OP_READ_FIXED: u8 = 4;
const OP_WRITE_FIXED: u8 = 5;
const OP_OPENAT: u8 = 18;
const OP_CLOSE: u8 = 19;
const OP_READ: u8 = 22;
const FIXED_FILE: u8 = 1;
const IO_LINK: u8 = 1 << 2;
/// Maximum files per linked-SQE read chunk (2 SQEs per file: OPENAT -> READ_FIXED, followed by
/// same-fd continuation/probe if needed and a single batched CLOSE).
const READ_BATCH: usize = MAX_RING_BATCH / 2;
/// Stack path arena sized for `READ_BATCH` typical workspace paths (zero heap alloc).
const PATH_ARENA_BYTES: usize = 32 * 1024;
const MAX_REGISTERED_BUFFERS: usize = MAX_RING_BATCH;
const MAX_RW_BYTES: usize = 1 << 30;

#[derive(Clone, Copy, Default)]
#[repr(C)]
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

#[derive(Clone, Copy, Default)]
#[repr(C)]
struct Cqe {
    user_data: u64,
    res: i32,
    flags: u32,
}

const _: () = {
    assert!(size_of::<Sqe>() == 64);
    assert!(offset_of!(Sqe, flags) == 1);
    assert!(offset_of!(Sqe, fd) == 4);
    assert!(offset_of!(Sqe, off) == 8);
    assert!(offset_of!(Sqe, addr) == 16);
    assert!(offset_of!(Sqe, len) == 24);
    assert!(offset_of!(Sqe, op_flags) == 28);
    assert!(offset_of!(Sqe, user_data) == 32);
    assert!(offset_of!(Sqe, buf_index) == 40);
    assert!(offset_of!(Sqe, file_index) == 44);
    assert!(offset_of!(Sqe, addr3) == 48);
    assert!(size_of::<Cqe>() == 16);
    assert!(offset_of!(Cqe, res) == 8);
    assert!(offset_of!(Cqe, flags) == 12);
};

impl Sqe {
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn open_direct(dir: Fd, path: *const u8, direct_slot: u32) -> Self {
        Self {
            opcode: OP_OPENAT,
            flags: IO_LINK,
            fd: dir.raw(),
            addr: path as u64,
            // Direct opens install no process fd and reject O_CLOEXEC on older 6.x kernels.
            op_flags: OpenFlags::READ.bits(),
            file_index: direct_slot.wrapping_add(1),
            ..Self::default()
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn read_fixed(
        direct_slot: u32,
        buf_index: u16,
        addr: *mut u8,
        len: u32,
        offset: u64,
    ) -> Self {
        Self {
            opcode: OP_READ_FIXED,
            flags: FIXED_FILE,
            fd: direct_slot as i32,
            off: offset,
            addr: addr as u64,
            len,
            buf_index,
            ..Self::default()
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn read_probe_1b(direct_slot: u32, addr: *mut u8, offset: u64) -> Self {
        Self {
            opcode: OP_READ,
            flags: FIXED_FILE,
            fd: direct_slot as i32,
            off: offset,
            addr: addr as u64,
            len: 1,
            ..Self::default()
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn close_direct(direct_slot: u32) -> Self {
        Self {
            opcode: OP_CLOSE,
            file_index: direct_slot.wrapping_add(1),
            ..Self::default()
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn write_fixed(
        direct_slot: u32,
        buf_index: u16,
        addr: *const u8,
        len: u32,
        offset: u64,
    ) -> Self {
        Self {
            opcode: OP_WRITE_FIXED,
            flags: FIXED_FILE,
            fd: direct_slot as i32,
            off: offset,
            addr: addr as u64,
            len,
            buf_index,
            ..Self::default()
        }
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn os(op: BulkOp, errno: Errno) -> BulkError {
    BulkError::Os { op, errno }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn invalid(op: BulkOp, what: &'static str) -> BulkError {
    BulkError::InvalidArg { op, what }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn completion(res: i32) -> Result<usize, Errno> {
    if res < 0 {
        Err(Errno::from_raw(res.unsigned_abs() as u16))
    } else {
        Ok(res as usize)
    }
}

/// Maximum per-enter `io_cqring_wait` slice so a bulk ring can never sleep unboundedly (Rule 18).
const RING_ENTER_WAIT_SLICE: Timespec = Timespec { sec: 1, nsec: 0 };
/// Maximum consecutive stalled wait slices (30 s total without a single CQE) before failing loudly.
const MAX_RING_WAIT_SLICES: usize = 30;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RingEnterAction {
    /// Re-check CQ and re-enter `io_uring_enter`. When `flush_cq_only` is true (`EBUSY` overflow),
    /// submit zero new SQEs and reap at least one completion to clear kernel CQ overflow.
    Retry { flush_cq_only: bool },
    /// Kernel took zero SQEs from this batch: roll back `sq_tail = start` and return `Err(errno)`.
    RollbackAndFail(Errno),
    /// Kernel already took SQEs referencing live stack/slab buffers and completions cannot be reaped.
    AbortUnreapable(Errno),
}

/// Sans-IO bounded wait/retry decision core for [`LinuxBulkRing::run`] (Rule 14, Rule 18, Rule 43).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RingWaitState {
    enter_retries: usize,
    stalled_slices: usize,
    max_retries: usize,
    max_wait_slices: usize,
    flush_cq_only: bool,
}

impl RingWaitState {
    #[blaze::noalloc]
    #[blaze::nopanic]
    const fn new(max_retries: usize, max_wait_slices: usize) -> Self {
        Self {
            enter_retries: 0,
            stalled_slices: 0,
            max_retries,
            max_wait_slices,
            flush_cq_only: false,
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn on_progress(&mut self) {
        self.enter_retries = 0;
        self.stalled_slices = 0;
        self.flush_cq_only = false;
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    const fn enter_args(&self, pending: u32, want: u32) -> (u32, u32) {
        if self.flush_cq_only {
            (0, if want > 0 { 1 } else { 0 })
        } else {
            (pending, want)
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn on_enter(
        &mut self,
        entered: Result<u32, Errno>,
        kernel_took_any: bool,
        cq_has_ready: bool,
    ) -> (RingEnterAction, bool) {
        match entered {
            Ok(_) => {
                self.flush_cq_only = false;
                if cq_has_ready {
                    return (RingEnterAction::Retry { flush_cq_only: false }, false);
                }
                self.enter_retries = self.enter_retries.saturating_add(1);
                if self.enter_retries > self.max_retries {
                    let action = if !kernel_took_any {
                        RingEnterAction::RollbackAndFail(Errno::Again)
                    } else {
                        RingEnterAction::AbortUnreapable(Errno::Again)
                    };
                    (action, false)
                } else {
                    (RingEnterAction::Retry { flush_cq_only: false }, false)
                }
            }
            Err(errno) if errno == ETIME => {
                self.flush_cq_only = false;
                if cq_has_ready {
                    return (RingEnterAction::Retry { flush_cq_only: false }, false);
                }
                self.stalled_slices = self.stalled_slices.saturating_add(1);
                if self.stalled_slices >= self.max_wait_slices {
                    let action = if !kernel_took_any {
                        RingEnterAction::RollbackAndFail(ETIME)
                    } else {
                        RingEnterAction::AbortUnreapable(ETIME)
                    };
                    (action, false)
                } else {
                    (RingEnterAction::Retry { flush_cq_only: false }, false)
                }
            }
            Err(Errno::Busy) => {
                self.enter_retries = self.enter_retries.saturating_add(1);
                if self.enter_retries > self.max_retries {
                    let action = if !kernel_took_any {
                        RingEnterAction::RollbackAndFail(Errno::Busy)
                    } else if cq_has_ready {
                        RingEnterAction::Retry { flush_cq_only: true }
                    } else {
                        RingEnterAction::AbortUnreapable(Errno::Busy)
                    };
                    (action, true)
                } else {
                    self.flush_cq_only = !cq_has_ready;
                    (RingEnterAction::Retry { flush_cq_only: self.flush_cq_only }, true)
                }
            }
            Err(errno) if retryable(errno) => {
                self.flush_cq_only = false;
                self.enter_retries = self.enter_retries.saturating_add(1);
                if self.enter_retries > self.max_retries {
                    if !kernel_took_any {
                        return (RingEnterAction::RollbackAndFail(errno), true);
                    }
                    if cq_has_ready {
                        return (RingEnterAction::Retry { flush_cq_only: false }, true);
                    }
                    self.stalled_slices = self.stalled_slices.saturating_add(1);
                    if self.stalled_slices >= self.max_wait_slices {
                        return (RingEnterAction::AbortUnreapable(errno), true);
                    }
                }
                (RingEnterAction::Retry { flush_cq_only: false }, true)
            }
            Err(errno) => {
                self.flush_cq_only = false;
                let action = if !kernel_took_any {
                    RingEnterAction::RollbackAndFail(errno)
                } else if cq_has_ready {
                    RingEnterAction::Retry { flush_cq_only: false }
                } else {
                    RingEnterAction::AbortUnreapable(errno)
                };
                (action, false)
            }
        }
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn retryable(errno: Errno) -> bool {
    matches!(errno, Errno::Intr | Errno::Again)
}

struct Mapping {
    ptr: NonNull<u8>,
    len: usize,
}

impl Mapping {
    #[blaze::noalloc]
    fn new(fd: Fd, len: usize, offset: u64) -> Result<Self, BulkError> {
        // SAFETY: fresh shared mapping of an io_uring queue; accessed only through raw pointers.
        let ptr =
            unsafe { mmap(None, len, Prot::READ | Prot::WRITE, MapFlags::SHARED, Some(fd), offset) }
                .map_err(|errno| os(BulkOp::RingSetup, errno))?;
        Ok(Self { ptr, len })
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn at<T>(&self, offset: u32) -> *mut T {
        self.ptr.as_ptr().wrapping_add(offset as usize).cast()
    }
}

impl Drop for Mapping {
    fn drop(&mut self) {
        // SAFETY: `self` is the sole userspace owner of this queue mapping, dropped after `fd`.
        _ = unsafe { munmap(self.ptr, self.len) };
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn queue_len<T>(start: u32, entries: u32) -> Result<usize, BulkError> {
    (entries as usize)
        .checked_mul(size_of::<T>())
        .and_then(|bytes| (start as usize).checked_add(bytes))
        .filter(|&bytes| bytes <= isize::MAX as usize)
        .ok_or(invalid(BulkOp::RingSetup, "queue size"))
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct RegisteredPool {
    id: u64,
    slot_count: usize,
    slot_bytes: usize,
}

/// Per-core synchronous `io_uring` ring with registered fixed buffers and sparse direct file table.
pub struct LinuxBulkRing {
    // Field drop order matters: close the ring fd BEFORE unmapping SQ/CQ/SQE rings.
    fd: Option<OwnedFd>,
    sq: Mapping,
    cq: Option<Mapping>,
    sqes: Mapping,
    registered: Option<RegisteredPool>,
    params: UringParams,
}

// SAFETY: queue mappings are uniquely owned and submissions require exclusive access.
// The kernel's SINGLE_ISSUER restriction on ordinary rings is independent of Rust ownership.
unsafe impl Send for LinuxBulkRing {}

impl LinuxBulkRing {
    /// Creates a per-core `io_uring` ring and installs a sparse direct file table.
    #[blaze::noalloc]
    pub fn new() -> Result<Self, BulkError> {
        Self::with_flags(SetupFlags::SINGLE_ISSUER | SetupFlags::COOP_TASKRUN | SetupFlags::SUBMIT_ALL)
    }

    #[blaze::noalloc]
    fn with_flags(flags: SetupFlags) -> Result<Self, BulkError> {
        let mut params = UringParams {
            flags: flags.bits(),
            ..UringParams::default()
        };
        let fd = io_uring_setup(MAX_RING_BATCH as u32, &mut params)
            .map_err(|errno| os(BulkOp::RingSetup, errno))?;
        if params.sq_entries < MAX_RING_BATCH as u32
            || params.cq_entries < MAX_RING_BATCH as u32
            || !params.sq_entries.is_power_of_two()
            || !params.cq_entries.is_power_of_two()
        {
            return Err(invalid(BulkOp::RingSetup, "queue capacity"));
        }
        let files = RsrcRegister {
            nr: (READ_BATCH + 1) as u32,
            flags: RSRC_REGISTER_SPARSE,
            ..RsrcRegister::default()
        };
        // SAFETY: sparse registration has null `data`/`tags`; `files` is live for the syscall.
        unsafe { io_uring_register(fd.fd(), Register::Files2(&files)) }
            .map_err(|errno| os(BulkOp::RingRegister, errno))?;

        let sq_len = queue_len::<u32>(params.sq_off.array, params.sq_entries)?;
        let cq_len = queue_len::<Cqe>(params.cq_off.cqes, params.cq_entries)?;
        let sqes_len = queue_len::<Sqe>(0, params.sq_entries)?;
        let common = params.features & FEAT_SINGLE_MMAP != 0;

        // Keep `fd` first in the tuple so any early `?` closes it before unmapping queues.
        let mut queues = (Some(fd), None, None, None);
        let Some(ring_fd) = queues.0.as_ref().map(OwnedFd::fd) else {
            return Err(invalid(BulkOp::RingSetup, "ring descriptor"));
        };
        queues.1 = Some(Mapping::new(
            ring_fd,
            if common { sq_len.max(cq_len) } else { sq_len },
            OFF_SQ_RING,
        )?);
        if !common {
            queues.2 = Some(Mapping::new(ring_fd, cq_len, OFF_CQ_RING)?);
        }
        queues.3 = Some(Mapping::new(ring_fd, sqes_len, OFF_SQES)?);
        let (fd, Some(sq), cq, Some(sqes)) = queues else {
            return Err(invalid(BulkOp::RingSetup, "mapped queues"));
        };
        Ok(Self { fd, sq, cq, sqes, registered: None, params })
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn fd(&self) -> Result<Fd, BulkError> {
        self.fd.as_ref().map(OwnedFd::fd).ok_or(invalid(BulkOp::RingSetup, "closed ring"))
    }

    #[blaze::noalloc]
    fn set_file(&mut self, slot: u32, fd: i32) -> Result<(), BulkError> {
        let update = RsrcUpdate2 {
            offset: slot,
            nr: 1,
            data: core::ptr::from_ref(&fd) as u64,
            ..RsrcUpdate2::default()
        };
        // SAFETY: `update` points to one live `i32` descriptor; the kernel takes its own file ref.
        unsafe { io_uring_register(self.fd()?, Register::FilesUpdate2(&update)) }
            .map_err(|errno| os(BulkOp::RingRegister, errno))
    }

    #[blaze::noalloc]
    fn clear_file(&mut self, slot: u32) -> Result<(), BulkError> {
        let result = self.set_file(slot, -1);
        if result.is_err() {
            drop(self.fd.take());
        }
        result
    }

    #[blaze::noalloc]
    fn register_pool(&mut self, pool: &FixedSlabPool) -> Result<(), BulkError> {
        let fd = self.fd()?;
        let key = RegisteredPool {
            id: pool.id(),
            slot_count: pool.slot_count(),
            slot_bytes: pool.slot_bytes(),
        };
        if self.registered == Some(key) {
            return Ok(());
        }
        if pool.slot_count() > MAX_REGISTERED_BUFFERS {
            return Err(invalid(BulkOp::RingRegister, "pool slot_count exceeds MAX_RING_BATCH"));
        }
        if self.registered.is_some() {
            // SAFETY: no requests are in flight; unregistering previous slab pool before re-binding.
            unsafe { io_uring_register(fd, Register::UnregisterBuffers) }
                .map_err(|errno| os(BulkOp::RingRegister, errno))?;
            self.registered = None;
        }
        let mut iovecs = [[0usize; 2]; MAX_REGISTERED_BUFFERS];
        let written = pool.as_iovecs(&mut iovecs);
        let Some(slice) = iovecs.get(..written) else {
            return Err(invalid(BulkOp::RingRegister, "fixed buffer count"));
        };
        // SAFETY: `slice` describes live 2 MiB-aligned slots of `pool`; the kernel pins the
        // backing pages (`pin_user_pages`) until `UnregisterBuffers` or `close(ring_fd)`, and
        // `pool.id()` distinguishes any future pool allocated at a recycled virtual address.
        unsafe { io_uring_register(fd, Register::Buffers(slice)) }
            .map_err(|errno| os(BulkOp::RingRegister, errno))?;
        self.registered = Some(key);
        Ok(())
    }

    /// Submits `sqes` and reaps every completion into `results` indexed by `user_data`.
    ///
    /// # Safety
    ///
    /// Every pointer referenced by `sqes` (paths and fixed buffers) must stay valid until all
    /// completions are reaped, with exclusive access for read targets.
    #[blaze::noalloc(trusted = "io_uring submission/completion ring uses only stack arrays and pre-registered slabs")]
    unsafe fn run(
        &mut self,
        sqes: &[Sqe],
        results: &mut [i32],
        stats: &mut BulkStats,
    ) -> Result<(), BulkError> {
        let fd = self.fd()?;
        let count = sqes.len() as u32;
        if sqes.len() != results.len() || sqes.len() > MAX_RING_BATCH {
            return Err(invalid(BulkOp::RingSetup, "submission batch size"));
        }
        if count == 0 {
            return Ok(());
        }
        let cq = match &self.cq {
            Some(cq) => cq,
            None => &self.sq,
        };
        // SAFETY: offsets come from the kernel's `io_uring_params` inside live ring mappings.
        let (sq_head, sq_tail, cq_head, cq_tail) = unsafe {
            (
                &*self.sq.at::<AtomicU32>(self.params.sq_off.head),
                &*self.sq.at::<AtomicU32>(self.params.sq_off.tail),
                &*cq.at::<AtomicU32>(self.params.cq_off.head),
                &*cq.at::<AtomicU32>(self.params.cq_off.tail),
            )
        };
        let start = sq_tail.load(Ordering::Relaxed);
        let end = start.wrapping_add(count);
        let sq_mask = self.params.sq_entries.wrapping_sub(1);
        let cq_mask = self.params.cq_entries.wrapping_sub(1);
        let array = self.sq.at::<u32>(self.params.sq_off.array);
        let entries = self.sqes.at::<Sqe>(0);
        for index in 0..sqes.len() {
            let slot = (start.wrapping_add(index as u32) & sq_mask) as usize;
            let mut tagged = sqes[index];
            tagged.user_data = index as u64;
            // SAFETY: `slot` is masked to `sq_entries`; previous batch was fully drained.
            unsafe {
                entries.add(slot).write_volatile(tagged);
                array.add(slot).write_volatile(slot as u32);
            }
        }
        sq_tail.store(end, Ordering::Release);

        let mut received = 0u32;
        let mut cursor = cq_head.load(Ordering::Relaxed);
        let completions = cq.at::<Cqe>(self.params.cq_off.cqes);
        let mut wait_state = RingWaitState::new(MAX_SHORT_IO_RETRIES, MAX_RING_WAIT_SLICES);
        let enter_wait = EnterWait { left: Some(RING_ENTER_WAIT_SLICE), mask: None };
        while received < count {
            let ready = cq_tail.load(Ordering::Acquire);
            let before_reap = received;
            while cursor != ready {
                let slot = (cursor & cq_mask) as usize;
                // SAFETY: Acquire load on `cq_tail` published this initialized CQE.
                let entry = unsafe { completions.add(slot).read_volatile() };
                match results.get_mut(entry.user_data as usize) {
                    Some(result) => *result = entry.res,
                    None => abort(),
                }
                cursor = cursor.wrapping_add(1);
                received = received.wrapping_add(1);
            }
            cq_head.store(cursor, Ordering::Release);
            if received == count {
                break;
            }
            if received > before_reap {
                wait_state.on_progress();
            }
            let submitted = sq_head.load(Ordering::Acquire);
            let pending = end.wrapping_sub(submitted);
            let want = count.wrapping_sub(received);
            let (to_submit, min_complete) = wait_state.enter_args(pending, want);
            // SAFETY: caller keeps all referenced paths and fixed buffers valid until all CQEs arrive.
            let entered = unsafe {
                io_uring_enter(fd, to_submit, min_complete, EnterFlags::GET_EVENTS, Some(&enter_wait))
            };
            let kernel_took_any = sq_head.load(Ordering::Acquire) != start;
            let cq_has_ready = cq_tail.load(Ordering::Acquire) != cursor;
            let (action, count_retry) = wait_state.on_enter(entered, kernel_took_any, cq_has_ready);
            if count_retry {
                stats.short_io_retries = stats.short_io_retries.saturating_add(1);
            }
            match action {
                RingEnterAction::Retry { .. } => {}
                RingEnterAction::RollbackAndFail(errno) => {
                    sq_tail.store(start, Ordering::Release);
                    return Err(os(BulkOp::RingSetup, errno));
                }
                RingEnterAction::AbortUnreapable(_) => abort(),
            }
        }
        Ok(())
    }
}

enum RingRef<'a> {
    Owned(LinuxBulkRing),
    Borrowed(&'a mut LinuxBulkRing),
}

impl RingRef<'_> {
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn get_mut(&mut self) -> &mut LinuxBulkRing {
        match self {
            Self::Owned(ring) => ring,
            Self::Borrowed(ring) => ring,
        }
    }
}

/// Per-core Linux batch reader using linked `OPENAT -> READ_FIXED -> CLOSE` SQEs over a
/// registered [`FixedSlabPool`].
pub struct LinuxBulkReader<'a> {
    dir: Fd,
    ring: RingRef<'a>,
    stats: Stats<'a>,
}

impl LinuxBulkReader<'static> {
    /// Creates a per-core `io_uring` bulk reader anchored at the current working directory.
    #[blaze::noalloc]
    pub fn new() -> Result<Self, BulkError> {
        Self::new_at(CWD)
    }

    /// Creates a per-core `io_uring` bulk reader anchored at directory descriptor `dir`.
    #[blaze::noalloc]
    pub fn new_at(dir: Fd) -> Result<Self, BulkError> {
        let ring = LinuxBulkRing::new()?;
        Ok(Self {
            dir,
            ring: RingRef::Owned(ring),
            stats: Stats::Owned(BulkStats::default()),
        })
    }
}

/// Finishes a short or `EINTR`/`EAGAIN` read directly against the already-open registered direct
/// file slot in `ring`, guaranteeing we never reopen by path or splice bytes across two inodes.
#[blaze::noalloc(trusted = "io_uring short-read retry uses only stack arrays and pre-registered slabs")]
fn finish_short_read_direct(
    ring: &mut LinuxBulkRing,
    direct_slot: u32,
    slot_index: usize,
    slot_ptr: *mut u8,
    start_offset: usize,
    max_bytes: usize,
    expected_len: Option<usize>,
    stats: &mut BulkStats,
) -> Result<usize, BulkError> {
    let minimum = expected_len.unwrap_or(0).min(max_bytes);
    let mut transferred = start_offset;
    let mut retries = 0usize;
    while transferred < max_bytes {
        let remaining = max_bytes.saturating_sub(transferred);
        let step = remaining.min(MAX_RW_BYTES);
        // SAFETY: `transferred + step <= max_bytes <= pool.slot_bytes()` was validated upfront.
        let addr = unsafe { slot_ptr.add(transferred) };
        let sqe = [Sqe::read_fixed(
            direct_slot,
            slot_index as u16,
            addr,
            step as u32,
            transferred as u64,
        )];
        let mut res = [0i32; 1];
        // SAFETY: `pool` remains registered and exclusively borrowed across `run`.
        unsafe { ring.run(&sqe, &mut res, stats) }?;
        match completion(res[0]) {
            Ok(0) => {
                if transferred < minimum {
                    return Err(BulkError::ShortIoExhausted {
                        op: BulkOp::ReadFixed,
                        offset: 0,
                        transferred,
                        expected: minimum,
                    });
                }
                break;
            }
            Ok(n) => {
                transferred = transferred.saturating_add(n);
                if expected_len.is_none() && n < step {
                    break;
                }
                if expected_len.is_some() && transferred >= minimum {
                    break;
                }
                if transferred >= max_bytes {
                    break;
                }
            }
            Err(errno) if retryable(errno) => {}
            Err(errno) => return Err(os(BulkOp::ReadFixed, errno)),
        }
        if retries >= MAX_SHORT_IO_RETRIES {
            return Err(BulkError::ShortIoExhausted {
                op: BulkOp::ReadFixed,
                offset: 0,
                transferred,
                expected: minimum.max(max_bytes),
            });
        }
        retries = retries.saturating_add(1);
        stats.short_io_retries = stats.short_io_retries.saturating_add(1);
    }
    Ok(transferred)
}

/// Probes whether the open registered direct file has at least one byte at `offset` (without
/// reopening or `fstatat`-ing by path).
#[blaze::noalloc(trusted = "io_uring 1-byte probe uses only a stack byte and pre-registered direct slot")]
fn probe_truncated_direct(
    ring: &mut LinuxBulkRing,
    direct_slot: u32,
    offset: u64,
    stats: &mut BulkStats,
) -> Result<bool, BulkError> {
    let mut probe = [0u8; 1];
    let mut retries = 0usize;
    loop {
        let sqe = [Sqe::read_probe_1b(direct_slot, probe.as_mut_ptr(), offset)];
        let mut res = [0i32; 1];
        // SAFETY: `probe` stays live on the stack until `ring.run` reaps the CQE.
        unsafe { ring.run(&sqe, &mut res, stats) }?;
        match completion(res[0]) {
            Ok(0) => return Ok(false),
            Ok(_) => return Ok(true),
            Err(errno) if retryable(errno) => {
                if retries >= MAX_SHORT_IO_RETRIES {
                    return Err(os(BulkOp::ReadFixed, errno));
                }
                retries = retries.saturating_add(1);
                stats.short_io_retries = stats.short_io_retries.saturating_add(1);
            }
            Err(errno) => return Err(os(BulkOp::ReadFixed, errno)),
        }
    }
}

impl LinuxBulkReader<'_> {
    #[blaze::noalloc(trusted = "io_uring read batch uses only stack arrays and pre-registered slabs")]
    fn read_chunk(
        &mut self,
        base_index: usize,
        requests: &[BatchReadReq<'_>],
        pool: &mut FixedSlabPool,
        outcomes: &mut [Result<BatchReadOutcome, BulkError>],
    ) -> Result<usize, BulkError> {
        self.ring.get_mut().register_pool(pool)?;
        let mut path_arena = [0u8; PATH_ARENA_BYTES];
        let mut arena_used = 0usize;
        let mut sqes = [Sqe::default(); MAX_RING_BATCH];
        let mut results = [0i32; MAX_RING_BATCH];
        // Maps active linked-chain index `k` -> index within `requests`.
        let mut chain_req = [0usize; READ_BATCH];
        let mut chain_read_len = [0usize; READ_BATCH];
        let mut chain_path_off = [0usize; READ_BATCH];
        let mut chain_slot_ptr = [core::ptr::null_mut::<u8>(); READ_BATCH];
        let mut chains = 0usize;

        for (local_idx, req) in requests.iter().enumerate() {
            let abs_idx = base_index.wrapping_add(local_idx);
            if req.slot_index >= pool.slot_count() {
                if let Some(slot) = outcomes.get_mut(local_idx) {
                    *slot = Err(BulkError::SlotOutOfRange {
                        slot: req.slot_index,
                        slot_count: pool.slot_count(),
                    });
                }
                continue;
            }
            if req.max_bytes > pool.slot_bytes() {
                if let Some(slot) = outcomes.get_mut(local_idx) {
                    *slot = Err(BulkError::BufferTooSmall {
                        needed: req.max_bytes,
                        capacity: pool.slot_bytes(),
                    });
                }
                continue;
            }
            let path_off = arena_used;
            let Some(tail) = path_arena.get_mut(path_off..) else {
                if let Some(slot) = outcomes.get_mut(local_idx) {
                    *slot = Err(BulkError::InvalidPath { index: abs_idx });
                }
                continue;
            };
            if let Err(err) = unix_path(req.path, tail, abs_idx) {
                if let Some(slot) = outcomes.get_mut(local_idx) {
                    *slot = Err(err);
                }
                continue;
            }
            let path_len = req.path.len().wrapping_add(1);
            arena_used = arena_used.wrapping_add(path_len);

            let slot_ptr = match pool.slot_ptr(req.slot_index) {
                Ok(p) => p,
                Err(err) => {
                    if let Some(slot) = outcomes.get_mut(local_idx) {
                        *slot = Err(err);
                    }
                    continue;
                }
            };
            let read_len = req.max_bytes.min(MAX_RW_BYTES);
            // Direct file slot 0 is reserved for writer; reader chains use `1..=READ_BATCH`.
            let direct_slot = (chains as u32).wrapping_add(1);
            let sqe_base = chains.wrapping_mul(2);
            if let Some(s) = sqes.get_mut(sqe_base) {
                *s = Sqe::open_direct(self.dir, core::ptr::null(), direct_slot);
            }
            if let Some(s) = sqes.get_mut(sqe_base.wrapping_add(1)) {
                *s = Sqe::read_fixed(
                    direct_slot,
                    req.slot_index as u16,
                    slot_ptr,
                    read_len as u32,
                    0,
                );
            }
            if let Some(entry) = chain_req.get_mut(chains) {
                *entry = local_idx;
            }
            if let Some(entry) = chain_read_len.get_mut(chains) {
                *entry = read_len;
            }
            if let Some(entry) = chain_path_off.get_mut(chains) {
                *entry = path_off;
            }
            if let Some(entry) = chain_slot_ptr.get_mut(chains) {
                *entry = slot_ptr;
            }
            chains = chains.wrapping_add(1);
        }

        // Derive every path pointer from one shared base borrow after all arena writes finish.
        let arena_base = path_arena.as_ptr();
        for chain_idx in 0..chains {
            let sqe_base = chain_idx.wrapping_mul(2);
            if let Some(s) = sqes.get_mut(sqe_base) {
                s.addr = arena_base.wrapping_add(chain_path_off[chain_idx]) as u64;
            }
        }

        let sqe_count = chains.wrapping_mul(2);
        if sqe_count > 0 {
            let Some(sqe_slice) = sqes.get(..sqe_count) else {
                return Err(invalid(BulkOp::RingSetup, "sqe slice"));
            };
            let Some(res_slice) = results.get_mut(..sqe_count) else {
                return Err(invalid(BulkOp::RingSetup, "cqe slice"));
            };
            // SAFETY: `path_arena` and `pool` stay live and exclusively borrowed through `run`.
            unsafe { self.ring.get_mut().run(sqe_slice, res_slice, self.stats.get_mut()) }?;
        }

        let mut close_sqes = [Sqe::default(); READ_BATCH];
        let mut close_slots = [0u32; READ_BATCH];
        let mut close_count = 0usize;
        let mut successes = 0usize;

        for chain_idx in 0..chains {
            let local_idx = chain_req[chain_idx];
            let direct_slot = (chain_idx as u32).wrapping_add(1);
            let sqe_base = chain_idx.wrapping_mul(2);
            let open_res = completion(results[sqe_base]);
            let read_res = completion(results[sqe_base.wrapping_add(1)]);
            if open_res.is_ok() {
                if let Some(s) = close_sqes.get_mut(close_count) {
                    *s = Sqe::close_direct(direct_slot);
                }
                if let Some(slot) = close_slots.get_mut(close_count) {
                    *slot = direct_slot;
                }
                close_count = close_count.wrapping_add(1);
            }

            let Some(req) = requests.get(local_idx) else {
                continue;
            };
            let ring = self.ring.get_mut();
            let stats = self.stats.get_mut();
            let outcome = match open_res {
                Err(errno) => Err(os(BulkOp::Open, errno)),
                Ok(_) => {
                    let bytes_read: Result<usize, BulkError> = match read_res {
                        Err(errno) if retryable(errno) => {
                            stats.short_io_retries = stats.short_io_retries.saturating_add(1);
                            finish_short_read_direct(
                                ring,
                                direct_slot,
                                req.slot_index,
                                chain_slot_ptr[chain_idx],
                                0,
                                req.max_bytes,
                                req.expected_len,
                                stats,
                            )
                        }
                        Err(errno) => Err(os(BulkOp::ReadFixed, errno)),
                        Ok(n) => {
                            let min_want = req.expected_len.unwrap_or(0).min(req.max_bytes);
                            let need_more = (req.expected_len.is_some() && n < min_want)
                                || (n == chain_read_len[chain_idx] && n < req.max_bytes);
                            if need_more {
                                stats.short_io_retries = stats.short_io_retries.saturating_add(1);
                                finish_short_read_direct(
                                    ring,
                                    direct_slot,
                                    req.slot_index,
                                    chain_slot_ptr[chain_idx],
                                    n,
                                    req.max_bytes,
                                    req.expected_len,
                                    stats,
                                )
                            } else {
                                Ok(n)
                            }
                        }
                    };
                    match bytes_read {
                        Err(err) => Err(err),
                        Ok(n) => {
                            let truncated = if n < req.max_bytes {
                                Ok(false)
                            } else if let Some(exp) = req.expected_len {
                                Ok(exp > n)
                            } else {
                                probe_truncated_direct(ring, direct_slot, n as u64, stats)
                            };
                            match truncated {
                                Ok(trunc) => {
                                    stats.fixed_reads = stats.fixed_reads.saturating_add(1);
                                    Ok(BatchReadOutcome { bytes_read: n, truncated: trunc })
                                }
                                Err(err) => Err(err),
                            }
                        }
                    }
                }
            };
            if outcome.is_ok() {
                successes = successes.saturating_add(1);
            }
            if let Some(slot) = outcomes.get_mut(local_idx) {
                *slot = outcome;
            }
        }

        // Batch-close every direct file slot opened in this chunk.
        if close_count > 0 {
            let mut close_res = [0i32; READ_BATCH];
            let ring = self.ring.get_mut();
            let stats = self.stats.get_mut();
            if let (Some(sqe_slice), Some(res_slice)) =
                (close_sqes.get(..close_count), close_res.get_mut(..close_count))
            {
                // SAFETY: `OP_CLOSE` on direct slots holds no user buffer pointers.
                if unsafe { ring.run(sqe_slice, res_slice, stats) }.is_err() {
                    for &slot in &close_slots[..close_count] {
                        let _ = ring.clear_file(slot);
                    }
                } else {
                    for i in 0..close_count {
                        if completion(res_slice[i]).is_err() {
                            let _ = ring.clear_file(close_slots[i]);
                        }
                    }
                }
            }
        }

        Ok(successes)
    }
}

impl BulkReader for LinuxBulkReader<'_> {
    #[blaze::noalloc]
    fn read_batch_into_slab(
        &mut self,
        requests: &[BatchReadReq<'_>],
        pool: &mut FixedSlabPool,
        outcomes: &mut [Result<BatchReadOutcome, BulkError>],
    ) -> Result<usize, BulkError> {
        if requests.len() != outcomes.len() {
            return Err(BulkError::OutputMismatch {
                requests: requests.len(),
                outcomes: outcomes.len(),
            });
        }
        let mut total_ok = 0usize;
        let mut pos = 0usize;
        while pos < requests.len() {
            // Bound each chunk by `READ_BATCH`, path-arena capacity, and distinct slab slots so
            // no two concurrent `READ_FIXED` SQEs ever race on the same `FixedSlabPool` slot.
            let mut count = 0usize;
            let mut path_bytes = 0usize;
            let mut used_slots = [0u64; 2];
            while count < READ_BATCH {
                let Some(req) = requests.get(pos.wrapping_add(count)) else {
                    break;
                };
                let needed = req.path.len().saturating_add(1);
                if count > 0 && path_bytes.saturating_add(needed) > PATH_ARENA_BYTES {
                    break;
                }
                if req.slot_index < MAX_RING_BATCH {
                    let word = req.slot_index >> 6;
                    let bit = 1u64 << (req.slot_index & 63);
                    if count > 0 && (used_slots[word] & bit) != 0 {
                        break;
                    }
                    used_slots[word] |= bit;
                }
                path_bytes = path_bytes.saturating_add(needed);
                count = count.wrapping_add(1);
            }
            let end = pos.wrapping_add(count);
            let Some(req_chunk) = requests.get(pos..end) else {
                break;
            };
            let Some(out_chunk) = outcomes.get_mut(pos..end) else {
                break;
            };
            let chunk_ok = self.read_chunk(pos, req_chunk, pool, out_chunk)?;
            total_ok = total_ok.saturating_add(chunk_ok);
            pos = end;
        }
        Ok(total_ok)
    }

    #[blaze::noalloc]
    fn read_file_into_slot(
        &mut self,
        path: &[u8],
        slot_index: usize,
        max_bytes: usize,
        pool: &mut FixedSlabPool,
    ) -> Result<BatchReadOutcome, BulkError> {
        let req = [BatchReadReq { path, slot_index, max_bytes, expected_len: None }];
        let mut out = [Err(invalid(BulkOp::ReadFixed, "uninitialized"))];
        let _ = self.read_batch_into_slab(&req, pool, &mut out)?;
        out[0]
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn stats(&self) -> BulkStats {
        self.stats.get()
    }
}

/// Parallel disjoint slice writer using `fallocate` + `IORING_OP_WRITE_FIXED` over registered
/// [`FixedSlabPool`] slots (zero write-`mmap` faults).
pub struct LinuxSliceWriter<'a> {
    file: OwnedFd,
    ring: RingRef<'a>,
    stats: Stats<'a>,
}

#[blaze::noalloc]
fn open_output_linux(dir: Fd, path: &[u8], flags: OpenFlags) -> Result<OwnedFd, BulkError> {
    let mut buffer = [0u8; UNIX_PATH_BYTES];
    let path = unix_path(path, &mut buffer, 0)?;
    openat(dir, path, OpenFlags::WRITE | OpenFlags::CLOSE_ON_EXEC | flags, 0o666)
        .map_err(|errno| os(BulkOp::Open, errno))
}

impl LinuxSliceWriter<'static> {
    /// Opens an existing output file relative to `dir` for disjoint fixed-buffer writes.
    #[blaze::noalloc]
    pub fn open_at(dir: Fd, path: &[u8]) -> Result<Self, BulkError> {
        let file = open_output_linux(dir, path, OpenFlags::NONE)?;
        Self::from_owned_fd(file)
    }

    /// Creates or truncates an output file relative to `dir` for disjoint fixed-buffer writes.
    #[blaze::noalloc]
    pub fn create_at(dir: Fd, path: &[u8]) -> Result<Self, BulkError> {
        let file = open_output_linux(dir, path, OpenFlags::CREATE | OpenFlags::TRUNCATE)?;
        Self::from_owned_fd(file)
    }

    /// Takes ownership of an already-open writable descriptor and binds it into slot 0 of a ring.
    /// Refuses `O_APPEND` descriptors since Linux `WRITE_FIXED` ignores explicit offsets on them.
    #[blaze::noalloc]
    pub fn from_owned_fd(file: OwnedFd) -> Result<Self, BulkError> {
        let open_flags = crate::linux::fdctl::status_flags(file.fd())
            .map_err(|errno| os(BulkOp::Open, errno))?;
        if open_flags.contains(OpenFlags::APPEND) {
            return Err(invalid(
                BulkOp::Open,
                "O_APPEND descriptor cannot perform positioned disjoint writes",
            ));
        }
        let mut ring = LinuxBulkRing::new()?;
        ring.set_file(0, file.fd().raw())?;
        Ok(Self {
            file,
            ring: RingRef::Owned(ring),
            stats: Stats::Owned(BulkStats::default()),
        })
    }
}

impl Drop for LinuxSliceWriter<'_> {
    fn drop(&mut self) {
        let _ = self.ring.get_mut().clear_file(0);
    }
}

#[derive(Clone, Copy, Default)]
struct PendingWrite {
    file_offset: u64,
    slot_index: usize,
    slot_offset: usize,
    transferred: usize,
    expected: usize,
    retries: usize,
}

impl LinuxSliceWriter<'_> {
    /// Sizes an open output before assigning disjoint slices to worker rings.
    #[blaze::noalloc]
    pub fn prepare_file(fd: Fd, total_bytes: u64) -> Result<(), BulkError> {
        if total_bytes > i64::MAX as u64 {
            return Err(invalid(BulkOp::Preallocate, "output length exceeds signed file offset"));
        }
        if total_bytes > 0 {
            match fallocate(fd, FallocateFlags::NONE, 0, total_bytes) {
                Ok(()) | Err(Errno::OpNotSupp) => {}
                Err(errno) => return Err(os(BulkOp::Preallocate, errno)),
            }
        }
        ftruncate(fd, total_bytes).map_err(|errno| os(BulkOp::Preallocate, errno))
    }

    #[blaze::noalloc(trusted = "io_uring fixed-write batch uses only stack arrays and pre-registered slabs")]
    fn submit_fixed_chunk(
        &mut self,
        pool: &FixedSlabPool,
        slices: &[FixedSliceWrite],
    ) -> Result<(), BulkError> {
        self.ring.get_mut().register_pool(pool)?;
        let mut pending = [PendingWrite::default(); MAX_RING_BATCH];
        let mut active = 0usize;
        for slice in slices {
            if slice.len == 0 {
                continue;
            }
            if let Some(entry) = pending.get_mut(active) {
                *entry = PendingWrite {
                    file_offset: slice.file_offset,
                    slot_index: slice.slot_index,
                    slot_offset: slice.slot_offset,
                    transferred: 0,
                    expected: slice.len,
                    retries: 0,
                };
            }
            active = active.wrapping_add(1);
        }

        let mut sqes = [Sqe::default(); MAX_RING_BATCH];
        let mut results = [0i32; MAX_RING_BATCH];
        let mut sqe_to_pending = [0usize; MAX_RING_BATCH];

        while active > 0 {
            let mut batch = 0usize;
            for idx in 0..active {
                let item = pending[idx];
                let remaining = item.expected.saturating_sub(item.transferred);
                if remaining == 0 {
                    continue;
                }
                let step = remaining.min(MAX_RW_BYTES);
                let base_ptr = pool.slot_ptr(item.slot_index)?;
                // SAFETY: `validate_disjoint_fixed_writes` checked `slot_offset + expected <= slot_bytes`.
                let addr = unsafe { base_ptr.add(item.slot_offset.wrapping_add(item.transferred)) };
                if let Some(s) = sqes.get_mut(batch) {
                    *s = Sqe::write_fixed(
                        0,
                        item.slot_index as u16,
                        addr,
                        step as u32,
                        item.file_offset.wrapping_add(item.transferred as u64),
                    );
                }
                if let Some(map) = sqe_to_pending.get_mut(batch) {
                    *map = idx;
                }
                batch = batch.wrapping_add(1);
            }
            if batch == 0 {
                break;
            }
            let Some(sqe_slice) = sqes.get(..batch) else {
                return Err(invalid(BulkOp::WriteFixed, "sqe slice"));
            };
            let Some(res_slice) = results.get_mut(..batch) else {
                return Err(invalid(BulkOp::WriteFixed, "cqe slice"));
            };
            // SAFETY: `pool` is borrowed immutably through `run` and registered on this ring.
            unsafe { self.ring.get_mut().run(sqe_slice, res_slice, self.stats.get_mut()) }?;

            let stats = self.stats.get_mut();
            let mut next_active = 0usize;
            for sqe_idx in 0..batch {
                let p_idx = sqe_to_pending[sqe_idx];
                let mut item = pending[p_idx];
                match completion(results[sqe_idx]) {
                    Ok(0) => {
                        return Err(BulkError::ShortIoExhausted {
                            op: BulkOp::WriteFixed,
                            offset: item.file_offset,
                            transferred: item.transferred,
                            expected: item.expected,
                        });
                    }
                    Ok(n) => {
                        item.transferred = item.transferred.saturating_add(n);
                        if item.transferred >= item.expected {
                            stats.fixed_writes = stats.fixed_writes.saturating_add(1);
                            continue;
                        }
                        if item.retries >= MAX_SHORT_IO_RETRIES {
                            return Err(BulkError::ShortIoExhausted {
                                op: BulkOp::WriteFixed,
                                offset: item.file_offset,
                                transferred: item.transferred,
                                expected: item.expected,
                            });
                        }
                        item.retries = item.retries.saturating_add(1);
                        stats.short_io_retries = stats.short_io_retries.saturating_add(1);
                    }
                    Err(errno) if retryable(errno) => {
                        if item.retries >= MAX_SHORT_IO_RETRIES {
                            return Err(BulkError::ShortIoExhausted {
                                op: BulkOp::WriteFixed,
                                offset: item.file_offset,
                                transferred: item.transferred,
                                expected: item.expected,
                            });
                        }
                        item.retries = item.retries.saturating_add(1);
                        stats.short_io_retries = stats.short_io_retries.saturating_add(1);
                    }
                    Err(errno) => return Err(os(BulkOp::WriteFixed, errno)),
                }
                if let Some(dst) = pending.get_mut(next_active) {
                    *dst = item;
                }
                next_active = next_active.wrapping_add(1);
            }
            active = next_active;
        }
        Ok(())
    }
}

impl SliceWriter for LinuxSliceWriter<'_> {
    #[blaze::noalloc]
    fn prepare_output(&mut self, total_bytes: u64) -> Result<(), BulkError> {
        Self::prepare_file(self.file.fd(), total_bytes)
    }

    #[blaze::noalloc]
    fn write_disjoint_slices(
        &mut self,
        pool: &mut FixedSlabPool,
        slices: &[DisjointWrite<'_>],
    ) -> Result<u64, BulkError> {
        let total = validate_disjoint_writes(slices)?;
        let max_slots = pool.slot_count().min(MAX_RING_BATCH);
        let slot_cap = pool.slot_bytes();
        let mut staged = [FixedSliceWrite { file_offset: 0, slot_index: 0, slot_offset: 0, len: 0 };
            MAX_RING_BATCH];
        let mut staged_count = 0usize;

        for slice in slices {
            let mut copied = 0usize;
            while copied < slice.bytes.len() {
                if staged_count == max_slots {
                    if let Some(batch) = staged.get(..staged_count) {
                        self.submit_fixed_chunk(pool, batch)?;
                    }
                    staged_count = 0;
                }
                let take = slice.bytes.len().saturating_sub(copied).min(slot_cap);
                let Some(part) = slice.bytes.get(copied..copied.wrapping_add(take)) else {
                    break;
                };
                pool.write_slot(staged_count, 0, part)?;
                if let Some(entry) = staged.get_mut(staged_count) {
                    *entry = FixedSliceWrite {
                        file_offset: slice.file_offset.wrapping_add(copied as u64),
                        slot_index: staged_count,
                        slot_offset: 0,
                        len: take,
                    };
                }
                staged_count = staged_count.wrapping_add(1);
                copied = copied.wrapping_add(take);
            }
        }
        if staged_count > 0
            && let Some(batch) = staged.get(..staged_count)
        {
            self.submit_fixed_chunk(pool, batch)?;
        }
        Ok(total)
    }

    #[blaze::noalloc]
    fn write_fixed_slices(
        &mut self,
        pool: &FixedSlabPool,
        slices: &[FixedSliceWrite],
    ) -> Result<u64, BulkError> {
        let total = validate_disjoint_fixed_writes(pool, slices)?;
        let mut pos = 0usize;
        while pos < slices.len() {
            let end = pos.saturating_add(MAX_RING_BATCH).min(slices.len());
            if let Some(chunk) = slices.get(pos..end) {
                self.submit_fixed_chunk(pool, chunk)?;
            }
            pos = end;
        }
        Ok(total)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn sync_data(&mut self) -> Result<(), BulkError> {
        fdatasync(self.file.fd()).map_err(|errno| os(BulkOp::SyncData, errno))
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn sync_full(&mut self) -> Result<(), BulkError> {
        fsync(self.file.fd()).map_err(|errno| os(BulkOp::SyncFull, errno))
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn stats(&self) -> BulkStats {
        self.stats.get()
    }
}

impl BulkWriter for LinuxSliceWriter<'_> {}

/// Per-core Linux bulk I/O context sharing one `io_uring` ring and cumulative [`BulkStats`].
pub struct LinuxBulkIo {
    dir: Fd,
    ring: LinuxBulkRing,
    stats: BulkStats,
}

impl LinuxBulkIo {
    /// Creates a per-core Linux bulk I/O context anchored at the current working directory.
    #[blaze::noalloc]
    pub fn new() -> Result<Self, BulkError> {
        Self::new_at(CWD)
    }

    /// Creates a per-core Linux bulk I/O context anchored at directory descriptor `dir`.
    #[blaze::noalloc]
    pub fn new_at(dir: Fd) -> Result<Self, BulkError> {
        Ok(Self { dir, ring: LinuxBulkRing::new()?, stats: BulkStats::default() })
    }
}

impl BulkIo for LinuxBulkIo {
    type Reader<'a> = LinuxBulkReader<'a>;
    type Writer<'a> = LinuxSliceWriter<'a>;
    type RoMap = SealedRoMap;

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn reader(&mut self) -> Self::Reader<'_> {
        LinuxBulkReader {
            dir: self.dir,
            ring: RingRef::Borrowed(&mut self.ring),
            stats: Stats::Borrowed(&mut self.stats),
        }
    }

    #[blaze::noalloc]
    fn open_writer(&mut self, path: &[u8], total_bytes: u64) -> Result<Self::Writer<'_>, BulkError> {
        if total_bytes > i64::MAX as u64 {
            return Err(invalid(BulkOp::Preallocate, "output length exceeds signed file offset"));
        }
        let file = open_output_linux(self.dir, path, OpenFlags::CREATE | OpenFlags::TRUNCATE)?;
        self.ring.set_file(0, file.fd().raw())?;
        let mut writer = LinuxSliceWriter {
            file,
            ring: RingRef::Borrowed(&mut self.ring),
            stats: Stats::Borrowed(&mut self.stats),
        };
        writer.prepare_output(total_bytes)?;
        Ok(writer)
    }

    #[blaze::noalloc]
    unsafe fn open_ro_map(&mut self, path: &[u8]) -> Result<Self::RoMap, BulkError> {
        let mut buffer = [0u8; UNIX_PATH_BYTES];
        let path = unix_path(path, &mut buffer, 0)?;
        // SAFETY: caller upholds `BulkIo::open_ro_map`'s immutable backing contract.
        unsafe { SealedRoMap::open_at(self.dir, path, &mut self.stats) }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn stats(&self) -> BulkStats {
        self.stats
    }
}

pub(super) fn read_host_file_chunked(
    path: &[u8],
    pool: &mut FixedSlabPool,
    stats: &mut BulkStats,
    on_chunk: &mut impl FnMut(&[u8]),
) -> Result<u64, BulkError> {
    let mut path_buf = [0u8; UNIX_PATH_BYTES];
    let sys_path = unix_path(path, &mut path_buf, 0)?;
    let file = openat(CWD, sys_path, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)
        .map_err(|errno| os(BulkOp::Open, errno))?;
    read_chunks(pool, stats, on_chunk, MAX_RW_BYTES, |buf, offset| {
        pread(file.fd(), buf, offset)
    })
}

#[cfg(test)]
mod ring_wait_tests {
    use super::{RingEnterAction, RingWaitState};
    use crate::{Errno, linux::ETIME};

    /// Deterministic state-machine test (Rule 43): verifies `RingWaitState` handles `EBUSY`
    /// CQ-overflow flushes, bounded `ETIME` wait slices, `EINTR`/`EAGAIN` retry caps, progress
    /// resets, and safe rollback vs unreapable abort across all interleavings.
    #[test]
    fn linux_bulk_ring_wait_state_machine_handles_ebusy_etime_eintr_and_bounds() {
        // 1. EBUSY switches next enter to CQ-flush-only (`to_submit = 0, min_complete = 1`)
        //    rather than aborting, then resets once a completion arrives.
        let mut state = RingWaitState::new(3, 4);
        assert_eq!(state.enter_args(8, 8), (8, 8));
        assert_eq!(
            state.on_enter(Err(Errno::Busy), true, false),
            (RingEnterAction::Retry { flush_cq_only: true }, true),
        );
        assert_eq!(state.enter_args(8, 8), (0, 1));
        assert_eq!(
            state.on_enter(Ok(0), true, true),
            (RingEnterAction::Retry { flush_cq_only: false }, false),
        );
        state.on_progress();
        assert_eq!(state.enter_args(4, 4), (4, 4));

        // 2. Bounded ETIME slices: retries up to `max_wait_slices - 1`, then rolls back cleanly
        //    if the kernel took no SQEs, or aborts loudly if SQEs are still in flight.
        let mut rollback = RingWaitState::new(3, 3);
        assert_eq!(rollback.on_enter(Err(ETIME), false, false), (RingEnterAction::Retry { flush_cq_only: false }, false));
        assert_eq!(rollback.on_enter(Err(ETIME), false, false), (RingEnterAction::Retry { flush_cq_only: false }, false));
        assert_eq!(rollback.on_enter(Err(ETIME), false, false), (RingEnterAction::RollbackAndFail(ETIME), false));

        let mut in_flight = RingWaitState::new(3, 2);
        assert_eq!(in_flight.on_enter(Err(ETIME), true, false), (RingEnterAction::Retry { flush_cq_only: false }, false));
        assert_eq!(in_flight.on_enter(Err(ETIME), true, false), (RingEnterAction::AbortUnreapable(ETIME), false));

        // 3. Persistent EINTR after kernel took SQEs terminates strictly in finite steps
        //    (never loops forever like the old unbounded `continue`).
        let mut eintr = RingWaitState::new(2, 2);
        let mut steps = 0usize;
        let final_action = loop {
            steps += 1;
            assert!(steps <= 16, "EINTR retry loop must be strictly bounded");
            let (action, counted) = eintr.on_enter(Err(Errno::Intr), true, false);
            assert!(counted);
            if !matches!(action, RingEnterAction::Retry { .. }) {
                break action;
            }
        };
        assert_eq!(final_action, RingEnterAction::AbortUnreapable(Errno::Intr));

        // 4. Deterministic fuzz over 256 seeded sequences of enter outcomes + progress flags:
        //    every sequence either makes progress or terminates within `max_retries + max_wait_slices + 2`.
        let mut rng: u64 = 0x28c0_beef_cafe_1234;
        for _ in 0..256 {
            let mut s = RingWaitState::new(4, 3);
            let mut stalled_steps = 0usize;
            for _ in 0..32 {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                let event = match rng % 6 {
                    0 => Ok(1),
                    1 => Err(ETIME),
                    2 => Err(Errno::Busy),
                    3 => Err(Errno::Intr),
                    4 => Err(Errno::Again),
                    _ => Err(Errno::Io),
                };
                let took = (rng & 0x100) != 0;
                let cq_ready = (rng & 0x200) != 0;
                let (action, _) = s.on_enter(event, took, cq_ready);
                if cq_ready {
                    s.on_progress();
                    stalled_steps = 0;
                    continue;
                }
                match action {
                    RingEnterAction::Retry { .. } => {
                        stalled_steps += 1;
                        assert!(stalled_steps <= 8, "unbounded stall detected in RingWaitState");
                    }
                    RingEnterAction::RollbackAndFail(_) => {
                        assert!(!took, "must never roll back sq_tail after kernel took SQEs");
                        break;
                    }
                    RingEnterAction::AbortUnreapable(_) => {
                        assert!(took, "must roll back instead of aborting when kernel took 0 SQEs");
                        break;
                    }
                }
            }
        }
    }
}
