//! Linux per-core `io_uring` fixed-buffer bulk I/O (`IORING_REGISTER_BUFFERS` +
//! `IORING_REGISTER_FILES` + linked `OPENAT -> READ_FIXED -> CLOSE` + parallel `WRITE_FIXED`).

use core::{
    mem::size_of,
    ptr::NonNull,
    sync::atomic::{AtomicU32, Ordering},
};

use crate::{
    Errno, Fd,
    linux::{
        CWD, EnterFlags, MapFlags, OpenFlags, OwnedFd, Prot, RSRC_REGISTER_SPARSE, Register,
        RsrcRegister, RsrcUpdate2, SetupFlags, UringParams, fdatasync,
        fdctl::{FallocateFlags, fallocate},
        fsync, ftruncate, io_uring_enter, io_uring_register, io_uring_setup, mmap, munmap,
        pread, signal::abort,
    },
};

use crate::posix::io::PrivateOpen;
use super::host::{Stats, read_chunks};
use super::{
    BatchReadOutcome, BatchReadReq, BulkError, BulkIo, BulkOp, BulkReader, BulkStats, BulkWriter,
    DisjointWrite, FixedSlabPool, FixedSliceWrite, MAX_RING_BATCH, MAX_SHORT_IO_RETRIES,
    ReadAction, ReadProgress, SealedRoMap, SliceWriter, UNIX_PATH_BYTES, unix_path,
    validate_disjoint_fixed_writes, validate_disjoint_writes,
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
    // The read-batch disjointness bitmap has two words. This also bounds u16 slot IDs.
    assert!(MAX_RING_BATCH <= 128);
    assert!(size_of::<Sqe>() == 64);
    assert!(core::mem::offset_of!(Sqe, flags) == 1);
    assert!(core::mem::offset_of!(Sqe, fd) == 4);
    assert!(core::mem::offset_of!(Sqe, off) == 8);
    assert!(core::mem::offset_of!(Sqe, addr) == 16);
    assert!(core::mem::offset_of!(Sqe, len) == 24);
    assert!(core::mem::offset_of!(Sqe, op_flags) == 28);
    assert!(core::mem::offset_of!(Sqe, user_data) == 32);
    assert!(core::mem::offset_of!(Sqe, buf_index) == 40);
    assert!(core::mem::offset_of!(Sqe, file_index) == 44);
    assert!(core::mem::offset_of!(Sqe, addr3) == 48);
    assert!(size_of::<Cqe>() == 16);
    assert!(core::mem::offset_of!(Cqe, res) == 8);
    assert!(core::mem::offset_of!(Cqe, flags) == 12);
};

impl Sqe {
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn open_direct(dir: Fd, path: *const u8, direct_slot: u16) -> Self {
        Self {
            opcode: OP_OPENAT,
            flags: IO_LINK,
            fd: dir.raw(),
            addr: crate::usize_to_u64(path.expose_provenance()),
            // Direct opens install no process fd and reject O_CLOEXEC on older 6.x kernels.
            op_flags: OpenFlags::READ.bits(),
            file_index: u32::from(direct_slot).wrapping_add(1),
            ..Self::default()
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn read_fixed(
        direct_slot: u16,
        buf_index: u16,
        addr: *mut u8,
        len: u32,
        offset: u64,
    ) -> Self {
        Self {
            opcode: OP_READ_FIXED,
            flags: FIXED_FILE,
            fd: i32::from(direct_slot),
            off: offset,
            addr: crate::usize_to_u64(addr.expose_provenance()),
            len,
            buf_index,
            ..Self::default()
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn read_probe_1b(direct_slot: u16, addr: *mut u8, offset: u64) -> Self {
        Self {
            opcode: OP_READ,
            flags: FIXED_FILE,
            fd: i32::from(direct_slot),
            off: offset,
            addr: crate::usize_to_u64(addr.expose_provenance()),
            len: 1,
            ..Self::default()
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn close_direct(direct_slot: u16) -> Self {
        Self {
            opcode: OP_CLOSE,
            file_index: u32::from(direct_slot).wrapping_add(1),
            ..Self::default()
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn write_fixed(
        direct_slot: u16,
        buf_index: u16,
        addr: *const u8,
        len: u32,
        offset: u64,
    ) -> Self {
        Self {
            opcode: OP_WRITE_FIXED,
            flags: FIXED_FILE,
            fd: i32::from(direct_slot),
            off: offset,
            addr: crate::usize_to_u64(addr.expose_provenance()),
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
fn registration_error(errno: Errno) -> BulkError {
    os(BulkOp::RingRegister, errno)
}

#[blaze::noalloc]
#[blaze::nopanic]
fn invalid(op: BulkOp, what: &'static str) -> BulkError {
    BulkError::InvalidArg { op, what }
}

// Each io_uring field has a fixed ABI width. TryFromIntError carries no
// payload, so identify the operation and field that overflowed.
#[blaze::noalloc]
#[blaze::nopanic]
fn ring_field<T>(
    value: Result<T, core::num::TryFromIntError>,
    op: BulkOp,
    field: &'static str,
) -> Result<T, BulkError> {
    let Ok(value) = value else {
        return Err(invalid(op, field));
    };
    Ok(value)
}

#[blaze::noalloc]
#[blaze::nopanic]
fn completion(res: i32) -> Result<usize, Errno> {
    if res < 0 {
        let code = u16::try_from(res.unsigned_abs()).map_err(crate::overflow)?;
        Err(Errno::from_raw(code))
    } else {
        Ok(crate::u32_to_usize(u32::from_ne_bytes(res.to_ne_bytes())))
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
        // SAFETY: kernel-chosen address, live ring fd and checked queue length. Only atomic
        // cursors and raw volatile entries access the shared mapping.
        let ptr =
            unsafe { mmap(None, len, Prot::READ | Prot::WRITE, MapFlags::SHARED, Some(fd), offset) }
                .map_err(|errno| os(BulkOp::RingSetup, errno))?;
        Ok(Self { ptr, len })
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn at<T>(&self, offset: u32) -> *mut T {
        self.ptr.as_ptr().wrapping_add(crate::u32_to_usize(offset)).cast()
    }
}

impl Drop for Mapping {
    fn drop(&mut self) {
        // SAFETY: `self` is the sole userspace owner of this queue mapping, dropped after `fd`.
        if let Err(_errno) = unsafe { munmap(self.ptr, self.len) } {
            // Drop cannot report a leaked queue mapping. Linux removes it at process exit.
        }
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn queue_len<T>(start: u32, entries: u32) -> Result<usize, BulkError> {
    crate::u32_to_usize(entries)
        .checked_mul(size_of::<T>())
        .and_then(|bytes| crate::u32_to_usize(start).checked_add(bytes))
        .filter(|&bytes| bytes <= usize::from_ne_bytes(isize::MAX.to_ne_bytes()))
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
    // Closing a poisoned ring releases all direct slots. Retain the failure
    // so the next borrower can observe an error from a writer's Drop.
    fd: Result<OwnedFd, Errno>,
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
        // Error recovery can retract unconsumed work only with no polling submitter.
        if flags.bits() & SetupFlags::SQ_POLL.bits() != 0 {
            return Err(invalid(BulkOp::RingSetup, "SQPOLL cannot retract pending submissions"));
        }
        let mut params = UringParams {
            flags: flags.bits(),
            ..UringParams::default()
        };
        let capacity = ring_field(u32::try_from(MAX_RING_BATCH), BulkOp::RingSetup, "queue capacity")?;
        let fd = io_uring_setup(capacity, &mut params)
            .map_err(|errno| os(BulkOp::RingSetup, errno))?;
        if params.sq_entries < capacity
            || params.cq_entries < capacity
            || !params.sq_entries.is_power_of_two()
            || !params.cq_entries.is_power_of_two()
        {
            return Err(invalid(BulkOp::RingSetup, "queue capacity"));
        }
        let files = RsrcRegister {
            nr: ring_field(u32::try_from(READ_BATCH + 1), BulkOp::RingRegister, "file count")?,
            flags: RSRC_REGISTER_SPARSE,
            ..RsrcRegister::default()
        };
        // SAFETY: sparse registration has null `data`/`tags`; `files` is live for the syscall.
        unsafe { io_uring_register(fd.fd(), Register::Files2(&files)) }
            .map_err(registration_error)?;

        let sq_len = queue_len::<u32>(params.sq_off.array, params.sq_entries)?;
        let cq_len = queue_len::<Cqe>(params.cq_off.cqes, params.cq_entries)?;
        let sqes_len = queue_len::<Sqe>(0, params.sq_entries)?;
        let common = params.features & FEAT_SINGLE_MMAP != 0;

        // Keep `fd` first in the tuple so any early `?` closes it before unmapping queues.
        let mut queues = (fd, None, None, None);
        let ring_fd = queues.0.fd();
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
        Ok(Self { fd: Ok(fd), sq, cq, sqes, registered: None, params })
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn fd(&self) -> Result<Fd, Errno> {
        match &self.fd {
            Ok(fd) => Ok(fd.fd()),
            Err(errno) => Err(*errno),
        }
    }

    #[blaze::noalloc]
    fn set_file(&mut self, slot: u32, fd: i32) -> Result<(), Errno> {
        let ring_fd = self.fd()?;
        let update = RsrcUpdate2 {
            offset: slot,
            nr: 1,
            data: crate::usize_to_u64(core::ptr::addr_of!(fd).expose_provenance()),
            ..RsrcUpdate2::default()
        };
        // SAFETY: `update` points to one live `i32` descriptor; the kernel takes its own file ref.
        unsafe { io_uring_register(ring_fd, Register::FilesUpdate2(&update)) }
    }

    #[blaze::noalloc]
    fn clear_file(&mut self, slot: u32) {
        if let Err(errno) = self.set_file(slot, -1) {
            self.fd = Err(errno);
        }
    }

    #[blaze::noalloc]
    fn register_pool(&mut self, pool: &FixedSlabPool) -> Result<(), BulkError> {
        let fd = self.fd().map_err(registration_error)?;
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
                .map_err(registration_error)?;
            self.registered = None;
        }
        let mut iovecs = [[0usize; 2]; MAX_REGISTERED_BUFFERS];
        let written = pool.as_iovecs(&mut iovecs);
        let Some(slice) = iovecs.get(..written) else {
            return Err(invalid(BulkOp::RingRegister, "fixed buffer count"));
        };
        // SAFETY: each iovec names a writable range of the live pool. The kernel pins pages,
        // run drains all uses before the borrow ends, and a new pool ID forces unregister
        // before any reuse, even if the virtual address was recycled.
        unsafe { io_uring_register(fd, Register::Buffers(slice)) }
            .map_err(registration_error)?;
        self.registered = Some(key);
        Ok(())
    }

    /// Submits `sqes` and reaps every completion into `results` indexed by `user_data`.
    ///
    /// # Safety
    ///
    /// Each SQE must produce exactly one CQE. Keep input paths and write sources readable
    /// and unchanged and read destinations disjoint and exclusive until return.
    #[blaze::noalloc(trusted = "io_uring submission/completion ring uses only stack arrays and pre-registered slabs")]
    unsafe fn run(
        &mut self,
        sqes: &[Sqe],
        results: &mut [i32],
        stats: &mut BulkStats,
    ) -> Result<(), BulkError> {
        let fd = self.fd().map_err(registration_error)?;
        if sqes.len() != results.len() || sqes.len() > MAX_RING_BATCH {
            return Err(invalid(BulkOp::RingSetup, "submission batch size"));
        }
        let count = ring_field(u32::try_from(sqes.len()), BulkOp::RingSetup, "submission batch size")?;
        if count == 0 {
            return Ok(());
        }
        let cq = match &self.cq {
            Some(cq) => cq,
            None => &self.sq,
        };
        // SAFETY: Linux supplies aligned u32 cursor offsets in these live writable mappings.
        // Only shared atomic views of the cursors are formed, including on SINGLE_MMAP.
        let (sq_head, sq_tail, cq_head, cq_tail) = unsafe {
            (
                &*self.sq.at::<AtomicU32>(self.params.sq_off.head),
                &*self.sq.at::<AtomicU32>(self.params.sq_off.tail),
                &*cq.at::<AtomicU32>(self.params.cq_off.head),
                &*cq.at::<AtomicU32>(self.params.cq_off.tail),
            )
        };
        let start = sq_tail.load(Ordering::Relaxed);
        // Pair with the kernel's SQ head publication before overwriting any consumed slot.
        if sq_head.load(Ordering::Acquire) != start {
            return Err(invalid(BulkOp::RingSetup, "undrained submission queue"));
        }
        let end = start.wrapping_add(count);
        let sq_mask = self.params.sq_entries.wrapping_sub(1);
        let cq_mask = self.params.cq_entries.wrapping_sub(1);
        let array = self.sq.at::<u32>(self.params.sq_off.array);
        let entries = self.sqes.at::<Sqe>(0);
        for (index, mut tagged) in (0..count).zip(sqes.iter().copied()) {
            let slot = start.wrapping_add(index) & sq_mask;
            tagged.user_data = u64::from(index);
            // SAFETY: both mappings cover sq_entries slots. The mask selects a free slot
            // owned solely by this producer until the Release store to sq_tail.
            unsafe {
                entries.add(crate::u32_to_usize(slot)).write_volatile(tagged);
                array.add(crate::u32_to_usize(slot)).write_volatile(slot);
            }
        }
        sq_tail.store(end, Ordering::Release);

        let mut received = 0u32;
        let mut cursor = cq_head.load(Ordering::Relaxed);
        let completions = cq.at::<Cqe>(self.params.cq_off.cqes);
        let mut enter_retries = 0usize;
        while received < count {
            let ready = cq_tail.load(Ordering::Acquire);
            while cursor != ready {
                let slot = crate::u32_to_usize(cursor & cq_mask);
                // SAFETY: the mask bounds the aligned slot in the CQ mapping. Acquire sees
                // its initialized CQE and the kernel cannot reuse it until cq_head advances.
                let entry = unsafe { completions.add(slot).read_volatile() };
                let Ok(index) = usize::try_from(entry.user_data) else {
                    abort();
                };
                match results.get_mut(index) {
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
            let submitted = sq_head.load(Ordering::Acquire);
            let pending = end.wrapping_sub(submitted);
            let want = count.wrapping_sub(received);
            // SAFETY: the caller holds every input and exclusive output through return.
            // Without SQPOLL an unchanged head after enter permits rollback. Otherwise
            // drain every one-shot CQE or terminate before any borrow can end.
            let entered = unsafe {
                io_uring_enter(fd, pending, want, EnterFlags::GET_EVENTS, None)
            };
            if let Err(errno) = entered {
                if retryable(errno) {
                    if enter_retries >= MAX_SHORT_IO_RETRIES {
                        if sq_head.load(Ordering::Acquire) == start {
                            sq_tail.store(start, Ordering::Release);
                            return Err(os(BulkOp::RingSetup, errno));
                        }
                        // Kernel already took SQEs: keep reaping so we never drop live buffers.
                        continue;
                    }
                    enter_retries = enter_retries.saturating_add(1);
                    stats.short_io_retries = stats.short_io_retries.saturating_add(1);
                    continue;
                }
                if sq_head.load(Ordering::Acquire) == start {
                    sq_tail.store(start, Ordering::Release);
                    return Err(os(BulkOp::RingSetup, errno));
                }
                if cq_tail.load(Ordering::Acquire) == cursor {
                    abort();
                }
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
        let mut chain_req = [(0usize, 0u16); READ_BATCH];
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
            let direct_slot = ring_field(u16::try_from(chains.wrapping_add(1)), BulkOp::ReadFixed, "direct file slot")?;
            let buf_index = ring_field(u16::try_from(req.slot_index), BulkOp::ReadFixed, "buffer index")?;
            let sqe_base = chains.wrapping_mul(2);
            if let Some(s) = sqes.get_mut(sqe_base) {
                *s = Sqe::open_direct(self.dir, core::ptr::null(), direct_slot);
            }
            if let Some(s) = sqes.get_mut(sqe_base.wrapping_add(1)) {
                *s = Sqe::read_fixed(
                    direct_slot,
                    buf_index,
                    slot_ptr,
                    u32::try_from(read_len).map_err(|cause| os(BulkOp::ReadFixed, crate::overflow(cause)))?,
                    0,
                );
            }
            if let Some(entry) = chain_req.get_mut(chains) {
                *entry = (local_idx, buf_index);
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
        for (open, &path_off) in sqes.iter_mut().step_by(2).zip(&chain_path_off).take(chains) {
            open.addr = crate::usize_to_u64(arena_base.wrapping_add(path_off).expose_provenance());
        }

        let sqe_count = chains.wrapping_mul(2);
        if sqe_count > 0 {
            let Some(sqe_slice) = sqes.get(..sqe_count) else {
                return Err(invalid(BulkOp::RingSetup, "sqe slice"));
            };
            let Some(res_slice) = results.get_mut(..sqe_count) else {
                return Err(invalid(BulkOp::RingSetup, "cqe slice"));
            };
            // SAFETY: unix_path terminated each live arena string. The batch bitmap excludes
            // duplicate slots and each one-shot read fits its exclusively borrowed slot.
            unsafe { self.ring.get_mut().run(sqe_slice, res_slice, self.stats.get_mut()) }?;
        }

        let mut close_sqes = [Sqe::default(); READ_BATCH];
        let mut close_slots = [0u32; READ_BATCH];
        let mut close_count = 0usize;
        let mut successes = 0usize;

        let metadata = chain_req.iter().zip(&chain_slot_ptr).take(chains);
        for ((direct_slot, (&(local_idx, buf_index), &slot_ptr)), pair) in
            (1u16..).zip(metadata).zip(results.chunks_exact(2))
        {
            let &[open, read] = pair else {
                return Err(invalid(BulkOp::ReadFixed, "linked completion pair"));
            };
            let open_res = completion(open);
            let read_res = completion(read);
            if open_res.is_ok() {
                if let Some(s) = close_sqes.get_mut(close_count) {
                    *s = Sqe::close_direct(direct_slot);
                }
                if let Some(slot) = close_slots.get_mut(close_count) {
                    *slot = u32::from(direct_slot);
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
                    let mut progress =
                        ReadProgress::new(req.max_bytes, req.expected_len, MAX_RW_BYTES);
                    // A zero-length linked read says nothing about EOF. Probe the open slot.
                    if req.max_bytes > 0 {
                        progress.on_read(read_res, stats);
                    }
                    loop {
                        match progress.next_action() {
                            ReadAction::Read { offset, len } => {
                                let Ok(len) = u32::try_from(len) else {
                                    break Err(os(BulkOp::ReadFixed, Errno::Overflow));
                                };
                                let sqe = [Sqe::read_fixed(
                                    direct_slot,
                                    buf_index,
                                    slot_ptr.wrapping_add(offset),
                                    len,
                                    crate::usize_to_u64(offset),
                                )];
                                let mut res = [0i32; 1];
                                // SAFETY: The registered slot stays exclusively borrowed through
                                // run, and progress bounds offset + len by the validated max_bytes.
                                if let Err(err) = unsafe { ring.run(&sqe, &mut res, stats) } {
                                    break Err(err);
                                }
                                let [result] = res;
                                progress.on_read(completion(result), stats);
                            }
                            ReadAction::ProbeCap { offset } => {
                                let mut probe = [0u8; 1];
                                let sqe = [Sqe::read_probe_1b(
                                    direct_slot,
                                    probe.as_mut_ptr(),
                                    offset,
                                )];
                                let mut res = [0i32; 1];
                                // SAFETY: The stack byte stays live until run reaps the CQE.
                                if let Err(err) = unsafe { ring.run(&sqe, &mut res, stats) } {
                                    break Err(err);
                                }
                                let [result] = res;
                                progress.on_probe(completion(result), stats);
                            }
                            ReadAction::Complete(outcome) => break Ok(outcome),
                            ReadAction::Error(err) => break Err(err),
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
                let batch_failed = unsafe { ring.run(sqe_slice, res_slice, stats) }.is_err();
                for (&slot, &result) in close_slots.iter().zip(res_slice.iter()) {
                    if batch_failed || completion(result).is_err() {
                        ring.clear_file(slot);
                        // A failed clear closed the whole ring, including remaining slots.
                        ring.fd().map_err(registration_error)?;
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
                    let used = used_slots.get_mut(word)
                        .ok_or(invalid(BulkOp::ReadFixed, "slot bitmap"))?;
                    if count > 0 && (*used & bit) != 0 {
                        break;
                    }
                    *used |= bit;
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
        self.read_batch_into_slab(&req, pool, &mut out)?;
        let [result] = out;
        result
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
    PrivateOpen::Follow(OpenFlags::WRITE | flags).open_at(dir, path, 0o666)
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
        Self::bind(file, SetupFlags::SINGLE_ISSUER | SetupFlags::COOP_TASKRUN | SetupFlags::SUBMIT_ALL)
    }

    /// Binds an output descriptor to a ring that can be used by different workers in turn.
    /// The caller still needs exclusive access for each submission.
    #[blaze::noalloc]
    pub fn from_owned_fd_worker_pool(file: OwnedFd) -> Result<Self, BulkError> {
        Self::bind(file, SetupFlags::SUBMIT_ALL)
    }

    #[blaze::noalloc]
    fn bind(file: OwnedFd, flags: SetupFlags) -> Result<Self, BulkError> {
        let open_flags = crate::linux::fdctl::status_flags(file.fd())
            .map_err(|errno| os(BulkOp::Open, errno))?;
        if open_flags.contains(OpenFlags::APPEND) {
            return Err(invalid(
                BulkOp::Open,
                "O_APPEND descriptor cannot perform positioned disjoint writes",
            ));
        }
        let mut ring = LinuxBulkRing::with_flags(flags)?;
        ring.set_file(0, file.fd().raw()).map_err(registration_error)?;
        Ok(Self {
            file,
            ring: RingRef::Owned(ring),
            stats: Stats::Owned(BulkStats::default()),
        })
    }
}

impl Drop for LinuxSliceWriter<'_> {
    fn drop(&mut self) {
        self.ring.get_mut().clear_file(0);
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
        if total_bytes > u64::from_ne_bytes(i64::MAX.to_ne_bytes()) {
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
            for (idx, item) in pending.iter().take(active).enumerate() {
                let remaining = item.expected.saturating_sub(item.transferred);
                if remaining == 0 {
                    continue;
                }
                let step = remaining.min(MAX_RW_BYTES);
                let base_ptr = pool.slot_ptr(item.slot_index)?;
                let addr = base_ptr.wrapping_add(item.slot_offset.wrapping_add(item.transferred));
                if let Some(s) = sqes.get_mut(batch) {
                    *s = Sqe::write_fixed(
                        0,
                        ring_field(u16::try_from(item.slot_index), BulkOp::WriteFixed, "buffer index")?,
                        addr,
                        u32::try_from(step).map_err(|cause| os(BulkOp::WriteFixed, crate::overflow(cause)))?,
                        item.file_offset.wrapping_add(crate::usize_to_u64(item.transferred)),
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
            // SAFETY: staging or validation bounded each source within its registered slot.
            // Each one-shot write reads at most the remaining bytes while pool stays borrowed.
            unsafe { self.ring.get_mut().run(sqe_slice, res_slice, self.stats.get_mut()) }?;

            let stats = self.stats.get_mut();
            let mut next_active = 0usize;
            for (&p_idx, &result) in sqe_to_pending.iter().zip(res_slice.iter()) {
                let mut item = *pending.get(p_idx)
                    .ok_or(invalid(BulkOp::WriteFixed, "pending write index"))?;
                match completion(result) {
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
                        file_offset: slice.file_offset.wrapping_add(crate::usize_to_u64(copied)),
                        slot_index: staged_count,
                        slot_offset: 0,
                        len: take,
                    };
                }
                staged_count = staged_count.wrapping_add(1);
                copied = copied.wrapping_add(take);
            }
        }
        if staged_count > 0 {
            if let Some(batch) = staged.get(..staged_count) {
                self.submit_fixed_chunk(pool, batch)?;
            }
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
        if total_bytes > u64::from_ne_bytes(i64::MAX.to_ne_bytes()) {
            return Err(invalid(BulkOp::Preallocate, "output length exceeds signed file offset"));
        }
        // Report a previous writer's failed cleanup before creating or truncating its successor.
        self.ring.fd().map_err(registration_error)?;
        let file = open_output_linux(self.dir, path, OpenFlags::CREATE | OpenFlags::TRUNCATE)?;
        self.ring.set_file(0, file.fd().raw()).map_err(registration_error)?;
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
    let file = PrivateOpen::Follow(OpenFlags::READ).open_at(CWD, sys_path, 0)
        .map_err(|errno| os(BulkOp::Open, errno))?;
    read_chunks(pool, stats, on_chunk, MAX_RW_BYTES, |buf, offset| {
        pread(file.fd(), buf, offset)
    })
}
