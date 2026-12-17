//! A [`Driver`] on Linux's io_uring: one ring, shared with the kernel through memory, that the
//! thread which polls fills with requests and reaps completions from. The kernel takes the
//! requests on a thread of its own (`IORING_SETUP_SQPOLL`), so a busy driver submits with no
//! system call; an idle one lets that thread sleep and wakes it when it writes again.
//!
//! Reads, appends, syncs, writes at an offset, whole-file writes and renames are the ring's;
//! timers are a [`Wheel`] whose next deadline ends the ring's wait. A file is opened once,
//! kept open and registered in the ring's table of files, so requests name its slot. A whole
//! file's write is one linked chain (written, synced, renamed over the old, its directory
//! synced), and a rename is linked to its directories' syncs. A write at an offset goes through
//! the page cache whatever its size (only a read into or a write from the asker's own memory
//! that asks to goes around it). A truncation is an open of its name and a call made where it
//! is submitted, never through a kept descriptor.
//!
//! A spawned process is watched through the ring too: a poll of its pidfd for its exit, its
//! output pipes read and its input written by the ring. A listen's accepts (one multishot
//! request for all of them: a TCP listen's connections put straight into the table, a Unix
//! listen's into a descriptor first, its peer's uid checked as every driver checks it, then
//! put in the table: `ops::UNIX_PEER`), a connect, a
//! connection's receives (one multishot request into a ring of provided buffers) and sends,
//! and a hangup's shutdown are the ring's; mapping a file is a call made where it is
//! submitted. A listing, which may take long, runs on a thread of its own, which wakes the ring
//! through an eventfd it reads.
//!
//! The ring is set up with the system calls themselves (`io_uring_setup`, `io_uring_enter`,
//! `io_uring_register` and `mmap`), the layouts as `linux/io_uring.h` has them. Linux 6.0 or
//! later: each feature's absence is an error naming it and the kernel that has it. Before 6.1
//! `statx` says no alignment for writes that bypass the cache, so none does.
//!
//! A request in flight is a slot of columns ([`ops`]): 32 bytes a completion reads, the buffer
//! it lends the kernel, and what only its submission and end read; its handle is the
//! `user_data` of its completions. The machinery that asks the kernel and steps completions is
//! in [`flight`]. A large send on a TCP connection goes from the asker's pages
//! (`IORING_OP_SEND_ZC`). docs/plan.md has the costs per request and
//! how they compare with other runtimes.
//!
//! Why unsafe: the rings are memory shared with the kernel (`mmap` of the ring's file), read and
//! written through pointers at the offsets the kernel gives, and every request lends the kernel
//! a buffer or a name by address until it completes. Std's blocking calls are the safe version,
//! at one system call (and a thread blocked) per operation, where a ring takes a batch in one
//! `io_uring_enter` or none (`SQPOLL`). What comes back is checked before it names memory: a
//! completion's `user_data` is a handle, looked up in the slab by index and generation, never
//! a pointer; a provided buffer's id is checked against its group (`Provided::buffer`); and a
//! ring offset against its mapping (`Mapping::at`), in every build.

mod files;
mod flight;
mod ops;

use std::{
    cell::{Cell, RefCell, UnsafeCell},
    collections::VecDeque,
    ffi::CStr,
    fmt::Write as _,
    io,
    mem::ManuallyDrop,
    os::{
        fd::{AsFd as _, AsRawFd as _, FromRawFd as _, OwnedFd, RawFd},
        unix::ffi::OsStrExt as _,
    },
    path::{Path, PathBuf},
    ptr,
    rc::Rc,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicU16, AtomicU32, AtomicU64, Ordering, fence},
    },
    time::{Duration, Instant},
};

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_mem::{Handle, Slab, Tag as MemTag, scratch};
use blaze_own::LenIdx as _;
use blaze_radix as radix;
use blaze_sys::{Errno, Fd, linux, posix::types::off_t};
use std::alloc::Global;

use self::ops::{Cold, Hot, Id, Kind};
/// What the process's fanotify watches have read and dropped: the cost of one group per watch
/// (`crate::fanotify`'s floor), readable from a running daemon.
pub use crate::fanotify::{WatchCounts, watch_counts};
use crate::{
    Command, Completion, Confine, Conn, Done, Driver, Effect, FileName, IoError, Names,
    PSI_TRIGGER, RECV_MOST, Stamp, Tag,
    handoff::Claims,
    wait::{self, Clock, Deadline, Monotonic},
    wheel::{self, Wheel},
};

/// `IORING_OP_NOP`: completes with 0 and does nothing, where a chain's sync is left out.
const OP_NOP: u8 = 0;
const OP_FSYNC: u8 = 3;
/// `fsync_flags` of an `IORING_OP_FSYNC`: the file's data and what a read of it needs (its
/// length), as `fdatasync` ([`crate::Effect::Barrier`]).
const IORING_FSYNC_DATASYNC: u32 = 1;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "direct PlannedSqe -> Sqe lowering for registered-buffer reads")
)]
const OP_READ_FIXED: u8 = 4;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "direct PlannedSqe -> Sqe lowering for registered-buffer writes")
)]
const OP_WRITE_FIXED: u8 = 5;
const OP_POLL_ADD: u8 = 6;
const OP_ACCEPT: u8 = 13;
const OP_ASYNC_CANCEL: u8 = 14;
const OP_CONNECT: u8 = 16;
const OP_OPENAT: u8 = 18;
const OP_CLOSE: u8 = 19;
const OP_FILES_UPDATE: u8 = 20;
const OP_STATX: u8 = 21;
const OP_READ: u8 = 22;
const OP_WRITE: u8 = 23;
const OP_SEND: u8 = 26;
const OP_RECV: u8 = 27;
const OP_SHUTDOWN: u8 = 34;
const OP_RENAMEAT: u8 = 35;
const OP_UNLINKAT: u8 = 36;
const OP_MKDIRAT: u8 = 37;
const OP_LINKAT: u8 = 39;
const OP_SEND_ZC: u8 = 47;

const SETUP_SQPOLL: u32 = 1 << 1;
const SETUP_CQSIZE: u32 = 1 << 3;
const SETUP_SUBMIT_ALL: u32 = 1 << 7;
const FEAT_SINGLE_MMAP: u32 = 1 << 0;
const FEAT_NODROP: u32 = 1 << 1;
const FEAT_SQPOLL_NONFIXED: u32 = 1 << 7;
const FEAT_EXT_ARG: u32 = 1 << 8;
/// `IORING_ENTER_SQ_WAKEUP`; the waiting flags are `wait::uring_enter`'s.
const ENTER_SQ_WAKEUP: u32 = 1 << 1;
/// In the submission ring's flags: the kernel's thread sleeps, to be woken by an enter.
const SQ_NEED_WAKEUP: u32 = 1 << 0;
/// In the submission ring's flags: completions wait in the kernel for room, flushed by an
/// enter that gets events.
const SQ_CQ_OVERFLOW: u32 = 1 << 1;
const OFF_SQ_RING: off_t = 0;
const OFF_SQES: off_t = 0x1000_0000;
/// How long the kernel's submission thread spins for work before it sleeps: an idle daemon
/// burns nothing, a busy one makes no system call to submit.
const SQ_THREAD_IDLE_MS: u32 = 50;

const SQE_FIXED_FILE: u8 = 1 << 0;
const SQE_IO_LINK: u8 = 1 << 2;
/// Run by the kernel's workers (io-wq) rather than tried inline on the submission thread.
const SQE_ASYNC: u8 = 1 << 4;
const SQE_BUFFER_SELECT: u8 = 1 << 5;
/// In an accept's `ioprio`: one request takes every connection until it is cancelled.
const ACCEPT_MULTISHOT: u16 = 1 << 0;
/// In a receive's `ioprio`: one request receives until it is cancelled or runs out of buffers.
const RECV_MULTISHOT: u16 = 1 << 1;
/// In an accept's file index: the kernel picks a free slot of the table's range for it.
const FILE_INDEX_ALLOC: u32 = u32::MAX;
/// In a completion's flags: it used the provided buffer named in the flags' upper half.
const CQE_F_BUFFER: u32 = 1 << 0;
/// In a completion's flags: the request goes on and will complete again.
const CQE_F_MORE: u32 = 1 << 1;
/// In a completion's flags: a zero-copy send's notification that the kernel reads its pages
/// no more.
const CQE_F_NOTIF: u32 = 1 << 3;
const CQE_BUFFER_SHIFT: u32 = 16;
/// In a cancel's flags: every request it matches, not the first, and every request at all.
const ASYNC_CANCEL_ALL: u32 = 1 << 0;
const ASYNC_CANCEL_ANY: u32 = 1 << 2;

/// The most slots of the table of registered files; fewer where `RLIMIT_NOFILE` is lower,
/// which the kernel holds the table to.
const TABLE: u32 = 1 << 16;
/// The provided buffers a connection's receives take from, and the size of each.
const RECV_BUFFERS: u16 = 64;
const RECV_BUFFER_SHIFT: u32 = 14;
const RECV_BUFFER: usize = 1 << RECV_BUFFER_SHIFT;
const RECV_GROUP: u16 = 0;
/// Bytes received and not yet asked for, past which a connection stops receiving until they
/// are taken.
const INBOX: usize = 4 << 20;
/// A send on a TCP connection of at least this many bytes goes from the asker's pages
/// (`IORING_OP_SEND_ZC`, Linux 6.0): it saves the copy into the socket's buffers (~3 µs at
/// 10 GB/s for 32 KiB) and costs the pinning of its pages and a second completion, the
/// notification, of ~1 µs together; below ~10 KiB the copy is the cheaper (the kernel's
/// `msg_zerocopy.rst`). A Unix socket has no zero-copy sends, so its sends always copy.
const ZERO_COPY_LEAST: usize = 32 << 10;
/// What a [`Stamp`] is made of, as `statx`'s mask asks for it (`linux/stat.h`; `libc` has these
/// only for some C libraries).
const STATX_STAMP: u32 = 0x0001 | 0x0002 | 0x0040 | 0x0080 | 0x0100 | 0x0200;
/// `statx`'s flag to answer from what the kernel has, never asking a network file system's
/// server first.
const AT_STATX_DONT_SYNC: u32 = 0x4000;
/// Names a stamper claims at once: enough to make the claim's atomic add and the reopen of a
/// chunk's first directory a percent or two of them (64 `statx`es are ~30 µs), few enough that
/// the cores' last chunks end within ~30 µs of each other, under 5% of 100 000 names' sweep on
/// 64 cores.
const STAMP_CHUNK: usize = 64;

/// Requests the ring holds at once, enough to keep an NVMe queue full; more wait in the
/// driver until there is room.
const ENTRIES: u32 = 4096;
/// Completions it holds unreaped: a multishot request may post many for one request.
const COMPLETIONS: u32 = 4 * ENTRIES;

/// What one read of a spawned process's pipe takes at most: a watch's read's size, so the two
/// share one pool of buffers.
const PIPE: usize = 64 << 10;
const _: () = assert!(PIPE == crate::watch::BUFFER);

/// The `user_data` of a request whose completion is nobody's: its index is above any
/// [`PENDING`] slot, so it names no request.
const NOBODY: u64 = u64::MAX;

/// The most requests in flight or waiting at once, files kept, connections, spawns and
/// watches: room reserved once, committed as it is used.
const PENDING: u32 = 1 << 20;
const KEPT: u32 = 1 << 20;
const CONNS: u32 = 1 << 20;
const SPAWNS: u32 = 1 << 16;
const WATCHES: u32 = 1 << 16;
const LISTENS: u32 = 1 << 16;
/// A request's slot is the `user_data`'s bits 3 to 31, beside its link.
const _: () = assert!(PENDING < 1 << 29);
/// Buffers, watches' tables and paths kept from what ended for what starts next.
const SPARES: usize = 64;

/// How long dropping the driver waits for the kernel to give back what it was lent.
const LETTING_GO: Duration = Duration::from_secs(5);

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub(crate) struct Sqe {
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
    splice_fd_in: i32,
    addr3: u64,
    pad: u64,
}

/// Applies a platform-independent [`crate::request::PlannedSqe`] directly onto a Linux kernel
/// `io_uring` [`Sqe`], mapping opcodes, `IOSQE_*` flags, fixed-file slot, fixed-buffer index,
/// offset, and transfer length.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "direct PlannedSqe -> Sqe lowering ready for ring submission")
)]
pub(crate) fn apply_planned_sqe(plan: &crate::request::PlannedSqe, sqe: &mut Sqe) {
    use crate::request::{SqeFlags, SqeOpcode};

    sqe.opcode = match plan.opcode {
        SqeOpcode::OpenAt => OP_OPENAT,
        SqeOpcode::Read => OP_READ,
        SqeOpcode::ReadFixed => OP_READ_FIXED,
        SqeOpcode::Write => OP_WRITE,
        SqeOpcode::WriteFixed => OP_WRITE_FIXED,
        SqeOpcode::Fsync => OP_FSYNC,
        SqeOpcode::Close => OP_CLOSE,
        SqeOpcode::RenameAt => OP_RENAMEAT,
        SqeOpcode::Statx => OP_STATX,
        SqeOpcode::Connect => OP_CONNECT,
        SqeOpcode::Accept => OP_ACCEPT,
        SqeOpcode::Send => OP_SEND,
        SqeOpcode::Recv => OP_RECV,
        SqeOpcode::PollAdd => OP_POLL_ADD,
    };

    let mut flags: u8 = 0;
    if plan.flags.contains(SqeFlags::FIXED_FILE) {
        flags |= SQE_FIXED_FILE;
    }
    if plan.flags.contains(SqeFlags::IO_LINK) {
        flags |= SQE_IO_LINK;
    }
    if plan.flags.contains(SqeFlags::BUFFER_SELECT) {
        flags |= SQE_BUFFER_SELECT;
    }
    sqe.flags = flags;

    if let Some(slot) = plan.fd_slot {
        sqe.fd = i32::try_from(slot.0).unwrap_or(-1);
    }
    if let Some(idx) = plan.buf_index {
        sqe.buf_index = idx.0;
    }
    sqe.off = plan.offset;
    sqe.len = plan.len;
}

/// Lowers a platform-independent [`crate::request::PlannedSqe`] into a fresh Linux kernel [`Sqe`].
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "direct PlannedSqe -> Sqe lowering ready for ring submission")
)]
pub(crate) fn sqe_from_plan(plan: &crate::request::PlannedSqe) -> Sqe {
    let mut sqe = Sqe::default();
    apply_planned_sqe(plan, &mut sqe);
    sqe
}

#[repr(C)]
struct Cqe {
    user_data: u64,
    res: i32,
    flags: u32,
}

/// An entry of a provided buffer ring; the ring's tail is the `resv` of its first entry.
#[repr(C)]
struct ProvidedBuf {
    addr: u64,
    len: u32,
    bid: u16,
    resv: u16,
}

const _: () = assert!(size_of::<linux::UringParams>() == 120);
const _: () = assert!(size_of::<Sqe>() == 64);
const _: () = assert!(size_of::<Cqe>() == 16);
const _: () = assert!(size_of::<linux::RsrcRegister>() == 32);
const _: () = assert!(size_of::<linux::RsrcUpdate2>() == 32);
const _: () = assert!(size_of::<linux::BufReg>() == 40);
const _: () = assert!(size_of::<linux::FileIndexRange>() == 16);
const _: () = assert!(size_of::<ProvidedBuf>() == 16);

const _: () = assert!(size_of::<linux::Statx>() == 256);

#[cfg(test)]
#[test]
fn statx_field_offsets() {
    let stat = core::mem::MaybeUninit::<linux::Statx>::uninit();
    let base = stat.as_ptr();
    // SAFETY: each field is inside the allocation. Taking its address reads no bytes.
    unsafe {
        assert_eq!(core::ptr::addr_of!((*base).mode).cast::<u8>(), base.cast::<u8>().wrapping_add(28));
        assert_eq!(core::ptr::addr_of!((*base).ino).cast::<u8>(), base.cast::<u8>().wrapping_add(32));
        assert_eq!(core::ptr::addr_of!((*base).ctime).cast::<u8>(), base.cast::<u8>().wrapping_add(96));
        assert_eq!(core::ptr::addr_of!((*base).mtime).cast::<u8>(), base.cast::<u8>().wrapping_add(112));
    }
}

/// A name's stamp where its `statx` failed with `-res`: gone where nothing is there, unknown
/// otherwise, as [`crate::fs::stamps`] has it.
fn stamp_of_error(res: i32) -> Stamp {
    let code = -res;
    if code == i32::from(Errno::NoEnt.raw()) || code == i32::from(Errno::NotDir.raw()) {
        Stamp::GONE
    } else {
        Stamp::UNKNOWN
    }
}

/// `io_uring_register(2)` of `request`, or an error naming what was asked and the kernel that
/// has it, where this one refuses it as unknown.
///
/// # Safety
///
/// Same as [`linux::io_uring_register`].
unsafe fn register(
    ring: RawFd,
    request: linux::Register<'_>,
    what: &str,
    since: &str,
) -> io::Result<()> {
    // SAFETY: caller upholds `linux::io_uring_register`'s safety invariants for `request`.
    let Err(errno) = (unsafe { linux::io_uring_register(Fd::new(ring), request) }) else {
        return Ok(());
    };
    let error = io::Error::from_raw_os_error(i32::from(errno.raw()));
    Err(if matches!(errno, Errno::Inval | Errno::OpNotSupp) {
        io::Error::new(
            io::ErrorKind::Unsupported,
            // alloc: the error of a setup that failed.
            format!(
                "io_uring {what}: {error}: Linux {since} or later has it, and this kernel \
                 (Linux {}) refuses it, by lacking it or by refusing what it was given",
                crate::cgroup::kernel()
            ),
        )
    } else {
        // alloc: the error of a setup that failed.
        io::Error::new(error.kind(), format!("io_uring {what}: {error}"))
    })
}

/// An anonymous mapping of `len` bytes, page-aligned, unmapped when dropped.
fn anonymous(len: usize) -> io::Result<Mapping> {
    // SAFETY: a private anonymous mapping without FIXED or an address hint replaces nothing.
    let at = unsafe {
        linux::mmap(
            None,
            len,
            linux::Prot::READ | linux::Prot::WRITE,
            linux::MapFlags::PRIVATE | linux::MapFlags::ANONYMOUS | linux::MapFlags::POPULATE,
            None,
            0,
        )
    }
    .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
    Ok(Mapping { at: at.as_ptr(), len })
}

/// The table of registered files: requests name a slot of it (`IOSQE_FIXED_FILE`), so the
/// kernel takes no reference to a file per request. The first half is the driver's, for the
/// files it keeps open and the sockets it connects; the second is the kernel's, which accepts
/// put connections into directly.
struct Table {
    ring: Rc<OwnedFd>,
    /// Slots of the driver's half that are free.
    free: RefCell<Vec<u32>>,
    /// Slots of either half whose file was let go, to empty through the ring
    /// (`IORING_OP_CLOSE`); free again once that completes.
    closing: RefCell<Vec<u32>>,
    ours: u32,
}

impl Table {
    fn new(ring: &Rc<OwnedFd>) -> io::Result<Rc<Table>> {
        let limit = linux::host::prlimit64(0, linux::host::Resource::NOFILE, None)
            .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
        let size = u32::try_from(limit.rlim_cur).unwrap_or(u32::MAX).min(TABLE) & !1;
        if size < 2 {
            // alloc: the error of a setup that failed.
            return Err(io::Error::other(format!(
                "RLIMIT_NOFILE is {}: no table of files fits",
                limit.rlim_cur
            )));
        }
        let fd = ring.as_raw_fd();
        let sparse = linux::RsrcRegister {
            nr: size,
            flags: linux::RSRC_REGISTER_SPARSE,
            resv2: 0,
            data: 0,
            tags: 0,
        };
        // SAFETY: sparse registration (`RSRC_REGISTER_SPARSE`) has `data == 0` and `tags == 0`.
        unsafe {
            register(
                fd,
                linux::Register::Files2(&sparse),
                "a sparse table of registered files",
                "5.19",
            )
        }?;
        let ours = size / 2;
        let range = linux::FileIndexRange { off: ours, len: size - ours, resv: 0 };
        // SAFETY: `FileAllocRange` carries only numeric slot indices and no memory addresses.
        unsafe {
            register(
                fd,
                linux::Register::FileAllocRange(&range),
                "a range of the file table for direct accepts",
                "6.0",
            )
        }?;
        // alloc: setup, once per driver: room for every slot, so a drop never grows it.
        let closing = RefCell::new(Vec::with_capacity(size.to_usize()));
        // alloc: clone: setup, once per driver; `ring` is a reference count.
        Ok(Rc::new(Table {
            ring: ring.clone(),
            free: RefCell::new((0..ours).rev().collect()),
            closing,
            ours,
        }))
    }

    /// Slot `slot` made `fd`'s file, or emptied with -1.
    fn set(&self, slot: u32, fd: RawFd) -> io::Result<()> {
        let fds = [fd];
        let update = linux::RsrcUpdate2 {
            offset: slot,
            resv: 0,
            data: kernel_addr(fds.as_ptr()),
            tags: 0,
            nr: 1,
            resv2: 0,
        };
        // SAFETY: `fds` holds 1 live `RawFd` (`nr == 1`) for the duration of the call; `tags` is 0.
        unsafe {
            register(
                self.ring.as_raw_fd(),
                linux::Register::FilesUpdate2(&update),
                "updating the file table",
                "5.13",
            )
        }
    }

    /// `fd` put in a slot of the driver's half, if one is free.
    fn install(self: &Rc<Table>, fd: OwnedFd) -> io::Result<Fixed> {
        let slot = self.free.borrow_mut().pop();
        if let Some(slot) = slot {
            if let Err(error) = self.set(slot, fd.as_raw_fd()) {
                self.free.borrow_mut().push(slot);
                return Err(error);
            }
        }
        // clone: a reference count.
        Ok(Fixed { fd: Some(fd), slot, table: Rc::clone(self) })
    }

    /// The connection an accept put in slot `slot` of the kernel's half.
    fn accepted(self: &Rc<Table>, slot: u32) -> Fixed {
        // clone: a reference count.
        Fixed { fd: None, slot: Some(slot), table: Rc::clone(self) }
    }
}

/// A file the ring's requests name: its slot of the [`Table`] where it has one, else its
/// descriptor. Kept by the one owner ([`Kept`], [`Connection`]) whose count of requests in
/// flight on it holds it, so its slot is emptied, and may be reused, only once no request can
/// name it any more.
struct Fixed {
    /// None for a connection an accept put straight into the table.
    fd: Option<OwnedFd>,
    /// None only where the driver's half of the table was full: the same file, through its
    /// descriptor, so the same bytes.
    slot: Option<u32>,
    table: Rc<Table>,
}

impl Fixed {
    /// The `fd` and flags of a request on it.
    fn target(&self) -> (RawFd, u8) {
        match self.slot {
            Some(slot) => (RawFd::try_from(slot).unwrap_or(-1), SQE_FIXED_FILE),
            None => (self.fd(), 0),
        }
    }

    fn fd(&self) -> RawFd {
        self.fd.as_ref().map_or(-1, |it| it.as_raw_fd())
    }
}

impl Fixed {
    /// A kept file's, until its open puts it in a slot.
    fn unopened(table: &Rc<Table>) -> Fixed {
        // clone: a reference count.
        Fixed { fd: None, slot: None, table: Rc::clone(table) }
    }
}

impl Drop for Fixed {
    /// Its slot emptied through the ring as the driver next writes to it: that drops the
    /// table's reference, so a socket accepted into it closes.
    fn drop(&mut self) {
        let Some(slot) = self.slot else { return };
        // alloc: none, its capacity is every slot's.
        self.table.closing.borrow_mut().push(slot);
    }
}

/// Addresses occupy a full 64-bit field in the Linux ABI, even on 32-bit targets.
pub(crate) fn kernel_addr<T>(ptr: *const T) -> u64 {
    crate::wide_len(ptr.expose_provenance())
}

/// The buffers a connection's multishot receive takes from (`IORING_REGISTER_PBUF_RING`): the
/// kernel picks one per completion, and each is given back once its bytes are copied out. The
/// buffers given back during a reap are published to the kernel together, one store of the
/// ring's tail for the batch ([`Provided::publish`]), so the cache line the kernel reads moves
/// once per reap, not once per buffer.
struct Provided {
    ring: Mapping,
    buffers: Mapping,
    tail: u16,
    /// The tail the kernel was last shown.
    published: u16,
}

impl Provided {
    fn new(fd: RawFd) -> io::Result<Provided> {
        let ring = anonymous(usize::from(RECV_BUFFERS) * size_of::<ProvidedBuf>())?;
        let buffers = anonymous(usize::from(RECV_BUFFERS) * RECV_BUFFER)?;
        let check = ReservedCheck::of(fd)?;
        let reg = linux::BufReg {
            ring_addr: kernel_addr(ring.at),
            ring_entries: RECV_BUFFERS.into(),
            bgid: RECV_GROUP,
            flags: 0,
            resv: check.reserved(),
        };
        // SAFETY: `reg` is the `io_uring_buf_reg` the call reads, alive for it; the ring it
        // names is `ring`, mapped for `RECV_BUFFERS` entries, which `Provided` keeps mapped
        // while the ring's file lives.
        if let Err(errno) =
            unsafe { linux::io_uring_register(Fd::new(fd), linux::Register::PbufRing(&reg)) }
        {
            return Err(pbuf_refused(
                &reg,
                check,
                &io::Error::from_raw_os_error(i32::from(errno.raw())),
            ));
        }
        let mut provided = Provided { ring, buffers, tail: 0, published: 0 };
        for bid in 0..RECV_BUFFERS {
            provided.give(bid);
        }
        provided.publish();
        Ok(provided)
    }

    /// The start of buffer `bid`. `bid` comes from a completion's flags, the kernel's word, so
    /// it is checked against the group in every build (one compare per 16 KiB received): a
    /// larger id would hand out memory past `buffers`.
    fn buffer(&self, bid: u16) -> Option<*mut u8> {
        (bid < RECV_BUFFERS).then(|| self.buffers.at.wrapping_add(usize::from(bid) * RECV_BUFFER))
    }

    /// The bytes the kernel put in buffer `bid`.
    fn bytes(&self, bid: u16, len: usize) -> &[u8] {
        let Some(at) = self.buffer(bid) else { return &[] };
        // SAFETY: `at` starts buffer `bid` (checked to be in the group by `buffer`), and at most
        // `RECV_BUFFER` bytes of it are read (`len` is the kernel's count, clamped), all in
        // `buffers`, which the kernel wrote for this completion and does not touch again until
        // `give(bid)`, which needs `&mut self` and so cannot run while the slice borrows
        // `self`; if not, the slice aliases a kernel write.
        unsafe { core::slice::from_raw_parts(at, len.min(RECV_BUFFER)) }
    }

    /// Buffer `bid` the kernel's again once [`Provided::publish`] next runs: its entry written
    /// past the tail the kernel was shown, which it does not read until then.
    fn give(&mut self, bid: u16) {
        let mask = RECV_BUFFERS - 1;
        let entry = self.ring.at.cast::<ProvidedBuf>().wrapping_add(usize::from(self.tail & mask));
        let Some(addr) = self.buffer(bid) else { return };
        // SAFETY: `entry` is slot `tail & mask` of the ring `new` mapped for `RECV_BUFFERS`
        // entries; the kernel does not read it until `publish` stores a tail past it (at most
        // `RECV_BUFFERS` given back between publishes, as every buffer is given back once per
        // completion that names it); if it did, it would read a half-written entry.
        unsafe { (*entry).addr = kernel_addr(addr) };
        // SAFETY: as above.
        unsafe { (*entry).len = 1 << RECV_BUFFER_SHIFT };
        // SAFETY: as above.
        unsafe { (*entry).bid = bid };
        self.tail = self.tail.wrapping_add(1);
        debug_assert!(self.tail.wrapping_sub(self.published) <= RECV_BUFFERS);
    }

    /// Every buffer given back since the last publish shown to the kernel, with one store.
    fn publish(&mut self) {
        if self.tail == self.published {
            return;
        }
        self.published = self.tail;
        // SAFETY: the page-aligned mapping holds at least one 16-byte entry. Its last
        // aligned u16 is the tail. The release publishes the entries written by `give`.
        unsafe {
            (*self.ring.at.wrapping_add(14).cast::<AtomicU16>()).store(self.tail, Ordering::Release)
        };
    }

    /// Buffers given back and not yet shown to the kernel.
    #[cfg(test)]
    fn unpublished(&self) -> u16 {
        self.tail.wrapping_sub(self.published)
    }

    /// The tail the kernel reads.
    #[cfg(test)]
    fn shown(&self) -> u16 {
        // SAFETY: the tail word at the fixed `resv` offset 14 of the ring `new` mapped, which
        // only `publish` stores.
        unsafe { (*self.ring.at.wrapping_add(14).cast::<AtomicU16>()).load(Ordering::Acquire) }
    }
}

const _: () = assert!(RECV_BUFFERS.is_power_of_two());
/// How this kernel checks the reserved words of a provided buffer ring's registration
/// (`io_uring_buf_reg.resv`).
///
/// Upstream Linux, from 5.19 on, refuses a registration whose reserved words are not zero.
/// Ubuntu's linux-azure 6.8 from 6.8.0-1063.71 (through 6.8.0-1070.78 at least, the kernel of
/// GitHub's hosted ubuntu-22.04 runners, x86-64 and AArch64, in November 2026) backported
/// upstream's `if (!mem_is_zero(reg.resv, sizeof(reg.resv))) return -EINVAL;` as
/// `if (!memchr_inv(reg.resv, 0, sizeof(reg.resv))) return -EINVAL;`. `memchr_inv` answers
/// NULL when every byte is zero, so that kernel refuses exactly the registrations upstream
/// takes, in io_register_pbuf_ring and io_unregister_pbuf_ring alike (io_uring/kbuf.c), and
/// takes only one whose reserved words are not zero, which it reads nowhere else.
///
/// The check is asked of the kernel before the registration, with no side effect: an
/// unregister of a group the ring does not have gets past a right check to the group's lookup
/// (ENOENT) and stops at an inverted one (EINVAL). It must run before the ring has any group,
/// as [`Provided::new`] runs it: upstream 6.8 answers EINVAL for an unregister of a group of
/// its array of the first 64 once that array is made. Each kernel then gets the one
/// registration it takes; there is no second attempt and no other kind of receive.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ReservedCheck {
    Upstream,
    Inverted,
}

impl ReservedCheck {
    fn of(fd: RawFd) -> io::Result<ReservedCheck> {
        let reg = linux::BufReg {
            ring_addr: 0,
            ring_entries: 0,
            bgid: RECV_GROUP,
            flags: 0,
            resv: [0; 3],
        };
        // SAFETY: `reg` is the `io_uring_buf_reg` the call reads, alive for it; the ring has no
        // group, so nothing is unregistered.
        let errno =
            unsafe { linux::io_uring_register(Fd::new(fd), linux::Register::UnregisterPbufRing(&reg)) }
                .err()
                .map(|errno| i32::from(errno.raw()));
        ReservedCheck::answered(errno).ok_or_else(|| {
            let answer = match errno {
                Some(errno) => io::Error::from_raw_os_error(errno).to_string(), // alloc: an error.
                None => "success, unregistering a group that is not there".to_owned(), // alloc: an error.
            };
            io::Error::other(
                // alloc: the error of a setup that failed.
                format!(
                    "io_uring a ring of provided buffers: asking this kernel (Linux {}) how it \
                     checks the reserved words of IORING_REGISTER_PBUF_RING, by unregistering \
                     group {RECV_GROUP}, which the ring does not have, answered {answer}, where a \
                     kernel answers ENOENT (upstream's check) or EINVAL (the inverted check of \
                     Ubuntu's linux-azure 6.8.0-1063 and later)",
                    crate::cgroup::kernel(),
                ),
            )
        })
    }

    /// The check the unregister probe's answer (its errno, `None` for a success) shows, if it
    /// shows one.
    fn answered(errno: Option<i32>) -> Option<ReservedCheck> {
        match errno {
            Some(code) if code == i32::from(Errno::NoEnt.raw()) => Some(ReservedCheck::Upstream),
            Some(code) if code == i32::from(Errno::Inval.raw()) => Some(ReservedCheck::Inverted),
            Some(_) | None => None,
        }
    }

    /// The reserved words this kernel takes.
    fn reserved(self) -> [u64; 3] {
        match self {
            ReservedCheck::Upstream => [0; 3],
            ReservedCheck::Inverted => [1, 0, 0],
        }
    }
}

/// Why `IORING_REGISTER_PBUF_RING` of `reg` failed with `error`: what was asked, and which of
/// io_register_pbuf_ring's requirements the answer stands for.
fn pbuf_refused(reg: &linux::BufReg, check: ReservedCheck, error: &io::Error) -> io::Error {
    let kernel = crate::cgroup::kernel();
    let inverted = match check {
        ReservedCheck::Upstream => "",
        ReservedCheck::Inverted => ", as this kernel's inverted check takes them",
    };
    let errno = error.raw_os_error().and_then(|code| u16::try_from(code).ok()).map(Errno::from_raw);
    let why = match errno {
        // alloc: the error of a setup that failed.
        Some(Errno::Inval) => format!(
            "every requirement io_register_pbuf_ring states is met (a power of two of entries \
             under 65536, a page-aligned ring, no flags, reserved words as this kernel checks \
             them), and this kernel (Linux {kernel}) refuses it all the same: its io_uring/kbuf.c \
             says for what"
        ),
        // alloc: the error of a setup that failed.
        Some(Errno::Exist) => format!("group {} already has buffers on this ring", reg.bgid),
        // alloc: the error of a setup that failed.
        Some(Errno::NoMem) => "the kernel had no memory for the group or to pin the ring's page".to_owned(),
        // alloc: the error of a setup that failed.
        Some(Errno::Fault) => "the kernel could not read the registration or pin the ring's page".to_owned(),
        // alloc: the error of a setup that failed.
        Some(_) | None => format!("an answer io_register_pbuf_ring is not known to give on Linux {kernel}"),
    };
    let [first, second, third] = reg.resv;
    io::Error::new(
        error.kind(),
        // alloc: the error of a setup that failed.
        format!(
            "io_uring a ring of provided buffers (IORING_REGISTER_PBUF_RING of {} entries at \
             {:#x}, group {}, flags {:#x}, reserved words {}, {}, {}{inverted}): {error}: {why}",
            reg.ring_entries, reg.ring_addr, reg.bgid, reg.flags, first, second, third,
        ),
    )
}

/// A mapping of the ring's memory, unmapped when dropped.
struct Mapping {
    at: *mut u8,
    len: usize,
}

impl Mapping {
    fn new(fd: RawFd, len: usize, offset: off_t) -> io::Result<Mapping> {
        // SAFETY: the kernel chooses a fresh address. Ring state that it can change is
        // accessed through raw pointers and the ring's atomic synchronization.
        let at = unsafe {
            linux::mmap(
                None,
                len,
                linux::Prot::READ | linux::Prot::WRITE,
                linux::MapFlags::SHARED | linux::MapFlags::POPULATE,
                Some(Fd::new(fd)),
                u64::try_from(offset).map_err(|_| io::Error::other("negative ring offset"))?,
            )
        }
        .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
        Ok(Mapping { at: at.as_ptr(), len })
    }

    /// Validate the kernel's offsets before any typed access to a ring mapping.
    fn checked_at<T>(&self, offset: u32) -> io::Result<*mut T> {
        let offset = offset.to_usize();
        let at = self.at.wrapping_add(offset).cast::<T>();
        if !at.is_aligned()
            || self.len.checked_sub(offset).map_or(true, |n| n < size_of::<T>())
        {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid io_uring mapping offset"));
        }
        Ok(at)
    }
}

impl Drop for Mapping {
    fn drop(&mut self) {
        // SAFETY: mmap returned this non-null address. No user of the range outlives the mapping.
        let _ = unsafe { linux::munmap(ptr::NonNull::new_unchecked(self.at), self.len) };
    }
}

/// The ring: its file, the mappings and where in them the kernel's counters are.
struct Ring {
    sq_head: *const AtomicU32,
    sq_tail: *const AtomicU32,
    sq_flags: *const AtomicU32,
    sq_mask: u32,
    sq_entries: u32,
    sqes: *mut Sqe,
    cq_head: *const AtomicU32,
    cq_tail: *const AtomicU32,
    cq_mask: u32,
    cqes: *const Cqe,
    /// The tail of the requests written, ahead of the kernel's until [`Ring::publish`] stores
    /// it there: one store, and one move of the cache line the kernel's thread polls, for every
    /// request of a step.
    sq_local: u32,
    /// The tail the kernel was last shown.
    sq_shown: u32,
    /// The kernel's head as last read: room is counted from it, read again only where the ring
    /// looks full.
    sq_seen: u32,
    /// Requests written to the ring since the kernel's thread was last told of them.
    unsubmitted: u32,
    // Dropped after the pointers into them are no longer used.
    _maps: Vec<Mapping>,
    /// Shared with the [`Table`], whose slots are emptied through it until the last goes.
    fd: Rc<OwnedFd>,
}

impl Ring {
    /// Submitted by a kernel thread of its own (`IORING_SETUP_SQPOLL`), which takes requests
    /// from the ring as they are written, with no system call, and sleeps after
    /// [`SQ_THREAD_IDLE_MS`] of nothing to do. Not `IORING_SETUP_SINGLE_ISSUER`: that binds the
    /// ring to the thread that made it (from 6.1 the kernel refuses `io_uring_register`, which
    /// a file's install calls, from any other with EEXIST), and a [`Uring`] is `Send`, driven
    /// by whichever thread holds its world's lock; with SQPOLL the kernel's thread is the one
    /// submitter anyway. With a thread of its own the kernel runs every completion's work
    /// there, so `IORING_SETUP_DEFER_TASKRUN`, `COOP_TASKRUN` and `TASKRUN_FLAG`, which say
    /// when the issuing thread runs it, mean nothing with SQPOLL, and the kernel refuses them
    /// with it.
    fn new(entries: u32, completions: u32) -> io::Result<Ring> {
        let mut params = linux::UringParams {
            flags: SETUP_SQPOLL | SETUP_CQSIZE | SETUP_SUBMIT_ALL,
            sq_thread_idle: SQ_THREAD_IDLE_MS,
            cq_entries: completions,
            ..linux::UringParams::default()
        };
        let fd = linux::io_uring_setup(entries, &mut params).map_err(|code| {
            let errno = i32::from(code.raw());
            let error = io::Error::from_raw_os_error(errno);
            let disabled = std::fs::read_to_string("/proc/sys/kernel/io_uring_disabled")
                .ok()
                .and_then(|it| it.trim().parse().ok());
            let kind = if matches!(code, Errno::NoSys | Errno::Inval) {
                io::ErrorKind::Unsupported
            } else {
                error.kind()
            };
            let why = setup_refused(errno, &error, disabled, &crate::cgroup::kernel());
            io::Error::new(kind, why)
        })?;
        // SAFETY: into_raw transfers sole ownership of the new ring descriptor.
        let fd = Rc::new(unsafe { OwnedFd::from_raw_fd(fd.into_raw()) }); // alloc: setup, once per driver.
        let wanted = [
            (FEAT_SINGLE_MMAP, "IORING_FEAT_SINGLE_MMAP", "5.4"),
            (FEAT_NODROP, "IORING_FEAT_NODROP", "5.5"),
            (FEAT_SQPOLL_NONFIXED, "IORING_FEAT_SQPOLL_NONFIXED", "5.11"),
            (FEAT_EXT_ARG, "IORING_FEAT_EXT_ARG", "5.11"),
        ];
        if let Some((_, name, since)) = wanted.iter().find(|(bit, ..)| params.features & bit == 0) {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                // alloc: the error of a setup that failed.
                format!(
                    "io_uring without {name}: Linux {since} or later has it, and this is Linux {}",
                    crate::cgroup::kernel()
                ),
            ));
        }
        let ring_len = |offset: u32, count: u32, stride: usize| {
            count.to_usize()
                .checked_mul(stride)
                .and_then(|n| n.checked_add(offset.to_usize()))
                .filter(|&n| isize::try_from(n).is_ok())
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "io_uring size overflow"))
        };
        if !params.sq_entries.is_power_of_two() || !params.cq_entries.is_power_of_two() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid io_uring entry count"));
        }
        let sq_len = ring_len(params.sq_off.array, params.sq_entries, size_of::<u32>())?;
        let cq_len = ring_len(params.cq_off.cqes, params.cq_entries, size_of::<Cqe>())?;
        let rings = Mapping::new(fd.as_raw_fd(), sq_len.max(cq_len), OFF_SQ_RING)?;
        let sqes_len = ring_len(0, params.sq_entries, size_of::<Sqe>())?;
        let sqes = Mapping::new(fd.as_raw_fd(), sqes_len, OFF_SQES)?;
        let (sq, cq) = (&params.sq_off, &params.cq_off);
        let array: *mut u32 = rings.checked_at(sq.array)?;
        for index in 0..params.sq_entries {
            // SAFETY: `index < sq_entries` and the kernel's array at `sq.array` has
            // `sq_entries` `u32` slots in `rings`.
            let slot = unsafe { array.add(index.to_usize()) };
            // SAFETY: `slot` is in the mapping, aligned (the kernel's offset) and not yet read by
            // the kernel, which waits for the first tail move.
            unsafe { slot.write(index) };
        }
        // SAFETY: the kernel put the submission ring's mask, a `u32` it never changes, at
        // `sq.ring_mask` of `rings`.
        let sq_mask = unsafe { *rings.checked_at::<u32>(sq.ring_mask)? };
        // SAFETY: as above, the completion ring's mask at `cq.ring_mask`.
        let cq_mask = unsafe { *rings.checked_at::<u32>(cq.ring_mask)? };
        if sq_mask != params.sq_entries - 1 || cq_mask != params.cq_entries - 1 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid io_uring ring mask"));
        }
        Ok(Ring {
            sq_head: rings.checked_at::<AtomicU32>(sq.head)?.cast_const(),
            sq_tail: rings.checked_at::<AtomicU32>(sq.tail)?.cast_const(),
            sq_flags: rings.checked_at::<AtomicU32>(sq.flags)?.cast_const(),
            sq_mask,
            sq_entries: params.sq_entries,
            sqes: sqes.checked_at(0)?,
            cq_head: rings.checked_at::<AtomicU32>(cq.head)?.cast_const(),
            cq_tail: rings.checked_at::<AtomicU32>(cq.tail)?.cast_const(),
            cq_mask,
            cqes: rings.checked_at::<Cqe>(cq.cqes)?.cast_const(),
            sq_local: 0,
            sq_shown: 0,
            sq_seen: 0,
            unsubmitted: 0,
            _maps: vec![rings, sqes], // alloc: setup, once per driver.
            fd,
        })
    }

    /// Writes `sqes` to the ring one after another, all or, where there is no room for all,
    /// none (a linked chain is links of requests next to each other). The kernel sees them at
    /// the next [`Ring::publish`].
    fn push(&mut self, sqes: &[Sqe]) -> bool {
        let Ok(wanted) = u32::try_from(sqes.len()) else { return false };
        let Some(limit) = self.sq_entries.checked_sub(wanted) else { return false };
        if self.sq_local.wrapping_sub(self.sq_seen) > limit {
            // SAFETY: `sq_head` points at the kernel's `AtomicU32` in `rings`, mapped while
            // `self` lives; the kernel moves it, so only atomic loads.
            self.sq_seen = unsafe { (*self.sq_head).load(Ordering::Acquire) };
            if self.sq_local.wrapping_sub(self.sq_seen) > limit {
                return false;
            }
        }
        for (n, sqe) in (0..wanted).zip(sqes) {
            let at = self.sq_local.wrapping_add(n) & self.sq_mask;
            // SAFETY: `at` is masked by `sq_mask`, so below `sq_entries`, the length of the SQE
            // array.
            let slot = unsafe { self.sqes.add(at.to_usize()) };
            // SAFETY: slots from the kernel's tail on are not the kernel's until `publish`
            // stores a tail past them, and the room check above keeps them behind its head; if
            // it read one early it would see a torn request.
            unsafe { slot.write(*sqe) };
        }
        self.sq_local = self.sq_local.wrapping_add(wanted);
        self.unsubmitted = self.unsubmitted.saturating_add(wanted);
        true
    }

    /// Shows the kernel every request written since it was last shown, with one store.
    fn publish(&mut self) {
        if self.sq_local == self.sq_shown {
            return;
        }
        self.sq_shown = self.sq_local;
        // SAFETY: `sq_tail` points at the kernel's `AtomicU32` in `rings`; only this thread
        // writes it, and the release publishes the entries `push` wrote before it.
        unsafe { (*self.sq_tail).store(self.sq_local, Ordering::Release) };
    }

    /// The submission ring's flags, read after every write of it is visible to the kernel's
    /// thread (the full fence pairs with the one the thread makes before it sleeps).
    fn flags(&self) -> u32 {
        fence(Ordering::SeqCst);
        // SAFETY: the kernel's counter at the offset it named.
        unsafe { (*self.sq_flags).load(Ordering::Relaxed) }
    }

    /// Wakes the kernel's thread where it sleeps with requests written since, and, with
    /// `until`, waits until that deadline on `clock` for one completion, through
    /// [`wait::uring_enter`] (the time left recomputed on every entry, asynchronous signals
    /// masked). Completions the kernel held for want of room are flushed to the ring by any
    /// enter that gets events.
    fn enter(&mut self, until: Option<Deadline>, clock: &impl Clock) -> io::Result<()> {
        self.publish();
        let flags = self.flags();
        // SAFETY: `sq_head` points at the kernel's `AtomicU32` in `rings`, mapped while `self`
        // lives; the kernel moves it, so only atomic loads.
        let head = unsafe { (*self.sq_head).load(Ordering::Acquire) };
        self.sq_seen = head;
        let queued = head != self.sq_local;
        let wake = queued && flags & SQ_NEED_WAKEUP != 0;
        self.unsubmitted = 0;
        let until = until.or((flags & SQ_CQ_OVERFLOW != 0).then_some(Deadline::PASSED));
        if until.is_none() && !wake {
            return Ok(());
        }
        let flags = match wake {
            true => ENTER_SQ_WAKEUP,
            false => 0,
        };
        let what = "a completion of the io_uring driver";
        wait::uring_enter(what, self.fd.as_raw_fd(), flags, until, clock)?;
        Ok(())
    }

    /// The completions posted and not yet reaped, from the first to one past the last: read
    /// each with [`Ring::cqe`], then give them all back with one [`Ring::consume`].
    fn completions(&self) -> (u32, u32) {
        // SAFETY: `cq_head` points at the kernel's `AtomicU32` in `rings`; only this thread
        // writes it.
        let head = unsafe { (*self.cq_head).load(Ordering::Relaxed) };
        // SAFETY: `cq_tail` as above; the kernel moves it, and the acquire pairs with its release
        // of the entries.
        let tail = unsafe { (*self.cq_tail).load(Ordering::Acquire) };
        (head, tail)
    }

    /// Completion `at` of [`Ring::completions`]: its `user_data`, its result and its flags
    /// ([`CQE_F_MORE`], [`CQE_F_BUFFER`] and the buffer's id, [`CQE_F_NOTIF`]).
    fn cqe(&self, at: u32) -> (u64, i32, u32) {
        // SAFETY: masked by `cq_mask`, so below the completion ring's `cq_entries`.
        let cqe = unsafe { self.cqes.add((at & self.cq_mask).to_usize()) };
        // SAFETY: entries from the head to the tail `completions` read are posted (its acquire)
        // and the kernel does not reuse one until `consume` stores a head past it; the copy is
        // made before that.
        let Cqe { user_data, res, flags } = unsafe { cqe.read() };
        (user_data, res, flags)
    }

    /// The completions before `head` the kernel's again, with one store for all of them: the
    /// kernel keeps what it posts meanwhile in its overflow list (`IORING_FEAT_NODROP`).
    fn consume(&mut self, head: u32) {
        // SAFETY: `cq_head` as in `completions`; the release orders the reads of the entries
        // before the kernel's reuse of them.
        unsafe { (*self.cq_head).store(head, Ordering::Release) };
    }

    /// Every completion the kernel has posted, in one pass.
    fn reap(&mut self, mut each: impl FnMut(u64, i32, u32)) {
        let (mut head, tail) = self.completions();
        if head == tail {
            return;
        }
        while head != tail {
            let (user_data, res, flags) = self.cqe(head);
            head = head.wrapping_add(1);
            each(user_data, res, flags);
        }
        self.consume(head);
    }
}

/// What blaze says when `io_uring_setup` fails with `errno`: what failed, the likely cause and
/// the fix. `disabled` is `/proc/sys/kernel/io_uring_disabled` (absent before Linux 6.6),
/// `kernel` the running kernel's release. On Linux the build runs on io_uring and on nothing
/// else, so this is where it stops.
fn setup_refused(errno: i32, error: &io::Error, disabled: Option<u8>, kernel: &str) -> String {
    use blaze_sys::Errno;

    let code = u16::try_from(errno).ok().map(Errno::from_raw);
    let name = match code {
        Some(e @ (Errno::NoSys | Errno::Perm | Errno::Acces | Errno::Inval | Errno::NoMem
            | Errno::MFile | Errno::NFile)) => e.name(),
        Some(_) | None => "",
    };
    let seccomp = "a seccomp policy that refuses io_uring_setup, such as Docker's default profile \
                   (Docker 25 and later) or a systemd unit's SystemCallFilter";
    let allow = "run under a seccomp profile that allows io_uring_setup, io_uring_enter and \
                 io_uring_register (Docker: --security-opt seccomp=<that profile>)";
    // alloc: the error of a setup that failed, once; the rest writes into it.
    let mut out = String::with_capacity(512);
    out.push_str("blaze runs its build on io_uring on Linux and cannot start without it: io_uring_setup failed with ");
    _ = match name {
        "" => write!(out, "errno {errno} ({error}). Likely cause: "),
        name => write!(out, "{name} ({error}). Likely cause: "),
    };
    _ = match (code, disabled) {
        (Some(Errno::Perm | Errno::Acces), Some(2)) => write!(
            out,
            "the sysctl kernel.io_uring_disabled is 2, which disables io_uring for every process. \
             Fix: sysctl -w kernel.io_uring_disabled=0 as root (and set it in /etc/sysctl.d to keep it)"
        ),
        (Some(Errno::Perm | Errno::Acces), Some(1)) => write!(
            out,
            "the sysctl kernel.io_uring_disabled is 1, which allows io_uring only to processes \
             in the group kernel.io_uring_group names or with CAP_SYS_ADMIN. \
             Fix: sysctl -w kernel.io_uring_disabled=0 as root, or add this user to the group \
             kernel.io_uring_group names"
        ),
        (Some(Errno::Perm | Errno::Acces), _) => write!(out, "{seccomp}. Fix: {allow}"),
        (Some(Errno::NoSys), _) => write!(
            out,
            "this kernel (Linux {kernel}) has no io_uring: older than 5.1 or built without \
             CONFIG_IO_URING; or {seccomp}, answering ENOSYS. \
             Fix: run on Linux 6.0 or later built with io_uring, or {allow}"
        ),
        (Some(Errno::Inval), _) => write!(
            out,
            "this kernel (Linux {kernel}) lacks IORING_SETUP_SQPOLL with \
             IORING_SETUP_SUBMIT_ALL, which Linux 5.18 and later have. \
             Fix: run on Linux 6.0 or later"
        ),
        (Some(Errno::NoMem), _) => write!(
            out,
            "the locked-memory limit (RLIMIT_MEMLOCK), which kernels before 5.12 charge a ring \
             to, is too small, or the machine is out of memory. \
             Fix: raise the limit (ulimit -l unlimited, or LimitMEMLOCK= for a systemd unit), or run \
             on Linux 6.0 or later"
        ),
        (Some(Errno::MFile | Errno::NFile), _) => write!(
            out,
            "no file descriptor is left for the ring, in this process or the system. \
             Fix: raise the open-file limit (ulimit -n)"
        ),
        (Some(_) | None, _) => write!(
            out,
            "an answer io_uring_setup is not known to give on Linux {kernel}. \
             Fix: check that the kernel is Linux 6.0 or later, that kernel.io_uring_disabled is 0, \
             and {allow}"
        ),
    };
    out.push('.');
    out
}

/// An [`Effect::ReadMany`] in flight: the asker's parts, handed back with each `got` set, and
/// how many of its requests have not ended.
struct Batch {
    parts: Vec<crate::ReadPart>,
    left: usize,
}

/// A watch's read and what it reads for, in [`Uring::watchings`], which is not freed while the
/// kernel may still write into `buffer` (see `Drop`).
struct Watching {
    tree: crate::watch::Tree,
    /// A buffer of [`Uring::buffers`].
    buffer: Vec<u8>,
    stopping: bool,
    /// Membership in `ungrown` belongs to this generation of the watch slot.
    queued: bool,
    /// Flushes waiting for this read, cancelled for them, to complete: the descriptor is
    /// drained then, while the ring's kernel thread holds no read of it.
    flushes: Vec<Tag>,
    /// The watched directory of an [`Effect::Journal`], whose batches are told as
    /// [`Done::Journaled`]; `None` for an [`Effect::Watch`].
    journal: Option<FileName>,
}

/// A file opened for reading and appending (for a sync alone, reading: `read_only`), kept
/// open: under its name in [`Uring::names`] while `named`, and kept while any request in
/// flight uses it (its open among them). Opened through the ring into its slot of the table,
/// by which every request on it names it; until `open`, they wait.
struct Kept {
    fixed: Fixed,
    users: u32,
    named: bool,
    open: bool,
    /// A request waiting for it makes it if missing.
    make: bool,
    /// Opened for reads into and writes from memory at offsets, not for appending: under its
    /// name in [`Uring::positional`] while `named`.
    positional: bool,
    /// A positional file opened `O_DIRECT`, around the page cache.
    direct: bool,
    /// Opened `O_RDONLY`: kept by a sync or a barrier of a name no request kept
    /// ([`Wants::Flush`]), of a file that is there, or, positional, by a read into memory. A
    /// sync and a read need no write access, and a file sealed read-only (a placed output,
    /// mode 0444) refuses an open for writing with `EACCES`. Cleared where its open found the
    /// file missing and made it, as an append's open does (`O_RDWR | O_APPEND | O_CREAT`).
    ///
    /// The invariant: nothing is written through a kept file while it is `read_only`.
    /// Upheld by [`Uring::file`], the one way a request reaches a file kept to append: one that
    /// writes ([`Wants::Append`]) and finds the name kept read-only lets that file go (its
    /// requests in flight keep it until they end) and keeps the name opened to append; reads
    /// and syncs take it as it is. A positional file is kept apart ([`Uring::positional`]):
    /// read-only where a read into memory kept it, as a placed file is read by a store opened
    /// after it was sealed, and let go the same way by the first write from memory to it
    /// ([`Uring::positional_file`]).
    read_only: bool,
}

/// What a request asks of the file kept under its name ([`Uring::file`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Wants {
    /// Reads of a file already kept: never made.
    Read,
    /// Appends: opened to read and append, made with its directories where missing.
    Append,
    /// A sync or a barrier ([`crate::Effect::Sync`], [`crate::Effect::Barrier`]): opened
    /// read-only where it is there; made, as for an append, only where it is missing.
    Flush,
}

/// The bits of a `user_data` that are its link.
const LINK_BITS: u32 = 3;
const _: () = assert!(ops::LINKS <= 1 << LINK_BITS);

fn link_of(user_data: u64) -> usize {
    let [lo, ..] = user_data.to_le_bytes();
    usize::from(lo & ((1 << LINK_BITS) - 1))
}

/// The `user_data` of link `link` of the request `id`, a request of no chain its link 0: the
/// generation in the high half, the slot and the link in the low.
fn data(id: Id, link: usize) -> u64 {
    debug_assert!(id.index() < PENDING && link < 1 << LINK_BITS);
    u64::from(id.generation()) << 32 | u64::from(id.index()) << LINK_BITS | crate::wide_len(link)
}

/// The request and link of a `user_data` [`data`] made; any other names no request.
fn of_data(user_data: u64) -> (Id, usize) {
    let index = (user_data & u64::from(u32::MAX)) >> LINK_BITS;
    (Handle::from_bits(user_data >> 32 << 32 | index), link_of(user_data))
}

/// The handle a [`Conn`] is.
fn conn_of(conn: Conn) -> Handle<Connection> {
    let handle = Handle::from_bits(conn.0);
    // The slab takes an odd generation to mean its entry holds a value, so bits it never
    // issued (an even generation, which a free slot may have) become a handle past every slot.
    if handle.generation() % 2 == 1 { handle } else { Handle::from_bits(u64::MAX) }
}

const _: () = assert!(CONNS < u32::MAX, "u32::MAX is no connection's index");

/// The tag of a request that is no effect's own (a receive, a cancel).
const NOBODYS: Tag = Tag(u64::MAX);

/// Work done on threads of its own rather than through the ring (a listing, which may take
/// long): their completions, and the eventfd that wakes the ring when one is sent.
struct Offload {
    sender: crate::chan::Sender<Completion>,
    receiver: crate::chan::Receiver<Completion>,
    /// Shared with the threads, so a write of one that ends after the driver is dropped
    /// still reaches an open descriptor.
    wake: Arc<Wake>,
    /// Work handed to threads whose completion has not been received.
    out: usize,
    /// The request reading `wake`, while there is one.
    reading: Option<Id>,
}

impl Offload {
    fn new() -> io::Result<Offload> {
        let fd = blaze_sys::linux::eventfd2(0, blaze_sys::linux::EventFlags::CLOSE_ON_EXEC)
            .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
        let (sender, receiver) = crate::chan::unbounded();
        // SAFETY: into_raw transfers sole ownership of the open eventfd.
        let fd = unsafe { OwnedFd::from_raw_fd(fd.into_raw()) };
        let wake = Arc::new(Wake { fd, parked: AtomicBool::new(false), asked: AtomicBool::new(false) }); // alloc: setup, once per driver.
        Ok(Offload { sender, receiver, wake, out: 0, reading: None })
    }
}

/// The most walks out on the [`Walker`] at once, starts and grows together: what its channels
/// hold, so a send on either never waits and allocates nothing. A start past it is refused,
/// naming its directory; a grow past it waits in [`Uring::ungrown`] for a walk to end.
const STARTS: usize = 64;

/// A watch whose start is a walk off the ring (inotify's, [`crate::watch::Walk`]), until the
/// walk is done: in [`Uring::starting`] by its tag.
struct Starting {
    dir: FileName,
    /// An [`Effect::Journal`]'s first batch, told once the watch is in place.
    first: Option<Done>,
    /// The list of flushes of the watch it will be, kept from one that ended.
    flushes: Vec<Tag>,
    /// Unwatched meanwhile: ended (with [`Done::Unwatched`]) as its walk is done, never put in
    /// place.
    stop: bool,
}

/// A watch's start the [`Walker`] is done with.
struct Started {
    tag: Tag,
    tree: io::Result<crate::watch::Tree>,
}

/// A walk for the [`Walker`]: a watch's start, or a grow of a watch in place, by the
/// [`Watching`] it is of (its handle's bits).
enum Walking {
    Start(Tag, crate::watch::Walk),
    Grow(Tag, u64, crate::watch::Grow),
}

/// What the [`Walker`] is done with.
enum Walked {
    Started(Started),
    Grown(Grown),
}

/// A grow the [`Walker`] is done with, to merge into its watch ([`Uring::merge`]).
struct Grown {
    tag: Tag,
    watching: u64,
    grown: crate::watch::Grown,
}

/// The thread that runs inotify's walks, each of a tree that may take seconds, so the ring's
/// thread never does (one took 128 s on 2026-11-14 and ended the daemon): a watch's start
/// ([`crate::watch::Walk`]) and the watches of a directory made under one
/// ([`crate::watch::Grow`]). Made for the first. Its channels are bounded by [`STARTS`] and it
/// wakes the ring as work off the ring does ([`Offload`]).
struct Walker {
    inbox: crate::chan::Sender<Walking>,
    done: crate::chan::Receiver<Walked>,
}

impl Walker {
    fn new(root: Arc<Path>, wake: Arc<Wake>, gate: crate::watch::Gate) -> io::Result<Walker> {
        let (inbox, jobs) = crate::chan::bounded::<Walking>(STARTS);
        let (told, done) = crate::chan::bounded(STARTS);
        std::thread::Builder::new().name("blaze-watch-walk".into()).spawn(move || {
            // The buffers of every grow's walk, kept for the next.
            let mut walker = crate::watch::Walker::default();
            let bytes = root.as_os_str().as_bytes();
            // Ends as the driver drops its end of the inbox.
            while let Ok(job) = jobs.recv() {
                crate::watch::pass(&gate);
                // Each walk's span is its own (`crate::watch`), naming the directory and the
                // count of directories it watched.
                let walked = match job {
                    Walking::Start(tag, walk) => {
                        Walked::Started(Started { tag, tree: walk.run(&root) })
                    }
                    Walking::Grow(tag, watching, grow) => {
                        Walked::Grown(Grown { tag, watching, grown: grow.run(bytes, &mut walker) })
                    }
                };
                if told.send(walked).is_err() {
                    return;
                }
                wake_ring(&wake);
            }
        })?;
        Ok(Walker { inbox, done })
    }
}

/// What became of a request whose completion was reaped.
enum Step {
    /// The rest of it asked for again.
    Again,
    /// `done` told, and it asked for again: a watch's change, a listen's accept.
    Goes(Done),
    /// Kept as it is, not asked again: a chain with links still to complete, or a multishot
    /// request the kernel still holds.
    Held,
    /// It ended, with its effect's completion if it has one of its own.
    Ends(Option<Done>),
}

/// A spawn in flight: its process, until it has exited and both its pipes have ended.
struct Spawning {
    tag: Tag,
    pid: blaze_sys::posix::types::pid_t,
    /// What a kill signals: the process itself, whatever its pid names by then.
    pidfd: OwnedFd,
    finish: crate::process::Finish,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    /// Its requests in flight: its exit, its output pipes and its input.
    parts: usize,
    exited: bool,
    /// Why it completes failed, whatever it exits with.
    failed: Option<String>,
}

impl Spawning {
    /// Its completion, once its exit and both its pipes have ended: reaped, and made the
    /// [`crate::Exit`] its [`crate::process::Finish`] says.
    fn end(self) -> Done {
        let Spawning { pid, pidfd, finish, stdout, stderr, failed, .. } = self;
        // alloc: the error of a spawn that failed.
        let failed = failed.map(|why| format!("{}: {why}", finish.command.program.display()));
        // Reaps it, and removes what was made for it even where it failed whatever it says.
        let exited = finish.exited(pid, stdout, stderr);
        drop(pidfd);
        match (exited, failed) {
            (_, Some(why)) => Done::Failed(IoError(why)),
            // alloc: `Done::Exited`'s own box, one per spawn.
            (Ok(exit), None) => Done::Exited(Box::new(exit)),
            // alloc: the error of a spawn that failed.
            (Err(error), None) => Done::Failed(IoError(error.to_string())),
        }
    }
}

/// A connection a listen accepted or a connect made, in [`Uring::conns`]; its [`Conn`] is
/// its handle's bits, so one hung up and let go is told from the next in its slot.
struct Connection {
    socket: Fixed,
    /// Requests in flight on it (its receive, sends, its shutdown): it is let go once none is
    /// and it is hung up.
    users: usize,
    hung: bool,
    /// A TCP connection, whose large sends go from the asker's pages ([`ZERO_COPY_LEAST`]).
    tcp: bool,
    /// What its receive took and no `Recv` has yet, in order.
    inbox: VecDeque<u8>,
    /// The `Recv`s waiting for bytes, in the order they were submitted, with their most and
    /// the buffer each appends to.
    recvs: VecDeque<(Tag, usize, Vec<u8>)>,
    /// Its multishot receive, while the kernel holds one.
    receiving: Option<Id>,
    /// Its receive is being cancelled: the inbox holds [`INBOX`] bytes no `Recv` took.
    pausing: bool,
    /// How its receiving ended: the peer hung up (or reset it), or why it failed.
    ended: Option<Result<(), String>>,
}

/// A connect in flight, in [`Uring::connectings`], which is not freed while the kernel may
/// still read `at` (see `Drop`): its socket, given to the connection it makes.
struct Connecting {
    socket: Option<Fixed>,
    at: crate::net::SockAddr,
    tcp: bool,
}

/// An [`Effect::Stamp`] on the [`Stampers`]: its names claimed [`STAMP_CHUNK`] at a time, each
/// chunk's stamps written into `out` by the stamper that claimed it. The stamper that finishes
/// the last chunk sends the completion and wakes the ring.
struct Job {
    tag: Tag,
    root: Arc<Path>,
    /// The root, opened by the first stamper to claim a chunk (never the ring's thread), or
    /// why it could not be: the sweep then fails, naming it.
    dir: std::sync::OnceLock<Result<OwnedFd, i32>>,
    names: Arc<Names>,
    /// The chunks of `names`, [`STAMP_CHUNK`] each, claimed and finished by the stampers.
    claims: Claims,
    /// One stamp per name, written through `base`.
    out: UnsafeCell<Vec<Stamp>>,
    base: *mut Stamp,
    sender: crate::chan::Sender<Completion>,
    wake: Arc<Wake>,
}

// SAFETY: `out` is written through `base` at disjoint chunks, each only by the one thread whose
// `Claims::claim` returned it, and taken whole only by the thread whose `Claims::finish` counted
// the last chunk, which orders every writer's chunk before it (`Job::run`; the protocol is
// model-checked in `handoff`). Every other field is `Sync`.
unsafe impl Sync for Job {}
// SAFETY: as above; `base` points into `out`'s heap buffer, which no move of the job moves.
unsafe impl Send for Job {}

impl Job {
    fn new(tag: Tag, root: Arc<Path>, names: Arc<Names>, offload: &Offload) -> Job {
        // alloc: the sweep's result, one per sweep, handed to its asker.
        let mut out = vec![Stamp::UNKNOWN; names.len()];
        let base = out.as_mut_ptr();
        Job {
            tag,
            root,
            dir: std::sync::OnceLock::new(),
            // One at least, so a sweep of no names still opens the root.
            claims: Claims::new(crate::chunks_for(names.len(), STAMP_CHUNK).max(1)),
            names,
            out: UnsafeCell::new(out),
            base,
            sender: offload.sender.clone(), // clone: a channel's handle, one per sweep.
            wake: Arc::clone(&offload.wake),
        }
    }

    /// Claims chunks until none is left, stamping each; whoever finishes the last completes
    /// the job. `parent` is the caller's buffer for a directory's name.
    fn run(&self, parent: &mut Vec<u8>) {
        while let Some(chunk) = self.claims.claim() {
            let from = (chunk * STAMP_CHUNK).min(self.names.len());
            let to = (from + STAMP_CHUNK).min(self.names.len());
            let dir = self.dir.get_or_init(|| {
                open_dir(&self.root)
                    .map_err(|it| it.raw_os_error().unwrap_or(i32::from(blaze_sys::Errno::Io.raw())))
            });
            if let Ok(dir) = dir {
                stamp_names(dir.as_raw_fd(), &self.names, from..to, parent, |at, stamp| {
                    if !(from..to).contains(&at) {
                        // Leave the claimed stamps unknown on an invalid index.
                        return;
                    }
                    let slot = self.base.wrapping_add(at);
                    // SAFETY: `at` is in `from..to` (checked above), below `names.len()`, the
                    // length of `out`'s buffer, and in the chunk this thread alone claimed, so
                    // no other thread reads or writes `slot` until the last finish.
                    unsafe { slot.write(stamp) };
                });
            }
            if self.claims.finish() {
                // SAFETY: every chunk is finished and ordered before this (`Claims::finish`),
                // and no thread writes or reads `out` after: every claim is taken.
                let out = core::mem::take(unsafe { &mut *self.out.get() });
                let done = match dir {
                    Ok(_) => Done::Stamped(out),
                    // alloc: the error of a sweep that failed.
                    Err(errno) => Done::Failed(IoError(format!(
                        "{}: {}",
                        self.root.display(),
                        io::Error::from_raw_os_error(*errno)
                    ))),
                };
                if self.sender.send(Completion { tag: self.tag, done }).is_ok() {
                    wake_ring(&self.wake);
                }
            }
        }
    }
}

/// Threads, up to one per core, that stamp [`Effect::Stamp`]'s names with `statx` calls of their own.
/// The ring would prepare each `IORING_OP_STATX` on its one submission thread and run it on a
/// worker after, two handoffs per name that take longer than the `statx` itself
/// (the speed of light). A job reaches stamper 0,
/// and stamper `i` hands it on to `2i + 1` and `2i + 2` before it starts, as far as the job has
/// chunks for: every core is at work after log2 of them wake-ups, none from the ring's thread
/// but the first. [`Effect::Entries`]' listings go to one stamper each, in turn, where a thread
/// of their own would cost as much to start as a listing of a hundred names.
///
/// A stamper starts the first time it is sent work, on the ring's thread, so the stampers
/// started are always the first few: a sweep starts as many as it has chunks (up to one a
/// core), a listing the one it goes to. A command that stamps one file starts one; one that
/// stamps nothing starts none. Each started thread costs its stack and, on its first
/// allocation, a malloc arena of its own (glibc's, a 2 MiB huge page where THP is on): 64 of
/// them were 130 of a no-op `blaze check`'s 153 MB on a 64-core machine.
struct Stampers {
    /// One per core, made with the stampers; a stamper's, though it may not have started.
    inboxes: Arc<[crate::chan::Sender<ToStamp>]>,
    /// The other ends of the inboxes of the stampers not yet started, in order: the next one
    /// started takes the first.
    unstarted: std::vec::IntoIter<crate::chan::Receiver<ToStamp>>,
    /// The stamper the next listing goes to.
    next: usize,
}

/// What a stamper is sent.
enum ToStamp {
    Sweep(Arc<Job>),
    /// A listing, for the stamper it is sent to alone.
    List(List),
    End,
}

/// An [`Effect::Entries`] on a stamper.
struct List {
    tag: Tag,
    root: Arc<Path>,
    dir: crate::DirName,
    sender: crate::chan::Sender<Completion>,
    wake: Arc<Wake>,
}

impl List {
    fn run(self) {
        // alloc: the directory's path, once per listing.
        let path = match self.dir.name() {
            Some(name) => self.root.join(name.as_str()),
            None => self.root.to_path_buf(),
        };
        let done = match crate::fs::entries(&path, &self.dir) {
            Ok(entries) => Done::Entries(Box::new(entries)),
            // alloc: the error of a listing that failed.
            Err(error) => Done::Failed(IoError(error.to_string())),
        };
        if self.sender.send(Completion { tag: self.tag, done }).is_ok() {
            wake_ring(&self.wake);
        }
    }
}

impl Stampers {
    /// One inbox a core, and no stamper started yet.
    fn new() -> Stampers {
        let count = std::thread::available_parallelism().map_or(1, |it| it.get());
        // alloc: setup, once per driver: an inbox per stamper it may start.
        let (senders, receivers): (
            Vec<crate::chan::Sender<ToStamp>>,
            Vec<crate::chan::Receiver<ToStamp>>,
        ) = (0..count).map(|_| crate::chan::unbounded()).unzip();
        Stampers { inboxes: senders.into(), unstarted: receivers.into_iter(), next: 0 }
    }

    /// The stampers started so far: always the first ones.
    fn started(&self) -> usize {
        self.inboxes.len() - self.unstarted.len()
    }

    /// Starts the stampers before the `count`th (up to one a core) that are not started yet.
    /// A thread the system refuses fails the work that wanted it, naming the stamper; the
    /// stampers started before it stay.
    fn start_first(&mut self, count: usize) -> io::Result<()> {
        while self.started() < count.min(self.inboxes.len()) {
            let me = self.started();
            // clone: keep the receiver and the started count intact if spawn fails.
            let inbox = self.unstarted.as_slice().first()
                .ok_or_else(|| io::Error::other("missing stamper inbox"))?.clone();
            let inboxes = Arc::clone(&self.inboxes);
            std::thread::Builder::new()
                .name(format!("blaze-stamp-{me}")) // alloc: setup, once per stamper.
                .spawn(move || stamper(me, &inbox, &inboxes))
                .map_err(|error| {
                    // alloc: the error of a stamper that could not start.
                    io::Error::new(
                        error.kind(),
                        format!("stamper {me} of the io_uring driver: {error}"),
                    )
                })?;
            drop(self.unstarted.next());
        }
        Ok(())
    }

    /// Hands `job` to stamper 0, having started as many as it has chunks for: stamper `i`
    /// hands it on only to those below that.
    fn start(&mut self, job: Arc<Job>) -> io::Result<()> {
        self.start_first(job.claims.chunks())?;
        self.inboxes.first().ok_or_else(|| io::Error::other("no sweep stamper"))?
            .send(ToStamp::Sweep(job))
            .map_err(|_| io::Error::new(io::ErrorKind::BrokenPipe, "the sweep stamper exited"))
    }

    fn list(&mut self, list: List) -> io::Result<()> {
        let at = self.next;
        self.start_first(at + 1)?;
        let inbox = self.inboxes.get(at).ok_or_else(|| io::Error::other("no listing stamper"))?;
        self.next = (at + 1) % self.inboxes.len();
        inbox.send(ToStamp::List(list))
            .map_err(|_| io::Error::new(io::ErrorKind::BrokenPipe, "the listing stamper exited"))
    }
}

impl Drop for Stampers {
    /// Each stamper ends once it has passed the end on, after the work sent before it. The
    /// started ones are the first, so a stamper not started has none started after it in the
    /// chain; the end it is sent goes with its inbox's other end, dropped here.
    fn drop(&mut self) {
        if let Some(first) = self.inboxes.first() { _ = first.send(ToStamp::End); }
    }
}

fn stamper(
    me: usize,
    inbox: &crate::chan::Receiver<ToStamp>,
    inboxes: &[crate::chan::Sender<ToStamp>],
) {
    // alloc: one buffer per stamper, reused for every directory of every job.
    let mut parent = Vec::with_capacity(blaze_sys::posix::proc::PATH_MAX.unsigned_abs().to_usize());
    while let Ok(work) = inbox.recv() {
        let wanted = match &work {
            ToStamp::Sweep(job) => job.claims.chunks(),
            ToStamp::List(_) => 0,
            ToStamp::End => usize::MAX,
        };
        for next in [2 * me + 1, 2 * me + 2] {
            if let Some(it) = inboxes.get(next).filter(|_| next < wanted) {
                _ = it.send(match &work {
                    ToStamp::Sweep(job) => ToStamp::Sweep(Arc::clone(job)),
                    ToStamp::List(_) => break,
                    ToStamp::End => ToStamp::End,
                });
            }
        }
        match work {
            ToStamp::Sweep(job) => job.run(&mut parent),
            ToStamp::List(list) => list.run(),
            ToStamp::End => return,
        }
    }
}

/// The stamps of `names[range]`, each handed to `put` with its index. Each is a `statx` of the
/// name's last part relative to its directory, opened once for each run of names in the same
/// one with `O_PATH`, which needs only the search permission a walk of the whole name would.
/// A directory that cannot be opened gives each of its names the stamp a `statx` of the whole
/// name would: gone for `ENOENT` and `ENOTDIR`, unknown otherwise.
fn stamp_names(
    root: RawFd,
    names: &Names,
    range: core::ops::Range<usize>,
    parent: &mut Vec<u8>,
    mut put: impl FnMut(usize, Stamp),
) {
    // The directory open, by its name and a NUL; `parent` empty before the first.
    parent.clear();
    let mut dir: Result<Option<OwnedFd>, Stamp> = Ok(None);
    for at in range {
        let name = names.with_nul(at);
        let mut parts = name.rsplitn(2, |&it| it == b'/');
        let leaf = parts.next().unwrap_or(name);
        let up = parts.next().unwrap_or_default();
        if parent.strip_suffix(&[0]) != Some(up) {
            parent.clear();
            parent.extend_from_slice(up);
            parent.push(0);
            dir = match up.is_empty() {
                true => Ok(None),
                false => open_path(root, parent).map(Some).map_err(stamp_of_error),
            };
        }
        let stamp = match &dir {
            Ok(None) => statx_at(root, leaf),
            Ok(Some(fd)) => statx_at(fd.as_raw_fd(), leaf),
            Err(stamp) => *stamp,
        };
        put(at, stamp);
    }
}

/// The directory `name` (with its NUL) under `dir`, opened only to name it in calls relative
/// to it; the error as a negative errno.
fn open_path(dir: RawFd, name: &[u8]) -> Result<OwnedFd, i32> {
    use blaze_sys::linux::OpenFlags;

    debug_assert_eq!(name.last(), Some(&0));
    let name = CStr::from_bytes_until_nul(name).map_err(|_| -i32::from(blaze_sys::Errno::Inval.raw()))?;
    let flags = OpenFlags::PATH | OpenFlags::DIRECTORY | OpenFlags::CLOSE_ON_EXEC;
    let fd = crate::raw::retry_intr(|| linux::openat(Fd::new(dir), blaze_sys::Path::new(name), flags, 0))
        .map_err(|error| -i32::from(error.raw()))?;
    // SAFETY: into_raw transfers sole ownership of the open directory.
    Ok(unsafe { OwnedFd::from_raw_fd(fd.into_raw()) })
}

/// The stamp of `leaf` (with its NUL) under `dir`, not followed through a symlink.
fn statx_at(dir: RawFd, leaf: &[u8]) -> Stamp {
    debug_assert_eq!(leaf.last(), Some(&0));
    let Ok(leaf) = CStr::from_bytes_until_nul(leaf) else { return Stamp::UNKNOWN };
    let flags = linux::AtFlags::NO_FOLLOW | linux::AtFlags::from_bits(AT_STATX_DONT_SYNC);
    let stat = match linux::statx(
        Fd::new(dir),
        blaze_sys::Path::new(leaf),
        flags,
        linux::StatxMask::from_bits(STATX_STAMP),
    ) {
        Ok(stat) => stat,
        Err(error) => return stamp_of_error(-i32::from(error.raw())),
    };
    if stat.mask & STATX_STAMP != STATX_STAMP {
        return Stamp::UNKNOWN;
    }
    let ns = |t: &linux::StatxTime| {
        u64::from_ne_bytes(t.sec.to_ne_bytes()).wrapping_mul(1_000_000_000).wrapping_add(u64::from(t.nsec))
    };
    Stamp {
        ino: stat.ino,
        size: stat.size,
        mtime_ns: ns(&stat.mtime),
        ctime_ns: ns(&stat.ctime),
        // Always filled, whatever the mask; encoded as `st_dev` is, as uring/files.rs's `Meta`.
        dev: blaze_sys::posix::proc::makedev(stat.dev_major, stat.dev_minor),
        mode: u32::from(stat.mode),
    }
}

/// The ring's wake for work done off it: the eventfd its thread reads while it waits, and
/// whether it is waiting.
///
/// The eventfd is written only when the ring's thread is parked in its wait (wake
/// coalescing): a completion sent while the thread is running is taken at its next poll
/// ([`Uring::take_offloaded`], every reap) with no system call from the sender. The order
/// that loses no wake: the sender puts its completion in the channel, then swaps `parked` to
/// false and writes only if it was true; the ring's thread sets `parked`, then looks at the
/// channel once more, and only then enters the kernel. Whichever comes second sees the
/// other's write (both sequentially consistent), so either the thread finds the completion
/// before it sleeps or the sender finds `parked` and writes.
struct Wake {
    fd: OwnedFd,
    /// Set by the ring's thread before it waits in the kernel, cleared by it after, and by
    /// the first sender that wakes it.
    parked: AtomicBool,
    /// A [`crate::Waker`] asked the wait to end ([`Driver::waker`]) with no completion of the
    /// ring's own: set before `parked` is swapped, read by the ring's thread after it set
    /// `parked`, so, both sequentially consistent, either the thread reads it before it sleeps
    /// or the waker finds `parked` and writes the eventfd.
    asked: AtomicBool,
}

impl crate::Wake for Wake {
    fn wake(&self) {
        self.asked.store(true, Ordering::SeqCst);
        wake_ring(self);
    }
}

/// Tells the ring's wait that work off the ring has sent its completion: a write of the
/// eventfd where the ring's thread is parked, nothing where it is running ([`Wake`]).
fn wake_ring(wake: &Wake) {
    if !wake.parked.swap(false, Ordering::SeqCst) {
        return;
    }
    let one = 1u64.to_ne_bytes();
    // We consumed the parked bit. No other writer will wake this wait if interrupted.
    let _ = crate::raw::write(wake.fd.as_fd(), &one);
}

pub struct Uring {
    start: Instant,
    /// The machine's boot, read once as the driver is made ([`crate::Driver::boot`]).
    boot: Result<crate::Boot, crate::NoBoot>,
    /// Shared with the work done off the ring, so handing it out is a count, not a copy.
    root: Arc<Path>,
    ring: Ring,
    table: Rc<Table>,
    /// Not freed while the kernel may still write into it (see `Drop`).
    provided: ManuallyDrop<Provided>,
    /// Each file opened, for reading and appending, and the name each is kept under.
    kept: Slab<Kept>,
    names: Map<FileName, Handle<Kept>, FixedState, Global>,
    /// Each file opened for reads into and writes from memory ([`Effect::ReadInto`],
    /// [`Effect::WriteFrom`]), by its name: the store's pool's packs, opened once and kept.
    positional: Map<FileName, Handle<Kept>, FixedState, Global>,
    /// Each [`Effect::ReadMany`] in flight, by its tag: its parts, each read by a request of
    /// its own on the ring (`ops::PART`), and how many of them are not in yet.
    batches: Map<Tag, Batch, FixedState, Global>,
    /// The table [`crate::threads::run`] is handed for the work done off the ring, which reads
    /// nothing into memory (this driver's reads are on the ring, `positional`'s): it stays
    /// empty, allocating nothing.
    descriptors: Arc<crate::descriptors::Descriptors>,
    /// Every request in flight or waiting, by the handle its `user_data` carries ([`data`]).
    /// Not freed while the kernel may still read or write what a request holds (see `Drop`).
    ops: ManuallyDrop<ops::Ops>,
    /// The names of whole-file writes and renames in flight, which the kernel reads; not freed
    /// while it may (see `Drop`).
    paths: ManuallyDrop<ops::Paths>,
    /// Requests for which the ring had no room.
    waiting: VecDeque<Id>,
    /// Requests on kept files whose open is in flight, in the order they were asked.
    on_open: Vec<Id>,
    /// Requests waiting for slots of the table for their opens, in the order they asked.
    slot_waiting: VecDeque<Id>,
    /// Reads of files no request keeps that hold a descriptor ([`files::LOADS`]), and those
    /// waiting for room among them, in the order they asked.
    loading: usize,
    load_waiting: VecDeque<Id>,
    /// Closes of slots in flight.
    closes: usize,
    /// Slots of the table requests on paths hold.
    slots_held: usize,
    /// Sends that went from the asker's pages (`IORING_OP_SEND_ZC`), ended.
    zero_copy_sends: u64,
    /// Completions to hand out at the next poll, in order.
    ready: Vec<Completion>,
    /// The request reading each watch's events, by the watch's tag.
    watches: Map<Tag, Id, FixedState, Global>,
    /// What each watch's read reads for. Not freed while the kernel may still write into a
    /// buffer of one (see `Drop`).
    watchings: ManuallyDrop<Slab<Watching>>,
    /// The request accepting each listen's connections, by the listen's tag.
    listens: Map<Tag, Id, FixedState, Global>,
    /// What each listen accepts on, by the handle in its accept's [`ops::Hot::of`].
    listeners: Slab<crate::net::Listener>,
    /// Each connect in flight, by the handle in its request's [`ops::Hot::of`]. Not freed while
    /// the kernel may still read an address of one (see `Drop`).
    connectings: ManuallyDrop<Slab<Connecting>>,
    spawns: Slab<Spawning>,
    /// Each spawn in flight by its tag, for a kill.
    spawning: Map<Tag, Handle<Spawning>, FixedState, Global>,
    conns: Slab<Connection>,
    /// By ticks since `start`; a wait of the ring ends at the next one due.
    timers: Wheel<Tag>,
    // dyn: the embedder's sandbox, called once per spawn, which makes a process anyway.
    confine: Option<Arc<dyn Confine>>,
    /// Where each sandboxed spawn's own directory is made: `root/.blaze-spawn` unless
    /// [`Uring::scratch`] says otherwise.
    spawn_dirs: PathBuf,
    /// Buffers of [`PIPE`] bytes, a watch's or a spawn's pipe's, kept from what ended for
    /// what starts next.
    buffers: Vec<Vec<u8>>,
    /// The tables of watches that ended, with their lists of flushes, for the next watch.
    trees: Vec<(crate::watch::Spare, Vec<Tag>)>,
    /// Watches whose start is out on the [`Walker`], by tag.
    starting: Map<Tag, Starting, FixedState, Global>,
    /// Effects that wait for a start ([`Uring::holds`]), in the order they were submitted:
    /// counted in flight, and submitted as a start is put in place.
    held: Vec<Effect>,
    /// Starts the walker told, to be put in place ([`Uring::put_in_place`]).
    started: Vec<Started>,
    /// Grows the walker told, to be merged ([`Uring::put_in_place`]).
    grown: Vec<Grown>,
    /// Grows sent and not yet merged: with `starting`, at most [`STARTS`].
    grows_out: usize,
    /// Watches waiting for room on the walker, in order of first request.
    ungrown: VecDeque<(Tag, Handle<Watching>)>,
    /// Made for the first inotify walk.
    walker: Option<Walker>,
    /// A test's hold on the walker, given it as it is made ([`crate::watch::Gate`]).
    #[cfg(test)]
    walk_gate: crate::watch::Gate,
    /// A test's: a walk of an inotify start runs on the ring's thread, as before 2026-11-14,
    /// for tests of what follows a start (a slot's reuse, a warm watch's allocations).
    #[cfg(test)]
    walks_here: bool,
    /// A test's planted bug: a Unix listen's connection put in the table with its peer
    /// unchecked, as every accept on the ring was until 2026-11-21 (flight.rs `admitted`).
    #[cfg(test)]
    peers_unchecked: bool,
    /// Made for the first [`Effect::Stamp`].
    stampers: Option<Stampers>,
    offload: Offload,
    /// What each read of `offload.wake` reads into, never read itself: one for the driver's life, so
    /// a wait allocates nothing, written by the kernel through the cell's pointer alone. Not
    /// freed while the kernel may still write into it (see `Drop`).
    wake_count: ManuallyDrop<Box<UnsafeCell<[u8; 8]>>>,

    /// The datagrams, the standard streams, the clock and randomness ([`crate::host`]), told
    /// as work off the ring is ([`HostSink`]).
    host: crate::host::Host,
    /// The file locks of [`Effect::Lock`], each taken as it is asked for.
    locks: crate::locks::Locks,
    in_flight: usize,
    /// Whether a [`crate::Waker`] was handed out ([`Driver::waker`]): a poll with nothing in
    /// flight then waits for its wake, to its deadline, rather than returning at once (which
    /// turned a caller's loop into a spin).
    waker_given: Cell<bool>,
}

// SAFETY: what is not `Send` in the driver is the raw pointers into the ring's mappings and
// the provided buffers, which it maps and unmaps itself, and the `Rc`s and `RefCell`s of its
// ring's file and table, every clone of which is held inside this driver, so they all move
// together. None is tied to the thread that made it: the ring is set up without
// `IORING_SETUP_SINGLE_ISSUER` (see `Ring::new`), the kernel's SQPOLL thread submits, and
// every `io_uring_enter` and `io_uring_register` names the ring's file, which any thread may.
// The driver is used from one thread at a time (`&mut self`; bstd drives it under its world's
// `Lock`), and that lock's hand-over orders the plain reads and writes of the ring's local
// counters between threads.
unsafe impl Send for Uring {}

/// Where the host's effects are told: the channel of the work off the ring, and its wake.
struct HostSink {
    done: crate::chan::Sender<Completion>,
    wake: Arc<Wake>,
}

impl crate::host::Sink for HostSink {
    fn tell(&self, completion: Completion) {
        // A driver dropped meanwhile takes nothing; the descriptor is kept open by `wake`.
        if self.done.send(completion).is_ok() {
            wake_ring(&self.wake);
        }
    }
}

/// A temporary's number, counted from the top half so that it never meets one of
/// [`crate::fs::temporary_next_to`]'s, which count from 0.
static TEMPORARY: AtomicU64 = AtomicU64::new(1 << 63);

impl Uring {
    /// A driver whose files are under `root`, or why this kernel has no ring for it.
    pub fn new(root: impl Into<PathBuf>) -> io::Result<Uring> {
        let ring = Ring::new(ENTRIES, COMPLETIONS)?;
        let offload = Offload::new()?;
        let table = Table::new(&ring.fd)?;
        fn slab<T>(max: u32) -> io::Result<Slab<T>> {
            Slab::new(max, MemTag::Io).map_err(io::Error::other)
        }
        let kept = slab(KEPT)?;
        let ops = ops::Ops::new(PENDING).map_err(io::Error::other)?;
        let paths = ops::Paths::new().map_err(io::Error::other)?;
        let watchings = slab(WATCHES)?;
        let listeners = slab(LISTENS)?;
        let connectings = slab(CONNS)?;
        let spawns = slab(SPAWNS)?;
        let conns = slab(CONNS)?;
        let timers = Wheel::try_new(wheel::MAX_TIMERS).map_err(io::Error::other)?;
        // Register buffers last. Until then, every partial allocation drops normally.
        let provided = Provided::new(ring.fd.as_raw_fd())?;
        let root: Arc<Path> = Arc::from(root.into());
        let spawn_dirs = root.join(".blaze-spawn"); // alloc: setup, once per driver.
        Ok(Uring {
            start: Instant::now(),
            boot: crate::boot::system(),
            root,
            ring,
            table,
            provided: ManuallyDrop::new(provided),
            kept,
            names: Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None }),
            positional: Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None }),
            batches: Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None }),
            // alloc: setup, once per driver: an empty table, which nothing reads through.
            descriptors: Arc::new(crate::descriptors::Descriptors::new()),
            ops: ManuallyDrop::new(ops),
            paths: ManuallyDrop::new(paths),
            // alloc: setup, once per driver: room for as many as the ring holds.
            waiting: VecDeque::with_capacity(ENTRIES.to_usize()),
            // alloc: setup, once per driver: room for as many as the ring holds, grown only
            // past that.
            on_open: Vec::with_capacity(ENTRIES.to_usize()),
            slot_waiting: VecDeque::with_capacity(ENTRIES.to_usize()), // alloc: setup, as above.
            loading: 0,
            load_waiting: VecDeque::with_capacity(ENTRIES.to_usize()), // alloc: setup, as above.
            closes: 0,
            slots_held: 0,
            zero_copy_sends: 0,
            ready: Vec::new(), // alloc: empty, nothing allocated; reused after.
            watches: Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None }),
            watchings: ManuallyDrop::new(watchings),
            listens: Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None }),
            listeners,
            connectings: ManuallyDrop::new(connectings),
            spawns,
            spawning: Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None }),
            conns,
            timers,
            confine: None,
            spawn_dirs,
            buffers: Vec::with_capacity(SPARES), // alloc: setup, once per driver.
            trees: Vec::with_capacity(SPARES),   // alloc: setup, once per driver.
            starting: Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: Some(STARTS) }),
            held: Vec::new_in(Global),
            started: Vec::with_capacity_in(STARTS, Global),
            grown: Vec::with_capacity_in(STARTS, Global),
            grows_out: 0,
            ungrown: VecDeque::with_capacity(STARTS),
            walker: None,
            #[cfg(test)]
            walk_gate: None,
            #[cfg(test)]
            walks_here: false,
            #[cfg(test)]
            peers_unchecked: false,
            stampers: None,
            host: crate::host::Host::new(Arc::new(HostSink {
                // clone: setup, a channel's handle and a count of the wake, for the host.
                done: offload.sender.clone(),
                wake: Arc::clone(&offload.wake),
            })), // alloc: setup, once per driver.
            offload,
            wake_count: ManuallyDrop::new(Box::new(UnsafeCell::new([0; 8]))), // alloc: setup.
            locks: crate::locks::Locks::new(),
            in_flight: 0,
            waker_given: Cell::new(false),
        })
    }

    /// The driver, making the sandbox of each spawn whose [`crate::Sandbox`] is on with
    /// `confine`.
    // dyn: the embedder's sandbox, set once.
    pub fn confined(mut self, confine: Arc<dyn Confine>) -> Uring {
        self.confine = Some(confine);
        self
    }

    /// The driver, making each sandboxed spawn's own directory under `dir`, made here.
    pub fn scratch(mut self, dir: impl Into<PathBuf>) -> io::Result<Uring> {
        let dir = dir.into();
        std::fs::create_dir_all(&dir)?;
        self.spawn_dirs = dir;
        Ok(self)
    }

    /// Every timer due, fired in the order they were due.
    fn fire_timers(&mut self) {
        let ready = &mut self.ready;
        self.timers.advance(wheel::ticks(self.start.elapsed()), |_, tag| {
            ready.push(Completion { tag, done: Done::Fired });
        });
    }

    /// Forgets the descriptor kept for `name`: the name now is another file.
    fn forget(&mut self, name: &FileName) {
        self.descriptors.forget(name);
        forget(&mut self.names, &mut self.kept, name);
        forget(&mut self.positional, &mut self.kept, name);
    }

    /// The file kept under `name` for what a request `wants`, its open through the ring
    /// started where none is: an append's makes it if missing, with its directories; a
    /// sync opens it read-only, and makes it only where its open finds it missing.
    /// Requests on it wait for the open ([`Uring::prepared`]); where the driver's half of the
    /// table is full, the files kept are let go (each request in flight holds its own until
    /// it ends) to make room.
    fn file(&mut self, name: &FileName, wants: Wants) -> io::Result<Handle<Kept>> {
        let make = matches!(wants, Wants::Append | Wants::Flush);
        if let Some(&file) = self.names.get(name) {
            let kept = self.kept.get_mut(file).ok_or_else(|| io::Error::other("stale named file"))?;
            // `Kept::read_only`'s invariant: a write never goes through a read-only file.
            if !(wants == Wants::Append && kept.read_only) {
                kept.make |= make && !kept.open;
                return Ok(file);
            }
            forget(&mut self.names, &mut self.kept, name);
        }
        let fixed = Fixed::unopened(&self.table);
        // Held by its open until it ends.
        let file = self.kept.try_insert(Kept {
            fixed,
            users: 1,
            named: true,
            open: false,
            make,
            positional: false,
            direct: false,
            read_only: wants != Wants::Append,
        }).map_err(io::Error::other)?;
        // clone: the name once per file opened, as the key it is kept under.
        self.names.insert(name.clone(), file);
        if let Err(error) = self.open(file, name, make) {
            self.names.remove(name);
            self.kept.remove(file);
            return Err(error);
        }
        Ok(file)
    }

    /// The file kept under `name` for reads into and writes from memory at offsets, around the
    /// page cache where `direct`, for a request that `writes` or only reads; its open through
    /// the ring started where none is, where the one kept goes through the cache the other way,
    /// or where it was kept read-only and this request writes (that one is let go once its
    /// requests end). Kept by a read, it is opened read-only (`Kept::read_only`). Never made: a
    /// missing file fails every request waiting for it, naming it.
    fn positional_file(
        &mut self,
        name: &FileName,
        direct: bool,
        writes: bool,
    ) -> io::Result<Handle<Kept>> {
        if let Some(&file) = self.positional.get(name) {
            // `Kept::read_only`'s invariant: a write never goes through a read-only file.
            let kept = self.kept.get(file);
            if kept.is_some_and(|it| it.direct == direct && !(writes && it.read_only)) {
                return Ok(file);
            }
            forget(&mut self.positional, &mut self.kept, name);
        }
        let fixed = Fixed::unopened(&self.table);
        // Held by its open until it ends.
        let file = self.kept.try_insert(Kept {
            fixed,
            users: 1,
            named: true,
            open: false,
            make: false,
            positional: true,
            direct,
            read_only: !writes,
        }).map_err(io::Error::other)?;
        // clone: the name once per file opened, as the key it is kept under.
        self.positional.insert(name.clone(), file);
        if let Err(error) = self.open(file, name, false) {
            self.positional.remove(name);
            self.kept.remove(file);
            return Err(error);
        }
        Ok(file)
    }

    /// Starts [`Effect::ReadInto`] (`kind` [`Kind::ReadInto`]) or [`Effect::WriteFrom`] `tag`
    /// of `span` at `at` of `name`, on its kept positional file: the kernel reads into or
    /// writes from the span's address, with no copy and no buffer of the driver's. Refused before
    /// anything is asked where the span is not one of a registered region's, or, around the page
    /// cache, is not whole blocks.
    fn on_memory(
        &mut self,
        tag: Tag,
        kind: Kind,
        name: &FileName,
        at: u64,
        span: &crate::Span,
        cache: crate::Cache,
        idle: bool,
        part: Option<u32>,
    ) -> io::Result<()> {
        let what = if kind == Kind::ReadInto {
            match part {
                None => "a read into memory of",
                Some(_) => "a batched read into memory of",
            }
        } else {
            "a write from memory to"
        };
        let span = crate::spans::resolve(span, name, at, cache, what)
            // alloc: an error path.
            .map_err(|why| io::Error::other(why.0))?;
        let addr = span.addr();
        let len = u32::try_from(span.len()).map_err(|_| {
            // alloc: an error path.
            io::Error::other(format!(
                "{what} {name}: a span of {} bytes, past the u32 length one io_uring op carries",
                span.len()
            ))
        })?;
        let direct = cache == crate::Cache::Bypassed;
        let file = self.positional_file(name, direct, kind == Kind::WriteFrom)?;
        let file = self.hold(file)?;
        let mut hot = Hot::new(tag, kind, file.to_bits());
        if direct {
            hot.flags |= ops::DIRECT;
        }
        if idle {
            hot.flags |= ops::IDLE;
        }
        if part.is_some() {
            hot.flags |= ops::PART;
        }
        let index = part.unwrap_or(0);
        let [a, b, c, d, e, f, g, h] = addr.to_le_bytes();
        let lo = u32::from_le_bytes([a, b, c, d]);
        let hi = u32::from_le_bytes([e, f, g, h]);
        let cold = Cold { at, names: [lo, hi, len, index, 0], ..Cold::EMPTY };
        self.start(hot, ops::NO_BYTES, cold);
        Ok(())
    }

    /// Starts [`Effect::ReadMany`] `tag`: each part a [`Kind::ReadInto`] of its own on its
    /// file's kept positional descriptor, all written to the ring before the next submit, so
    /// the batch is one `io_uring_enter` where the ring has room. A part refused before it is
    /// asked (its span, its file's open) fails alone, at once; the batch is told when its last
    /// part is in ([`Uring::read_part_ended`]).
    fn read_many(
        &mut self,
        tag: Tag,
        parts: Vec<crate::ReadPart>,
        cache: crate::Cache,
        idle: bool,
    ) -> io::Result<()> {
        let count = u32::try_from(parts.len()).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidInput, "more than u32::MAX batched reads")
        })?;
        if count == 0 {
            self.ready.push(Completion { tag, done: Done::ReadMany(parts) });
            return Ok(());
        }
        if self.batches.contains_key(&tag) {
            // alloc: an error path.
            return Err(io::Error::other(format!("a batched read is in flight as {tag:?} already")));
        }
        // alloc: a slot of the table of batches, grown once to the most at once.
        self.batches.insert(tag, Batch { left: parts.len(), parts });
        for index32 in 0..count {
            let (file, at, into) = {
                let part = self.batches.get(&tag).and_then(|batch| batch.parts.get(index32.to_usize()))
                    .ok_or_else(|| io::Error::other("missing batched read part"))?;
                (part.file.clone(), part.at, part.into) // clone: a refcount
            };
            if let Err(error) =
                self.on_memory(tag, Kind::ReadInto, &file, at, &into, cache, idle, Some(index32))
            {
                // alloc: an error path.
                let why = IoError(format!("{file} at {at} ({} bytes): {error}", into.len));
                self.read_part_ended(tag, index32, Done::Failed(why));
            }
        }
        Ok(())
    }

    /// The part `index` of the batch `tag` ended as `done`; the batch is told once its last
    /// part has.
    pub(super) fn read_part_ended(&mut self, tag: Tag, index: u32, done: Done) {
        let Some(batch) = self.batches.get_mut(&tag) else { return };
        let Some(part) = batch.parts.get_mut(index.to_usize()) else { return };
        let Some(left) = batch.left.checked_sub(1) else { return };
        part.got = if let Done::ReadInto { len } = done {
            crate::Got::Read(len)
        } else if let Done::Failed(why) = done {
            if why.0.starts_with(part.file.as_str()) {
                crate::Got::Failed(why)
            } else {
                crate::Got::Failed(IoError(format!(
                    "{} at {} ({} bytes): {}",
                    part.file, part.at, part.into.len, why.0
                )))
            }
        } else {
            crate::Got::Failed(IoError(format!("invalid batched read result: {done:?}")))
        };
        batch.left = left;
        if batch.left == 0 {
            let Some(batch) = self.batches.remove(&tag) else { return };
            self.ready.push(Completion { tag, done: Done::ReadMany(batch.parts) });
        }
    }

    /// A kept file's sync, done: [`Done::Synced`], unless the file kept under its name has no
    /// name left, removed by another process while the driver kept it open (`blaze clean`, an
    /// `rm` of blaze's state). What was appended to it is then in no file: an error naming the
    /// path, never a sync that passes for one of the file at the name. The name is let go, so
    /// the next request on it opens what is there now.
    fn synced(&mut self, file: Handle<Kept>) -> Done {
        let Some(kept) = self.kept.get(file) else { return Done::Synced };
        if !kept.named {
            return Done::Synced;
        }
        let links = links_of(kept.fixed.fd());
        if matches!(links, Ok(1..)) {
            return Done::Synced;
        }
        // clone: an error path, the name it is about.
        let Some(name) =
            self.names.iter().find(|(_, it)| **it == file).map(|(name, _)| name.clone())
        else {
            return Done::Synced;
        };
        let path = under(&self.root, &name, |path| path.display().to_string());
        self.forget(&name);
        // alloc: an error.
        Done::Failed(IoError(match links {
            Ok(_) => format!(
                "{path}: removed while blaze kept it open, so what was written to it since it was opened is in no file"
            ),
            Err(error) => format!("{path}: looking at the file kept open after its sync: {error}"),
        }))
    }

    /// `file` held by one more request, until [`unkeep`].
    fn hold(&mut self, file: Handle<Kept>) -> io::Result<Handle<Kept>> {
        let kept = self.kept.get_mut(file).ok_or_else(|| io::Error::other("stale file handle"))?;
        kept.users = kept.users.checked_add(1).ok_or_else(|| io::Error::other("too many file users"))?;
        Ok(file)
    }

    /// A buffer of [`PIPE`] bytes, kept from one that ended where there is one.
    fn buffer(&mut self) -> Vec<u8> {
        // alloc: a pipe's or a watch's buffer, where none that ended is kept for it.
        self.buffers.pop().unwrap_or_else(|| vec![0; PIPE])
    }

    /// `buffer` kept for the next that needs one, where there is room.
    fn give_back(&mut self, buffer: Vec<u8>) {
        if self.buffers.len() < SPARES && buffer.len() == PIPE {
            self.buffers.push(buffer);
        }
    }

    /// `effect` done by [`crate::threads::run`] on a thread of its own, its completion taken
    /// in at a poll once the thread wakes the ring.
    fn off_ring(&mut self, effect: Effect) -> io::Result<()> {
        let tag = effect.tag();
        let descriptors = Arc::clone(&self.descriptors); // clone: a count, for the thread.
        self.off_ring_with(tag, move |root| {
            // What the thread waits in is said by file (every-wait-says-what): a write-back
            // of 162 MB is a second of this thread, and was in no span.
            let (op, file) = if let Effect::WriteBack { file, .. } = &effect {
                ("write back", file.as_str())
            } else if let Effect::Prewarm { file, .. } = &effect {
                ("prewarm", file.as_str())
            } else if let Effect::CopyData { from, .. } = &effect {
                ("copy the data of", from.as_str())
            } else if let Effect::List { dir, .. } = &effect {
                ("list", dir.name().map_or(".", crate::FileName::as_str))
            } else if let Effect::Private { dir, .. } = &effect {
                ("make private", dir.as_str())
            } else if let Effect::Allocate { file, .. } = &effect {
                ("allocate", file.as_str())
            } else if let Effect::Discard { file, .. } = &effect {
                ("discard", file.as_str())
            } else if let Effect::ReadAdvise { file, .. } = &effect {
                ("read advise", file.as_str())
            } else if let Effect::Swap { a, .. } = &effect {
                ("swap", a.as_str())
            } else if let Effect::WriteMany { file, .. } = &effect {
                ("write many", file.as_str())
            } else {
                ("carry out", "")
            };
            // alloc: clone: the file's name for the span, once a call off the ring
            let file = file.to_owned();
            crate::lock::io_wait(op, &file, move || crate::threads::run(root, &descriptors, effect))
        })
    }

    /// `work`, given the root, done on a thread of its own for the effect `tag`, as
    /// [`Uring::off_ring`] does an effect.
    fn off_ring_with(
        &mut self,
        tag: Tag,
        work: impl FnOnce(&Path) -> io::Result<Done> + Send + 'static,
    ) -> io::Result<()> {
        let root = Arc::clone(&self.root);
        // clone: a channel's handle, for the thread to answer on.
        let sender = self.offload.sender.clone();
        let wake = Arc::clone(&self.offload.wake);
        std::thread::Builder::new().name("blaze-uring-off".into()).spawn(move || {
            // alloc: the error of work that failed.
            let done = work(&root).unwrap_or_else(|error| Done::Failed(IoError(error.to_string())));
            // A driver dropped meanwhile takes nothing.
            // The descriptor is kept open by this thread's `Arc`.
            if sender.send(Completion { tag, done }).is_ok() {
                wake_ring(&wake);
            }
        })?;
        self.offloaded(tag);
        Ok(())
    }

    /// Starts the listing of [`Effect::Entries`] `tag` of `dir` on a stamper, the
    /// [`Stampers`] made for the first sweep or listing. Fails here only where the stamper it
    /// goes to cannot start.
    fn list(&mut self, tag: Tag, dir: crate::DirName) -> io::Result<()> {
        let list = List {
            tag,
            root: Arc::clone(&self.root),
            dir,
            // clone: a channel's handle, one per listing.
            sender: self.offload.sender.clone(),
            wake: Arc::clone(&self.offload.wake),
        };
        self.stampers.get_or_insert_with(Stampers::new).list(list)?;
        self.offloaded(tag);
        Ok(())
    }

    /// Starts the sweep of [`Effect::Stamp`] `tag` over `names` on the [`Stampers`], made for
    /// the first sweep or listing. Fails here only where a stamper it needs cannot start;
    /// where the root cannot be opened, its completion says so.
    fn sweep(&mut self, tag: Tag, names: Arc<Names>) -> io::Result<()> {
        // alloc: one per sweep, shared by the stampers.
        let job = Arc::new(Job::new(tag, Arc::clone(&self.root), names, &self.offload));
        self.stampers.get_or_insert_with(Stampers::new).start(job)?;
        self.offloaded(tag);
        Ok(())
    }

    /// Puts the read of the wake's eventfd in flight unless it is: asked before every wait in
    /// the kernel, so a write of [`wake_ring`] (a [`crate::Waker`]'s, or a thread's off the
    /// ring) completes it and ends the wait. Before, it was asked only while work off the ring
    /// was out ([`Uring::offloaded`]), and a waker's write with none out ended nothing: the
    /// thread slept to its next deadline, and the turn it was woken for waited with it. Its
    /// completion is nobody's ([`Kind::Wake`] ends with no effect's completion); the eventfd's
    /// count is level, so a write made before the read is asked completes it as it is asked.
    fn read_wakes(&mut self) {
        if self.offload.reading.is_none() {
            let id = self.start(Hot::new(NOBODYS, Kind::Wake, 0), ops::NO_BYTES, Cold::EMPTY);
            self.offload.reading = Some(id);
        }
    }

    /// The completions the threads off the ring have sent, and the starts the walker is done
    /// with (put in place by [`Uring::put_in_place`]).
    fn take_offloaded(&mut self) {
        while let Ok(completion) = self.offload.receiver.try_recv() {
            self.offload.out -= 1;
            self.ready.push(completion);
        }
        if let Some(walker) = &self.walker {
            while let Ok(walked) = walker.done.try_recv() {
                self.offload.out -= 1;
                match walked {
                    Walked::Started(started) => self.started.push(started),
                    Walked::Grown(grown) => self.grown.push(grown),
                }
            }
        }
    }

    /// Whether `effect` waits for a watch's start: a look at the disk at or under the directory
    /// of a watch whose walk is out, or a flush of such a watch.
    ///
    /// The invariant: a look under a watched directory asked after its watch is answered only
    /// once the watch is in place, so a change made after the look was answered is heard
    /// (what a watcher's start relies on: blaze-vfs's `Watcher::start` sweeps its stamps right
    /// after its journal, and a watch is confirmed by a stat asked after it). A flush of it
    /// waits too, so it is answered by the watch it asked of. Tested by
    /// `a_look_under_a_starting_watch_waits_for_its_walk`, whose control holds nothing.
    fn holds(&self, effect: &Effect) -> bool {
        if self.starting.is_empty() {
            return false;
        }
        if let Effect::Flush { watch, .. } = effect {
            #[cfg(test)]
            if crate::watch::HOLDS_NOTHING.get() {
                return false;
            }
            return self.starting.contains_key(watch);
        }
        crate::watch::looks_under(effect, |name| {
            self.starting.values().any(|it| crate::watch::is_under(name, it.dir.as_str()))
        })
    }

    /// Merge completed grows, then put each finished start in place (its read in flight, a
    /// journal's first batch told), end it if unwatched meanwhile, or report its failure. What was
    /// held for a start goes, in the order it was asked; what waits for a start still out is
    /// held again.
    fn put_in_place(&mut self) {
        if !self.grown.is_empty() {
            let mut grown = core::mem::take(&mut self.grown);
            for it in grown.drain(..) {
                self.merge(it);
            }
            self.grown = grown;
        }
        if self.started.is_empty() {
            return;
        }
        let mut started = core::mem::take(&mut self.started);
        for Started { tag, tree } in started.drain(..) {
            let Some(mut start) = self.starting.remove(&tag) else {
                self.ready.push(Completion {
                    tag,
                    done: Done::Failed(IoError(format!("unexpected watch start for {tag:?}"))),
                });
                continue;
            };
            self.drain_ungrown();
            match tree {
                Ok(tree) if start.stop => {
                    let spare = tree.end();
                    if self.trees.len() < SPARES {
                        start.flushes.clear();
                        self.trees.push((spare, start.flushes));
                    }
                    self.ready.push(Completion { tag, done: Done::Unwatched });
                }
                Ok(tree) => self.in_place(tag, tree, start),
                Err(error) => {
                    let why = IoError(format!("watching {}: {error}", start.dir));
                    self.ready.push(Completion { tag, done: Done::Failed(why) });
                }
            }
        }
        self.started = started;
        if self.held.is_empty() {
            return;
        }
        let mut held = core::mem::take(&mut self.held);
        // Counted in flight as they were held; `submit` counts each again.
        self.in_flight = self.in_flight.saturating_sub(held.len());
        self.submit(&mut held);
        if self.held.is_empty() {
            self.held = held;
        }
    }

    /// An effect that fails as it is submitted, with no request of its own to end.
    fn refuse(&mut self, tag: Tag, why: String) {
        self.in_flight += 1;
        self.ready.push(Completion { tag, done: Done::Failed(IoError(why)) });
    }

    /// A request of `spawn` ended; once all have, it completes.
    fn part_ended(&mut self, spawn: Handle<Spawning>) {
        let Some(it) = self.spawns.get_mut(spawn) else { return };
        let Some(parts) = it.parts.checked_sub(1) else { return };
        it.parts = parts;
        if it.parts == 0 {
            let Some(it) = self.spawns.remove(spawn) else { return };
            if self.spawning.get(&it.tag) == Some(&spawn) {
                self.spawning.remove(&it.tag);
            }
            let tag = it.tag;
            self.ready.push(Completion { tag, done: it.end() });
        }
    }

    /// `spawn` completes failed, saying `why`; its process is killed so that it ends.
    fn spoil(&mut self, spawn: Handle<Spawning>, why: String) {
        let Some(spawn) = self.spawns.get_mut(spawn) else { return };
        spawn.failed.get_or_insert(why);
        if !spawn.exited {
            _ = kill(spawn.pidfd.as_raw_fd());
        }
    }

    fn kill(&mut self, tag: Tag) {
        let Some(&handle) = self.spawning.get(&tag) else { return };
        let Some(spawn) = self.spawns.get(handle) else { return };
        if spawn.exited {
            return;
        }
        if let Err(error) = kill(spawn.pidfd.as_raw_fd()) {
            self.spoil(handle, format!("killing it: {error}")); // alloc: an error.
        }
    }

    /// `conn`, used by one more request until [`Uring::release`] says it ended, and whether it
    /// is TCP's; `None` for one that names nothing or is hung up, which nothing more uses.
    fn use_conn(&mut self, conn: Conn) -> Option<bool> {
        let connection = self.conns.get_mut(conn_of(conn)).filter(|it| !it.hung)?;
        connection.users = connection.users.checked_add(1)?;
        Some(connection.tcp)
    }

    fn release(&mut self, conn: Conn) {
        let Some(connection) = self.conns.get_mut(conn_of(conn)) else { return };
        let Some(users) = connection.users.checked_sub(1) else { return };
        connection.users = users;
        if connection.hung && connection.users == 0 {
            self.conns.remove(conn_of(conn));
        }
    }

    /// A receive of at most `most` bytes on `conn`, appended to `into`: from what its receive
    /// took, in order, once there is any.
    fn recv(&mut self, conn: Conn, tag: Tag, most: usize, into: Vec<u8>) {
        let Some(connection) = self.conns.get_mut(conn_of(conn)).filter(|it| !it.hung) else {
            self.ready.push(Completion { tag, done: Done::unread(into, gone(conn)) });
            return;
        };
        connection.recvs.push_back((tag, most, into));
        self.deliver(conn);
    }
}

/// SIGKILL to the process of `pidfd`; one that has exited already is left as it is.
fn kill(pidfd: RawFd) -> io::Result<()> {
    let signal = u32::try_from(blaze_sys::posix::signal::SIGKILL).map_err(io::Error::other)?;
    match linux::pidfd_send_signal(Fd::new(pidfd), signal) {
        Ok(()) | Err(Errno::Srch) => Ok(()),
        Err(errno) => Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
    }
}

fn gone(conn: Conn) -> io::Error {
    io::Error::new(
        io::ErrorKind::NotConnected,
        format!("{conn:?}: no such connection (never made, or hung up)"), // alloc: an error.
    )
}

/// Answers the flushes of the watch `watch`, whose read has completed and is not yet asked
/// again, so nothing else reads its descriptor: what is still queued on it is told first. While
/// a grow of the watch is out or directories wait for one ([`crate::watch::Tree::pending`]),
/// what it will find came before the flushes, so they wait for its merge ([`Uring::merge`]).
fn flushed<A: core::alloc::Allocator + std::alloc::AllocatorNightly, B: core::alloc::Allocator>(
    ready: &mut Vec<Completion, B>,
    watch: Tag,
    tree: &mut crate::watch::Tree,
    buffer: &mut [u8],
    flushes: &mut Vec<Tag, A>,
    journal: Option<&FileName>,
) {
    if flushes.is_empty() || tree.pending() {
        return;
    }
    let drained =
        tree.drain(buffer, |done| ready.push(Completion { tag: watch, done: told(journal, done) }));
    // The drain heard directories made: answered once they are grown.
    if drained.is_ok() && tree.pending() {
        return;
    }
    for tag in flushes.drain(..) {
        let done = match &drained {
            Ok(()) => Done::Flushed,
            // alloc: an error path.
            Err(error) => Done::Failed(IoError(format!("flushing the watch: {error}"))),
        };
        ready.push(Completion { tag, done });
    }
}

/// What a watch's read says, as its effect tells it: for a journal, as the batch of a journal
/// on a system that keeps none.
fn told(journal: Option<&FileName>, done: Done) -> Done {
    match journal {
        Some(dir) => crate::journal::live(dir, done),
        None => done,
    }
}

/// Fails the flushes of a watch that ended first.
fn unflushed(ready: &mut Vec<Completion>, flushes: &mut Vec<Tag>) {
    for tag in flushes.drain(..) {
        let why = IoError("the watch ended before the flush".into());
        ready.push(Completion { tag, done: Done::Failed(why) });
    }
}

/// Forgets the descriptor kept for `name`: the name now is another file. It is closed once no
/// request in flight holds it.
fn forget(
    names: &mut Map<FileName, Handle<Kept>, FixedState, Global>,
    kept: &mut Slab<Kept>,
    name: &FileName,
) {
    let Some(file) = names.remove(name) else { return };
    let Some(it) = kept.get_mut(file) else { return };
    it.named = false;
    if it.users == 0 {
        kept.remove(file);
    }
}

/// A request that held `file` ended.
fn unkeep(kept: &mut Slab<Kept>, file: Handle<Kept>) {
    let Some(it) = kept.get_mut(file) else { return };
    let Some(users) = it.users.checked_sub(1) else { return };
    it.users = users;
    if it.users == 0 && !it.named {
        kept.remove(file);
    }
}

/// `f` of `name` under `root`, joined in the thread's scratch path.
fn under<R>(root: &Path, name: &FileName, f: impl FnOnce(&Path) -> R) -> R {
    scratch::with_path(|path| {
        path.push(root);
        path.push(name.as_str());
        f(path)
    })
}

/// `f` of `path` NUL-terminated, in the thread's scratch bytes.
fn with_c<R>(path: &Path, f: impl FnOnce(&CStr) -> io::Result<R>) -> io::Result<R> {
    scratch::with_bytes(|bytes| {
        bytes.extend_from_slice(path.as_os_str().as_bytes());
        bytes.push(0);
        let c = CStr::from_bytes_with_nul(bytes)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?;
        f(c)
    })
}

/// The directory `dir`, opened on a stamper's thread for calls relative to it.
fn open_dir(dir: &Path) -> io::Result<OwnedFd> {
    with_c(dir, crate::raw::open_dir)
}

/// How many names the file open as `fd` has: 0 once it was removed.
fn links_of(fd: RawFd) -> io::Result<u64> {
    let stat = blaze_sys::linux::task::fstat(blaze_sys::Fd::new(fd))
        .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
    Ok(u64::from(stat.st_nlink))
}

/// Reserve exactly the requested read size, as the ring reads up to the spare capacity.
fn read_buffer(len: usize) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    // alloc: the read's result, handed to its asker.
    bytes.try_reserve_exact(len).map_err(io::Error::other)?;
    Ok(bytes)
}

fn whole_file_buffer(fd: RawFd) -> io::Result<Vec<u8>> {
    let stat = blaze_sys::linux::task::fstat(blaze_sys::Fd::new(fd))
        .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
    let len = usize::try_from(stat.st_size).map_err(|_| {
        io::Error::new(io::ErrorKind::InvalidData, "file size outside the addressable range")
    })?;
    read_buffer(len)
}

/// A socket made for a connect, the connect's options set on it before it connects
/// ([`crate::sockopt::for_stream`]), in the driver's half of the table. A listen's are set by
/// `crate::net::listen` before its bind; the ring accepts straight into its table, and each
/// connection keeps the listen's options as Linux copies them (sockopt's test
/// `an_accepted_connection_carries_the_listen_s_options`).
fn connect_socket(table: &Rc<Table>, domain: core::ffi::c_int, options: &crate::sockopt::Tcp) -> io::Result<Fixed> {
    let fd = crate::net::stream_socket(domain)?;
    crate::sockopt::for_stream(fd.as_raw_fd(), domain, options, crate::sockopt::Side::Connect)?;
    table.install(fd)
}

impl Uring {
    /// [`Driver::now`]'s clock as a value read with no `&self` (`Kqueue::clock`'s doc).
    pub fn clock(&self) -> crate::wait::Monotonic {
        crate::wait::Monotonic::since(self.start)
    }
}

impl Driver for Uring {
    fn submit(&mut self, effects: &mut Vec<Effect>) {
        // The one now of every timer in this submit: each one's `after` counts from when it was
        // asked, which is this call, so timers asked together fire in the order of their
        // `after`s whatever the thread is kept from running between two of them. With a clock
        // read per timer, a preemption longer than the gap between two `after`s orders them by
        // when each was read instead (`more_than_the_ring_holds` fired 2, 0, 1 under a load of
        // about 55 on 2026-11-14).
        let now = wheel::ticks(self.start.elapsed());
        for effect in effects.drain(..) {
            if self.holds(&effect) {
                self.in_flight += 1;
                self.held.push(effect);
                continue;
            }
            let tag = effect.tag();
            if let Effect::Unwatch { .. } = &effect {
                match self.watches.get(&tag).copied() {
                    Some(id) => self.stop(id),
                    None => match self.starting.get_mut(&tag) {
                        // Ended once its walk is done: the walker holds its tables till then.
                        Some(starting) => starting.stop = true,
                        None => self.refuse(tag, format!("nothing is watched as {tag:?}")),
                    },
                }
                continue;
            } else if let Effect::Unlisten { .. } = &effect {
                match self.listens.get(&tag).copied() {
                    Some(id) => self.stop(id),
                    None => self.refuse(tag, format!("nothing is listened on as {tag:?}")), // alloc: an error.
                }
                continue;
            } else if let Effect::Kill { .. } = &effect {
                self.kill(tag);
                continue;
            }
            // The host's, told as work off the ring is: the ring reads its wake until the
            // completion is in.
            if crate::host::Host::takes(&effect) {
                self.in_flight += 1;
                self.offloaded(tag);
                self.host.submit(effect);
                continue;
            }
            self.in_flight += 1;
            let started = match effect {
                Effect::Write { file, bytes, .. } => {
                    self.write(tag, file, bytes, 0).map(|()| None)
                }
                Effect::WriteUnsynced { file, bytes, .. } => {
                    self.write(tag, file, bytes, ops::UNSYNCED).map(|()| None)
                }
                Effect::Clone { from, to, .. } => {
                    self.copy(tag, Kind::Clone, &from, &to).map(|()| None)
                }
                Effect::Link { from, to, .. } => {
                    self.copy(tag, Kind::Link, &from, &to).map(|()| None)
                }
                Effect::Stat { file, .. } => self.look(tag, Kind::Stat, true, &file).map(|()| None),
                Effect::Lstat { file, .. } => {
                    self.look(tag, Kind::Stat, false, &file).map(|()| None)
                }
                // On a thread of its own (`sync_file_range`, waited for there): the ring's
                // submitter never waits for a device, and the asker waits for nothing.
                back @ Effect::WriteBack { .. } => self.off_ring(back).map(|()| None),
                // `mincore` of a mapping and a read-ahead call a run: on a thread of its own,
                // as a write-back is.
                warm @ Effect::Prewarm { .. } => self.off_ring(warm).map(|()| None),
                // `lseek` and `copy_file_range` an extent: on a thread of its own, as the
                // `FICLONE` of a clone is (`uring/files.rs`), since a copy of tens of MB of
                // data is milliseconds the submitter must not wait in.
                copy @ Effect::CopyData { .. } => self.off_ring(copy).map(|()| None),
                // A directory's `fsync`, waited for on a thread of its own as a list is.
                names @ Effect::SyncDir { .. } => self.off_ring(names).map(|()| None),
                list @ Effect::List { .. } => self.off_ring(list).map(|()| None),
                // The folders above the root: rare reads, on a thread of their own as a list.
                above @ (Effect::Ancestors { .. } | Effect::Above { .. }) => self.off_ring(above).map(|()| None),
                private @ Effect::Private { .. } => self.off_ring(private).map(|()| None),
                Effect::WriteAt { file, at, bytes, .. } => {
                    self.write_at(tag, &file, at, bytes).map(|()| None)
                }
                Effect::Rename { from, to, .. } => self.rename(tag, &from, &to, 0).map(|()| None),
                Effect::RenameUnsynced { from, to, .. } => {
                    self.rename(tag, &from, &to, ops::UNSYNCED).map(|()| None)
                }
                Effect::Mode { file, mode, .. } => {
                    under(&self.root, &file, |path| crate::fs::set_mode(path, mode))
                        .map(|()| Some(Done::Moded))
                }
                // An open, an `fstat` and an `fchmod`, here as a mode is set.
                Effect::Seal { file, mode, .. } => {
                    under(&self.root, &file, |path| crate::fs::seal(path, mode))
                        .map(|()| Some(Done::Moded))
                }
                // No io_uring op sets a file's times: one `utimensat` here on the driver's
                // thread, as a mode is set, its path in the thread's scratch buffers. A thread
                // of its own (`off_ring`) would cost a spawn per file for a call of microseconds.
                Effect::Times { file, modified_ns, .. } => {
                    under(&self.root, &file, |path| crate::fs::set_times(path, modified_ns))
                        .map(|()| Some(Done::Timed))
                }
                // No io_uring op reads a link: one `readlink` here, as a file's times are set.
                Effect::ReadLink { file, .. } => {
                    crate::threads::read_link(&self.root, &file).map(Some)
                }
                Effect::Remove { file, .. } => self.remove(tag, &file).map(|()| None),
                // One `mkdir` or `rmdir` here on the driver's thread, as a mode is set: the
                // ring's `IORING_OP_MKDIRAT` and `IORING_OP_UNLINKAT` are not used for them yet.
                effect @ (Effect::MakeDir { .. } | Effect::RemoveDir { .. }) => {
                    crate::threads::run(&self.root, &self.descriptors, effect).map(Some)
                }
                // An open, a cut and an `mmap` here, as a directory is made: no ring op maps.
                effect @ Effect::MapWrite { .. } => {
                    crate::threads::run(&self.root, &self.descriptors, effect).map(Some)
                }
                effect @ Effect::Allocate { .. } => {
                    if let Effect::Allocate { ref file, .. } = effect {
                        self.forget(file);
                    }
                    crate::threads::run(&self.root, &self.descriptors, effect).map(Some)
                }
                effect @ Effect::Swap { .. } => {
                    if let Effect::Swap { ref a, ref b, .. } = effect {
                        self.forget(a);
                        self.forget(b);
                    }
                    crate::threads::run(&self.root, &self.descriptors, effect).map(Some)
                }
                effect @ (Effect::Discard { .. } | Effect::ReadAdvise { .. } | Effect::WriteMany { .. }) => {
                    crate::threads::run(&self.root, &self.descriptors, effect).map(Some)
                }
                // No io_uring op takes a lock, and `flock` without waiting is one call: here on
                // the driver's thread, as a mode is set.
                Effect::Lock { file, mode, .. } => {
                    self.locks.lock(&self.root, &file, mode, tag).map(Some)
                }
                Effect::Unlock { lock, .. } => self.locks.unlock(lock).map(Some),
                Effect::Watch { dir, .. } => self.watch(tag, dir, None).map(|()| None),
                Effect::Pressure { .. } => self.pressure(tag).map(|()| None),
                // Linux keeps no journal across a restart: the first batch says what of the
                // cursor is lost, told once the watch is in place, and the watch is live from
                // then.
                Effect::Journal { dir: crate::DirName::Named(dir), since, .. } => {
                    let first = crate::journal::first_on_linux(&since);
                    self.watch(tag, dir, Some(first)).map(|()| None)
                }
                Effect::Journal { dir: crate::DirName::Root, .. } => {
                    Ok(Some(crate::journal::root_not_journaled("io_uring")))
                }
                Effect::Stamp { files, .. } => crate::journal::stamp_rows(&files).and_then(|()| {
                    if files.is_empty() {
                        Ok(Some(Done::Stamped(Vec::new())))
                    } else {
                        self.sweep(tag, files).map(|()| None)
                    }
                }),
                Effect::Entries { dir, .. } => self.list(tag, dir).map(|()| None),
                Effect::Flush { watch, .. } => self.flush(watch, tag).map(|()| None),
                Effect::Unwatch { .. }
                | Effect::Unlisten { .. }
                | Effect::Kill { .. }
                | Effect::Bind { .. }
                | Effect::SendTo { .. }
                | Effect::RecvFrom { .. }
                | Effect::Unbind { .. }
                | Effect::Resolve { .. }
                | Effect::ReadStdin { .. }
                | Effect::WriteOut { .. }
                | Effect::Now { .. }
                | Effect::Random { .. }
                | Effect::Roots { .. } => Err(io::Error::other("misrouted io_uring effect")),
                // Of a file kept for appending, through its descriptor, after what was asked
                // of it before; of any other, the file at its name now, opened for the read
                // alone. Its buffer is the file's size, once it is open (a missing file's,
                // empty).
                Effect::ReadAll { file, .. } => match self.names.contains_key(&file) {
                    true => self.file(&file, Wants::Read).and_then(|file| {
                        let file = self.hold(file)?;
                        let mut hot = Hot::new(tag, Kind::Read, file.to_bits());
                        hot.flags |= ops::WHOLE;
                        self.start(hot, ops::NO_BYTES, Cold::EMPTY);
                        Ok(None)
                    }),
                    false => self.load(tag, &file, 0, None).map(|()| None),
                },
                Effect::Read { file, at, len, .. } => flight::positional(at, len).and_then(|()| {
                    match self.names.contains_key(&file) {
                        true => self.file(&file, Wants::Read).and_then(|file| {
                            let bytes = read_buffer(len)?;
                            let file = self.hold(file)?;
                            let hot = Hot::new(tag, Kind::Read, file.to_bits());
                            self.start(hot, bytes, Cold { at, ..Cold::EMPTY });
                            Ok(None)
                        }),
                        false => self.load(tag, &file, at, Some(len)).map(|()| None),
                    }
                }),
                Effect::ReadInto { file, at, into, cache, priority, .. } => {
                    let idle = priority == crate::Priority::Idle;
                    self.on_memory(tag, Kind::ReadInto, &file, at, &into, cache, idle, None)
                        .map(|()| None)
                }
                Effect::ReadMany { parts, cache, priority, .. } => {
                    let idle = priority == crate::Priority::Idle;
                    self.read_many(tag, parts, cache, idle).map(|()| None)
                }
                Effect::WriteFrom { file, at, from, cache, .. } => self
                    .on_memory(tag, Kind::WriteFrom, &file, at, &from, cache, false, None)
                    .map(|()| None),
                // An empty one too, so it answers once the file it makes is there.
                Effect::Append { file, bytes, .. } => self.file(&file, Wants::Append).and_then(|file| {
                    let file = self.hold(file)?;
                    self.start(Hot::new(tag, Kind::Append, file.to_bits()), bytes, Cold::EMPTY);
                    Ok(None)
                }),
                // Resolve the current name without sharing an open that can create it
                // or waiting for a fixed-file slot held by a connection.
                Effect::SyncExisting { file, tag } => {
                    self.forget(&file);
                    let effect = Effect::SyncExisting { file, tag };
                    crate::threads::run(&self.root, &self.descriptors, effect).map(Some)
                }
                Effect::Sync { file, .. } => self.file(&file, Wants::Flush).and_then(|file| {
                    let file = self.hold(file)?;
                    self.start(
                        Hot::new(tag, Kind::Sync, file.to_bits()),
                        ops::NO_BYTES,
                        Cold::EMPTY,
                    );
                    Ok(None)
                }),
                // The same request with `IORING_FSYNC_DATASYNC`: Linux's cheapest ordering.
                Effect::Barrier { file, .. } => self.file(&file, Wants::Flush).and_then(|file| {
                    let file = self.hold(file)?;
                    let mut hot = Hot::new(tag, Kind::Sync, file.to_bits());
                    hot.flags |= ops::DATA;
                    self.start(hot, ops::NO_BYTES, Cold::EMPTY);
                    Ok(None)
                }),
                // No io_uring op cuts a file below Linux 6.9 (`IORING_OP_FTRUNCATE`): one open
                // and `ftruncate` of the name here, as a mode is set. Never through a kept
                // descriptor, which may be of a file no longer at the name (a build directory
                // removed by `blaze clean` and made again): the cut would go to the removed file
                // and the writes after it, which open the name, find nothing there. A file kept
                // under the name is let go, so the next request on it opens what the name is now.
                Effect::Truncate { file, len, .. } => {
                    self.forget(&file);
                    under(&self.root, &file, |path| crate::fs::truncate(path, len))
                        .map(|()| Some(Done::Truncated))
                }
                Effect::TruncateExisting { file, len, .. } => {
                    self.forget(&file);
                    under(&self.root, &file, |path| crate::fs::truncate_existing(path, len))
                        .map(|()| Some(Done::Truncated))
                }
                Effect::Timer { after, .. } => self.timers
                    .try_insert(now.saturating_add(wheel::ticks(after)), tag)
                    .map(|_| None)
                    .map_err(io::Error::other),
                Effect::Map { file, extent, .. } => self.map(tag, &file, extent).map(|()| None),
                Effect::Spawn { command, .. } => self.spawn(tag, command).map(|()| None),
                Effect::Listen { at: address, options, .. } => crate::net::listen(&self.root, &address, &options)
                    .and_then(|listener| {
                        let unix = listener.is_unix();
                        let listener = self.listeners.try_insert(listener).map_err(io::Error::other)?;
                        let mut hot = Hot::new(tag, Kind::Accept, listener.to_bits());
                        if unix {
                            hot.flags |= ops::UNIX_PEER;
                        }
                        let id = self.start(hot, ops::NO_BYTES, Cold::EMPTY);
                        self.listens.insert(tag, id);
                        Ok(None)
                    }),
                Effect::Connect { at: address, options, .. } => crate::net::sockaddr(&self.root, &address)
                    .and_then(|address| {
                        let socket = connect_socket(&self.table, address.domain, &options)?;
                        let tcp = address.domain != blaze_sys::posix::net::AF_UNIX;
                        let connecting = self.connectings.try_insert(Connecting {
                            socket: Some(socket),
                            at: address,
                            tcp,
                        }).map_err(io::Error::other)?;
                        self.start(
                            Hot::new(tag, Kind::Connect, connecting.to_bits()),
                            ops::NO_BYTES,
                            Cold::EMPTY,
                        );
                        Ok(None)
                    }),
                Effect::Recv { conn, most, into, .. } => {
                    self.recv(conn, tag, most, into);
                    Ok(None)
                }
                Effect::Send { conn, bytes, .. } if bytes.is_empty() => {
                    Ok(Some(match self.conns.get(conn_of(conn)).is_some_and(|it| !it.hung) {
                        true => Done::Sent(bytes),
                        false => Done::unsent(bytes, gone(conn)),
                    }))
                }
                Effect::Send { conn, bytes, .. } => match self.use_conn(conn) {
                    Some(tcp) => {
                        let mut hot = Hot::new(tag, Kind::Send, conn.0);
                        if tcp && bytes.len() >= ZERO_COPY_LEAST {
                            hot.flags |= ops::ZERO_COPY;
                        }
                        self.start(hot, bytes, Cold::EMPTY);
                        Ok(None)
                    }
                    None => Ok(Some(Done::unsent(bytes, gone(conn)))),
                },
                Effect::Hangup { conn, .. } => self.hang_up(conn, tag).map(|()| None),
            };
            match started {
                Ok(None) => {}
                Ok(Some(done)) => self.ready.push(Completion { tag, done }),
                Err(error) => self
                    .ready
                    .push(Completion { tag, done: Done::Failed(IoError(error.to_string())) }), // alloc: an error.
            }
        }
        self.flush_waiting();
        self.submit_ring();
    }

    fn poll(&mut self, out: &mut Vec<Completion>, until: Deadline) -> usize {
        let before = out.len();
        self.reap();
        self.fire_timers();
        self.put_in_place();
        out.append(&mut self.ready);
        // With nothing in flight only a waker can end the wait, so it is waited for once one
        // has been handed out; with neither, nothing can come and the poll only looks (the
        // rule on `Driver::waker`).
        if out.len() == before && (self.in_flight > 0 || self.waker_given.get()) {
            let clock = Monotonic::since(self.start);
            while out.len() == before {
                // The caller's deadline or the next timer's, whichever is sooner.
                let wait = self
                    .timers
                    .next_deadline()
                    .map_or(until, |due| until.min(Deadline::at(Duration::from_nanos(due))));
                // The eventfd's read, in flight before the thread parks: the write of a waker or
                // of a thread off the ring ends the kernel's wait only by completing it.
                self.read_wakes();
                // Parked from here ([`Wake`]): a thread off the ring that sends its completion
                // after this writes the eventfd; one that sent before it is found by the look
                // below, and the kernel is not entered to wait.
                self.offload.wake.parked.store(true, Ordering::SeqCst);
                self.take_offloaded();
                // A start the walker finished is put in place before the kernel is entered:
                // its eventfd's count was read, so nothing else would end the wait for it.
                self.put_in_place();
                // A waker's ask ends the poll with what there is, which may be nothing: what
                // it woke the loop for is in a queue of the caller's own.
                let asked = self.offload.wake.asked.swap(false, Ordering::SeqCst);
                if !self.ready.is_empty() || asked {
                    self.offload.wake.parked.store(false, Ordering::SeqCst);
                    out.append(&mut self.ready);
                    break;
                }
                let entered = self.ring.enter(Some(wait), &clock);
                self.offload.wake.parked.store(false, Ordering::SeqCst);
                if let Err(error) = entered {
                    self.fail_unsubmitted(&error);
                    out.append(&mut self.ready);
                    break;
                }
                self.reap();
                self.fire_timers();
                self.put_in_place();
                out.append(&mut self.ready);
                if until.passed(clock.now()) {
                    break;
                }
            }
        }
        // A watch or a journal goes on after a change, a listen after an accept, and a watch of
        // memory pressure after an event.
        let ended = out.iter().skip(before)
            .filter(|it| {
                !matches!(
                    it.done,
                    Done::Changed { .. }
                        | Done::Journaled(_)
                        | Done::Accepted { .. }
                        | Done::Pressed { .. }
                )
            })
            .count();
        self.in_flight = self.in_flight.saturating_sub(ended);
        out.len() - before
    }

    fn in_flight(&self) -> usize {
        self.in_flight
    }

    fn now(&self) -> Duration {
        self.start.elapsed()
    }

    fn wall_ns(&self) -> u64 {
        crate::system_wall_ns()
    }

    fn boot(&self) -> Result<crate::Boot, crate::NoBoot> {
        self.boot.clone()
    }

    fn direct_mmap_root(&self) -> Option<String> {
        self.root.to_str().map(str::to_owned)
    }

    fn waker(&self) -> Option<crate::Waker> {
        self.waker_given.set(true);
        // clone: a handle to the ring's wake, once per waker asked for
        Some(crate::Waker::new(self.offload.wake.clone()))
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use blaze_sys::{Errno, linux::OpenFlags, posix::signal};

    use super::*;
    use crate::{
        Address, Confined, Cursor, FileName, Journaled, Lost, Sandbox, Traced, Untraceable,
        run_until_idle, threads::Threads,
    };

    #[expect(
        blaze::tmp_path,
        reason = "the ring's tests take a root not made yet (one sweeps a root that is not there) and clone it as a \
                  PathBuf; moving them onto TempDir means each of some fifty callers holds a guard and a child path \
                  under it, to be done and run on Linux, where these tests compile"
    )]
    fn dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("blaze-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        dir
    }

    /// An offset into a ring's mapping is checked in every build: the last whole value is
    /// handed out, one byte further is refused, never a pointer past the mapping.
    #[test]
    fn a_ring_offset_past_its_mapping_is_refused() {
        let map = anonymous(4096).unwrap();
        let last: *mut u32 = map.checked_at(4092).unwrap();
        assert_eq!(last.cast::<u8>(), map.at.wrapping_add(4092));
        assert!(map.checked_at::<u32>(4096).is_err());
        assert!(map.checked_at::<u32>(1).is_err());
    }
    #[test]
    fn as_threads_do() {
        let file = FileName::new("vfs/journal").unwrap();
        fn script(driver: &mut impl Driver, file: &FileName) -> Vec<Done> {
            let mut effects =
                vec![Effect::Append { file: file.clone(), bytes: b"one".to_vec(), tag: Tag(1) }];
            let mut seen = Vec::new();
            run_until_idle(driver, &mut effects, |done, effects| {
                seen.push(done.done.clone());
                match done.tag {
                    Tag(1) => effects.push(Effect::Sync { file: file.clone(), tag: Tag(2) }),
                    Tag(2) => {
                        effects.push(Effect::Timer { after: Duration::from_millis(1), tag: Tag(3) })
                    }
                    Tag(3) => effects.push(Effect::Read {
                        file: file.clone(),
                        at: 1,
                        len: 10,
                        tag: Tag(4),
                    }),
                    Tag(4) => {
                        effects.push(Effect::Truncate { file: file.clone(), len: 2, tag: Tag(5) })
                    }
                    Tag(5) => effects.push(Effect::ReadAll { file: file.clone(), tag: Tag(6) }),
                    Tag(6) => effects.push(Effect::ReadAll {
                        file: FileName::new("missing").unwrap(),
                        tag: Tag(7),
                    }),
                    Tag(7) => effects.push(Effect::Read {
                        file: FileName::new("missing").unwrap(),
                        at: 0,
                        len: 1,
                        tag: Tag(8),
                    }),
                    _ => {}
                }
            }).expect("the effects end");
            seen
        }
        let (ours, theirs) = (dir("uring"), dir("uring-threads"));
        let ring = script(&mut Uring::new(&ours).unwrap(), &file);
        let threads = script(&mut Threads::new(&theirs, 2), &file);
        assert_eq!(&ring[..7], &threads[..7]);
        assert_eq!(
            &ring[..7],
            &[
                Done::Appended,
                Done::Synced,
                Done::Fired,
                Done::Read(b"ne".to_vec()),
                Done::Truncated,
                Done::Read(b"on".to_vec()),
                Done::Read(Vec::new()),
            ]
        );
        assert!(matches!((&ring[7], &threads[7]), (Done::Failed(_), Done::Failed(_))));
        for it in [ours, theirs] {
            std::fs::remove_dir_all(it).unwrap();
        }
    }

    /// A file cut, then its directory removed by another process (`blaze clean` of a build
    /// directory while the daemon runs) and the file cut and written again (the next build's
    /// run of a build script): the second cut makes the file again at its name, and the write
    /// at an offset after it, which opens the name, finds it, as on the threads' driver. A cut
    /// through a descriptor kept from the first went to the removed file, and the write failed
    /// "opening .../run/stdout: No such file or directory".
    #[test]
    fn a_cut_after_its_directory_was_removed_makes_the_file_again() {
        let file = FileName::new("build/run/stdout").unwrap();
        fn script(driver: &mut impl Driver, root: &Path, file: &FileName) -> Vec<Done> {
            let mut seen = Vec::new();
            for round in 0..2u64 {
                if round == 1 {
                    std::fs::remove_dir_all(root.join("build")).unwrap();
                }
                let mut effects =
                    vec![Effect::Truncate { file: file.clone(), len: 0, tag: Tag(10 * round + 1) }];
                run_until_idle(driver, &mut effects, |done, effects| {
                    if done.tag.0 % 10 == 1 {
                        let bytes = format!("round {round}").into_bytes();
                        effects.push(Effect::WriteAt {
                            file: file.clone(),
                            at: 0,
                            bytes,
                            tag: Tag(done.tag.0 + 1),
                        });
                    }
                    seen.push(done.done);
                }).expect("the effects end");
            }
            seen
        }
        let (ours, theirs) = (dir("uring-cut-removed"), dir("uring-threads-cut-removed"));
        let ring = script(&mut Uring::new(&ours).unwrap(), &ours, &file);
        let threads = script(&mut Threads::new(&theirs, 2), &theirs, &file);
        let wanted = [Done::Truncated, Done::Written, Done::Truncated, Done::Written];
        assert_eq!(ring, wanted);
        assert_eq!(threads, wanted);
        for it in [ours, theirs] {
            assert_eq!(std::fs::read(it.join(file.as_str())).unwrap(), b"round 1");
            std::fs::remove_dir_all(it).unwrap();
        }
    }

    /// A file kept open for appends, removed by another process: its sync fails naming the
    /// path, as what was appended is in no file, and the next append makes the file again at
    /// its name.
    #[test]
    fn a_sync_of_a_kept_file_removed_under_it_fails_naming_it() {
        let root = dir("uring-sync-removed");
        let file = FileName::new("state/journal").unwrap();
        let mut driver = Uring::new(&root).unwrap();
        let mut seen = BTreeMap::new();
        let mut effects =
            vec![Effect::Append { file: file.clone(), bytes: b"one".to_vec(), tag: Tag(1) }];
        run_until_idle(&mut driver, &mut effects, |done, _| _ = seen.insert(done.tag.0, done.done))
        .expect("the effects end");
        std::fs::remove_dir_all(root.join("state")).unwrap();
        let mut effects = vec![Effect::Sync { file: file.clone(), tag: Tag(2) }];
        run_until_idle(&mut driver, &mut effects, |done, effects| {
            if done.tag == Tag(2) {
                effects.push(Effect::Append {
                    file: file.clone(),
                    bytes: b"two".to_vec(),
                    tag: Tag(3),
                });
            }
            _ = seen.insert(done.tag.0, done.done);
        }).expect("the effects end");
        assert_eq!(seen[&1], Done::Appended);
        let path = root.join("state/journal").display().to_string();
        assert!(
            matches!(&seen[&2], Done::Failed(IoError(why)) if why.starts_with(&path) && why.contains("removed while blaze kept it open")),
            "{:?}",
            seen[&2]
        );
        assert_eq!(seen[&3], Done::Appended);
        assert_eq!(std::fs::read(&path).unwrap(), b"two");
        std::fs::remove_dir_all(root).unwrap();
    }

    /// More requests than the ring holds, all in flight at once, each to its own file, with
    /// timers among them that fire in their order.
    #[test]
    fn more_than_the_ring_holds() {
        let root = dir("uring-many");
        let mut driver = Uring::new(&root).unwrap();
        let count = u64::from(ENTRIES) * 4;
        let mut effects: Vec<Effect> = (0..count)
            .map(|n| Effect::Append {
                file: FileName::new(&format!("f/{}", n % 64)).unwrap(),
                bytes: n.to_le_bytes().to_vec(),
                tag: Tag(n),
            })
            .collect();
        effects.extend((0..3).map(|n| Effect::Timer {
            after: Duration::from_millis(5 * (3 - n)),
            tag: Tag(count + n),
        }));
        let mut appended = 0;
        let mut fired = Vec::new();
        run_until_idle(&mut driver, &mut effects, |done, _| match done.done {
            Done::Appended => appended += 1,
            Done::Fired => fired.push(done.tag.0 - count),
            other => panic!("{other:?}"),
        }).expect("the effects end");
        assert_eq!((appended, fired), (count, vec![2, 1, 0]));
        let mut total = 0;
        for n in 0..64 {
            total += std::fs::read(root.join(format!("f/{n}"))).unwrap().len();
        }
        assert_eq!(crate::wide_len(total), count * 8);
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn a_wait_ends_at_its_time() {
        let mut driver = Uring::new(dir("uring-wait")).unwrap();
        let mut effects = vec![Effect::Timer { after: Duration::from_secs(60), tag: Tag(1) }];
        driver.submit(&mut effects);
        let began = Instant::now();
        let mut out = Vec::new();
        let until = Deadline::after(driver.now(), Duration::from_millis(20));
        assert_eq!(driver.poll(&mut out, until), 0);
        let waited = began.elapsed();
        assert!(
            waited >= Duration::from_millis(19) && waited < Duration::from_secs(5),
            "{waited:?}"
        );
        assert_eq!(driver.in_flight(), 1);
    }

    /// A watch of memory pressure is a PSI trigger in flight until it is unwatched, or, on a
    /// kernel without PSI or that lets this user arm none, fails at once naming the file.
    #[test]
    fn a_memory_pressure_watch_stays_until_unwatched() {
        let mut driver = Uring::new(dir("uring-pressure")).unwrap();
        driver.submit(&mut vec![Effect::Pressure { tag: Tag(1) }]);
        let mut out = Vec::new();
        driver.poll(&mut out, Deadline::after(driver.now(), Duration::from_millis(20)));
        if let Some(Done::Failed(IoError(why))) = out.first().map(|it| &it.done) {
            assert!(why.contains("pressure"), "the failure names the pressure file: {why}");
            assert_eq!(driver.in_flight(), 0);
            return;
        }
        assert!(out.iter().all(|it| matches!(it.done, Done::Pressed { .. })), "{out:?}");
        assert_eq!(driver.in_flight(), 1, "the watch stays in flight");
        let mut seen = Vec::new();
        run_until_idle(&mut driver, &mut vec![Effect::Unwatch { tag: Tag(1) }], |done, _| {
            seen.push(done.done)
        });
        assert_eq!(seen.last(), Some(&Done::Unwatched), "{seen:?}");
        assert!(driver.watches.is_empty());
        assert_eq!(driver.in_flight(), 0);
    }

    fn command(program: &str, args: &[&str], stdin: &[u8]) -> Command {
        Command {
            program: program.into(),
            args: args.iter().map(Into::into).collect(),
            env: vec![("PATH".into(), "/usr/bin:/bin".into())],
            dir: "/".into(),
            stdin: stdin.to_vec(),
            sandbox: Sandbox::Off,
            memory: None,
        }
    }

    fn sh(script: &str, stdin: &[u8]) -> Box<Command> {
        Box::new(command("/bin/sh", &["-c", script], stdin))
    }

    /// A completion as two drivers must agree on it: without the memory measured, which
    /// differs from run to run, and a failure without its words.
    fn shown(done: &Done) -> String {
        let text = |bytes: &[u8]| match bytes.len() {
            0..100 => format!("{:?}", String::from_utf8_lossy(bytes)),
            len => format!("{len} bytes"),
        };
        match done {
            Done::Exited(exit) => format!(
                "exited code {:?} signal {:?} stdout {} stderr {} traced {:?}",
                exit.code,
                exit.signal,
                text(&exit.stdout),
                text(&exit.stderr),
                exit.traced
            ),
            Done::Mapped(mapping) => format!("mapped {}", text(mapping.bytes())),
            Done::Sent(bytes) => format!("sent, {} bytes back", bytes.len()),
            Done::Broken { buffer, .. } => format!("broken, {} bytes back", buffer.len()),
            Done::Failed(_) => "failed".into(),
            other => format!("{other:?}"),
        }
    }

    /// Processes with input, output, an exit code and a signal; one killed; one in a sandbox
    /// no driver was given the means to make; one whose program is not there.
    fn processes(driver: &mut impl Driver) -> BTreeMap<u64, Done> {
        let unconfined = Sandbox::On {
            read: Vec::new(),
            write: Vec::new(),
            network: false,
            trace: false,
            services: Vec::new(),
        };
        let mut effects = vec![
            Effect::Spawn {
                command: sh("tr a-z A-Z; echo oops >&2; exit 3", b"hello\n"),
                tag: Tag(1),
            },
            Effect::Spawn { command: sh("kill -TERM $$", b""), tag: Tag(2) },
            Effect::Spawn { command: sh("exec sleep 60", b""), tag: Tag(3) },
            Effect::Spawn {
                command: sh("wc -c; head -c 200000 /dev/zero", &vec![b'x'; 300_000]),
                tag: Tag(4),
            },
            Effect::Spawn {
                command: Box::new(Command {
                    sandbox: unconfined,
                    ..command("/bin/true", &[], b"")
                }),
                tag: Tag(5),
            },
            Effect::Spawn {
                command: Box::new(command("/nonexistent/blaze-test", &[], b"")),
                tag: Tag(6),
            },
            // A kill of nothing in flight does nothing.
            Effect::Kill { tag: Tag(77) },
            Effect::Timer { after: Duration::from_millis(50), tag: Tag(7) },
        ];
        let mut seen = BTreeMap::new();
        run_until_idle(driver, &mut effects, |done, effects| {
            if done.tag == Tag(7) {
                effects.push(Effect::Kill { tag: Tag(3) });
            }
            seen.insert(done.tag.0, done.done);
        }).expect("the effects end");
        assert_eq!(driver.in_flight(), 0);
        seen
    }

    #[test]
    fn processes_end_as_on_threads() {
        let ring = processes(&mut Uring::new(dir("uring-spawn")).unwrap());
        let exited = |tag: u64| match &ring[&tag] {
            Done::Exited(exit) => exit.clone(),
            other => panic!("{tag}: {other:?}"),
        };
        let one = exited(1);
        assert_eq!((one.code, one.signal), (Some(3), None));
        assert_eq!((&one.stdout[..], &one.stderr[..]), (&b"HELLO\n"[..], &b"oops\n"[..]));
        assert_eq!((exited(2).code, exited(2).signal), (None, Some(signal::SIGTERM)));
        assert_eq!(exited(3).signal, Some(signal::SIGKILL));
        let four = exited(4);
        assert_eq!(four.code, Some(0));
        assert!(four.stdout.starts_with(b"300000\n"), "{:?}", four.stdout.get(..10));
        assert_eq!(four.stdout.len(), 7 + 200_000);
        assert!(
            matches!(&ring[&5], Done::Failed(why) if why.0.contains("no Confine")),
            "{:?}",
            ring[&5]
        );
        assert!(
            matches!(&ring[&6], Done::Failed(why) if why.0.contains("/nonexistent/blaze-test")),
            "{:?}",
            ring[&6]
        );
        assert_eq!(ring[&7], Done::Fired);
        assert!(!ring.contains_key(&77));
        let threads = processes(&mut Threads::new(dir("uring-spawn-threads"), 2));
        let show = |it: &BTreeMap<u64, Done>| -> BTreeMap<u64, String> {
            it.iter().map(|(tag, done)| (*tag, shown(done))).collect()
        };
        assert_eq!(show(&ring), show(&threads));
    }

    struct Fake;

    fn fake_trace() -> Traced {
        Traced::try_new(
            [("/etc/hostname".into(), Some([7; 32])), ("/missing".into(), None)],
            [("/usr".into(), [1; 32])],
            [("HOME".into(), None)],
            [Untraceable::Clock],
        ).expect("trace")
    }

    impl Confine for Fake {
        fn confine(&self, command: &Command, scratch: &Path) -> Result<Confined, crate::ConfineError> {
            assert!(scratch.is_dir(), "{}", scratch.display());
            Confined::try_new(
                "/bin/sh".into(),
                ["-c".into(), format!("echo confined {}", command.args.len()).into()],
                [],
                "/".into(),
            )
        }

        fn traced(&self, _: &Command, scratch: &Path) -> Result<Traced, crate::ConfineError> {
            assert!(scratch.is_dir(), "{}", scratch.display());
            Ok(fake_trace())
        }
    }

    /// A sandboxed spawn runs what its `Confine` says, and its trace is the sandbox's.
    #[test]
    fn a_confined_spawn_is_traced() {
        let root = dir("uring-confined");
        let mut driver = Uring::new(&root).unwrap().confined(Arc::new(Fake));
        let sandbox = Sandbox::On {
            read: vec!["/usr".into()],
            write: Vec::new(),
            network: false,
            trace: true,
            services: Vec::new(),
        };
        let mut effects = vec![Effect::Spawn {
            command: Box::new(Command { sandbox, ..command("/usr/bin/env", &["a", "b"], b"") }),
            tag: Tag(1),
        }];
        let mut seen = Vec::new();
        run_until_idle(&mut driver, &mut effects, |done, _| seen.push(done.done))
        .expect("the effects end");
        let [Done::Exited(exit)] = &seen[..] else { panic!("{seen:?}") };
        assert_eq!(exit.stdout, b"confined 2\n");
        assert_eq!(exit.traced, Some(fake_trace()));
        let left: Vec<_> = std::fs::read_dir(root.join(".blaze-spawn")).unwrap().collect();
        assert!(left.is_empty(), "{left:?}");
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// A connection to the listen `Tag(1)`, submitted already, at `at`: a ping and a pong, each
    /// side hung up, a receive on a connection gone, the listen ended and an unlisten of
    /// nothing. What each step did, by its tag, with connections by their role.
    fn round_trip(driver: &mut impl Driver, at: &Address) -> BTreeMap<u64, Vec<String>> {
        let mut seen: BTreeMap<u64, Vec<String>> = BTreeMap::new();
        let (mut server, mut client, mut pinged) = (None, None, false);
        let mut effects = vec![Effect::Timer { after: Duration::from_millis(20), tag: Tag(2) }];
        run_until_idle(driver, &mut effects, |done, effects| {
            let tag = done.tag.0;
            let shown = match &done.done {
                Done::Accepted { conn } => {
                    server = Some(*conn);
                    "accepted".to_owned()
                }
                Done::Connected { conn } => {
                    client = Some(*conn);
                    "connected".to_owned()
                }
                other => shown(other),
            };
            seen.entry(tag).or_default().push(shown);
            if tag == 2 {
                effects.push(Effect::Connect { at: at.clone(), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(3) });
            }
            let (Some(server), Some(client)) = (server, client) else { return };
            assert_ne!(server, client);
            if !pinged {
                pinged = true;
                effects.push(Effect::Send { conn: client, bytes: b"ping".to_vec(), tag: Tag(4) });
                effects.push(Effect::Recv {
                    conn: server,
                    most: 64,
                    into: Vec::new(),
                    tag: Tag(5),
                });
            }
            match tag {
                5 => {
                    effects.push(Effect::Send {
                        conn: server,
                        bytes: b"pong".to_vec(),
                        tag: Tag(6),
                    });
                    effects.push(Effect::Recv {
                        conn: client,
                        most: 64,
                        into: Vec::new(),
                        tag: Tag(7),
                    });
                }
                7 => effects.push(Effect::Hangup { conn: client, tag: Tag(8) }),
                8 => {
                    effects.push(Effect::Recv {
                        conn: server,
                        most: 64,
                        into: Vec::new(),
                        tag: Tag(9),
                    });
                    effects.push(Effect::Recv {
                        conn: client,
                        most: 64,
                        into: Vec::new(),
                        tag: Tag(10),
                    });
                }
                9 => {
                    effects.push(Effect::Hangup { conn: server, tag: Tag(11) });
                    effects.push(Effect::Unlisten { tag: Tag(1) });
                    effects.push(Effect::Unlisten { tag: Tag(12) });
                }
                _ => {}
            }
        }).expect("the effects end");
        assert_eq!(driver.in_flight(), 0);
        seen
    }

    fn round_tripped() -> BTreeMap<u64, Vec<String>> {
        let one = |it: &str| vec![it.to_owned()];
        let read = |it: &[u8]| one(&format!("{:?}", Done::Read(it.to_vec())));
        BTreeMap::from([
            (1, vec!["accepted".to_owned(), "Unlistened".to_owned()]),
            (2, one("Fired")),
            (3, one("connected")),
            (4, one("sent, 0 bytes back")),
            (5, read(b"ping")),
            (6, one("sent, 0 bytes back")),
            (7, read(b"pong")),
            (8, one("HungUp")),
            (9, read(b"")),
            (10, one("broken, 0 bytes back")),
            (11, one("HungUp")),
            (12, one("failed")),
        ])
    }

    #[test]
    fn a_unix_socket_round_trip_as_on_threads() {
        let at = Address::Unix(FileName::new("run/api.sock").unwrap());
        let root = dir("uring-unix");
        let mut ring = Uring::new(&root).unwrap();
        ring.submit(&mut vec![Effect::Listen { at: at.clone(), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) }]);
        assert_eq!(ring.in_flight(), 1);
        assert_eq!(ring.local_addr(Tag(1)), None);
        let ours = round_trip(&mut ring, &at);
        assert_eq!(ours, round_tripped());
        assert!(!root.join("run/api.sock").exists());
        let mut threads = Threads::new(dir("uring-unix-threads"), 2);
        threads.submit(&mut vec![Effect::Listen { at: at.clone(), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) }]);
        assert_eq!(ours, round_trip(&mut threads, &at));
    }

    /// A Unix listen's connection of another user is refused on the ring by the decision every
    /// driver's accept takes (net.rs `Listener::admit`, `peer_is`, `peer_judged`): closed
    /// before a byte of it is read, never told as `Done::Accepted`, and the listen goes on: the
    /// next connection, of the listener's own user, is accepted. No second user exists where
    /// tests run, so the listener is told another uid (`answer_only`) and this process plays the
    /// foreign peer. CONTROL (rule 23): the check planted away (`peers_unchecked`, the ring's
    /// accept as it was until 2026-11-21), the same foreign connection is adopted.
    #[test]
    fn a_foreign_peer_is_closed_unread_on_the_ring() {
        use std::io::{Read as _, Write as _};
        use std::os::unix::net::UnixStream;

        #[derive(PartialEq, Eq, Debug)]
        enum Foreign {
            Adopted,
            ClosedUnread,
        }
        fn foreign(planted: bool) -> Foreign {
            let root = dir(if planted { "uring-peer-planted" } else { "uring-peer" });
            let mut ring = Uring::new(&root).unwrap();
            ring.peers_unchecked = planted;
            let at = Address::Unix(FileName::new("p.sock").unwrap());
            ring.submit(&mut vec![Effect::Listen { at, options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) }]);
            let own = blaze_sys::posix::thread::geteuid();
            let told = |ring: &mut Uring, uid: u32| {
                for (_, listener) in ring.listeners.iter_mut() {
                    listener.answer_only(uid);
                }
            };
            told(&mut ring, own.wrapping_add(1));
            let socket = root.join("p.sock");
            let mut peer = UnixStream::connect(&socket).unwrap();
            peer.write_all(b"x").unwrap();
            peer.set_nonblocking(true).unwrap();
            let mut out = Vec::new();
            let mut answer = [0u8; 1];
            let deadline = Instant::now() + Duration::from_secs(10);
            let seen = loop {
                assert!(Instant::now() < deadline, "the foreign connection was neither accepted nor closed in 10 s: {out:?}");
                ring.poll(&mut out, Deadline::after(ring.now(), Duration::from_millis(50)));
                if out.iter().any(|it| matches!(it.done, Done::Accepted { .. })) {
                    break Foreign::Adopted;
                }
                match peer.read(&mut answer) {
                    Ok(0) => break Foreign::ClosedUnread,
                    Ok(_) => panic!("the foreign peer was answered"),
                    Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {}
                    // Reset: closed with its byte unread.
                    Err(_) => break Foreign::ClosedUnread,
                }
            };
            if seen == Foreign::ClosedUnread {
                // The listen went on: a connection of its own user is accepted.
                assert!(out.is_empty(), "a refused connection was told: {out:?}");
                told(&mut ring, own);
                let _ours = UnixStream::connect(&socket).unwrap();
                poll_until(&mut ring, &mut out, |out| !out.is_empty());
                assert!(matches!(&out[..], [Completion { tag: Tag(1), done: Done::Accepted { .. } }]), "{out:?}");
            }
            drop(ring);
            std::fs::remove_dir_all(&root).unwrap();
            seen
        }
        assert_eq!(foreign(false), Foreign::ClosedUnread);
        assert_eq!(foreign(true), Foreign::Adopted, "CONTROL: with the check left out, the foreign peer is adopted");
    }

    #[test]
    fn a_tcp_round_trip() {
        let mut ring = Uring::new(dir("uring-tcp")).unwrap();
        let any = Address::Tcp("127.0.0.1:0".parse().unwrap());
        ring.submit(&mut vec![Effect::Listen { at: any, options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) }]);
        assert_eq!(ring.in_flight(), 1);
        let at = ring.local_addr(Tag(1)).expect("listening");
        assert_ne!(at.port(), 0);
        assert_eq!(round_trip(&mut ring, &Address::Tcp(at)), round_tripped());
        assert_eq!(ring.local_addr(Tag(1)), None);
        // A connect to a port held and refusing, not to the port just let go of, which another
        // test or process may bind before the connect (it failed 2 runs in 24 that way, told
        // `[Connected { .. }]`).
        let (refusing, _held) = held_refusing_port();
        let mut effects = vec![Effect::Connect { at: Address::Tcp(refusing), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) }];
        let mut seen = Vec::new();
        run_until_idle(&mut ring, &mut effects, |done, _| seen.push(done.done))
        .expect("the effects end");
        assert!(matches!(&seen[..], [Done::Failed(_)]), "{seen:?}");
    }

    /// A loopback address that refuses every connect for as long as the second value lives,
    /// and that no other socket is handed meanwhile: the local port of a connection held open
    /// (its client end, its listener). Closing a listener and connecting to its port instead
    /// races whoever binds next; a port held this way cannot be taken by a bind to port 0.
    ///
    /// Why it refuses and is held, as each kernel's source reads:
    /// - Linux: a SYN is matched against established sockets by their four-tuple, then against
    ///   listening ones (`__inet_lookup_listener`); none listens on the port, so the kernel
    ///   answers with a reset (`ECONNREFUSED`). The port is in the bind table with a socket that
    ///   has no `SO_REUSEADDR`, so every other bind of it conflicts (`inet_csk_bind_conflict`),
    ///   and port 0's search skips it.
    /// - macOS (xnu, `tcp_input`): the wildcard lookup (`in_pcblookup_hash`) walks only sockets
    ///   with no foreign address, so a connected one is not found, and a segment to no socket
    ///   is dropped with a reset (`dropwithresetnosock`). A bind to port 0 searches with the
    ///   wildcard (`in_pcbbind`, `wild = 1`), which counts the connected socket, so its port is
    ///   never handed out. A socket bound and never listening would not do here: xnu finds it,
    ///   sees `TCPS_CLOSED` and drops the SYN with no reset, so the connect hangs to its timeout.
    fn held_refusing_port() -> (core::net::SocketAddr, (std::net::TcpListener, std::net::TcpStream)) {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let to = listener.local_addr().unwrap();
        // A loopback connect to a listener completes in the kernel at once; the bound says so.
        let client = std::net::TcpStream::connect_timeout(&to, Duration::from_secs(10)).unwrap();
        (client.local_addr().unwrap(), (listener, client))
    }

    fn maps(driver: &mut impl Driver, root: &Path) -> BTreeMap<u64, String> {
        std::fs::create_dir_all(root.join("store")).unwrap();
        std::fs::write(root.join("store/pack"), b"packed").unwrap();
        std::fs::write(root.join("store/empty"), b"").unwrap();
        let name = |it: &str| FileName::new(it).unwrap();
        let whole = crate::Extent::Whole;
        let mut effects = vec![
            Effect::Map { file: name("store/pack"), extent: whole, tag: Tag(1) },
            Effect::Map { file: name("store/empty"), extent: whole, tag: Tag(2) },
            Effect::Map { file: name("store/missing"), extent: whole, tag: Tag(3) },
            // A range sees its bytes and nothing past its length; one past the end fails.
            Effect::Map {
                file: name("store/pack"),
                extent: crate::Extent::Range { at: 2, len: 3 },
                tag: Tag(4),
            },
            Effect::Map {
                file: name("store/pack"),
                extent: crate::Extent::Range { at: 4, len: 3 },
                tag: Tag(5),
            },
        ];
        let mut seen = BTreeMap::new();
        run_until_idle(driver, &mut effects, |done, _| {
            _ = seen.insert(done.tag.0, shown(&done.done))
        }).expect("the effects end");
        seen
    }

    #[test]
    fn a_mapping_is_the_file_as_on_threads() {
        let root = dir("uring-map");
        let ours = maps(&mut Uring::new(&root).unwrap(), &root);
        assert_eq!(
            ours,
            BTreeMap::from([
                (1, "mapped \"packed\"".to_owned()),
                (2, "mapped \"\"".to_owned()),
                (3, "failed".to_owned()),
                (4, "mapped \"cke\"".to_owned()),
                (5, "failed".to_owned()),
            ])
        );
        let root = dir("uring-map-threads");
        assert_eq!(ours, maps(&mut Threads::new(&root, 2), &root));
    }

    /// Listings done off the ring: many at once, one of a missing directory; each wakes the
    /// poll that waits, with a timer far off in flight beside them.
    #[test]
    fn listings_wake_the_ring_from_their_threads() {
        let root = dir("uring-list");
        for file in ["tree/a", "tree/b/c", "tree/b/d/e"] {
            let path = root.join(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, file).unwrap();
        }
        let mut driver = Uring::new(&root).unwrap();
        let name = |it: &str| FileName::new(it).unwrap();
        let mut effects: Vec<Effect> =
            (0..16).map(|n| Effect::List { dir: name("tree").into(), tag: Tag(n) }).collect();
        effects.push(Effect::List { dir: name("missing").into(), tag: Tag(16) });
        effects.push(Effect::Timer { after: Duration::from_secs(60), tag: Tag(17) });
        driver.submit(&mut effects);
        let started = Instant::now();
        let mut seen = BTreeMap::new();
        let mut done = Vec::new();
        while seen.len() < 17 && started.elapsed() < Duration::from_secs(20) {
            driver.poll(&mut done, Deadline::after(driver.now(), Duration::from_secs(10)));
            for completion in done.drain(..) {
                let shown = match completion.done {
                    Done::Listed(found) => {
                        found.iter().map(|(it, _)| it.as_str()).collect::<Vec<_>>().join(" ")
                    }
                    Done::Failed(_) => "failed".to_owned(),
                    other => panic!("{other:?}"),
                };
                seen.insert(completion.tag.0, shown);
            }
        }
        assert!(started.elapsed() < Duration::from_secs(5), "{:?}", started.elapsed());
        let all = "tree/a tree/b tree/b/c tree/b/d tree/b/d/e";
        let mut expected: BTreeMap<u64, String> = (0..16).map(|n| (n, all.to_owned())).collect();
        expected.insert(16, "failed".to_owned());
        assert_eq!(seen, expected);
        assert_eq!(driver.in_flight(), 1);
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// Dropping the driver with a process, a listen and a receive in flight kills the process
    /// and takes everything back from the kernel.
    #[test]
    fn a_driver_dropped_with_work_in_flight() {
        let root = dir("uring-drop");
        let mut ring = Uring::new(&root).unwrap();
        let at = Address::Unix(FileName::new("api.sock").unwrap());
        ring.submit(&mut vec![
            Effect::Spawn { command: sh("exec sleep 60", b""), tag: Tag(1) },
            Effect::Listen { at: at.clone(), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(2) },
            Effect::Connect { at, options: crate::sockopt::Tcp::DEFAULT, tag: Tag(3) },
            Effect::Timer { after: Duration::from_secs(60), tag: Tag(4) },
        ]);
        let mut out = Vec::new();
        let deadline = Instant::now() + Duration::from_secs(5);
        let mut client = None;
        while client.is_none() && Instant::now() < deadline {
            ring.poll(&mut out, Deadline::after(ring.now(), Duration::from_millis(50)));
            client = out.iter().find_map(|it| {
                if let Done::Connected { conn } = it.done { Some(conn) } else { None }
            });
        }
        let client = client.expect("connected");
        ring.submit(&mut vec![Effect::Recv {
            conn: client,
            most: 16,
            into: Vec::new(),
            tag: Tag(5),
        }]);
        let pid = ring.spawns.get(ring.spawning[&Tag(1)]).expect("in flight").pid;
        let began = Instant::now();
        drop(ring);
        assert!(began.elapsed() < LETTING_GO, "{:?}", began.elapsed());
        // Reaped: no process of this pid is a child of this one any more.
        assert!(blaze_sys::linux::task::waitpid(pid, blaze_sys::linux::WaitOptions::NO_HANG).is_err());
        assert!(!root.join("api.sock").exists());
    }

    /// A file kept open is in the driver's half of the table, and its reads and appends name
    /// the slot; forgetting it empties the slot for the next.
    #[test]
    fn kept_files_are_registered() {
        let root = dir("uring-fixed");
        let mut driver = Uring::new(&root).unwrap();
        let name = |it: &str| FileName::new(it).unwrap();
        let mut effects = vec![
            Effect::Append { file: name("a"), bytes: b"one".to_vec(), tag: Tag(1) },
            Effect::Append { file: name("b"), bytes: b"two".to_vec(), tag: Tag(2) },
        ];
        let mut seen = Vec::new();
        run_until_idle(&mut driver, &mut effects, |done, _| seen.push(done.done))
        .expect("the effects end");
        assert_eq!(seen, [Done::Appended, Done::Appended]);
        let slot = |driver: &Uring, it: &str| {
            driver.kept.get(driver.names[&name(it)]).expect("kept").fixed.slot
        };
        let (a, b) = (slot(&driver, "a").expect("a slot"), slot(&driver, "b").expect("a slot"));
        assert!(a != b && a < driver.table.ours && b < driver.table.ours, "{a} {b}");
        let free = driver.table.free.borrow().len();
        let mut effects = vec![
            Effect::Read { file: name("a"), at: 0, len: 3, tag: Tag(3) },
            Effect::Remove { file: name("b"), tag: Tag(4) },
        ];
        // Independent SQEs (Read on "a", Remove on "b") may complete in either order on io_uring.
        let mut seen = Vec::new();
        run_until_idle(&mut driver, &mut effects, |done, _| seen.push((done.tag, done.done)))
            .expect("the effects end");
        seen.sort_by_key(|(tag, _)| *tag);
        assert_eq!(seen, [(Tag(3), Done::Read(b"one".to_vec())), (Tag(4), Done::Removed)]);
        // The slot is emptied through the ring, a close no effect waits for.
        let deadline = Instant::now() + Duration::from_secs(5);
        while driver.table.free.borrow().len() < free + 1 && Instant::now() < deadline {
            driver.poll(&mut Vec::new(), Deadline::after(driver.now(), Duration::from_millis(1)));
        }
        assert_eq!((driver.table.free.borrow().len(), driver.closes), (free + 1, 0));
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// The kernel's submission thread sleeps once idle; a request written after is still
    /// taken, the thread woken by the enter that says so.
    #[test]
    fn a_sleeping_submission_thread_is_woken() {
        let root = dir("uring-sqpoll");
        let mut driver = Uring::new(&root).unwrap();
        let file = FileName::new("log").unwrap();
        for n in 0..3u8 {
            blaze_spin::SpinWait::within(
                "the submission thread to sleep, past its idle time",
                Duration::from_millis(u64::from(SQ_THREAD_IDLE_MS) * 100),
                || driver.ring.flags() & SQ_NEED_WAKEUP != 0,
            );
            let began = Instant::now();
            let mut effects =
                vec![Effect::Append { file: file.clone(), bytes: vec![n], tag: Tag(n.into()) }];
            let mut seen = Vec::new();
            run_until_idle(&mut driver, &mut effects, |done, _| seen.push(done.done))
            .expect("the effects end");
            assert_eq!(seen, [Done::Appended]);
            assert!(began.elapsed() < Duration::from_secs(1), "{:?}", began.elapsed());
        }
        assert_eq!(std::fs::read(root.join("log")).unwrap(), [0, 1, 2]);
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// The invariant: a [`crate::Waker`]'s wake ends the poll under way while the ring's thread
    /// is parked in the kernel with no work off the ring, first with nothing in flight (a poll
    /// then waits for the wake, to its deadline, rather than returning at once and spinning its
    /// caller), then with a timer far past the deadline in flight. Each wake comes once the
    /// thread has parked and had time to enter the kernel, so it is the eventfd's write, not the
    /// `asked` look before the enter, that ends the wait.
    ///
    /// Its control is the driver before the fix, where the eventfd was read only while work off
    /// the ring was out (`Uring::offloaded`): the first poll returned at once and never parked
    /// (the waking thread times out waiting for it), and with that skipped the second slept to
    /// its deadline. That lost wake is why blaze-http's driver thread on Linux slept to an old
    /// deadline with a request in its inbox (the registry client's
    /// `requests_reuse_a_pooled_connection_and_a_refused_one_says_where`, "no answer ... in 10s").
    #[test]
    fn a_wake_ends_a_wait_parked_in_the_kernel() {
        const BOUND: Duration = Duration::from_secs(20);
        /// How long the waking thread lets the parked thread get into `io_uring_enter`.
        const SETTLE: Duration = Duration::from_millis(100);
        let root = dir("uring-wake");
        std::fs::create_dir_all(&root).unwrap();
        let mut driver = Uring::new(&root).unwrap();
        let waker = driver.waker().expect("the ring driver has a waker");
        for timer_in_flight in [false, true] {
            if timer_in_flight {
                let mut effects = vec![Effect::Timer { after: BOUND * 2, tag: Tag(1) }];
                driver.submit(&mut effects);
            }
            assert_eq!(driver.in_flight(), usize::from(timer_in_flight));
            // clone: the wake's count and the waker, for the waking thread.
            let (parked, waker) = (Arc::clone(&driver.offload.wake), waker.clone());
            let waking = std::thread::spawn(move || {
                blaze_spin::SpinWait::within("the ring's thread to park", BOUND, || {
                    parked.parked.load(Ordering::SeqCst)
                });
                let clock = Monotonic::new();
                wait::sleep_until(
                    "the parked ring's thread to enter the kernel",
                    Deadline::after(clock.now(), SETTLE),
                    &clock,
                )
                .unwrap();
                waker.wake();
            });
            let began = Instant::now();
            let mut out = Vec::new();
            driver.poll(&mut out, Deadline::after(driver.now(), BOUND));
            let waited = began.elapsed();
            waking.join().expect("the waking thread saw the ring's thread park, and woke it");
            assert!(out.is_empty(), "a wake completes nothing: {out:?}");
            assert!(
                waited >= SETTLE && waited < BOUND / 2,
                "with a timer in flight: {timer_in_flight}, the poll waited {waited:?}: the wake did not end it"
            );
        }
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// The invariant: a write at an offset goes through the page cache whatever its size and
    /// alignment, so it completes without waiting for a device. Writes of 8 MiB at multiples
    /// of 8 MiB (a linked image's runs, as an edit's output is placed) and one unaligned: the
    /// open of each asks for no `O_DIRECT`, each is one buffered write on its slot, and each
    /// reads back as written. Its control is
    /// `the_oracle_catches_a_write_at_an_offset_opened_around_the_cache`.
    #[test]
    fn a_write_at_an_offset_goes_through_the_page_cache() {
        const RUN: usize = 8 << 20;
        let root = dir("uring-buffered-runs");
        std::fs::create_dir_all(root.join("build")).unwrap();
        let mut driver = Uring::new(&root).unwrap();
        let image = FileName::new("build/image").unwrap();
        let count = 3;
        let bytes = |n: usize| -> Vec<u8> { (0..RUN).map(|at| (at * 31 + n * 7).to_le_bytes()[0]).collect() };
        std::fs::write(root.join("build/image"), b"").unwrap();
        let mut effects: Vec<Effect> = (0..count)
            .map(|n| Effect::WriteAt {
                file: image.clone(),
                at: crate::wide_len(n * RUN),
                bytes: bytes(n),
                tag: Tag(crate::wide_len(n)),
            })
            .collect();
        let odd = crate::wide_len(count * RUN) + 7;
        effects.push(Effect::WriteAt {
            file: image.clone(),
            at: odd,
            bytes: vec![9; RUN + 1],
            tag: Tag(99),
        });
        driver.submit(&mut effects);
        let writes: Vec<Id> = (driver.ops.iter())
            .filter(|(_, hot)| hot.kind == Kind::WriteAt)
            .map(|(id, _)| id)
            .collect();
        assert_eq!(writes.len(), count + 1);
        for id in writes {
            let mut sqes = [Sqe::default(); ops::LINKS];
            let n = driver.path_sqes(id, &mut sqes).expect("path request");
            assert_eq!(around_the_cache(&sqes[..n]), None);
        }
        let mut seen = Vec::new();
        run_until_idle(&mut driver, &mut effects, |done, _| seen.push(done.done))
        .expect("the effects end");
        assert_eq!(seen, vec![Done::Written; count + 1]);
        let file = std::fs::read(root.join("build/image")).unwrap();
        for n in 0..count {
            assert!(file[n * RUN..(n + 1) * RUN] == bytes(n), "run {n}");
        }
        assert!(file[usize::try_from(odd).unwrap()..].iter().all(|&it| it == 9));
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// Which of a request's `sqes` goes around the page cache, and how: an open with
    /// `O_DIRECT`, or a write from a registered buffer (`IORING_OP_WRITE_FIXED`, 5). The oracle
    /// of `a_write_at_an_offset_goes_through_the_page_cache`.
    fn around_the_cache(sqes: &[Sqe]) -> Option<String> {
        sqes.iter().find_map(|sqe| match sqe.opcode {
            OP_OPENAT if sqe.op_flags & OpenFlags::DIRECT.bits() != 0 => {
                Some("an open asks for O_DIRECT".to_owned())
            }
            5 => Some("a write is from a registered buffer (WRITE_FIXED)".to_owned()),
            _ => None,
        })
    }

    /// The planted bug: the chain the driver made until 2026-11-11 for a write of a MiB or
    /// more at a sector's offset, its open `O_DIRECT`. The oracle names it.
    #[test]
    fn the_oracle_catches_a_write_at_an_offset_opened_around_the_cache() {
        let planted = Sqe {
            opcode: OP_OPENAT,
            op_flags: (OpenFlags::WRITE | OpenFlags::DIRECT).bits(),
            ..Sqe::default()
        };
        let write = Sqe { opcode: OP_WRITE, ..Sqe::default() };
        let said = around_the_cache(&[planted, write]);
        assert_eq!(said.as_deref(), Some("an open asks for O_DIRECT"));
        let fixed = Sqe { opcode: 5, ..Sqe::default() };
        assert!(around_the_cache(&[fixed]).is_some_and(|it| it.contains("WRITE_FIXED")));
        let buffered = Sqe { opcode: OP_OPENAT, op_flags: OpenFlags::WRITE.bits(), ..Sqe::default() };
        assert_eq!(around_the_cache(&[buffered, write]), None);
    }

    /// Many sends, one after another, received by one multishot receive through a ring of
    /// fewer buffers than they fill, in order and whole.
    #[test]
    fn one_receive_takes_many_messages_through_few_buffers() {
        let root = dir("uring-multishot");
        let mut ring = Uring::new(&root).unwrap();
        let at = Address::Unix(FileName::new("s.sock").unwrap());
        let message = |n: usize| -> Vec<u8> { (0..4096).map(|at| (at + n).to_le_bytes()[0]).collect() };
        let messages = 4 * usize::from(RECV_BUFFERS) * RECV_BUFFER / 4096;
        let mut effects = vec![
            Effect::Listen { at: at.clone(), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) },
            Effect::Connect { at, options: crate::sockopt::Tcp::DEFAULT, tag: Tag(2) },
        ];
        let (mut server, mut client) = (None, None);
        let (mut sent, mut got) = (0, Vec::new());
        let mut tag = 10;
        run_until_idle(&mut ring, &mut effects, |done, effects| {
            let mut next = || {
                tag += 1;
                Tag(tag)
            };
            match &done.done {
                Done::Accepted { conn } => server = Some(*conn),
                Done::Connected { conn } => client = Some(*conn),
                Done::Sent(_) => sent += 1,
                Done::Read(bytes) => {
                    assert!(!bytes.is_empty(), "ended after {} bytes", got.len());
                    got.extend_from_slice(bytes);
                }
                Done::Unlistened | Done::HungUp => {}
                other => panic!("{other:?}"),
            }
            let (Some(server), Some(client)) = (server, client) else { return };
            if matches!(done.done, Done::Accepted { .. } | Done::Connected { .. }) {
                effects.push(Effect::Recv {
                    conn: server,
                    most: 64 << 10,
                    into: Vec::new(),
                    tag: next(),
                });
                effects.push(Effect::Send { conn: client, bytes: message(0), tag: next() });
                return;
            }
            if matches!(done.done, Done::Sent(_)) && sent < messages {
                effects.push(Effect::Send { conn: client, bytes: message(sent), tag: next() });
            }
            if matches!(done.done, Done::Read(_)) {
                if got.len() < messages * 4096 {
                    effects.push(Effect::Recv {
                        conn: server,
                        most: 64 << 10,
                        into: Vec::new(),
                        tag: next(),
                    });
                } else {
                    effects.push(Effect::Hangup { conn: client, tag: next() });
                    effects.push(Effect::Hangup { conn: server, tag: next() });
                    effects.push(Effect::Unlisten { tag: Tag(1) });
                }
            }
        }).expect("the effects end");
        assert_eq!(sent, messages);
        let wanted: Vec<u8> = (0..messages).flat_map(message).collect();
        assert!(got == wanted, "{} bytes of {}", got.len(), wanted.len());
        assert_eq!(ring.in_flight(), 0);
        assert!(ring.conns.is_empty());
        drop(ring);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// A whole file's write is one linked chain: written, synced, renamed over the old and the
    /// directory synced. Where the rename fails the old is as it was and no temporary is left;
    /// a rename across directories is linked to both directories' syncs.
    #[test]
    fn a_linked_write_whose_rename_fails_leaves_the_old() {
        let root = dir("uring-linked");
        std::fs::create_dir_all(root.join("out/blocked")).unwrap();
        std::fs::write(root.join("out/blocked/kept"), b"old").unwrap();
        std::fs::write(root.join("out/file"), b"old").unwrap();
        let mut driver = Uring::new(&root).unwrap();
        let name = |it: &str| FileName::new(it).unwrap();
        let mut effects = vec![
            Effect::Write { file: name("out/blocked"), bytes: b"new".to_vec(), tag: Tag(1) },
            Effect::Write { file: name("out/file"), bytes: vec![5; 3 << 20], tag: Tag(2) },
            Effect::Write { file: name("out/fresh"), bytes: Vec::new(), tag: Tag(3) },
        ];
        let mut seen = BTreeMap::new();
        run_until_idle(&mut driver, &mut effects, |done, _| {
            _ = seen.insert(done.tag.0, shown(&done.done))
        }).expect("the effects end");
        assert_eq!(
            seen,
            BTreeMap::from([
                (1, "failed".to_owned()),
                (2, "Written".to_owned()),
                (3, "Written".to_owned())
            ])
        );
        assert_eq!(std::fs::read(root.join("out/blocked/kept")).unwrap(), b"old");
        assert_eq!(std::fs::read(root.join("out/file")).unwrap(), vec![5; 3 << 20]);
        assert_eq!(std::fs::read(root.join("out/fresh")).unwrap(), b"");
        let mut left: Vec<String> = std::fs::read_dir(root.join("out"))
            .unwrap()
            .map(|it| it.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        left.sort();
        assert_eq!(left, ["blocked", "file", "fresh"]);
        let mut effects = vec![
            Effect::Rename { from: name("out/file"), to: name("moved/file"), tag: Tag(4) },
            Effect::Rename { from: name("out/missing"), to: name("out/other"), tag: Tag(5) },
        ];
        let mut seen = BTreeMap::new();
        run_until_idle(&mut driver, &mut effects, |done, _| {
            _ = seen.insert(done.tag.0, shown(&done.done))
        }).expect("the effects end");
        assert_eq!(seen, BTreeMap::from([(4, "Renamed".to_owned()), (5, "failed".to_owned())]));
        assert_eq!(std::fs::read(root.join("moved/file")).unwrap().len(), 3 << 20);
        assert!(!root.join("out/file").exists());
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// `files` files of 8 bytes in directories of 100 under `src`, one of them executable; a
    /// file at the top; a symlink to a file, one to nothing and one to a directory; a directory
    /// that can be searched and not read, with a file in it. The names to stamp of it: every
    /// file (one through the directory's link), directories, the links, and names with nothing
    /// there (under a file, under a dangling link, through the directory's link). Undone by
    /// [`unsweep`].
    fn sweep_tree(root: &Path, files: usize) -> Arc<Names> {
        let mut names = Names::default();
        for n in 0..files {
            if n % 100 == 0 {
                std::fs::create_dir_all(root.join(format!("src/d{}", n / 100))).unwrap();
            }
            let name = format!("src/d{}/f{n}.rs", n / 100);
            std::fs::write(root.join(&name), crate::wide_len(n).to_le_bytes()).unwrap();
            assert!(names.push_str(&name));
        }
        std::os::unix::fs::symlink("d0/f0.rs", root.join("src/link")).unwrap();
        std::os::unix::fs::symlink("nowhere", root.join("src/dangling")).unwrap();
        std::os::unix::fs::symlink("d0", root.join("src/via")).unwrap();
        crate::fs::set_mode(&root.join("src/d0/f1.rs"), 0o755).unwrap();
        std::fs::write(root.join("top.rs"), b"top").unwrap();
        std::fs::create_dir_all(root.join("src/sealed")).unwrap();
        std::fs::write(root.join("src/sealed/inside.rs"), b"in").unwrap();
        crate::fs::set_mode(&root.join("src/sealed"), 0o111).unwrap();
        let others = [
            "src",
            "src/d0",
            "src/link",
            "src/dangling",
            "src/via",
            "src/via/f0.rs",
            "top.rs",
            "src/sealed",
            "src/sealed/inside.rs",
        ];
        for name in GONE.iter().chain(&others) {
            assert!(names.push_str(name));
        }
        Arc::new(names)
    }

    /// Files of [`sweep_tree`]'s besides the `files` in `src/d*`.
    const OTHER_FILES: usize = 3;

    /// Removes what [`sweep_tree`] made.
    fn unsweep(root: &Path) {
        crate::fs::set_mode(&root.join("src/sealed"), 0o755).unwrap();
        std::fs::remove_dir_all(root).unwrap();
    }

    const GONE: [&str; 5] = [
        "src/missing",
        "src/d0/f0.rs/under-a-file",
        "gone/deep/name",
        "src/dangling/name",
        "src/via/missing",
    ];

    /// The stampers' sweep, over many chunks and directories, gives name by name the stamps of
    /// the reference sweep's `fstatat`s of whole names: files, directories, links not followed
    /// (but followed as a directory on the way), the mode's bits, a directory searched and not
    /// read, and names with nothing there gone.
    #[test]
    fn a_sweep_stamps_as_the_reference_does() {
        let root = dir("uring-stamp");
        let names = sweep_tree(&root, 10_000);
        assert!(names.len() > 8 * STAMP_CHUNK);
        let reference = crate::fs::stamps(&root, &names).unwrap();
        let mut driver = Uring::new(&root).unwrap();
        let mut effects = vec![Effect::Stamp { files: names.clone(), tag: Tag(1) }];
        let mut seen = Vec::new();
        run_until_idle(&mut driver, &mut effects, |done, _| seen.push(done))
        .expect("the effects end");
        let [Completion { tag: Tag(1), done: Done::Stamped(stamps) }] = &seen[..] else {
            panic!("{seen:?}")
        };
        assert_eq!(stamps.len(), names.len());
        for (at, (ours, theirs)) in stamps.iter().zip(&reference).enumerate() {
            assert_eq!(ours, theirs, "{}", names.get(at));
        }
        let of = |name: &str| stamps[names.iter().position(|it| it == name).expect("stamped")];
        assert_eq!(stamps.iter().filter(|it| it.is_file()).count(), 10_000 + OTHER_FILES);
        assert!(stamps.iter().all(|it| !it.is_unknown()));
        assert!(of("src").is_dir() && of("src/d0").is_dir() && of("src/sealed").is_dir());
        assert!(
            of("src/link").is_link() && of("src/dangling").is_link() && of("src/via").is_link()
        );
        assert_eq!(of("src/via/f0.rs"), of("src/d0/f0.rs"));
        assert!(of("src/d0/f1.rs").executable() && !of("src/d0/f0.rs").executable());
        assert_eq!(
            (of("src/d0/f3.rs").size, of("top.rs").size, of("src/sealed/inside.rs").size),
            (8, 3, 2)
        );
        for gone in GONE {
            assert_eq!(of(gone), Stamp::GONE, "{gone}");
        }
        assert_eq!(driver.in_flight(), 0);
        drop(driver);
        unsweep(&root);
    }

    /// A stamper starts when it is first sent work, never before: a driver asked no sweep or
    /// listing starts none, a sweep of one name one, a listing the next one in turn, and a
    /// sweep of `k` chunks the first `k`, up to one a core. Before 2026-11-17 the first sweep
    /// started one a core, and on a 64-core machine a no-op `blaze check` held 64 malloc
    /// arenas for one file's stamp (153 MB peak, 23 MB without them).
    #[test]
    fn stampers_start_as_their_work_asks_up_to_one_a_core() {
        let root = dir("uring-stamp-lazy");
        let tree = sweep_tree(&root, 5_000);
        let cores = std::thread::available_parallelism().map_or(1, |it| it.get());
        let first = |count: usize| {
            let mut names = Names::default();
            for at in 0..count {
                assert!(names.push_str(tree.get(at)));
            }
            Arc::new(names)
        };
        let started = |driver: &Uring| driver.stampers.as_ref().map_or(0, Stampers::started);
        let mut driver = Uring::new(&root).unwrap();
        let ask = |driver: &mut Uring, effect: Effect| {
            let mut effects = vec![effect];
            let mut seen = Vec::new();
            run_until_idle(driver, &mut effects, |done, _| seen.push(done))
                .expect("the effects end");
            let [Completion { done: Done::Stamped(_) | Done::Entries(_), .. }] = &seen[..] else {
                panic!("{seen:?}")
            };
        };
        assert_eq!(started(&driver), 0, "a driver asked nothing");
        ask(&mut driver, Effect::Stamp { files: first(0), tag: Tag(1) });
        assert_eq!(started(&driver), 0, "a sweep of no names, answered on the ring");
        ask(&mut driver, Effect::Stamp { files: first(1), tag: Tag(2) });
        assert_eq!(started(&driver), 1, "a sweep of one name");
        let src = || FileName::new("src/d0").unwrap().into();
        ask(&mut driver, Effect::Entries { dir: src(), tag: Tag(3) });
        assert_eq!(started(&driver), 1, "a listing, on stamper 0");
        ask(&mut driver, Effect::Entries { dir: src(), tag: Tag(4) });
        assert_eq!(started(&driver), 2.min(cores), "a second listing, on stamper 1");
        ask(&mut driver, Effect::Stamp { files: first(3 * STAMP_CHUNK), tag: Tag(5) });
        assert_eq!(started(&driver), 3.min(cores), "a sweep of three chunks");
        assert!(crate::chunks_for(tree.len(), STAMP_CHUNK) >= 64, "chunks for 64 cores");
        ask(&mut driver, Effect::Stamp { files: Arc::clone(&tree), tag: Tag(6) });
        assert_eq!(started(&driver), crate::chunks_for(tree.len(), STAMP_CHUNK).min(cores), "every chunk");
        assert_eq!(driver.in_flight(), 0);
        drop(driver);
        unsweep(&root);
    }

    /// The allocation budget of sweeps and listings: nothing per name on a stamper; on the
    /// ring's thread, the root's name to open, the job and its result per sweep (a restart's,
    /// not the warm loop's), however many names, and for either at most one block of a
    /// stamper's channel now and then. The wake's read allocates nothing.
    #[test]
    fn a_sweep_allocates_per_sweep_not_per_name() {
        let root = dir("uring-stamp-alloc");
        let names = sweep_tree(&root, 2_000);
        let fd = open_dir(&root).unwrap();
        let mut parent = Vec::with_capacity(blaze_sys::posix::proc::PATH_MAX.unsigned_abs().to_usize());
        let mut stamps = vec![Stamp::UNKNOWN; names.len()];
        blaze_alloc_count::assert_at_most(0, "stamp_names", || {
            stamp_names(fd.as_raw_fd(), &names, 0..names.len(), &mut parent, |at, stamp| {
                stamps[at] = stamp
            });
        });
        assert!(stamps.iter().all(|it| !it.is_unknown()));
        let mut driver = Uring::new(&root).unwrap();
        for round in 0..3 {
            let mut effects = Vec::with_capacity(1);
            effects.push(Effect::Stamp { files: names.clone(), tag: Tag(round) });
            // The first starts the stampers.
            match round {
                0 => driver.submit(&mut effects),
                _ => blaze_alloc_count::assert_at_most(4, "submitting a sweep", || {
                    driver.submit(&mut effects)
                }),
            }
            let mut seen = 0;
            run_until_idle(&mut driver, &mut Vec::new(), |done, _| {
                assert!(matches!(done.done, Done::Stamped(_)), "{done:?}");
                seen += 1;
            }).expect("the effects end");
            assert_eq!(seen, 1);
        }
        for round in 0..3 {
            let mut effects = Vec::with_capacity(1);
            effects.push(Effect::Entries {
                dir: FileName::new("src/d0").unwrap().into(),
                tag: Tag(10 + round),
            });
            blaze_alloc_count::assert_at_most(1, "submitting a listing", || {
                driver.submit(&mut effects)
            });
            let mut seen = 0;
            run_until_idle(&mut driver, &mut Vec::new(), |done, _| {
                assert!(matches!(done.done, Done::Entries(_)), "{done:?}");
                seen += 1;
            }).expect("the effects end");
            assert_eq!(seen, 1);
        }
        drop(driver);
        unsweep(&root);
    }

    /// Two sweeps in flight at once, with an empty one, an append, a timer and a listing of
    /// entries among them: each ends as the reference has it. A sweep of a root not there
    /// fails, naming it.
    #[test]
    fn sweeps_in_flight_together_and_with_other_effects() {
        let root = dir("uring-stamps");
        let names = sweep_tree(&root, 6_000);
        let mut reversed = Names::default();
        for at in (0..names.len()).rev() {
            assert!(reversed.push_str(names.get(at)));
        }
        let reference = crate::fs::stamps(&root, &names).unwrap();
        let src: crate::DirName = FileName::new("src").unwrap().into();
        let entries = crate::fs::entries(&root.join("src"), &src).unwrap();
        let mut invalid = Names::default();
        invalid.push_checked("../outside");
        let mut driver = Uring::new(&root).unwrap();
        let mut effects = vec![
            Effect::Stamp { files: names.clone(), tag: Tag(1) },
            Effect::Append {
                file: FileName::new("log").unwrap(),
                bytes: b"x".to_vec(),
                tag: Tag(2),
            },
            Effect::Stamp { files: Arc::new(reversed), tag: Tag(3) },
            Effect::Stamp { files: Arc::default(), tag: Tag(4) },
            Effect::Timer { after: Duration::from_millis(1), tag: Tag(5) },
            Effect::Entries { dir: src, tag: Tag(6) },
            Effect::Entries { dir: FileName::new("src/missing").unwrap().into(), tag: Tag(7) },
            Effect::Stamp { files: Arc::new(invalid), tag: Tag(8) },
        ];
        driver.submit(&mut effects);
        assert_eq!(driver.in_flight(), 8);
        assert_eq!(driver.offload.out, 4, "two sweeps and two listings off the ring");
        let mut seen = BTreeMap::new();
        run_until_idle(&mut driver, &mut Vec::new(), |done, _| {
            _ = seen.insert(done.tag.0, done.done)
        }).expect("the effects end");
        assert!(seen[&1] == Done::Stamped(reference.clone()), "the first sweep");
        let mut backwards = reference;
        backwards.reverse();
        assert!(seen[&3] == Done::Stamped(backwards), "the reversed sweep");
        assert_eq!(seen[&2], Done::Appended);
        assert_eq!(seen[&4], Done::Stamped(Vec::new()));
        assert_eq!(seen[&5], Done::Fired);
        assert_eq!(seen[&6], Done::Entries(Box::new(entries)));
        assert!(matches!(&seen[&7], Done::Failed(_)), "{:?}", seen[&7]);
        assert!(matches!(&seen[&8], Done::Failed(IoError(why)) if why.contains("invalid stamp name")));
        assert_eq!(driver.in_flight(), 0);
        drop(driver);

        let nowhere = dir("uring-stamp-no-root");
        let mut driver = Uring::new(&nowhere).unwrap();
        let mut effects = vec![Effect::Stamp { files: names, tag: Tag(1) }];
        let mut seen = Vec::new();
        run_until_idle(&mut driver, &mut effects, |done, _| seen.push(done.done))
        .expect("the effects end");
        let [Done::Failed(why)] = &seen[..] else { panic!("{seen:?}") };
        assert!(why.0.contains(&*nowhere.to_string_lossy()), "{why}");
        unsweep(&root);
    }

    /// the budget, a warm sweep of 100 000 tracked names in 50 ms,
    /// and the speed of light: the kernel's own
    /// work for every name, measured as one thread's plain `statx` calls of them, over the
    /// cores. The sweep comes within 10% of it; the reference sweep's time is printed beside.
    #[test]
    #[ignore = "a benchmark: makes 100 000 files and times sweeps of them"]
    fn a_sweep_of_100k_names_is_within_the_restart_budget() {
        let root = dir("uring-stamp-bench");
        let names = sweep_tree(&root, 100_000);
        let mut driver = Uring::new(&root).unwrap();
        let mut best = Duration::MAX;
        for round in 0..6 {
            let began = Instant::now();
            let mut effects = vec![Effect::Stamp { files: names.clone(), tag: Tag(round) }];
            let mut stamped = 0;
            run_until_idle(&mut driver, &mut effects, |done, _| match done.done {
                Done::Stamped(stamps) => stamped = stamps.len(),
                other => panic!("{other:?}"),
            }).expect("the effects end");
            assert_eq!(stamped, names.len());
            // The first warms the caches, as a daemon's earlier life has.
            if round > 0 {
                best = best.min(began.elapsed());
            }
        }
        let began = Instant::now();
        crate::fs::stamps(&root, &names).unwrap();
        let threads = began.elapsed();
        let dir = open_dir(&root).unwrap();
        let mut one = Duration::MAX;
        for _ in 0..3 {
            let began = Instant::now();
            for at in 0..names.len() {
                core::hint::black_box(statx_at(dir.as_raw_fd(), names.with_nul(at)));
            }
            one = one.min(began.elapsed());
        }
        let cores = std::thread::available_parallelism().map_or(1, |it| it.get());
        let light = one / u32::try_from(cores).unwrap();
        eprintln!(
            "100 000 names: the stampers {best:?}, the speed of light {light:?} ({one:?} on one \
             core of {cores}), the reference on threads {threads:?}"
        );
        assert!(best < Duration::from_millis(50), "{best:?}");
        assert!(best.as_secs_f64() * 0.9 <= light.as_secs_f64(), "{best:?} against {light:?}");
        drop(driver);
        unsweep(&root);
    }

    /// The invariant (`Uring::holds`): with inotify, whose start is a walk of the tree, the
    /// submit that starts a watch walks nothing (the start is out on the walker as it returns),
    /// and a stat of the watched directory asked right after the watch, as a watcher confirms
    /// one, is answered only once the watch is in place. The walker waits at a gate the test
    /// holds, so the stat is asked while the watch is provably not in place: the driver holds
    /// it until the test lets the walk through, and the control, nothing held, answers it
    /// before.
    #[test]
    fn a_look_under_a_starting_watch_waits_for_its_walk() {
        fn in_place_at_stat(holds_nothing: bool) -> bool {
            let root = dir(&format!("uring-starting-{holds_nothing}"));
            std::fs::create_dir_all(root.join("src/deep")).unwrap();
            let src = FileName::new("src").unwrap();
            let mut driver = Uring::new(&root).unwrap();
            let (open, gate) = crate::chan::unbounded();
            driver.walk_gate = Some(gate);
            crate::watch::FANOTIFY_REFUSED.set(true);
            crate::watch::HOLDS_NOTHING.set(holds_nothing);
            driver.submit(&mut vec![
                Effect::Watch { dir: src.clone(), tag: Tag(1) },
                Effect::Stat { file: src.clone(), tag: Tag(2) },
            ]);
            crate::watch::FANOTIFY_REFUSED.set(false);
            assert!(
                driver.starting.contains_key(&Tag(1)) && !driver.watches.contains_key(&Tag(1)),
                "the submit walked the tree"
            );
            // A held stat is answered only after the walk, which waits at the gate: let it
            // through. A stat not held is answered with the gate shut, so before the walk.
            let held = driver.held.iter().any(|it| it.tag() == Tag(2));
            if held {
                open.send(()).unwrap();
            }
            let (mut out, mut at_stat) = (Vec::new(), None);
            let deadline = Instant::now() + Duration::from_secs(30);
            while at_stat.is_none() {
                assert!(Instant::now() < deadline, "the stat never came (held: {held})");
                driver.poll(&mut out, Deadline::after(driver.now(), Duration::from_millis(50)));
                for it in out.drain(..) {
                    match (it.tag.0, it.done) {
                        (2, Done::Stat(Some(_))) => {
                            at_stat = Some(driver.watches.contains_key(&Tag(1)));
                        }
                        (1, Done::Changed { .. }) => {}
                        other => panic!("{other:?}"),
                    }
                }
            }
            // Every walk through from here, the start's among them where it waits still.
            drop(open);
            crate::watch::HOLDS_NOTHING.set(false);
            let mut ended = false;
            run_until_idle(&mut driver, &mut vec![Effect::Unwatch { tag: Tag(1) }], |it, _| {
                match (it.tag.0, it.done) {
                    (1, Done::Unwatched) => ended = true,
                    (1, Done::Changed { .. }) => {}
                    other => panic!("{other:?}"),
                }
            })
            .expect("the effects end");
            assert!(ended && driver.in_flight() == 0);
            drop(driver);
            std::fs::remove_dir_all(root).unwrap();
            at_stat.expect("polled until the stat came")
        }
        assert!(in_place_at_stat(false), "the stat was answered before the watch was in place");
        assert!(!in_place_at_stat(true), "the control was not caught");
    }

    /// Keep the walker under the test's control. Starts occupy their slots until the test
    /// supplies a result. No worker thread can complete a grow incidentally.
    fn controlled_walker(root: &Path, starts: usize) -> (Uring, crate::chan::Receiver<Walking>) {
        std::fs::create_dir_all(root).unwrap();
        let mut driver = Uring::new(root).unwrap();
        let (inbox, jobs) = crate::chan::bounded(STARTS);
        let (_told, done) = crate::chan::bounded(STARTS);
        driver.walker = Some(Walker { inbox, done });
        for n in 0..starts {
            driver.starting.insert(
                Tag(crate::wide_len(n)),
                Starting {
                    dir: FileName::new("starting").unwrap(),
                    first: None,
                    flushes: Vec::new(),
                    stop: false,
                },
            );
        }
        (driver, jobs)
    }

    fn pending_watch(driver: &mut Uring, name: &str) -> Handle<Watching> {
        let dir = FileName::new(name).unwrap();
        let path = driver.root.join(name);
        std::fs::create_dir(&path).unwrap();
        crate::watch::FANOTIFY_REFUSED.set(true);
        let tree = crate::watch::Tree::reusing(None, &driver.root, &dir, true);
        crate::watch::FANOTIFY_REFUSED.set(false);
        let mut tree = tree.unwrap();
        std::fs::create_dir(path.join("new")).unwrap();
        let mut buffer = driver.buffer();
        tree.drain(&mut buffer, |_| {}).unwrap();
        assert!(tree.pending());
        driver.watchings.insert(Watching {
            tree,
            buffer,
            stopping: false,
            queued: false,
            flushes: Vec::new(),
            journal: None,
        })
    }

    #[test]
    fn a_watch_tag_is_reserved_from_start_to_end() {
        fn reject_duplicates(driver: &mut Uring, tag: Tag) {
            let other = FileName::new("other").unwrap();
            let error = driver.watch(tag, other, None).unwrap_err();
            assert_eq!(error.kind(), io::ErrorKind::AlreadyExists);
            assert_eq!(driver.pressure(tag).unwrap_err().kind(), io::ErrorKind::AlreadyExists);
        }

        let root = dir("uring-duplicate-watch");
        let (mut driver, jobs) = controlled_walker(&root, 0);
        let tag = Tag(1);
        std::fs::create_dir(root.join("src")).unwrap();
        crate::watch::FANOTIFY_REFUSED.set(true);
        let start = driver.watch(tag, FileName::new("src").unwrap(), None);
        crate::watch::FANOTIFY_REFUSED.set(false);
        start.unwrap();
        reject_duplicates(&mut driver, tag);
        assert_eq!(driver.starting.get(&tag).unwrap().dir.as_str(), "src");
        let Ok(Walking::Start(original, walk)) = jobs.try_recv() else {
            panic!("expected the original watch's start")
        };
        assert_eq!(original, tag);
        driver.started.push(Started { tag, tree: walk.run(&root) });
        driver.put_in_place();
        let id = *driver.watches.get(&tag).unwrap();
        reject_duplicates(&mut driver, tag);
        assert_eq!(driver.watches.get(&tag), Some(&id));
        assert!(jobs.try_recv().is_err());
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn a_start_releases_its_slot_to_growth_without_a_grow_completion() {
        let root = dir("uring-start-to-grow");
        let (mut driver, jobs) = controlled_walker(&root, STARTS);
        let watch = pending_watch(&mut driver, "src");
        driver.grow(Tag(100), watch);
        assert_eq!(driver.ungrown.len(), 1);
        assert_eq!(driver.grows_out, 0);
        driver.started.push(Started { tag: Tag(0), tree: Err(io::Error::other("start failed")) });
        driver.put_in_place();
        assert!(driver.ungrown.is_empty());
        assert_eq!(driver.grows_out, 1);
        assert!(matches!(
            jobs.try_recv(),
            Ok(Walking::Grow(Tag(100), bits, _)) if bits == watch.to_bits()
        ));
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn queued_growth_is_fifo_and_unique_per_watch_generation() {
        let root = dir("uring-grow-fifo");
        let (mut driver, jobs) = controlled_walker(&root, STARTS);
        let old = pending_watch(&mut driver, "old");
        driver.grow(Tag(100), old);
        drop(driver.watchings.remove(old).unwrap());
        let next = pending_watch(&mut driver, "next");
        assert_eq!(old.index(), next.index());
        assert_ne!(old.generation(), next.generation());
        let first = pending_watch(&mut driver, "first");
        driver.grow(Tag(101), first);
        driver.grow(Tag(100), next);
        driver.grow(Tag(101), first);
        assert_eq!(driver.ungrown.len(), 3);
        // Popping the stale entry and the first live entry must leave the tail in place.
        let tail: *const (Tag, Handle<Watching>) = driver.ungrown.back().unwrap();
        driver.started.push(Started { tag: Tag(0), tree: Err(io::Error::other("start failed")) });
        driver.put_in_place();
        assert_eq!(driver.ungrown.len(), 1);
        assert_eq!(driver.ungrown.front().unwrap() as *const _, tail);
        let Ok(Walking::Grow(tag, watching, grow)) = jobs.try_recv() else {
            panic!("the oldest live watch did not grow")
        };
        assert_eq!((tag, watching), (Tag(101), first.to_bits()));
        driver.merge(Grown { tag, watching, grown: grow.refused(io::Error::other("walk failed")) });
        assert!(driver.ungrown.is_empty());
        assert_eq!(driver.grows_out, 1);
        assert!(matches!(
            jobs.try_recv(),
            Ok(Walking::Grow(Tag(100), bits, _)) if bits == next.to_bits()
        ));
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// The invariant (`crate::watch`, "A directory made in"): under inotify a directory made
    /// under a watched one is watched off the loop, and a file made in it before its watch is
    /// in place is told, by the grow's own listing, before a flush asked after it is answered.
    /// The walker waits at a gate the test holds, so the file is made while the new directory
    /// provably has no watch. The control (`GROW_DROPS_FOUND`) drops what the walk finds: the
    /// file is then never told.
    #[test]
    fn a_file_made_in_a_new_directory_before_its_watch_is_heard() {
        /// Asks a flush of the watch 1 as `tag` and polls until it is answered, each name a
        /// change of the watch told into `heard`.
        fn flush(driver: &mut Uring, tag: Tag, heard: &mut Vec<FileName>) {
            driver.submit(&mut vec![Effect::Flush { watch: Tag(1), tag }]);
            poll_heard(driver, heard, |it, _| it == Some(tag));
        }
        /// Polls until `enough` says yes, asked of each flush answered and of what was heard
        /// so far, or thirty seconds pass.
        fn poll_heard(
            driver: &mut Uring,
            heard: &mut Vec<FileName>,
            mut enough: impl FnMut(Option<Tag>, &[FileName]) -> bool,
        ) {
            let (mut out, deadline) = (Vec::new(), Instant::now() + Duration::from_secs(30));
            loop {
                assert!(Instant::now() < deadline, "never came; heard {heard:?}");
                driver.poll(&mut out, Deadline::after(driver.now(), Duration::from_millis(50)));
                let mut done = false;
                for it in out.drain(..) {
                    match it.done {
                        Done::Changed { files, .. } => heard.extend(files),
                        Done::Flushed => done |= enough(Some(it.tag), heard),
                        other => panic!("{:?}: {other:?}", it.tag),
                    }
                }
                if done || enough(None, heard) {
                    return;
                }
            }
        }
        fn heard_it(drops_found: bool) -> bool {
            let root = dir(&format!("uring-grow-{drops_found}"));
            std::fs::create_dir_all(root.join("src")).unwrap();
            let file = FileName::new("src/new/deeper/lib.rs").unwrap();
            let mut driver = Uring::new(&root).unwrap();
            let (open, gate) = crate::chan::unbounded();
            driver.walk_gate = Some(gate);
            crate::watch::FANOTIFY_REFUSED.set(true);
            crate::watch::GROW_DROPS_FOUND.set(drops_found);
            driver.submit(&mut vec![Effect::Watch { dir: FileName::new("src").unwrap(), tag: Tag(1) }]);
            crate::watch::FANOTIFY_REFUSED.set(false);
            // The start's walk through; the watch is in place once a flush after it is answered.
            open.send(()).unwrap();
            let mut heard = Vec::new();
            flush(&mut driver, Tag(2), &mut heard);
            std::fs::create_dir(root.join("src/new")).unwrap();
            let new = FileName::new("src/new").unwrap();
            poll_heard(&mut driver, &mut heard, |_, heard| heard.contains(&new));
            assert_eq!(driver.grows_out, 1, "the new directory's grow is out, at the gate");
            // Made while `src/new` has no watch: the grow waits at the gate.
            std::fs::create_dir(root.join("src/new/deeper")).unwrap();
            std::fs::write(root.join(file.as_str()), b"fn f() {}").unwrap();
            open.send(()).unwrap();
            flush(&mut driver, Tag(3), &mut heard);
            let told = heard.contains(&file);
            crate::watch::GROW_DROPS_FOUND.set(false);
            drop(open);
            let mut ended = false;
            run_until_idle(&mut driver, &mut vec![Effect::Unwatch { tag: Tag(1) }], |it, _| {
                match (it.tag.0, it.done) {
                    (1, Done::Unwatched) => ended = true,
                    (1, Done::Changed { .. }) => {}
                    other => panic!("{other:?}"),
                }
            })
            .expect("the effects end");
            assert!(ended && driver.in_flight() == 0);
            drop(driver);
            std::fs::remove_dir_all(root).unwrap();
            told
        }
        assert!(
            heard_it(false),
            "a file made in a new directory before its watch was in place was never told"
        );
        assert!(!heard_it(true), "the control was not caught");
    }

    /// A journal on Linux first says the changes since a saved cursor are lost (and nothing is
    /// for no cursor), then tells a file written as a live batch, before a flush asked after
    /// it; it ends at an unwatch, as a watch does.
    #[test]
    fn a_journal_tells_what_is_lost_then_what_is_written() {
        for (since, lost) in [(Cursor::Sim { journal: 1, next: 9 }, true), (Cursor::None, false)] {
            let root = dir("uring-journal");
            std::fs::create_dir_all(root.join("src")).unwrap();
            let src = FileName::new("src").unwrap();
            let mut driver = Uring::new(&root).unwrap();
            driver.submit(&mut vec![Effect::Journal { dir: crate::DirName::Named(src.clone()), since, tag: Tag(7) }]);
            let mut done = Vec::new();
            driver.poll(&mut done, Deadline::after(driver.now(), Duration::from_secs(5)));
            let whole = lost.then_some(Lost::NoJournal);
            match done.remove(0) {
                Completion { tag: Tag(7), done: Done::Journaled(first) } => assert_eq!(
                    *first,
                    Journaled { files: Vec::new(), lost: Vec::new(), whole, itself: false, cursor: Cursor::None, caught_up: true }
                ),
                other => panic!("{other:?}"),
            }
            assert!(done.is_empty(), "{done:?}");
            assert_eq!(driver.in_flight(), 1);
            let written = FileName::new("src/new.rs").unwrap();
            std::fs::write(root.join(written.as_str()), b"fn f() {}").unwrap();
            driver.submit(&mut vec![Effect::Flush { watch: Tag(7), tag: Tag(8) }]);
            let (mut heard, mut flushed) = (Vec::new(), false);
            let deadline = Instant::now() + Duration::from_secs(10);
            while !flushed && Instant::now() < deadline {
                driver.poll(&mut done, Deadline::after(driver.now(), Duration::from_millis(50)));
                for it in done.drain(..) {
                    match (it.tag.0, it.done) {
                        (7, Done::Journaled(batch)) => {
                            assert!(batch.caught_up && batch.lost.is_empty() && batch.whole.is_none(), "{batch:?}");
                            heard.extend(batch.files);
                        }
                        (8, Done::Flushed) => {
                            assert!(heard.contains(&written), "flushed first; {heard:?}");
                            flushed = true;
                        }
                        other => panic!("{other:?}"),
                    }
                }
            }
            assert!(flushed, "the flush never came; heard {heard:?}");
            let mut ended = false;
            run_until_idle(
                &mut driver,
                &mut vec![Effect::Unwatch { tag: Tag(7) }],
                |it, _| match (it.tag.0, it.done) {
                    (7, Done::Journaled(_)) => {}
                    (7, Done::Unwatched) => ended = true,
                    other => panic!("{other:?}"),
                },
            ).expect("the effects end");
            assert!(ended);
            assert_eq!(driver.in_flight(), 0);
            drop(driver);
            std::fs::remove_dir_all(root).unwrap();
        }
    }

    /// The columns of requests answer as a map of ids does, over random starts, completions and
    /// ends of many seeds: each `user_data` names its request and link, a completion steps its
    /// own request's progress and buffer alone, and one of a request that ended (a stale
    /// completion) names nothing, even once its slot holds another; [`NOBODY`] names nothing.
    #[test]
    fn the_columns_of_requests_agree_with_a_map() {
        // A request as the model has it: its tag, whose it is, its progress, its buffer, its offset.
        type Model = (Tag, u64, u64, Vec<u8>, u64);
        let shown = |ops: &ops::Ops, id: Id| -> Option<Model> {
            let hot = ops.get(id)?;
            Some((hot.tag, hot.of, hot.done, ops.buf(id)?.clone(), ops.cold(id)?.at))
        };
        for seed in 0..64 {
            let mut rng = crate::sim::Rng::new(seed);
            let mut ours = ops::Ops::new(PENDING).unwrap();
            let mut theirs: Map<u64, Model, FixedState, Global> = Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None });
            let (mut live, mut ended): (Vec<(u64, Id)>, Vec<Id>) = (Vec::new(), Vec::new());
            for next in 0..2_000u64 {
                match rng.below(4) {
                    _ if live.is_empty() || (live.len() < 256 && rng.below(3) != 0) => {
                        let model = (
                            Tag(next),
                            next.wrapping_mul(7),
                            0,
                            next.to_le_bytes().to_vec(),
                            next * 3,
                        );
                        let cold = Cold { at: model.4, ..Cold::EMPTY };
                        let id = ours.insert(
                            Hot::new(model.0, Kind::Read, model.1),
                            model.3.clone(),
                            cold,
                        );
                        theirs.insert(next, model);
                        live.push((next, id));
                    }
                    // A completion of a request in flight, by its `user_data`: its progress moves.
                    0 | 1 => {
                        let (key, id) = live[rng.index(live.len())];
                        let link = rng.index(4);
                        let (found, at) = of_data(data(id, link));
                        assert_eq!((found, at), (id, link));
                        let got = rng.below(100);
                        ours.get_mut(found).expect("in flight").done += got;
                        ours.buf_mut(found).expect("in flight").push(u8::try_from(got).unwrap());
                        let model = theirs.get_mut(&key).expect("in flight");
                        model.2 += got;
                        model.3.push(u8::try_from(got).unwrap());
                    }
                    _ => {
                        let (key, id) = live.swap_remove(rng.index(live.len()));
                        let (hot, buf, cold) = ours.remove(id).expect("in flight");
                        let model = theirs.remove(&key).expect("in flight");
                        assert_eq!((hot.tag, hot.of, hot.done, buf, cold.at), model);
                        ended.push(id);
                    }
                }
                assert_eq!(ours.len(), theirs.len());
                if !ended.is_empty() {
                    let id = ended[rng.index(ended.len())];
                    let link = rng.index(4);
                    assert!(ours.get(of_data(data(id, link)).0).is_none(), "{id:?} ended");
                }
                assert!(ours.get(of_data(NOBODY).0).is_none());
            }
            for (key, id) in &live {
                assert_eq!(shown(&ours, *id).as_ref(), theirs.get(key));
            }
            let reused =
                ended.iter().any(|old| live.iter().any(|(_, it)| it.index() == old.index()));
            assert!(reused, "seed {seed}: no slot of an ended request holds another");
        }
    }

    /// Each request in flight, by its handle.
    /// The effects' requests in flight. The read of the wake's eventfd is the driver's own,
    /// in flight across every wait once a waker is given, and no effect's: it is left out.
    fn requests(driver: &Uring) -> Vec<Id> {
        driver.ops.iter().filter(|(_, hot)| hot.kind != Kind::Wake).map(|(id, _)| id).collect()
    }

    /// The invariant: a sync and a barrier of a file sealed read-only succeed through the
    /// ring and through the threads driver, and of a missing file make it
    /// ([`crate::fs::assert_syncs_a_sealed_file`], with its control); on the ring a file a
    /// sync kept read-only (`Kept::read_only`) is let go by the append after it, which writes
    /// through a descriptor of its own.
    #[test]
    fn a_sync_of_a_sealed_file_succeeds_on_uring_driver() {
        let root = dir("uring-sync-sealed");
        std::fs::create_dir_all(&root).unwrap();
        let mut driver = Uring::new(&root).unwrap();
        crate::fs::assert_syncs_a_sealed_file(&mut driver, &root);
        let plain = FileName::new("sealed/plain").unwrap();
        let kept = driver.names.get(&plain).copied().expect("the append's file is named");
        assert!(!driver.kept.get(kept).expect("kept").read_only, "the append's file is kept");
        drop(driver);
        let threads = dir("uring-sync-sealed-threads");
        std::fs::create_dir_all(&threads).unwrap();
        crate::fs::assert_syncs_a_sealed_file(&mut Threads::new(&threads, 2), &threads);
        std::fs::remove_dir_all(root).unwrap();
        std::fs::remove_dir_all(threads).unwrap();
    }

    /// A completion that comes after its request ended, once the request's slot holds another
    /// (a read's, a sync's, an unwatched watch's read's), is told from the other's and dropped:
    /// it completes nothing, and the other goes on to its own end.
    #[test]
    fn a_completion_of_an_ended_request_is_stale() {
        let root = dir("uring-stale");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::write(root.join("file"), b"bytes").unwrap();
        let mut driver = Uring::new(&root).unwrap();
        // A watch's read in flight as it is submitted, whatever watches it.
        driver.walks_here = true;
        let file = FileName::new("file").unwrap();
        // Kept open from here, so each request on it is its own alone.
        run_until_idle(
            &mut driver,
            &mut vec![Effect::Sync { file: file.clone(), tag: Tag(0) }],
            |_, _| {},
        ).expect("the effects end");
        driver.submit(&mut vec![Effect::Sync { file: file.clone(), tag: Tag(1) }]);
        let ids = requests(&driver);
        let [synced] = ids[..] else { panic!("{ids:?}") };
        let mut seen = Vec::new();
        run_until_idle(&mut driver, &mut Vec::new(), |done, _| seen.push(done.done))
        .expect("the effects end");
        assert_eq!(seen, [Done::Synced]);
        driver.submit(&mut vec![Effect::Read { file: file.clone(), at: 0, len: 5, tag: Tag(2) }]);
        let ids = requests(&driver);
        let [read] = ids[..] else { panic!("{ids:?}") };
        assert_eq!(read.index(), synced.index(), "the sync's slot is the read's");
        assert_ne!(read, synced);
        driver.completed(data(synced, 0), 0, 0);
        driver.completed(data(synced, 0), -i32::from(Errno::Io.raw()), 0);
        assert!(driver.ready.is_empty(), "{:?}", driver.ready);
        assert!(driver.ops.contains(read));
        let mut seen = Vec::new();
        run_until_idle(&mut driver, &mut Vec::new(), |done, _| seen.push(done.done))
        .expect("the effects end");
        assert_eq!(seen, [Done::Read(b"bytes".to_vec())]);

        let src = FileName::new("src").unwrap();
        driver.submit(&mut vec![Effect::Watch { dir: src.clone(), tag: Tag(3) }]);
        let watched = driver.watches[&Tag(3)];
        let mut seen = Vec::new();
        run_until_idle(&mut driver, &mut vec![Effect::Unwatch { tag: Tag(3) }], |done, _| {
            seen.push(done.done)
        }).expect("the effects end");
        let (last, rest) = seen.split_last().expect("unwatched");
        assert_eq!(last, &Done::Unwatched);
        assert!(rest.iter().all(|it| matches!(it, Done::Changed { .. })), "{seen:?}");
        // The two slots let go (the read's and its cancel's), both taken again.
        driver.submit(&mut vec![
            Effect::Watch { dir: src, tag: Tag(4) },
            Effect::Sync { file, tag: Tag(5) },
        ]);
        let reused = requests(&driver).into_iter().find(|it| it.index() == watched.index());
        let reused = reused.expect("the watch's read's slot is taken again");
        assert_ne!(reused, watched);
        driver.completed(data(watched, 0), 16, 0);
        driver.completed(data(watched, 0), -i32::from(Errno::Canceled.raw()), 0);
        assert!(driver.ready.is_empty(), "{:?}", driver.ready);
        assert!(driver.ops.contains(reused) && driver.watches.contains_key(&Tag(4)));
        let mut seen = BTreeMap::new();
        run_until_idle(&mut driver, &mut vec![Effect::Unwatch { tag: Tag(4) }], |done, _| {
            _ = seen.insert(done.tag.0, done.done)
        }).expect("the effects end");
        assert_eq!((seen.get(&4), seen.get(&5)), (Some(&Done::Unwatched), Some(&Done::Synced)));
        assert_eq!(driver.in_flight(), 0);
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// Polls `driver` into `out` until `enough` says it holds what is waited for, or ten
    /// seconds pass.
    fn poll_until(
        driver: &mut Uring,
        out: &mut Vec<Completion>,
        mut enough: impl FnMut(&[Completion]) -> bool,
    ) {
        let deadline = Instant::now() + Duration::from_secs(10);
        while !enough(out) && Instant::now() < deadline {
            driver.poll(out, Deadline::after(driver.now(), Duration::from_millis(50)));
        }
    }

    /// The rounds before this one open what is kept and grow what is reused.
    const WARM: u64 = 3;

    /// docs/plan/design/memory.md's budget: a warm sync, stat and read of a file kept
        /// open allocate the read's bytes and nothing else.
    #[test]
    fn a_warm_cycle_allocates_the_read_alone() {
        let root = dir("uring-warm-file");
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("cached"), b"cached bytes").unwrap();
        let mut driver = Uring::new(&root).unwrap();
        let file = FileName::new("cached").unwrap();
        let mut out = Vec::with_capacity(16);
        for round in 0..2 * WARM {
            let mut effects = Vec::with_capacity(4);
            effects.push(Effect::Sync { file: file.clone(), tag: Tag(3 * round) });
            effects.push(Effect::Stat { file: file.clone(), tag: Tag(3 * round + 1) });
            effects.push(Effect::Read {
                file: file.clone(),
                at: 0,
                len: 6,
                tag: Tag(3 * round + 2),
            });
            out.clear();
            let ((), used) = blaze_alloc_count::measure(|| {
                driver.submit(&mut effects);
                poll_until(&mut driver, &mut out, |out| out.len() == 3);
            });
            out.sort_by_key(|it| it.tag.0);
            let [synced, stat, read] = &out[..] else { panic!("{out:?}") };
            assert_eq!(
                (&synced.done, &read.done),
                (&Done::Synced, &Done::Read(b"cached".to_vec()))
            );
            assert!(matches!(stat.done, Done::Stat(Some(_))), "{stat:?}");
            if round >= WARM {
                assert!(
                    used.allocations <= 1,
                    "round {round}: {} allocations ({} bytes), budget 1",
                    used.allocations,
                    used.bytes
                );
            }
        }
        assert_eq!(driver.in_flight(), 0);
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// A warm timer armed and fired allocates nothing.
    #[test]
    fn a_warm_timer_allocates_nothing() {
        let mut driver = Uring::new(dir("uring-warm-timer")).unwrap();
        let mut out = Vec::with_capacity(4);
        for round in 0..2 * WARM {
            let mut effects = Vec::with_capacity(1);
            effects.push(Effect::Timer { after: Duration::from_millis(1), tag: Tag(round) });
            out.clear();
            let ((), used) = blaze_alloc_count::measure(|| {
                driver.submit(&mut effects);
                poll_until(&mut driver, &mut out, |out| !out.is_empty());
            });
            assert_eq!(
                out.iter().map(|it| (it.tag, &it.done)).collect::<Vec<_>>(),
                [(Tag(round), &Done::Fired)]
            );
            if round >= WARM {
                assert_eq!(used.allocations, 0, "round {round}: {} bytes", used.bytes);
            }
        }
        assert_eq!(driver.in_flight(), 0);
    }

    /// A warm watch added, told of a file written, and removed allocates the payload of its
    /// [`Done::Changed`]s (each one's list and names) and nothing else: its tables, its buffer
    /// and its list of flushes are those of the watch before it.
    #[test]
    fn a_warm_watch_allocates_its_changes_alone() {
        let root = dir("uring-warm-watch");
        std::fs::create_dir_all(root.join("src")).unwrap();
        let mut driver = Uring::new(&root).unwrap();
        // In place as it is submitted, so the file written right after is heard.
        driver.walks_here = true;
        let src = FileName::new("src").unwrap();
        let mut out = Vec::with_capacity(64);
        for round in 0..2 * WARM {
            let tag = Tag(round);
            let written = FileName::new(&format!("src/f{round}.rs")).unwrap();
            let path = root.join(written.as_str());
            let (mut watch, mut unwatch) = (Vec::with_capacity(1), Vec::with_capacity(1));
            watch.push(Effect::Watch { dir: src.clone(), tag });
            unwatch.push(Effect::Unwatch { tag });
            out.clear();
            let heard = |out: &[Completion]| {
                out.iter().any(|it| matches!(&it.done, Done::Changed { files, .. } if files.contains(&written)))
            };
            let unwatched = |out: &[Completion]| out.iter().any(|it| it.done == Done::Unwatched);
            let ((), added) = blaze_alloc_count::measure(|| driver.submit(&mut watch));
            std::fs::write(&path, b"fn f() {}").unwrap();
            let ((), told) =
                blaze_alloc_count::measure(|| poll_until(&mut driver, &mut out, heard));
            let ((), removed) = blaze_alloc_count::measure(|| {
                driver.submit(&mut unwatch);
                poll_until(&mut driver, &mut out, unwatched);
            });
            assert!(heard(&out) && unwatched(&out), "{out:?}");
            assert!(out.iter().all(|it| it.tag == tag), "{out:?}");
            let payload: u64 = out
                .iter()
                .map(|it| {
                    if let Done::Changed { files, .. } = &it.done {
                        if !files.is_empty() {
                            return 1 + crate::wide_len(files.len());
                        }
                    }
                    0
                })
                .sum();
            let used = added.allocations + told.allocations + removed.allocations;
            if round >= WARM {
                assert!(
                    used <= payload,
                    "round {round}: {used} allocations (the add {}, its changes {}, the remove {}), \
                     the changes' payload {payload}",
                    added.allocations,
                    told.allocations,
                    removed.allocations
                );
            }
        }
        assert_eq!(driver.in_flight(), 0);
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// A warm send on a connection and a receive of it on the other side, each handed the
    /// buffer the last gave back, allocate nothing.
    #[test]
    fn a_warm_send_and_receive_into_buffers_handed_back_allocate_nothing() {
        let root = dir("uring-warm-conn");
        let mut ring = Uring::new(&root).unwrap();
        let at = Address::Unix(FileName::new("s.sock").unwrap());
        ring.submit(&mut vec![
            Effect::Listen { at: at.clone(), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) },
            Effect::Connect { at, options: crate::sockopt::Tcp::DEFAULT, tag: Tag(2) },
        ]);
        let (mut server, mut client) = (None, None);
        let mut out = Vec::with_capacity(16);
        poll_until(&mut ring, &mut out, |out| {
            out.iter().any(|it| matches!(it.done, Done::Accepted { .. }))
                && out.iter().any(|it| matches!(it.done, Done::Connected { .. }))
        });
        for it in out.drain(..) {
            match it.done {
                Done::Accepted { conn } => server = Some(conn),
                Done::Connected { conn } => client = Some(conn),
                other => panic!("{other:?}"),
            }
        }
        let (server, client) = (server.expect("accepted"), client.expect("connected"));
        let (mut sending, mut receiving) = (Vec::with_capacity(64), Vec::with_capacity(64));
        let mut effects = Vec::with_capacity(8);
        for round in 0..2 * WARM {
            out.clear();
            let ((), used) = blaze_alloc_count::measure(|| {
                sending.extend_from_slice(b"ping");
                effects.push(Effect::Send {
                    conn: client,
                    bytes: core::mem::take(&mut sending),
                    tag: Tag(10 + 2 * round),
                });
                effects.push(Effect::Recv {
                    conn: server,
                    most: 64,
                    into: core::mem::take(&mut receiving),
                    tag: Tag(11 + 2 * round),
                });
                ring.submit(&mut effects);
                let deadline = Instant::now() + Duration::from_secs(10);
                let (mut seen, mut sent, mut read) = (0, false, false);
                while (!read || !sent) && Instant::now() < deadline {
                    ring.poll(&mut out, Deadline::after(ring.now(), Duration::from_millis(50)));
                    for it in &mut out[seen..] {
                        if let Done::Sent(bytes) = &mut it.done {
                            sent = true;
                            sending = core::mem::take(bytes);
                        } else if let Done::Read(bytes) = &mut it.done {
                            if bytes.len() < 4 {
                                let into = core::mem::take(bytes);
                                effects.push(Effect::Recv {
                                    conn: server,
                                    most: 64,
                                    into,
                                    tag: it.tag,
                                });
                            } else {
                                read = true;
                                receiving = core::mem::take(bytes);
                            }
                        }
                    }
                    seen = out.len();
                    if !effects.is_empty() {
                        ring.submit(&mut effects);
                    }
                }
            });
            assert!(
                out.iter().all(|it| matches!(it.done, Done::Sent(_) | Done::Read(_))),
                "{out:?}"
            );
            assert_eq!(
                (&receiving[..], sending.len(), sending.capacity() >= 4),
                (&b"ping"[..], 0, true),
                "{out:?}"
            );
            receiving.clear();
            if round >= WARM {
                assert_eq!(used.allocations, 0, "round {round}");
            }
        }
        // Bits no connection was given (an even generation, as a free slot may have) name none.
        let forged = Conn(server.0 ^ 1 << 32);
        // Polled for its one completion, not run until idle: the listen stays in flight until
        // its unlisten below (an accept does not end it), so the driver is never idle here.
        let mut seen = Vec::new();
        ring.submit(&mut vec![Effect::Send { conn: forged, bytes: b"x".to_vec(), tag: Tag(5) }]);
        poll_until(&mut ring, &mut seen, |seen| !seen.is_empty());
        assert!(
            matches!(&seen[..], [Completion { tag: Tag(5), done: Done::Broken { buffer, .. } }]
                if buffer.is_empty()),
            "{seen:?}"
        );
        assert_eq!(ring.in_flight(), 1, "only the listen is left in flight");
        let mut effects = vec![
            Effect::Hangup { conn: client, tag: Tag(3) },
            Effect::Hangup { conn: server, tag: Tag(4) },
            Effect::Unlisten { tag: Tag(1) },
        ];
        run_until_idle(&mut ring, &mut effects, |_, _| {}).expect("the effects end");
        assert_eq!(ring.in_flight(), 0);
        assert!(ring.conns.is_empty());
        drop(ring);
        _ = std::fs::remove_dir_all(root);
    }

    /// The calls of this thread that open, make, link, rename or unlink a name, counted from
    /// [`path_calls::forbid`] on: each traps (`SECCOMP_RET_TRAP`), is counted and fails with
    /// `EPERM`, as the budget tests count allocations. The ring's requests are no calls of the
    /// thread's, so they pass.
    mod path_calls {
        use blaze_sys::linux::{self, nr};
        use core::sync::atomic::{AtomicU64, Ordering};

        static TRAPPED: AtomicU64 = AtomicU64::new(0);

        #[cfg(target_arch = "x86_64")]
        const ARCH: u32 = 0xc000_003e; // AUDIT_ARCH_X86_64
        #[cfg(target_arch = "aarch64")]
        const ARCH: u32 = 0xc000_00b7; // AUDIT_ARCH_AARCH64
        #[cfg(target_arch = "x86_64")]
        const CALLS: &[usize] = &[
            nr::OPEN,
            nr::CREAT,
            nr::OPENAT,
            nr::OPENAT2,
            nr::MKDIR,
            nr::MKDIRAT,
            nr::RMDIR,
            nr::UNLINK,
            nr::UNLINKAT,
            nr::LINK,
            nr::LINKAT,
            nr::RENAME,
            nr::RENAMEAT,
            nr::RENAMEAT2,
        ];
        #[cfg(target_arch = "aarch64")]
        const CALLS: &[usize] = &[
            nr::OPENAT,
            nr::OPENAT2,
            nr::MKDIRAT,
            nr::UNLINKAT,
            nr::LINKAT,
            nr::RENAMEAT,
            nr::RENAMEAT2,
        ];

        extern "C" fn trapped(
            _: core::ffi::c_int,
            _: *mut blaze_sys::posix::signal::siginfo_t,
            context: *mut core::ffi::c_void,
        ) {
            TRAPPED.fetch_add(1, Ordering::Relaxed);
            let context = context.cast::<blaze_sys::posix::signal::ucontext_t>();
            // SAFETY: the context the kernel hands an `SA_SIGINFO` handler, of the thread whose
            // call trapped; the register written is the one the call returns in.
            #[cfg(target_arch = "x86_64")]
            unsafe {
                use blaze_own::LenIdx as _;
                let reg = blaze_sys::posix::signal::REG_RAX.unsigned_abs().to_usize();
                (*context).uc_mcontext.gregs[reg] = -i64::from(blaze_sys::Errno::Perm.raw())
            };
            // SAFETY: as above.
            #[cfg(target_arch = "aarch64")]
            unsafe {
                (*context).uc_mcontext.regs[0] = u64::from_ne_bytes((-i64::from(blaze_sys::Errno::Perm.raw())).to_ne_bytes())
            };
        }

        /// From now on, this thread's calls on names trap; it should be one of the test's own.
        pub(super) fn forbid() {
            static HANDLER: std::sync::Once = std::sync::Once::new();
            HANDLER.call_once(|| {
                use blaze_sys::{
                    linux::signal::{SigAction, set_action},
                    posix::signal::{SA_SIGINFO, SIGSYS},
                };
                let action = SigAction {
                    sa_sigaction: trapped as usize,
                    sa_flags: SA_SIGINFO,
                    ..SigAction::DEFAULT
                };
                // SAFETY: the three-argument handler lives for the process's lifetime and
                // touches only a lock-free atomic and its own signal context.
                assert!(unsafe { set_action(SIGSYS.unsigned_abs(), &action) }.is_ok());
            });
            const LD_W_ABS: u16 = 0x20;
            const JEQ_K: u16 = 0x15;
            const RET_K: u16 = 0x06;
            const ALLOW: u32 = 0x7fff_0000;
            const TRAP: u32 = 0x0003_0000;
            let insn = |code, jt, jf, k| linux::SockFilter { code, jt, jf, k };
            let mut program = vec![
                insn(LD_W_ABS, 0, 0, 4), // the architecture
                insn(JEQ_K, 1, 0, ARCH),
                insn(RET_K, 0, 0, ALLOW),
                insn(LD_W_ABS, 0, 0, 0), // the call
            ];
            for &call in CALLS {
                program.extend([insn(JEQ_K, 0, 1, u32::try_from(call).unwrap()), insn(RET_K, 0, 0, TRAP)]);
            }
            program.push(insn(RET_K, 0, 0, ALLOW));
            assert!(linux::prctl(linux::Prctl::NoNewPrivs).is_ok());
            assert_eq!(linux::seccomp_filter(&program, linux::SeccompFlags::NONE), Ok(()));
        }

        pub(super) fn count() -> u64 {
            TRAPPED.load(Ordering::Relaxed)
        }
    }

    /// A warm append, positioned write, whole file's write and rename allocate nothing and
    /// call nothing on a name: their bytes are the asker's, their names go in an arena, and
    /// every open, rename and unlink is a request of the ring's, each open into a slot of the
    /// table that a close through the ring empties after.
    #[test]
    fn warm_writes_and_renames_allocate_nothing() {
        let root = dir("uring-warm-writes");
        std::fs::create_dir_all(root.join("d")).unwrap();
        std::fs::write(root.join("d/block"), [0u8; 64]).unwrap();
        // On a thread of its own: the filter that counts calls on names stays with it.
        let ours = root.clone();
        std::thread::spawn(move || {
            let mut driver = Uring::new(&ours).unwrap();
            let name = |it: &str| FileName::new(it).unwrap();
            let (log, block, whole, moved) =
                (name("d/log"), name("d/block"), name("d/whole"), name("d/moved"));
            let mut out = Vec::with_capacity(16);
            for round in 0..2 * WARM {
                if round == WARM {
                    path_calls::forbid();
                }
                let at = 8 * round;
                let mut writes = Vec::with_capacity(4);
                writes.push(Effect::Append {
                    file: log.clone(),
                    bytes: b"line\n".to_vec(),
                    tag: Tag(10 * round),
                });
                let bytes = round.to_le_bytes().to_vec();
                writes.push(Effect::WriteAt {
                    file: block.clone(),
                    at,
                    bytes,
                    tag: Tag(10 * round + 1),
                });
                let bytes = round.to_le_bytes().to_vec();
                writes.push(Effect::Write { file: whole.clone(), bytes, tag: Tag(10 * round + 2) });
                let mut renames = Vec::with_capacity(1);
                renames.push(Effect::Rename {
                    from: whole.clone(),
                    to: moved.clone(),
                    tag: Tag(10 * round + 3),
                });
                out.clear();
                let calls = path_calls::count();
                let ((), used) = blaze_alloc_count::measure(|| {
                    driver.submit(&mut writes);
                    poll_until(&mut driver, &mut out, |out| out.len() == 3);
                    driver.submit(&mut renames);
                    poll_until(&mut driver, &mut out, |out| out.len() == 4);
                });
                let calls = path_calls::count() - calls;
                out.sort_by_key(|it| it.tag.0);
                let done: Vec<&Done> = out.iter().map(|it| &it.done).collect();
                assert_eq!(
                    done,
                    [&Done::Appended, &Done::Written, &Done::Written, &Done::Renamed],
                    "round {round}"
                );
                if round >= WARM {
                    assert_eq!(used.allocations, 0, "round {round}: {} bytes", used.bytes);
                    assert_eq!(calls, 0, "round {round}: calls on names on the driver's thread");
                }
            }
            assert_eq!((driver.paths.held(), driver.slots_held), ([0, 0], 0));
            assert_eq!(driver.in_flight(), 0);
        })
        .join()
        .unwrap();
        let last = 2 * WARM - 1;
        assert_eq!(std::fs::read(root.join("d/moved")).unwrap(), last.to_le_bytes());
        assert_eq!(
            std::fs::read(root.join("d/block")).unwrap()[8 * usize::try_from(last).unwrap()..][..8],
            last.to_le_bytes()
        );
        assert_eq!(std::fs::read(root.join("d/log")).unwrap().len(), 5 * 2 * usize::try_from(WARM).unwrap());
        assert!(!root.join("d/whole").exists());
        std::fs::remove_dir_all(root).unwrap();
    }

    /// An open through the ring that fails ends its request failed, the error naming the path
    /// it opened, and every link after it cancelled: a write at an offset of a missing file, a
    /// whole file's write and a rename into a directory that is a file, a read of a file under
    /// one. Each slot it took is free again after, and the files are as they were.
    #[test]
    fn a_failed_open_fails_its_chain_naming_the_path() {
        let root = dir("uring-open-fails");
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("plain"), b"x").unwrap();
        let mut driver = Uring::new(&root).unwrap();
        let free = driver.table.free.borrow().len();
        let name = |it: &str| FileName::new(it).unwrap();
        let mut effects = vec![
            Effect::WriteAt { file: name("missing"), at: 0, bytes: b"a".to_vec(), tag: Tag(1) },
            Effect::Write { file: name("plain/under"), bytes: b"b".to_vec(), tag: Tag(2) },
            Effect::Rename { from: name("plain"), to: name("plain/under"), tag: Tag(3) },
            Effect::Read { file: name("plain/under"), at: 0, len: 1, tag: Tag(4) },
        ];
        let mut seen = BTreeMap::new();
        run_until_idle(&mut driver, &mut effects, |done, _| _ = seen.insert(done.tag.0, done.done))
        .expect("the effects end");
        let opened = |tag: u64, path: PathBuf| match &seen[&tag] {
            Done::Failed(IoError(why)) => {
                let path = path.display().to_string();
                assert!(
                    why.starts_with(&format!("opening {path}: ")),
                    "{tag}: {why} (wanted {path})"
                );
            }
            other => panic!("{tag}: {other:?}"),
        };
        opened(1, root.join("missing"));
        opened(2, root.join("plain"));
        opened(3, root.join("plain"));
        opened(4, root.join("plain/under"));
        let deadline = Instant::now() + Duration::from_secs(5);
        while (driver.table.free.borrow().len() < free || driver.closes > 0)
            && Instant::now() < deadline
        {
            driver.poll(&mut Vec::new(), Deadline::after(driver.now(), Duration::from_millis(1)));
        }
        assert_eq!(
            (driver.table.free.borrow().len(), driver.closes, driver.slots_held),
            (free, 0, 0)
        );
        assert_eq!(driver.paths.held(), [0, 0]);
        drop(driver);
        assert!(!root.join("missing").exists());
        assert_eq!(std::fs::read(root.join("plain")).unwrap(), b"x");
        std::fs::remove_dir_all(root).unwrap();
    }

    fn read_all(driver: &mut Uring, mut effects: Vec<Effect>) -> BTreeMap<u64, Done> {
        let mut seen = BTreeMap::new();
        run_until_idle(driver, &mut effects, |done, _| _ = seen.insert(done.tag.0, done.done))
        .expect("the effects end");
        seen
    }

    /// A read of a file no request keeps is of the file at its name when it is asked, as the
    /// threads driver's: after a new file is renamed over the name (an editor's save, a
    /// checkout), the next read has the new bytes. The read keeps no descriptor, slot or name.
    #[test]
    fn a_read_is_of_the_file_at_its_name_now() {
        let root = dir("uring-read-now");
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("src.rs"), b"old").unwrap();
        std::fs::write(root.join("empty"), b"").unwrap();
        let mut driver = Uring::new(&root).unwrap();
        let free = driver.table.free.borrow().len();
        let name = |it: &str| FileName::new(it).unwrap();
        let seen = read_all(
            &mut driver,
            vec![
                Effect::ReadAll { file: name("src.rs"), tag: Tag(1) },
                Effect::Read { file: name("src.rs"), at: 1, len: 10, tag: Tag(2) },
                Effect::Read { file: name("src.rs"), at: 9, len: 1, tag: Tag(3) },
                Effect::ReadAll { file: name("missing"), tag: Tag(4) },
                Effect::ReadAll { file: name("empty"), tag: Tag(5) },
            ],
        );
        let reads = |seen: &BTreeMap<u64, Done>| -> Vec<Vec<u8>> {
            seen.values()
                .map(|it| match it {
                    Done::Read(bytes) => bytes.clone(),
                    other => panic!("{other:?}"),
                })
                .collect()
        };
        assert_eq!(reads(&seen), [&b"old"[..], b"ld", b"", b"", b""]);
        std::fs::write(root.join("new"), b"new contents").unwrap();
        std::fs::rename(root.join("new"), root.join("src.rs")).unwrap();
        let seen = read_all(
            &mut driver,
            vec![
                Effect::ReadAll { file: name("src.rs"), tag: Tag(1) },
                Effect::Read { file: name("src.rs"), at: 4, len: 8, tag: Tag(2) },
            ],
        );
        assert_eq!(reads(&seen), [&b"new contents"[..], b"contents"]);
        assert_eq!(reads(&seen)[0], std::fs::read(root.join("src.rs")).unwrap());
        assert!(driver.kept.is_empty() && driver.names.is_empty());
        assert_eq!((driver.loading, driver.load_waiting.len()), (0, 0));
        assert_eq!((driver.table.free.borrow().len(), driver.slots_held), (free, 0));
        assert_eq!(driver.paths.held(), [0, 0]);
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// Reads of more files than may be open at once hold at most [`Uring::loads_most`]
    /// descriptors, the rest waiting in the order asked; once [`files::SPREAD_LEAST`] are open
    /// their opens go to the kernel's workers. Each read has what `std::fs::read` has.
    #[test]
    fn reads_of_many_files_hold_few_descriptors() {
        let root = dir("uring-many-reads");
        std::fs::create_dir_all(root.join("f")).unwrap();
        let mut driver = Uring::new(&root).unwrap();
        let most = driver.loads_most();
        let count = 2 * most + 5;
        for n in 0..count {
            std::fs::write(root.join(format!("f/{n}")), n.to_string().repeat(n % 7)).unwrap();
        }
        let mut effects: Vec<Effect> = (0..count)
            .map(|n| Effect::ReadAll {
                file: FileName::new(&format!("f/{n}")).unwrap(),
                tag: Tag(crate::wide_len(n)),
            })
            .collect();
        driver.submit(&mut effects);
        assert_eq!((driver.loading, driver.load_waiting.len()), (most, count - most));
        let open = (driver.ops.iter())
            .find(|(id, hot)| hot.kind == Kind::Load && !driver.load_waiting.contains(id))
            .map(|(id, _)| id)
            .expect("an admitted read");
        let mut sqes = [Sqe::default(); ops::LINKS];
        driver.path_sqes(open, &mut sqes).expect("path request");
        assert_eq!(sqes[0].flags & SQE_ASYNC != 0, most >= files::SPREAD_LEAST);
        let (mut out, mut seen) = (Vec::new(), BTreeMap::new());
        let deadline = Instant::now() + Duration::from_secs(30);
        while driver.in_flight() > 0 && Instant::now() < deadline {
            driver.poll(&mut out, Deadline::after(driver.now(), Duration::from_millis(50)));
            assert!(driver.loading <= most, "{} reads open of {most}", driver.loading);
            seen.extend(out.drain(..).map(|it| (usize::try_from(it.tag.0).unwrap(), it.done)));
        }
        assert_eq!(seen.len(), count);
        for (n, done) in seen {
            assert_eq!(
                done,
                Done::Read(std::fs::read(root.join(format!("f/{n}"))).unwrap()),
                "f/{n}"
            );
        }
        assert_eq!((driver.loading, driver.load_waiting.len()), (0, 0));
        assert_eq!(driver.paths.held(), [0, 0]);
        drop(driver);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// A warm read of a file no request keeps allocates its result alone and calls nothing on
    /// a name on the driver's thread: the open is the ring's, the size an `fstat` of the
    /// descriptor it opened.
    #[test]
    fn warm_reads_allocate_their_bytes_alone() {
        let root = dir("uring-warm-reads");
        std::fs::create_dir_all(root.join("d")).unwrap();
        std::fs::write(root.join("d/src.rs"), b"fn main() {}\n").unwrap();
        let ours = root.clone();
        std::thread::spawn(move || {
            let mut driver = Uring::new(&ours).unwrap();
            let file = FileName::new("d/src.rs").unwrap();
            let mut out = Vec::with_capacity(16);
            for round in 0..2 * WARM {
                if round == WARM {
                    path_calls::forbid();
                }
                let mut reads = Vec::with_capacity(2);
                reads.push(Effect::ReadAll { file: file.clone(), tag: Tag(2 * round) });
                reads.push(Effect::Read {
                    file: file.clone(),
                    at: 3,
                    len: 4,
                    tag: Tag(2 * round + 1),
                });
                out.clear();
                let calls = path_calls::count();
                let ((), used) = blaze_alloc_count::measure(|| {
                    driver.submit(&mut reads);
                    poll_until(&mut driver, &mut out, |out| out.len() == 2);
                });
                let calls = path_calls::count() - calls;
                out.sort_by_key(|it| it.tag.0);
                let done: Vec<&Done> = out.iter().map(|it| &it.done).collect();
                assert_eq!(
                    done,
                    [&Done::Read(b"fn main() {}\n".to_vec()), &Done::Read(b"main".to_vec())]
                );
                if round >= WARM {
                    assert!(
                        used.allocations <= 2,
                        "round {round}: {} allocations",
                        used.allocations
                    );
                    assert_eq!(calls, 0, "round {round}: calls on names on the driver's thread");
                }
            }
            assert!(driver.kept.is_empty());
            assert_eq!((driver.paths.held(), driver.loading), ([0, 0], 0));
        })
        .join()
        .unwrap();
        std::fs::remove_dir_all(root).unwrap();
    }

    /// A timed poll ends by its deadline while signals keep coming, as the profile's sampler
    /// sent them every 20 ms: `Ring::enter` once entered again with the whole relative timeout
    /// after each EINTR, so a wait longer than the gap between signals never ended and the
    /// daemon never got past its first turn. Now the wait masks the signal
    /// (`wait::uring_enter`) and, interrupted by one it lets through, waits only for what is
    /// left of its deadline (`wait::until`, proven in wait/tests.rs).
    #[test]
    fn a_timed_poll_ends_under_a_storm_of_signals() {
        use blaze_sys::linux::{
            getpid, sample::gettid,
            signal::{SigAction, set_action, tgkill},
        };
        extern "C" fn nothing(_: core::ffi::c_int) {}
        let signal = u32::try_from(blaze_sys::posix::signal::sigrtmin() + 5).unwrap();
        let action = SigAction { sa_sigaction: nothing as usize, ..SigAction::DEFAULT };
        // SAFETY: this process-lifetime handler takes one argument and does nothing.
        assert!(unsafe { set_action(signal, &action) }.is_ok());
        let root = dir("uring-eintr");
        let mut ring = Uring::new(&root).unwrap();
        let at = Address::Unix(FileName::new("s.sock").unwrap());
        ring.submit(&mut vec![
            Effect::Listen { at: at.clone(), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) },
            Effect::Connect { at, options: crate::sockopt::Tcp::DEFAULT, tag: Tag(2) },
        ]);
        let mut out = Vec::new();
        poll_until(&mut ring, &mut out, |out| out.len() == 2);
        out.sort_by_key(|it| it.tag.0);
        let server = match &out[0].done {
            Done::Accepted { conn } => *conn,
            other => panic!("{other:?}"),
        };
        // Nothing is sent, so the receive stays in flight through the poll.
        ring.submit(&mut vec![Effect::Recv { conn: server, most: 64, into: Vec::new(), tag: Tag(3) }]);
        let (process, me) = (getpid(), gettid());
        let stop = std::sync::Arc::new(core::sync::atomic::AtomicBool::new(false));
        let storm = std::thread::spawn({
            let stop = stop.clone();
            move || {
                while !stop.load(core::sync::atomic::Ordering::Relaxed) {
                    let _ = tgkill(process, me, signal);
                    std::thread::sleep(Duration::from_millis(5));
                }
            }
        });
        let started = Instant::now();
        let mut out = Vec::new();
        ring.poll(&mut out, Deadline::after(ring.now(), Duration::from_millis(50)));
        let took = started.elapsed();
        stop.store(true, core::sync::atomic::Ordering::Relaxed);
        storm.join().unwrap();
        assert!(out.is_empty(), "nothing was sent, and the poll ended with {out:?}");
        assert!(took < Duration::from_secs(2), "a 50 ms poll under signals every 5 ms took {took:?}");
    }

    /// The reserved-word check `ReservedCheck::of` reads is the one this kernel applies: a
    /// ring registers with the words it chose and is refused (EINVAL) with the other choice,
    /// upstream's zeroes on an inverted kernel (Ubuntu's linux-azure 6.8.0-1063 and later)
    /// and a set word on any other.
    #[test]
    fn the_reserved_check_is_the_kernels() {
        let ring = Ring::new(ENTRIES, COMPLETIONS).unwrap();
        let fd = ring.fd.as_raw_fd();
        let check = ReservedCheck::of(fd).unwrap();
        let other = match check {
            ReservedCheck::Upstream => ReservedCheck::Inverted,
            ReservedCheck::Inverted => ReservedCheck::Upstream,
        };
        let map = anonymous(usize::from(RECV_BUFFERS) * size_of::<ProvidedBuf>()).unwrap();
        let reg = |bgid: u16, check: ReservedCheck| linux::BufReg {
            ring_addr: kernel_addr(map.at),
            ring_entries: RECV_BUFFERS.into(),
            bgid,
            flags: 0,
            resv: check.reserved(),
        };
        let call = |reg: linux::BufReg| {
            // SAFETY: `reg` is the `io_uring_buf_reg` the call reads, alive for it; the ring
            // it names is `map`, mapped for `RECV_BUFFERS` entries and kept past the ring.
            unsafe { linux::io_uring_register(Fd::new(fd), linux::Register::PbufRing(&reg)) }
                .err()
                .map(|errno| i32::from(errno.raw()))
        };
        let kernel = crate::cgroup::kernel();
        assert_eq!(call(reg(1, other)), Some(i32::from(blaze_sys::Errno::Inval.raw())), "{other:?} on Linux {kernel}");
        assert_eq!(call(reg(1, check)), None, "{check:?} on Linux {kernel}");
        drop(ring);
    }

    /// The provided buffers a pass of completions gives back are shown to the kernel together,
    /// with one store of the ring's tail after the pass, not one per buffer; between, the
    /// kernel's tail is as it was.
    #[test]
    fn provided_buffers_go_back_once_per_pass() {
        let root = dir("uring-provided");
        let mut ring = Uring::new(&root).unwrap();
        assert_eq!((ring.provided.unpublished(), ring.provided.shown()), (0, RECV_BUFFERS));
        let at = Address::Unix(FileName::new("s.sock").unwrap());
        ring.submit(&mut vec![
            Effect::Listen { at: at.clone(), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(1) },
            Effect::Connect { at, options: crate::sockopt::Tcp::DEFAULT, tag: Tag(2) },
        ]);
        let mut out = Vec::new();
        poll_until(&mut ring, &mut out, |out| out.len() == 2);
        let conn = |it: &Done| match it {
            Done::Accepted { conn } | Done::Connected { conn } => *conn,
            other => panic!("{other:?}"),
        };
        out.sort_by_key(|it| it.tag.0);
        let (server, client) = (conn(&out[0].done), conn(&out[1].done));
        let sent = 5 * RECV_BUFFER / 2;
        ring.submit(&mut vec![
            Effect::Recv { conn: server, most: 64 << 10, into: Vec::new(), tag: Tag(3) },
            Effect::Send { conn: client, bytes: vec![7; sent], tag: Tag(4) },
        ]);
        let mut received = 0;
        let deadline = Instant::now() + Duration::from_secs(10);
        while received < sent && Instant::now() < deadline {
            ring.submit_ring();
            let clock = Monotonic::since(ring.start);
            let until = Deadline::after(clock.now(), Duration::from_millis(50));
            ring.ring.enter(Some(until), &clock).unwrap();
            let shown = ring.provided.shown();
            let (first, tail) = ring.ring.completions();
            let (mut head, mut given) = (first, 0);
            while head != tail {
                let (user_data, res, flags) = ring.ring.cqe(head);
                head = head.wrapping_add(1);
                if flags & CQE_F_BUFFER != 0 && res > 0 {
                    received += usize::try_from(res).unwrap();
                    given += 1;
                }
                ring.completed(user_data, res, flags);
            }
            if head != first {
                ring.ring.consume(head);
            }
            assert_eq!((ring.provided.unpublished(), ring.provided.shown()), (given, shown));
            ring.provided.publish();
            assert_eq!(
                (ring.provided.unpublished(), ring.provided.shown()),
                (0, shown.wrapping_add(given))
            );
        }
        assert_eq!(received, sent);
        let mut effects = vec![
            Effect::Hangup { conn: client, tag: Tag(5) },
            Effect::Hangup { conn: server, tag: Tag(6) },
            Effect::Unlisten { tag: Tag(1) },
        ];
        run_until_idle(&mut ring, &mut effects, |_, _| {}).expect("the effects end");
        assert_eq!(ring.in_flight(), 0);
        drop(ring);
        _ = std::fs::remove_dir_all(root);
    }

    /// A large send on a TCP connection goes from the asker's pages: it ends once the kernel's
    /// notification says it is done with them, received whole, its buffer handed back empty.
    /// A small one copies.
    #[test]
    fn a_large_tcp_send_goes_from_the_askers_pages() {
        let mut ring = Uring::new(dir("uring-zero-copy")).unwrap();
        ring.submit(&mut vec![Effect::Listen {
            at: Address::Tcp("127.0.0.1:0".parse().unwrap()),
            options: crate::sockopt::Tcp::DEFAULT,
            tag: Tag(1),
        }]);
        let at = ring.local_addr(Tag(1)).expect("listening");
        ring.submit(&mut vec![Effect::Connect { at: Address::Tcp(at), options: crate::sockopt::Tcp::DEFAULT, tag: Tag(2) }]);
        let mut out = Vec::new();
        poll_until(&mut ring, &mut out, |out| out.len() == 2);
        let conn = |it: &Done| match it {
            Done::Accepted { conn } | Done::Connected { conn } => *conn,
            other => panic!("{other:?}"),
        };
        out.sort_by_key(|it| it.tag.0);
        let (server, client) = (conn(&out[0].done), conn(&out[1].done));
        // `IORING_OP_SEND_ZC` pins the send buffer's pages against the calling user's
        // `RLIMIT_MEMLOCK` (`mm_account_pinned_pages`). Under default Linux limits (e.g. 8 MiB
        // shared across concurrent test processes under the same UID), a 4 MiB send can exceed
        // `RLIMIT_MEMLOCK` and fail with `ENOMEM`. Use 4 MiB when `RLIMIT_MEMLOCK` is unlimited or
        // generous (>= 32 MiB), and otherwise stay safely below the limit while still exceeding
        // `ZERO_COPY_LEAST` (32 KiB) and requiring multiple receives.
        let memlock = linux::host::prlimit64(0, linux::host::Resource::MEMLOCK, None)
            .map(|limit| limit.rlim_cur)
            .unwrap_or(0);
        let large_len = if memlock == linux::host::RLIM_INFINITY || memlock >= 32 << 20 {
            4 << 20
        } else if memlock >= 1 << 20 {
            128 << 10
        } else {
            usize::try_from(memlock / 4)
                .unwrap_or(ZERO_COPY_LEAST)
                .clamp(ZERO_COPY_LEAST, 128 << 10)
        };
        let recv_most = (large_len / 4).clamp(8 << 10, 64 << 10);
        let large: Vec<u8> = (0..large_len).map(|at: usize| (at * 13).to_le_bytes()[0]).collect();
        let whole = large.len() + 4;
        // The small send only once the large one ended: sends in flight together may interleave.
        let mut effects = vec![
            Effect::Send { conn: client, bytes: large.clone(), tag: Tag(3) },
            Effect::Recv { conn: server, most: recv_most, into: Vec::new(), tag: Tag(10) },
        ];
        let (mut got, mut sent, mut next) = (Vec::new(), Vec::new(), 11);
        run_until_idle(&mut ring, &mut effects, |done, effects| match done.done {
            Done::Sent(bytes) => {
                sent.push((done.tag, bytes.len(), bytes.capacity()));
                if done.tag == Tag(3) {
                    effects.push(Effect::Send {
                        conn: client,
                        bytes: b"tail".to_vec(),
                        tag: Tag(4),
                    });
                }
            }
            Done::Read(mut bytes) => {
                got.extend_from_slice(&bytes);
                bytes.clear();
                if got.len() < whole {
                    effects.push(Effect::Recv {
                        conn: server,
                        most: recv_most,
                        into: bytes,
                        tag: Tag(next),
                    });
                    next += 1;
                } else {
                    effects.push(Effect::Hangup { conn: client, tag: Tag(5) });
                    effects.push(Effect::Hangup { conn: server, tag: Tag(6) });
                    effects.push(Effect::Unlisten { tag: Tag(1) });
                }
            }
            Done::HungUp | Done::Unlistened => {}
            other => panic!("{other:?}"),
        }).expect("the effects end");
        assert_eq!(got.len(), whole);
        assert!(got[..large.len()] == large[..] && got[large.len()..] == b"tail"[..]);
        assert_eq!(
            sent.iter().map(|it| (it.0, it.1)).collect::<Vec<_>>(),
            [(Tag(3), 0), (Tag(4), 0)]
        );
        assert!(sent[0].2 >= large.len(), "the asker's own buffer handed back");
        assert_eq!(ring.zero_copy_sends(), 1);
        assert_eq!(ring.in_flight(), 0);
    }

    #[test]
    fn a_ring_refused_by_seccomp_says_what_failed_why_and_the_fix() {
        let error = io::Error::from_raw_os_error(i32::from(blaze_sys::Errno::Perm.raw()));
        assert_eq!(
            super::setup_refused(i32::from(blaze_sys::Errno::Perm.raw()), &error, Some(0), "6.8.0"),
            "blaze runs its build on io_uring on Linux and cannot start without it: \
             io_uring_setup failed with EPERM (Operation not permitted (os error 1)). \
             Likely cause: a seccomp policy that refuses io_uring_setup, such as Docker's \
             default profile (Docker 25 and later) or a systemd unit's SystemCallFilter. \
             Fix: run under a seccomp profile that allows io_uring_setup, io_uring_enter and \
             io_uring_register (Docker: --security-opt seccomp=<that profile>)."
        );
    }

    #[test]
    fn each_refusal_names_its_errno_cause_and_fix() {
        let says = |errno: i32, disabled: Option<u8>| {
            super::setup_refused(errno, &io::Error::from_raw_os_error(errno), disabled, "5.0.0")
        };
        let cases: [(i32, Option<u8>, &str, &str, &str); 7] = [
            (
                i32::from(blaze_sys::Errno::Perm.raw()),
                Some(2),
                "with EPERM",
                "kernel.io_uring_disabled is 2",
                "sysctl -w kernel.io_uring_disabled=0",
            ),
            (
                i32::from(blaze_sys::Errno::Perm.raw()),
                Some(1),
                "with EPERM",
                "kernel.io_uring_group",
                "sysctl -w kernel.io_uring_disabled=0",
            ),
            (
                i32::from(blaze_sys::Errno::Perm.raw()),
                None,
                "with EPERM",
                "seccomp",
                "io_uring_setup, io_uring_enter and io_uring_register",
            ),
            (i32::from(blaze_sys::Errno::NoSys.raw()), None, "with ENOSYS", "Linux 5.0.0", "Linux 6.0 or later"),
            (i32::from(blaze_sys::Errno::Inval.raw()), None, "with EINVAL", "IORING_SETUP_SUBMIT_ALL", "Linux 6.0 or later"),
            (i32::from(blaze_sys::Errno::NoMem.raw()), None, "with ENOMEM", "RLIMIT_MEMLOCK", "ulimit -l"),
            (i32::from(blaze_sys::Errno::BadF.raw()), None, "with errno 9", "not known", "kernel.io_uring_disabled is 0"),
        ];
        for (errno, disabled, failed, cause, fix) in cases {
            let text = says(errno, disabled);
            let (head, rest) = text.split_once(" Likely cause: ").expect("a cause");
            let (because, how) = rest.split_once(" Fix: ").expect("a fix");
            assert!(head.contains(failed), "{text}");
            assert!(because.contains(cause), "{text}");
            assert!(how.contains(fix), "{text}");
        }
    }

    #[test]
    fn sqe_from_plan_lowers_typed_requests_to_kernel_sqes() {
        use blaze_machine::{Chain, ChainOutcome, Handler, Perform};
        use blaze_own::testing::heap;
        use blaze_own::with_brand;

        use crate::handle::{ExitKind, FixedFileSlot, TaskId};
        use crate::request::{
            ByteLen, ByteOffset, DirectFsHandler, DmaBuf, FixedBufIndex, InMemoryDirectFs,
            OpenOpts, PlannedSqe, ReadIntoOpts, SqeFlags, SqeOpcode, WriteFromOpts,
            plan_chain_write_flush, plan_read_into, plan_stat, plan_write_from,
        };

        let h = heap();
        let mut fs = InMemoryDirectFs::new(h.alloc());
        let path = FileName::new("sqe-plan.bin").unwrap();

        with_brand(|brand| {
            let mut handler = DirectFsHandler::new(&mut fs, TaskId(701), brand, h.alloc());
            let root = handler.root();
            let dir_slot = root.id().fixed_file_slot();

            // 1. `plan_stat` -> `IORING_OP_STATX` with `IOSQE_FIXED_FILE` on the dir slot.
            let stat_req = root.stat(path.clone());
            let stat_sqe = super::sqe_from_plan(&plan_stat(&stat_req));
            assert_eq!(stat_sqe.opcode, super::OP_STATX);
            assert_eq!(stat_sqe.flags, super::SQE_FIXED_FILE);
            assert_eq!(stat_sqe.fd, i32::try_from(dir_slot.0).unwrap());
            assert_eq!(stat_sqe.buf_index, 0);
            assert_eq!(stat_sqe.off, 0);
            assert_eq!(stat_sqe.len, 0);
            assert_eq!(
                handler
                    .perform(stat_req, |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    })
                    .unwrap(),
                Ok(None)
            );

            let file = handler
                .perform(
                    root.open_write(OpenOpts { path: path.clone(), create: true, truncate: true }),
                    |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    },
                )
                .unwrap()
                .unwrap();
            let file_slot = file.fixed_file_slot();

            // 2. `plan_write_from` (unregistered buffer -> `IORING_OP_WRITE`).
            let write_req = file.write_from(WriteFromOpts {
                at: ByteOffset(16),
                buf: DmaBuf::from_slice_in(b"hello-uring", h.alloc()),
            });
            let write_sqe = super::sqe_from_plan(&plan_write_from(&write_req));
            assert_eq!(write_sqe.opcode, super::OP_WRITE);
            assert_eq!(write_sqe.flags, super::SQE_FIXED_FILE);
            assert_eq!(write_sqe.fd, i32::try_from(file_slot.0).unwrap());
            assert_eq!(write_sqe.buf_index, 0);
            assert_eq!(write_sqe.off, 16);
            assert_eq!(write_sqe.len, 11);
            let written = handler
                .perform(write_req, |p| {
                    let Perform::Answered(res) = p else { unreachable!() };
                    res
                })
                .unwrap()
                .unwrap();
            written.release();

            // 3. `plan_read_into` (registered fixed buffer -> `IORING_OP_READ_FIXED`).
            let read_req = file.read_into(ReadIntoOpts {
                at: ByteOffset(16),
                buf: DmaBuf::with_capacity_in(ByteLen(64), h.alloc())
                    .with_registered_index(FixedBufIndex(7)),
            });
            let read_sqe = super::sqe_from_plan(&plan_read_into(&read_req));
            assert_eq!(read_sqe.opcode, super::OP_READ_FIXED);
            assert_eq!(read_sqe.flags, super::SQE_FIXED_FILE);
            assert_eq!(read_sqe.fd, i32::try_from(file_slot.0).unwrap());
            assert_eq!(read_sqe.buf_index, 7);
            assert_eq!(read_sqe.off, 16);
            assert_eq!(read_sqe.len, 64);
            let filled = handler
                .perform(read_req, |p| {
                    let Perform::Answered(res) = p else { unreachable!() };
                    res
                })
                .unwrap()
                .unwrap();
            assert_eq!(filled.buf.as_slice(), b"hello-uring");
            filled.buf.release();

            // 4. `plan_chain_write_flush` -> `[OP_WRITE_FIXED | FIXED_FILE | IO_LINK, OP_FSYNC | FIXED_FILE]`.
            let chain_req = Chain::new(
                file.write_from(WriteFromOpts {
                    at: ByteOffset(0),
                    buf: DmaBuf::from_slice_in(b"chained-payload!", h.alloc())
                        .with_registered_index(FixedBufIndex(3)),
                }),
                file.flush(),
            );
            let [chain_write_plan, chain_flush_plan] = plan_chain_write_flush(&chain_req);
            let chain_write_sqe = super::sqe_from_plan(&chain_write_plan);
            let mut chain_flush_sqe = super::Sqe { user_data: 0xDEAD_BEEF, ..super::Sqe::default() };
            super::apply_planned_sqe(&chain_flush_plan, &mut chain_flush_sqe);

            assert_eq!(chain_write_sqe.opcode, super::OP_WRITE_FIXED);
            assert_eq!(chain_write_sqe.flags, super::SQE_FIXED_FILE | super::SQE_IO_LINK);
            assert_eq!(chain_write_sqe.fd, i32::try_from(file_slot.0).unwrap());
            assert_eq!(chain_write_sqe.buf_index, 3);
            assert_eq!(chain_write_sqe.off, 0);
            assert_eq!(chain_write_sqe.len, 16);

            assert_eq!(chain_flush_sqe.opcode, super::OP_FSYNC);
            assert_eq!(chain_flush_sqe.flags, super::SQE_FIXED_FILE);
            assert_eq!(chain_flush_sqe.fd, i32::try_from(file_slot.0).unwrap());
            assert_eq!(chain_flush_sqe.buf_index, 0);
            assert_eq!(chain_flush_sqe.off, 0);
            assert_eq!(chain_flush_sqe.len, 0);
            assert_eq!(chain_flush_sqe.user_data, 0xDEAD_BEEF);

            let flushed_file = match handler
                .perform(chain_req, |p| {
                    let Perform::Answered(out) = p else { unreachable!() };
                    out
                })
                .unwrap()
            {
                ChainOutcome::Both(Ok(buf), Ok((f, _proof))) => {
                    buf.release();
                    f
                }
                other => panic!("expected ChainOutcome::Both(Ok, Ok), got {other:?}"),
            };
            assert_eq!(
                handler
                    .perform(flushed_file.close(), |p| {
                        let Perform::Answered(res) = p else { unreachable!() };
                        res
                    })
                    .unwrap(),
                Ok(())
            );
            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });

        // 5. Verify `BUFFER_SELECT` flag and network opcodes lower to the exact Linux constants.
        let recv_plan = PlannedSqe {
            opcode: SqeOpcode::Recv,
            flags: SqeFlags::FIXED_FILE | SqeFlags::BUFFER_SELECT,
            fd_slot: Some(FixedFileSlot(12)),
            buf_index: Some(FixedBufIndex(2)),
            offset: 0,
            len: 4096,
        };
        let recv_sqe = super::sqe_from_plan(&recv_plan);
        assert_eq!(recv_sqe.opcode, super::OP_RECV);
        assert_eq!(recv_sqe.flags, super::SQE_FIXED_FILE | super::SQE_BUFFER_SELECT);
        assert_eq!(recv_sqe.fd, 12);
        assert_eq!(recv_sqe.buf_index, 2);
        assert_eq!(recv_sqe.len, 4096);
    }
}
