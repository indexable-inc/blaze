//! The ring a thread waits on (Linux), one per thread that waits, made at its first wait: a
//! small io_uring of its own (`IORING_SETUP_SINGLE_ISSUER | DEFER_TASKRUN`, no kernel thread)
//! on which each blocking wait is one request, a futex wait (`IORING_OP_FUTEX_WAIT`, 6.7), a
//! child's exit (`IORING_OP_WAITID`, 6.7), a poll of one descriptor (`IORING_OP_POLL_ADD`) or
//! a sleep (`IORING_OP_TIMEOUT` to an absolute time). Each waiting enter's argument — the
//! deadline and the waiting signal mask — uses the ring's registered wait region where the
//! kernel accepts `IORING_REGISTER_MEM_REGION` with `MEM_REGION_REG_WAIT_ARG` (6.13+, told to
//! `io_uring_enter` by offset with `IORING_ENTER_EXT_ARG_REG | ABS_TIMER`), or an inline
//! `io_uring_getevents_arg` (`IORING_ENTER_EXT_ARG`, 5.11+) on older kernels (6.7–6.12); a
//! retry after an interruption waits only for what is left, recomputed from the wait's clock
//! by [`super::until`]. A request whose deadline passed is cancelled and its end taken before
//! the wait returns, so the kernel never writes memory the wait no longer holds.
//!
//! Which wait-argument form a ring uses is decided once at ring setup by an explicit typed
//! capability probe ([`wait_arg_of`]): `Ok(())` selects [`WaitArg::Region`], `EINVAL` /
//! `ENOSYS` (unknown register opcode or flag on Linux 6.7–6.12) selects [`WaitArg::Inline`]
//! and immediately unmaps the unused region page, and any other refusal (such as a seccomp
//! filter's `EPERM`, `EACCES`, `EBADF`, or `ENOMEM`) fails ring creation loudly naming the
//! step (`no-fallback`).
//!
//! Linux 6.7 is the wait ring's floor (`IORING_OP_WAITID`, `IORING_OP_FUTEX_WAIT`,
//! `IORING_OP_FUTEX_WAKE`); the setup flags (6.1) and both wait-argument forms are supported
//! from there on. Nothing else is probed: a kernel without one of these fails the wait with
//! an error naming it.
//!
//! The sandbox launcher stays off this ring: its seccomp filter refuses io_uring to what it
//! launches, and it waits between its fork and its exec, where nothing may be made. What it
//! launches is told so (`wait/choice.rs`), and a blaze there waits with direct system calls
//! (`wait/direct.rs`); a process not told so that meets the filter fails here, naming it.

use blaze_sys::{Errno, Fd, Timespec, linux, posix::{proc, signal::siginfo_t, types::pid_t}};
use core::ffi::{c_int, c_short};
use std::{
    alloc::Global,
    boxed::Box,
    cell::RefCell,
    io,
    os::fd::RawFd,
    ptr,
    sync::atomic::{AtomicU32, AtomicU64, Ordering},
    time::Duration,
};

use super::{
    CallError, Clock, Deadline, Monotonic, Once, WaitError, Waited,
    direct::monotonic,
    linux::{KERNEL_SIGSET, WAITING_MASK},
    parking::Futex,
    reaping::Children,
    until,
};

const OP_POLL_ADD: u8 = 6;
const OP_TIMEOUT: u8 = 11;
const OP_ASYNC_CANCEL: u8 = 14;
const OP_WAITID: u8 = 50;
const OP_FUTEX_WAIT: u8 = 51;
const OP_FUTEX_WAKE: u8 = 52;

const TIMEOUT_ABS: u32 = 1 << 0;
/// `FUTEX2_SIZE_U32 | FUTEX2_PRIVATE`: a 32-bit word of this process.
const FUTEX2_U32_PRIVATE: i32 = 0x02 | 0x80;
/// `FUTEX2_SIZE_U32`: a 32-bit word of a shared mapping, keyed by its page, so processes that
/// map one file meet on it ([`super::wait_shared`]).
const FUTEX2_U32_SHARED: i32 = 0x02;
/// `FUTEX_BITSET_MATCH_ANY`.
const FUTEX_ANY: u64 = 0xffff_ffff;

const OFF_SQ_RING: u64 = 0;
const OFF_SQES: u64 = 0x1000_0000;

/// Requests in flight at once: the wait's, its cancel and a wake.
const ENTRIES: u32 = 8;
/// The `user_data` of the wait's own request; every other completion is taken and dropped.
const WAITED: u64 = 1;
const CANCEL: u64 = 2;
const WAKE: u64 = 3;
/// How long a cancelled request may take to end: past it the ring is let go (its requests
/// end with it) and the wait fails naming it.
const LETTING_GO: Duration = Duration::from_secs(5);
/// The size of the registered region: one page, the wait argument at 0 and its mask after.
const REGION: usize = 4096;
const MASK_AT: usize = 64;

#[allow(dead_code, reason = "a layout of linux/io_uring.h, read by the kernel")]
#[expect(blaze::unwired, reason = "wired: a kernel ABI layout whose fields the kernel reads, not Rust")]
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

#[allow(dead_code, reason = "a layout of linux/io_uring.h, read by the kernel")]
#[expect(blaze::unwired, reason = "wired: a kernel ABI layout whose fields the kernel reads, not Rust")]
#[repr(C)]
struct Cqe {
    user_data: u64,
    res: i32,
    flags: u32,
}

/// A mapping, unmapped when dropped.
struct Map {
    at: ptr::NonNull<u8>,
    len: usize,
}

impl Map {
    /// `len` bytes of `fd` at `offset`, or anonymous memory for `fd` -1.
    fn new(fd: RawFd, len: usize, offset: u64) -> io::Result<Map> {
        let flags = match fd {
            -1 => linux::MapFlags::PRIVATE | linux::MapFlags::ANONYMOUS | linux::MapFlags::POPULATE,
            _ => linux::MapFlags::SHARED | linux::MapFlags::POPULATE,
        };
        // SAFETY: the kernel places a new mapping. Shared ring words are accessed through
        // raw pointers and atomics according to the io_uring ownership protocol.
        let at = unsafe {
            linux::mmap(None, len, linux::Prot::READ | linux::Prot::WRITE, flags, (fd != -1).then(|| Fd::new(fd)), offset)
        }
        .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
        Ok(Map { at, len })
    }

    /// The `T` at `offset`, checked against the mapping.
    fn at<T>(&self, offset: usize) -> io::Result<*mut T> {
        let at = self.at.as_ptr().wrapping_add(offset).cast::<T>();
        if !at.is_aligned() || offset.checked_add(size_of::<T>()).map_or(true, |end| end > self.len) {
            return Err(io::Error::other("wait ring: misaligned or out-of-bounds mapping offset"));
        }
        Ok(at)
    }
}

impl Drop for Map {
    fn drop(&mut self) {
        // SAFETY: the mapping is owned by this Map and no user accesses it after drop.
        _ = unsafe { linux::munmap(self.at, self.len) };
    }
}

/// Converts a kernel ring offset/index (`u32`) to `usize` without `as` casts.
fn u32_usize(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

/// Converts a pointer address to the 64-bit field used by the kernel ABI.
fn ptr_u64<T>(pointer: *const T) -> u64 {
    pointer as u64
}

/// How a waiting `io_uring_enter` passes its deadline and signal mask to the kernel, chosen once
/// at ring setup from the kernel's answer to `IORING_REGISTER_MEM_REGION` ([`wait_arg_of`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum WaitArgKind {
    /// Registered wait region (`IORING_REGISTER_MEM_REGION` + `MEM_REGION_REG_WAIT_ARG`,
    /// Linux 6.13+): `io_uring_enter_reg_wait` names offset 0 with `ABS_TIMER`.
    Region,
    /// Inline `io_uring_getevents_arg` (`IORING_ENTER_EXT_ARG`, Linux 5.11+): `io_uring_enter`
    /// passes the remaining length recomputed by [`until`] before each entry (no `ABS_TIMER`
    /// before Linux 6.12).
    Inline,
}

/// Classifies the kernel's answer to `IORING_REGISTER_MEM_REGION` with
/// `MEM_REGION_REG_WAIT_ARG`:
/// - `Ok(())` => registered wait region ([`WaitArgKind::Region`], Linux 6.13+);
/// - `Err(Errno::Inval | Errno::NoSys)` => kernel lacks `IORING_REGISTER_MEM_REGION`
///   (Linux 6.7–6.12), use inline `io_uring_getevents_arg` ([`WaitArgKind::Inline`]);
/// - any other error (`EPERM`, `EACCES`, `EBADF`, `ENOMEM`, ...) fails ring creation loudly,
///   naming the step (`no-fallback`).
const fn wait_arg_of(registered: Result<(), Errno>) -> Result<WaitArgKind, Errno> {
    match registered {
        Ok(()) => Ok(WaitArgKind::Region),
        Err(Errno::Inval | Errno::NoSys) => Ok(WaitArgKind::Inline),
        Err(refused) => Err(refused),
    }
}

/// Storage and dispatch mode for waiting `io_uring_enter` calls on a [`WaitRing`].
enum WaitArg {
    /// Registered wait region (`IORING_REGISTER_MEM_REGION` + `MEM_REGION_REG_WAIT_ARG`):
    /// `wait` points at offset 0 of `_region`, which stays mapped until after `WaitRing::fd`
    /// is closed.
    Region {
        wait: *mut linux::RegWait,
        _region: Map,
    },
    /// Inline `io_uring_getevents_arg` (`IORING_ENTER_EXT_ARG`, Linux 5.11+): no registered
    /// region mapping is retained.
    Inline,
}

/// Builds the inline `io_uring_getevents_arg` wait descriptor: remaining duration `left`
/// (recomputed by [`until`] before each entry; `None` for no timeout) under [`WAITING_MASK`].
fn inline_wait(left: Option<Duration>) -> linux::EnterWait {
    linux::EnterWait {
        left: left.map(Timespec::from_duration),
        mask: Some(linux::SigSet(WAITING_MASK)),
    }
}

/// A thread's wait ring.
struct WaitRing {
    // Closed first: the kernel ends what is in flight, then the memory it names goes.
    fd: linux::OwnedFd,
    sq_head: *const AtomicU32,
    sq_tail: *const AtomicU32,
    sq_mask: u32,
    sq_entries: u32,
    sqes: *mut Sqe,
    cq_head: *const AtomicU32,
    cq_tail: *const AtomicU32,
    cq_mask: u32,
    cqes: *const Cqe,
    tail: u32,
    /// How waiting `io_uring_enter` calls carry their deadline and signal mask (registered
    /// wait region on Linux 6.13+, or inline `io_uring_getevents_arg` on Linux 6.7–6.12).
    arg: WaitArg,
    /// What a `waitid` writes of its child, and a sleep's absolute time: the kernel's until
    /// the request ends.
    info: Box<siginfo_t, Global>,
    sleep: Box<Timespec, Global>,
    /// A cancel or wake left a request unresolved. Drop the ring before reusing it.
    lost: bool,
    _rings: Map,
    _sqe_map: Map,
}

impl WaitRing {
    fn new() -> io::Result<WaitRing> {
        Self::new_with_override(None)
    }

    fn new_with_override(force_arg: Option<WaitArgKind>) -> io::Result<WaitRing> {
        let refused = |step: &str, error: io::Error| {
            io::Error::new(
                error.kind(),
                // alloc: the error of a setup that failed.
                format!(
                    "a thread's wait ring: {step}: {error} (blaze's wait ring needs Linux 6.7 or later, and this is Linux {})",
                    crate::cgroup::kernel()
                ),
            )
        };
        let setup_flags = linux::SetupFlags::SUBMIT_ALL
            | linux::SetupFlags::R_DISABLED
            | linux::SetupFlags::SINGLE_ISSUER
            | linux::SetupFlags::DEFER_TASKRUN;
        let mut params = linux::UringParams {
            flags: setup_flags.bits(),
            ..linux::UringParams::default()
        };
        let fd = linux::io_uring_setup(ENTRIES, &mut params).map_err(|error| {
            // The sandbox's filter answers so, as a kernel with no io_uring does.
            let step = if error == Errno::NoSys {
                "io_uring_setup (a kernel with no io_uring answers so, and so does blaze's sandbox to what it \
                 runs: a blaze the sandbox launched waits with direct system calls when its environment has \
                 the launcher's `__BLAZE_SANDBOXED=1`, which this process's has not)"
            } else {
                "io_uring_setup"
            };
            refused(step, io::Error::from_raw_os_error(i32::from(error.raw())))
        })?;
        let (sq, cq) = (&params.sq_off, &params.cq_off);
        let extent = |offset: u32, count: u32, stride: usize| {
            u32_usize(count)
                .checked_mul(stride)
                .and_then(|bytes| u32_usize(offset).checked_add(bytes))
                .filter(|&len| isize::try_from(len).is_ok())
                .ok_or_else(|| io::Error::other("wait ring: mapping size overflow"))
        };
        let sq_len = extent(sq.array, params.sq_entries, size_of::<u32>())?;
        let cq_len = extent(cq.cqes, params.cq_entries, size_of::<Cqe>())?;
        let sqe_len = extent(0, params.sq_entries, size_of::<Sqe>())?;
        let rings = Map::new(fd.fd().raw(), sq_len.max(cq_len), OFF_SQ_RING)
            .map_err(|error| refused("mapping its rings", error))?;
        let sqe_map =
            Map::new(fd.fd().raw(), sqe_len, OFF_SQES)
                .map_err(|error| refused("mapping its requests", error))?;
        let array: *mut u32 = rings.at(u32_usize(sq.array))?;
        for index in 0..params.sq_entries {
            // SAFETY: the kernel's array has `sq_entries` slots in `rings`, not yet read by it.
            unsafe { array.add(u32_usize(index)).write(index) };
        }
        let arg = if force_arg == Some(WaitArgKind::Inline) {
            WaitArg::Inline
        } else {
            let region =
                Map::new(-1, REGION, 0).map_err(|error| refused("its wait region", error))?;
            let mask: *mut u64 = region.at(MASK_AT)?;
            // SAFETY: in the region, aligned, and no one else's.
            unsafe { mask.write(WAITING_MASK) };
            let wait: *mut linux::RegWait = region.at(0)?;
            // SAFETY: as above; the kernel reads it at each waiting enter.
            unsafe {
                wait.write(linux::RegWait {
                    sigmask: ptr_u64(mask),
                    sigmask_sz: KERNEL_SIGSET,
                    ..linux::RegWait::ZERO
                });
            };
            let mut desc = linux::RegionDesc {
                user_addr: ptr_u64(region.at.as_ptr()),
                size: u64::try_from(REGION).unwrap_or(0),
                flags: linux::MEM_REGION_TYPE_USER,
                ..linux::RegionDesc::default()
            };
            let reg = linux::MemRegionReg {
                region_uptr: ptr_u64(&mut desc as *mut linux::RegionDesc),
                flags: linux::MEM_REGION_REG_WAIT_ARG,
                resv: [0; 2],
            };
            // SAFETY: `desc` is a live writable local for the call, and `region` stays mapped in
            // `WaitArg::Region` until after `fd` is closed (or is dropped below if inline mode is
            // selected).
            let registered =
                unsafe { linux::io_uring_register(fd.fd(), linux::Register::MemRegion(&reg)) };
            match wait_arg_of(registered) {
                Ok(WaitArgKind::Region) => WaitArg::Region { wait, _region: region },
                Ok(WaitArgKind::Inline) => {
                    drop(region);
                    WaitArg::Inline
                }
                Err(error) => {
                    return Err(refused(
                        "registering its wait region",
                        io::Error::from_raw_os_error(i32::from(error.raw())),
                    ));
                }
            }
        };
        // Enabled by the thread that waits on it, its one issuer.
        // SAFETY: no submission entries are queued yet; `fd` is a valid ring owned here.
        unsafe { linux::io_uring_register(fd.fd(), linux::Register::EnableRings) }.map_err(
            |error| refused("enabling it", io::Error::from_raw_os_error(i32::from(error.raw()))),
        )?;
        // SAFETY: the kernel put each ring's mask, a `u32` it never changes, at its offset.
        let sq_mask = unsafe { *rings.at::<u32>(u32_usize(sq.ring_mask))? };
        // SAFETY: as above.
        let cq_mask = unsafe { *rings.at::<u32>(u32_usize(cq.ring_mask))? };
        if sq_mask.checked_add(1) != Some(params.sq_entries) || cq_mask.checked_add(1) != Some(params.cq_entries) {
            return Err(io::Error::other("wait ring: masks disagree with entry counts"));
        }
        Ok(WaitRing {
            sq_head: rings.at::<AtomicU32>(u32_usize(sq.head))?.cast_const(),
            sq_tail: rings.at::<AtomicU32>(u32_usize(sq.tail))?.cast_const(),
            sq_mask,
            sq_entries: params.sq_entries,
            sqes: sqe_map.at::<Sqe>(0)?,
            cq_head: rings.at::<AtomicU32>(u32_usize(cq.head))?.cast_const(),
            cq_tail: rings.at::<AtomicU32>(u32_usize(cq.tail))?.cast_const(),
            cq_mask,
            cqes: rings.at::<Cqe>(u32_usize(cq.cqes))?.cast_const(),
            tail: 0,
            arg,
            info: Box::new_in(siginfo_t::ZERO, Global), // alloc: once per thread's ring.
            sleep: Box::new_in(Timespec::ZERO, Global), // alloc: once per thread's ring.
            lost: false,
            fd,
            _rings: rings,
            _sqe_map: sqe_map,
        })
    }

    /// Writes `sqe` for the next enter to submit: false where the ring is full.
    fn push(&mut self, sqe: Sqe) -> bool {
        // SAFETY: the kernel's counter in `rings`, mapped while `self` lives.
        let head = unsafe { (*self.sq_head).load(Ordering::Acquire) };
        if self.tail.wrapping_sub(head) >= self.sq_entries {
            return false;
        }
        // SAFETY: masked below `sq_entries`; a slot past the kernel's tail is not the kernel's.
        unsafe { self.sqes.add(u32_usize(self.tail & self.sq_mask)).write(sqe) };
        self.tail = self.tail.wrapping_add(1);
        // SAFETY: only this thread writes the tail; the release publishes the request.
        unsafe { (*self.sq_tail).store(self.tail, Ordering::Release) };
        true
    }

    /// One `io_uring_enter`: submits what was pushed and, with `wait`, waits for a completion
    /// for up to `left` (no limit for `None`), using the ring's probed [`WaitArg`] form.
    fn enter(&mut self, wait: bool, left: Option<Duration>) -> io::Result<Once<()>> {
        // SAFETY: the kernel's counter, as in `push`.
        let head = unsafe { (*self.sq_head).load(Ordering::Acquire) };
        let submit = self.tail.wrapping_sub(head);
        let entered = if !wait {
            // SAFETY: the ring's submissions stay live through completion.
            unsafe { linux::io_uring_enter(self.fd.fd(), submit, 0, linux::EnterFlags::NONE, None) }
        } else {
            match &self.arg {
                WaitArg::Region { wait, .. } => {
                    let wait = *wait;
                    let (ts, ts_flags, flags) = match left {
                        Some(left) => (
                            Timespec::from_duration(monotonic()?.saturating_add(left)),
                            linux::REG_WAIT_TS,
                            linux::EnterFlags::GET_EVENTS | linux::EnterFlags::ABS_TIMER,
                        ),
                        None => (Timespec::ZERO, 0, linux::EnterFlags::GET_EVENTS),
                    };
                    // SAFETY: the region's wait argument; the kernel reads it only inside an
                    // enter, and this thread is its only writer.
                    unsafe {
                        (&raw mut (*wait).ts).write(ts);
                        (&raw mut (*wait).flags).write(ts_flags);
                    }
                    // SAFETY: the ring's submissions stay live through completion; offset 0 in the
                    // registered wait region was written above and is not modified during the call.
                    unsafe { linux::io_uring_enter_reg_wait(self.fd.fd(), submit, 1, flags, 0) }
                }
                WaitArg::Inline => {
                    let inline = inline_wait(left);
                    // SAFETY: the ring's submissions stay live through completion; `inline` and
                    // the timespec/sigmask it holds live for the duration of the syscall.
                    unsafe {
                        linux::io_uring_enter(
                            self.fd.fd(),
                            submit,
                            1,
                            linux::EnterFlags::GET_EVENTS,
                            Some(&inline),
                        )
                    }
                }
            }
        };
        match entered {
            Ok(_) => Ok(Once::Ready(())),
            Err(Errno::Intr) => Ok(Once::Interrupted),
            Err(linux::ETIME) => Ok(Once::TimedOut),
            Err(Errno::Busy | Errno::Again) => Ok(Once::Ready(())),
            Err(error) => Err(io::Error::from_raw_os_error(i32::from(error.raw()))),
        }
    }

    /// Drain all completions, returning the result of the selected request if it ended.
    fn take(&mut self, target: u64) -> Option<i32> {
        // SAFETY: only this thread writes the head.
        let mut head = unsafe { (*self.cq_head).load(Ordering::Relaxed) };
        // SAFETY: the kernel moves the tail; the acquire pairs with its release of entries.
        let tail = unsafe { (*self.cq_tail).load(Ordering::Acquire) };
        let mut waited = None;
        while head != tail {
            // SAFETY: masked below the completion ring's entries; posted (the acquire above)
            // and not reused until the head moves past it.
            let Cqe { user_data, res, .. } =
                unsafe { self.cqes.add(u32_usize(head & self.cq_mask)).read() };
            if user_data == target {
                waited = Some(res);
            }
            head = head.wrapping_add(1);
        }
        // SAFETY: as above; the release orders the reads before the kernel's reuse.
        unsafe { (*self.cq_head).store(head, Ordering::Release) };
        waited
    }

    /// `sqe` as the wait's own request, until it ends or `deadline` on `clock`: its result,
    /// or `Deadline` once it was cancelled unended (or ended `ECANCELED` by the cancel).
    fn wait_for(
        &mut self,
        what: &'static str,
        sqe: Sqe,
        deadline: Option<Deadline>,
        clock: &impl Clock,
    ) -> Result<Waited<i32>, WaitError> {
        _ = self.take(WAITED);
        let request = Sqe { user_data: WAITED, ..sqe };
        if !self.push(request) {
            return Err(WaitError::io(what, io::Error::other("this thread's wait ring is full")));
        }
        let waited = until(what, clock, deadline, |left| {
            let entered = self.enter(true, left)?;
            if let Some(res) = self.take(WAITED) {
                // An interrupted completion retired the request, unlike EINTR from
                // enter itself. Reissue it under the original deadline. If the ring
                // has no room, report that failure without cancelling a retired SQE.
                if res == -i32::from(Errno::Intr.raw()) {
                    return Ok(if self.push(request) {
                        Once::Interrupted
                    } else {
                        Once::Ready(-i32::from(Errno::Busy.raw()))
                    });
                }
                return Ok(Once::Ready(res));
            }
            Ok(match entered {
                Once::Ready(()) | Once::Spurious => Once::Spurious,
                Once::Interrupted => Once::Interrupted,
                Once::TimedOut => Once::TimedOut,
            })
        });
        match waited {
            Ok(Waited::Ready(res)) => Ok(Waited::Ready(res)),
            Ok(Waited::Deadline) => match self.cancel(what)? {
                res if res == -i32::from(Errno::Canceled.raw()) || res == -i32::from(Errno::Intr.raw()) => {
                    Ok(Waited::Deadline)
                }
                // It ended between the deadline and the cancel: what it ended with.
                res => Ok(Waited::Ready(res)),
            },
            Err(error) => {
                // Ended before the error is returned, whatever it ended with.
                self.cancel(what)?;
                Err(error)
            }
        }
    }

    /// Cancels the wait's own request and takes its end, within [`LETTING_GO`].
    fn cancel(&mut self, what: &'static str) -> Result<i32, WaitError> {
        let sqe =
            Sqe { opcode: OP_ASYNC_CANCEL, addr: WAITED, user_data: CANCEL, ..Sqe::default() };
        if !self.push(sqe) {
            self.lost = true;
            return Err(WaitError::io(
                what,
                io::Error::other("no room in the wait ring to cancel"),
            ));
        }
        let clock = Monotonic::new();
        let deadline = Deadline::after(clock.now(), LETTING_GO);
        let ended = until(what, &clock, Some(deadline), |left| {
            let entered = self.enter(true, left)?;
            if let Some(res) = self.take(WAITED) {
                return Ok(Once::Ready(res));
            }
            Ok(match entered {
                Once::Interrupted => Once::Interrupted,
                Once::TimedOut => Once::TimedOut,
                Once::Ready(()) | Once::Spurious => Once::Spurious,
            })
        });
        match ended {
            Ok(Waited::Ready(res)) => Ok(res),
            Ok(Waited::Deadline) => {
                self.lost = true;
                Err(WaitError::io(
                    what,
                    io::Error::new(
                        io::ErrorKind::TimedOut,
                        "its request in the thread's wait ring did not end within 5 s of its cancel",
                    ),
                ))
            }
            Err(error) => {
                self.lost = true;
                Err(error)
            }
        }
    }

    /// One futex wait on the 32-bit word at `word` (this process's alone with
    /// [`FUTEX2_U32_PRIVATE`], keyed by the mapped page with [`FUTEX2_U32_SHARED`]).
    fn futex_wait(
        &mut self,
        what: &'static str,
        word: *const u32,
        flags: i32,
        expected: u32,
        deadline: Option<Deadline>,
        clock: &impl Clock,
    ) -> Result<Waited<()>, WaitError> {
        let sqe = Sqe {
            opcode: OP_FUTEX_WAIT,
            fd: flags,
            addr: ptr_u64(word),
            off: u64::from(expected),
            addr3: FUTEX_ANY,
            ..Sqe::default()
        };
        match self.wait_for(what, sqe, deadline, clock)? {
            Waited::Deadline => Ok(Waited::Deadline),
            // Woken, or the word no longer held `expected`: the parker looks again.
            Waited::Ready(res) if res >= 0 || res == -i32::from(Errno::Again.raw()) => Ok(Waited::Ready(())),
            Waited::Ready(res) => Err(WaitError::io(what, io::Error::from_raw_os_error(-res))),
        }
    }

    /// Wakes one waiter on `word` through the ring: false without a successful completion.
    fn futex_wake(&mut self, word: &crate::atomic::AtomicU32) -> bool {
        _ = self.take(WAKE);
        let sqe = Sqe {
            opcode: OP_FUTEX_WAKE,
            fd: FUTEX2_U32_PRIVATE,
            addr: ptr_u64(word.as_ptr()),
            off: 1,
            addr3: FUTEX_ANY,
            user_data: WAKE,
            ..Sqe::default()
        };
        if !self.push(sqe) {
            return false;
        }
        // An enter can return busy or interrupted without submitting the wake.
        // Only its inline completion proves success. Never submit an outstanding
        // wake on a later call, after the borrow of the word has ended.
        if let (Ok(_), Some(res)) = (self.enter(false, None), self.take(WAKE)) {
            return res >= 0;
        }
        self.lost = true;
        false
    }

    fn waitid(
        &mut self,
        what: &'static str,
        pid: pid_t,
        keep: bool,
        deadline: Option<Deadline>,
        clock: &impl Clock,
    ) -> Result<Waited<()>, WaitError> {
        let options = proc::WEXITED | if keep { proc::WNOWAIT } else { 0 };
        let sqe = Sqe {
            opcode: OP_WAITID,
            len: proc::P_PID,
            fd: pid,
            file_index: u32::from_ne_bytes(options.to_ne_bytes()),
            off: ptr_u64(&mut *self.info as *mut siginfo_t),
            ..Sqe::default()
        };
        match self.wait_for(what, sqe, deadline, clock)? {
            Waited::Deadline => Ok(Waited::Deadline),
            Waited::Ready(0) => Ok(Waited::Ready(())),
            Waited::Ready(res) => Err(WaitError::io(what, io::Error::from_raw_os_error(-res))),
        }
    }

    fn poll(
        &mut self,
        what: &'static str,
        fd: RawFd,
        events: c_short,
        deadline: Option<Deadline>,
        clock: &impl Clock,
    ) -> Result<Waited<c_short>, WaitError> {
        let sqe = Sqe {
            opcode: OP_POLL_ADD,
            fd,
            op_flags: u32::from(u16::from_ne_bytes(events.to_ne_bytes())),
            ..Sqe::default()
        };
        match self.wait_for(what, sqe, deadline, clock)? {
            Waited::Deadline => Ok(Waited::Deadline),
            Waited::Ready(res) if res >= 0 => {
                let revents = u16::try_from(res)
                    .map(|bits| i16::from_ne_bytes(bits.to_ne_bytes()))
                    .map_err(|_| WaitError::io(what, io::Error::other("io_uring poll revents out of 16-bit range")))?;
                Ok(Waited::Ready(revents))
            }
            Waited::Ready(res) => Err(WaitError::io(what, io::Error::from_raw_os_error(-res))),
        }
    }

    fn sleep_until(
        &mut self,
        what: &'static str,
        deadline: Deadline,
        clock: &impl Clock,
    ) -> Result<(), WaitError> {
        let left = deadline.left(clock.now());
        let at = monotonic().map_err(|error| WaitError::io(what, error))?.saturating_add(left);
        *self.sleep = Timespec::from_duration(at);
        let sqe = Sqe {
            opcode: OP_TIMEOUT,
            addr: ptr_u64(&*self.sleep as *const Timespec),
            len: 1,
            op_flags: TIMEOUT_ABS,
            ..Sqe::default()
        };
        match self.wait_for(what, sqe, Some(deadline), clock)? {
            // The ring's timeout fired (`ETIME`), or the deadline passed on the wait's clock.
            Waited::Deadline => Ok(()),
            Waited::Ready(res) if res == -i32::from(linux::ETIME.raw()) || res >= 0 => Ok(()),
            Waited::Ready(res) => Err(WaitError::io(what, io::Error::from_raw_os_error(-res))),
        }
    }
}

thread_local! {
    /// This thread's wait ring, made at its first wait.
    static RING: RefCell<Option<WaitRing>> = const { RefCell::new(None) };
}

/// `f` on this thread's wait ring, made if it has none; let go after a cancel that failed.
///
/// Returns `None` ONLY when `RING`'s thread-local slot has already been destroyed (for example
/// during glibc `__nptl_deallocate_tsd` pthread key destructors or `__run_exit_handlers`
/// `atexit` callbacks after `__call_tls_dtors()`), so callers execute the equivalent zero-TLS
/// direct kernel syscall (`super::direct::*`) instead of panicking with `AccessError` inside
/// an `extern "C"` teardown frame.
#[inline(never)]
fn with_ring<T>(
    what: &'static str,
    f: impl FnOnce(&mut WaitRing) -> Result<T, WaitError>,
) -> Option<Result<T, WaitError>> {
    RING.try_with(|cell| {
        let mut held = cell.try_borrow_mut().map_err(|_| {
            WaitError::io(
                what,
                io::Error::other("this thread's wait ring is held by a wait it is inside"),
            )
        })?;
        // A caller's Clock can unwind after staging a wait. Own the ring until
        // the call returns so a later wait cannot submit that abandoned SQE.
        let mut ring = match held.take() {
            Some(ring) => ring,
            None => WaitRing::new().map_err(|error| WaitError::io(what, error))?,
        };
        let done = f(&mut ring);
        if !ring.lost {
            *held = Some(ring);
        }
        done
    })
    .ok()
}

/// The futex of a [`super::Parker`] on Linux: a wait through this thread's ring, a wake
/// through the waker's ring where it has one and with a plain `FUTEX_WAKE` where it has none.
pub(crate) struct Futexes;

impl Futex for Futexes {
    fn wait<C: Clock>(
        &self,
        what: &'static str,
        word: &crate::atomic::AtomicU32,
        expected: u32,
        deadline: Option<Deadline>,
        clock: &C,
    ) -> Result<Waited<()>, WaitError> {
        match with_ring(what, |ring| {
            ring.futex_wait(what, word.as_ptr(), FUTEX2_U32_PRIVATE, expected, deadline, clock)
        }) {
            Some(done) => done,
            None => super::direct::Direct(&super::direct::Kernel).wait(what, word, expected, deadline, clock),
        }
    }

    #[inline(never)]
    fn wake(&self, word: &crate::atomic::AtomicU32) {
        let woke = RING
            .try_with(|cell| match cell.try_borrow_mut() {
                Ok(mut held) => {
                    let Some(ring) = held.as_mut() else { return false };
                    let woke = ring.futex_wake(word);
                    if ring.lost {
                        *held = None;
                    }
                    woke
                }
                Err(_) => false,
            })
            .unwrap_or(false);
        if !woke {
            super::direct::word_wake(word, false);
        }
    }
}

/// The shared-address wait of [`super::wait_shared`] on this thread's ring: one
/// `IORING_OP_FUTEX_WAIT` of [`FUTEX2_U32_SHARED`] on `word`'s low half (its address, the
/// word being little-endian), with the deadline in the ring's registered wait region.
pub(crate) fn wait_shared(
    what: &'static str,
    word: &AtomicU64,
    expected: u32,
    deadline: Deadline,
    clock: &impl Clock,
) -> Result<Waited<()>, WaitError> {
    let low = word.as_ptr().cast::<u32>().cast_const();
    match with_ring(what, |ring| {
        ring.futex_wait(what, low, FUTEX2_U32_SHARED, expected, Some(deadline), clock)
    }) {
        Some(done) => done,
        None => super::direct::wait_shared(what, word, expected, deadline, clock),
    }
}

/// This process's children on Linux: a reap is `wait4(WNOHANG)`, a wait for an exit is
/// `IORING_OP_WAITID` on this thread's ring.
pub(crate) struct Kids;

impl Children for Kids {
    type Reaped = (c_int, linux::Rusage);

    fn reap_now(&mut self, pid: i32) -> Result<Option<Self::Reaped>, CallError> {
        // `WNOHANG` never blocks; an interruption is retried a few times, then is the error.
        for _ in 0..4 {
            match linux::wait4_now(pid) {
                Ok(reaped) => return Ok(reaped),
                Err(Errno::Intr) => {}
                Err(error) => {
                    return Err(CallError::Os(io::Error::from_raw_os_error(i32::from(error.raw()))));
                }
            }
        }
        Err(CallError::Os(io::Error::from_raw_os_error(i32::from(Errno::Intr.raw()))))
    }

    fn exited<C: Clock>(
        &mut self,
        what: &'static str,
        pid: i32,
        keep: bool,
        deadline: Option<Deadline>,
        clock: &C,
    ) -> Result<Waited<()>, WaitError> {
        match with_ring(what, |ring| ring.waitid(what, pid, keep, deadline, clock)) {
            Some(done) => done,
            None => super::direct::Direct(&super::direct::Kernel).exited(what, pid, keep, deadline, clock),
        }
    }
}

/// Waits until `fd` is ready for `events` through this thread's ring: its `revents`.
pub(crate) fn poll(
    what: &'static str,
    fd: RawFd,
    events: c_short,
    deadline: Option<Deadline>,
    clock: &impl Clock,
) -> Result<Waited<c_short>, WaitError> {
    match with_ring(what, |ring| ring.poll(what, fd, events, deadline, clock)) {
        Some(done) => done,
        None => super::direct::poll(what, fd, events, deadline, clock),
    }
}

/// Sleeps until `deadline` on `clock` on a ring timeout.
pub(crate) fn sleep_until(
    what: &'static str,
    deadline: Deadline,
    clock: &impl Clock,
) -> Result<(), WaitError> {
    match with_ring(what, |ring| ring.sleep_until(what, deadline, clock)) {
        Some(done) => done,
        None => super::direct::sleep_until(what, deadline, clock),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::atomic::AtomicU32;
    use std::sync::Arc;

    /// The wait argument's form follows the kernel's answer to `IORING_REGISTER_MEM_REGION`:
    /// registered region when accepted (`Ok(())`), inline `io_uring_getevents_arg` when unknown
    /// to older Linux 6.7–6.12 kernels (`EINVAL` / `ENOSYS`), and loud failure on any other
    /// error (`EPERM`, `EACCES`, `EBADF`, `ENOMEM`, `EFAULT`) — never a silent downgrade.
    #[test]
    fn the_wait_arguments_form_follows_the_kernels_answer() {
        assert_eq!(wait_arg_of(Ok(())), Ok(WaitArgKind::Region));
        assert_eq!(wait_arg_of(Err(Errno::Inval)), Ok(WaitArgKind::Inline));
        assert_eq!(wait_arg_of(Err(Errno::NoSys)), Ok(WaitArgKind::Inline));
        for refused in [Errno::Perm, Errno::Acces, Errno::BadF, Errno::NoMem, Errno::Fault] {
            assert_eq!(wait_arg_of(Err(refused)), Err(refused), "must refuse {refused:?} loudly");
        }
    }

    /// The inline form's argument carries the remaining relative duration (not an absolute
    /// timestamp, since `IORING_ENTER_ABS_TIMER` is 6.12+) under [`WAITING_MASK`], both with
    /// and without a deadline.
    #[test]
    fn the_inline_wait_names_what_is_left_under_the_waiting_mask() {
        let left = Duration::from_millis(40);
        let wait = inline_wait(Some(left));
        assert_eq!(wait.left, Some(Timespec::from_duration(left)));
        assert_eq!(wait.mask, Some(linux::SigSet(WAITING_MASK)));
        let endless = inline_wait(None);
        assert_eq!(endless.left, None);
        assert_eq!(endless.mask, Some(linux::SigSet(WAITING_MASK)));
    }

    /// Returns `true` when `io_uring_setup` is reachable on this host (not blocked by a sandbox
    /// seccomp filter or disabled in the kernel).
    fn uring_available() -> bool {
        matches!(linux::probe_setup_null(), Errno::Fault)
    }

    /// A sleep on this thread's ring ends at its deadline on whichever wait-argument form this
    /// kernel supports (registered region on 6.13+, inline `getevents` on 6.7–6.12).
    #[test]
    fn a_ring_sleep_ends_at_its_deadline() {
        if !uring_available() {
            return;
        }
        let clock = Monotonic::new();
        let began = clock.now();
        sleep_until("a test's sleep", Deadline::after(began, Duration::from_millis(30)), &clock)
            .expect("the ring sleeps");
        let slept = clock.now().saturating_sub(began);
        assert!(slept >= Duration::from_millis(30), "slept {slept:?}");
        assert!(slept < Duration::from_secs(5), "slept {slept:?}");
    }

    /// A futex wait through the ring ends at its deadline when unwoken and wakes promptly when
    /// another thread wakes it (through its own ring's `IORING_OP_FUTEX_WAKE`).
    #[test]
    fn a_ring_futex_wait_ends_at_its_deadline_and_at_a_wake() {
        if !uring_available() {
            return;
        }
        let clock = Monotonic::new();
        let word = AtomicU32::new(0);
        let began = clock.now();
        let waited = Futexes
            .wait("a test's park", &word, 0, Some(Deadline::after(began, Duration::from_millis(30))), &clock)
            .expect("the ring waits");
        assert_eq!(waited, Waited::Deadline);

        let word = Arc::new_in(AtomicU32::new(0), Global);
        let waker = {
            let word = Arc::clone(&word);
            std::thread::spawn(move || {
                let clock = Monotonic::new();
                let _ = sleep_until("the waker's delay", Deadline::after(clock.now(), Duration::from_millis(20)), &clock);
                word.store(1, Ordering::Release);
                Futexes.wake(&word);
            })
        };
        let began = clock.now();
        let waited = Futexes
            .wait("a test's park", &word, 0, Some(Deadline::after(began, Duration::from_secs(5))), &clock)
            .expect("the ring waits");
        assert_eq!(waited, Waited::Ready(()));
        assert!(clock.now().saturating_sub(began) < Duration::from_secs(5));
        waker.join().expect("the waker");
    }

    /// Exercises the inline `io_uring_getevents_arg` path directly even on Linux 6.13+ kernels
    /// that support `IORING_REGISTER_MEM_REGION`, proving both sleep and futex-wait timeouts
    /// work end-to-end without a registered wait region.
    #[test]
    fn an_inline_wait_ring_completes_sleep_and_futex_wait() {
        if !uring_available() {
            return;
        }
        let mut ring = WaitRing::new_with_override(Some(WaitArgKind::Inline))
            .expect("inline wait ring setup");
        assert!(matches!(ring.arg, WaitArg::Inline));

        let clock = Monotonic::new();
        let began = clock.now();
        ring.sleep_until("inline ring sleep", Deadline::after(began, Duration::from_millis(25)), &clock)
            .expect("inline ring sleep");
        let slept = clock.now().saturating_sub(began);
        assert!(slept >= Duration::from_millis(25), "slept {slept:?}");
        assert!(slept < Duration::from_secs(5), "slept {slept:?}");

        let word = AtomicU32::new(0);
        let began = clock.now();
        let waited = ring
            .futex_wait(
                "inline ring futex wait",
                word.as_ptr(),
                FUTEX2_U32_PRIVATE,
                0,
                Some(Deadline::after(began, Duration::from_millis(25))),
                &clock,
            )
            .expect("inline ring futex wait");
        assert_eq!(waited, Waited::Deadline);
    }

    /// Causal regression (Rule 23): on Linux glibc, thread teardown runs `__call_tls_dtors()`
    /// (destroying Rust `thread_local!`s including `RING`) strictly BEFORE `__nptl_deallocate_tsd()`
    /// runs `pthread_key_create` destructors (such as the JIT indexed-TLS `ender` stub). Any ring
    /// wait called during that phase must observe `RING` destroyed and delegate to zero-TLS
    /// `direct::*` syscalls instead of panicking with `AccessError` inside an `extern "C"` frame.
    #[test]
    fn ring_waits_survive_tls_destruction_via_direct_syscalls() {
        use blaze_sys::posix::thread::{
            pthread_key_create, pthread_key_delete, pthread_key_t, pthread_setspecific,
        };
        use core::ffi::c_void;

        if !uring_available() {
            return;
        }

        const BIT_TLS_DESTROYED: u32 = 1 << 0;
        const BIT_SHARED_READY: u32 = 1 << 1;
        const BIT_SHARED_DEADLINE: u32 = 1 << 2;
        const BIT_FUTEX_DEADLINE: u32 = 1 << 3;
        const BIT_SLEEP_OK: u32 = 1 << 4;
        const EXPECTED_BITS: u32 =
            BIT_TLS_DESTROYED | BIT_SHARED_READY | BIT_SHARED_DEADLINE | BIT_FUTEX_DEADLINE | BIT_SLEEP_OK;

        struct TeardownState {
            bits: core::sync::atomic::AtomicU32,
            shared_ready: AtomicU64,
            shared_zero: AtomicU64,
            futex_zero: AtomicU32,
        }

        unsafe extern "C" fn on_pthread_exit(raw: *mut c_void) {
            // SAFETY: `raw` points to the scoped `TeardownState` that outlives `thread::scope`.
            let state = unsafe { &*raw.cast::<TeardownState>() };
            let mut bits = 0u32;
            if RING.try_with(|_| ()).is_err() {
                bits |= BIT_TLS_DESTROYED;
            }
            let clock = Monotonic::new();
            if matches!(
                wait_shared(
                    "tls-teardown-wait-shared-ready",
                    &state.shared_ready,
                    0,
                    Deadline::after(clock.now(), Duration::from_millis(20)),
                    &clock,
                ),
                Ok(Waited::Ready(()))
            ) {
                bits |= BIT_SHARED_READY;
            }
            if matches!(
                wait_shared(
                    "tls-teardown-wait-shared-deadline",
                    &state.shared_zero,
                    0,
                    Deadline::after(clock.now(), Duration::from_millis(5)),
                    &clock,
                ),
                Ok(Waited::Deadline)
            ) {
                bits |= BIT_SHARED_DEADLINE;
            }
            if matches!(
                Futexes.wait(
                    "tls-teardown-futex-deadline",
                    &state.futex_zero,
                    0,
                    Some(Deadline::after(clock.now(), Duration::from_millis(5))),
                    &clock,
                ),
                Ok(Waited::Deadline)
            ) {
                bits |= BIT_FUTEX_DEADLINE;
            }
            if sleep_until(
                "tls-teardown-sleep",
                Deadline::after(clock.now(), Duration::from_millis(2)),
                &clock,
            )
            .is_ok()
            {
                bits |= BIT_SLEEP_OK;
            }
            state.bits.store(bits, Ordering::Release);
        }

        let mut key: pthread_key_t = 0;
        // SAFETY: `key` is a live local; `on_pthread_exit` is a static `extern "C"` destructor.
        let rc = unsafe { pthread_key_create(&mut key, Some(on_pthread_exit)) };
        assert_eq!(rc, 0, "pthread_key_create failed: {rc}");

        let state = TeardownState {
            bits: core::sync::atomic::AtomicU32::new(0),
            shared_ready: AtomicU64::new(1),
            shared_zero: AtomicU64::new(0),
            futex_zero: AtomicU32::new(0),
        };
        let state_addr = &state as *const TeardownState as usize;

        std::thread::scope(|scope| {
            let handle = scope.spawn(move || {
                // Force `RING` initialization on this thread so glibc destroys it during
                // `__call_tls_dtors()` strictly before running `on_pthread_exit`.
                let clock = Monotonic::new();
                sleep_until(
                    "init-ring-before-teardown",
                    Deadline::after(clock.now(), Duration::from_millis(1)),
                    &clock,
                )
                .expect("init ring before teardown");
                // SAFETY: `key` is live and `state_addr` outlives `scope`.
                let set_rc = unsafe { pthread_setspecific(key, state_addr as *const c_void) };
                assert_eq!(set_rc, 0, "pthread_setspecific failed: {set_rc}");
            });
            handle.join().expect("thread exits cleanly without TLS AccessError abort");
        });

        // SAFETY: no thread holds a value under `key` once `scope` joined the worker thread.
        unsafe { pthread_key_delete(key) };

        let got = state.bits.load(Ordering::Acquire);
        assert_eq!(
            got, EXPECTED_BITS,
            "ring waits during TLS destruction must observe destroyed RING and succeed via direct syscalls (got {got:#x}, expected {EXPECTED_BITS:#x})"
        );
    }
}
