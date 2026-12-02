//! The ring a thread waits on (Linux), one per thread that waits, made at its first wait: a
//! small io_uring of its own (`IORING_SETUP_SINGLE_ISSUER | DEFER_TASKRUN`, no kernel thread)
//! on which each blocking wait is one request, a futex wait (`IORING_OP_FUTEX_WAIT`, 6.7), a
//! child's exit (`IORING_OP_WAITID`, 6.7), a poll of one descriptor (`IORING_OP_POLL_ADD`) or
//! a sleep (`IORING_OP_TIMEOUT` to an absolute time). Each request's deadline is in the ring's
//! registered wait region (`IORING_REGISTER_MEM_REGION`, 6.13): the region holds the absolute
//! `CLOCK_MONOTONIC` time and the signal mask, `io_uring_enter` is told only its offset
//! (`IORING_ENTER_EXT_ARG_REG | ABS_TIMER`), and a retry after an interruption rewrites only
//! the region's time, recomputed from the wait's clock by [`super::until`]. A request whose
//! deadline passed is cancelled and its end taken before the wait returns, so the kernel
//! never writes memory the wait no longer holds.
//!
//! Linux 7.3 is blaze's floor (docs/v2/plan/design/deadline-waits.md step 5): its fix of
//! io_uring futex in-flight accounting is what lets an idle pool's threads park here. Nothing
//! is probed: a kernel without one of these fails the wait with an error naming it.
//!
//! The sandbox launcher stays off this ring: its seccomp filter refuses io_uring to what it
//! launches, and it waits between its fork and its exec, where nothing may be made. What it
//! launches is told so (`wait/choice.rs`), and a blaze there waits with direct system calls
//! (`wait/direct.rs`); a process not told so that meets the filter fails here, naming it.

use blaze_sys::{Errno, Fd, Timespec, linux, posix::{proc, signal::siginfo_t, types::{off_t, pid_t}}};
use core::ffi::{c_int, c_short};
use std::{
    cell::RefCell,
    io,
    os::fd::RawFd,
    ptr,
    sync::atomic::{AtomicU32, AtomicU64, Ordering},
    time::Duration,
};

use super::{
    CallError, Clock, Deadline, Monotonic, Once, WaitError, Waited,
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

const OFF_SQ_RING: off_t = 0;
const OFF_SQES: off_t = 0x1000_0000;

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
    fn new(fd: RawFd, len: usize, offset: off_t) -> io::Result<Map> {
        let flags = match fd {
            -1 => linux::MapFlags::PRIVATE | linux::MapFlags::ANONYMOUS | linux::MapFlags::POPULATE,
            _ => linux::MapFlags::SHARED | linux::MapFlags::POPULATE,
        };
        // SAFETY: the kernel places a new mapping. Shared ring words are accessed through
        // raw pointers and atomics according to the io_uring ownership protocol.
        let at = unsafe {
            linux::mmap(None, len, linux::Prot::READ | linux::Prot::WRITE, flags, (fd != -1).then(|| Fd::new(fd)), offset.cast_unsigned())
        }
        .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
        Ok(Map { at, len })
    }

    /// The `T` at `offset`, checked against the mapping.
    fn at<T>(&self, offset: usize) -> *mut T {
        assert!(
            offset + size_of::<T>() <= self.len,
            "offset {offset} of a {}-byte value is past the {}-byte wait ring mapping",
            size_of::<T>(),
            self.len,
        );
        self.at.as_ptr().wrapping_add(offset).cast()
    }
}

impl Drop for Map {
    fn drop(&mut self) {
        // SAFETY: the mapping is owned by this Map and no user accesses it after drop.
        _ = unsafe { linux::munmap(self.at, self.len) };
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
    /// The region's wait argument, which every waiting enter names.
    wait: *mut linux::RegWait,
    /// What a `waitid` writes of its child, and a sleep's absolute time: the kernel's until
    /// the request ends.
    info: Box<siginfo_t>,
    sleep: Box<Timespec>,
    /// A cancel that did not end its request in time: the ring is let go after this wait.
    lost: bool,
    _rings: Map,
    _sqe_map: Map,
    _region: Map,
}

/// `CLOCK_MONOTONIC` now.
fn monotonic() -> io::Result<Duration> {
    let now = linux::clock_gettime(linux::ClockId::Monotonic)
        .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
    Ok(Duration::new(u64::try_from(now.sec).unwrap_or(0), now.nsec as u32))
}

impl WaitRing {
    fn new() -> io::Result<WaitRing> {
        let refused = |step: &str, error: io::Error| {
            io::Error::new(
                error.kind(),
                // alloc: the error of a setup that failed.
                format!(
                    "a thread's wait ring: {step}: {error} (blaze needs Linux 7.3 or later, and this is Linux {})",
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
            let step = match error {
                Errno::NoSys => {
                    "io_uring_setup (a kernel with no io_uring answers so, and so does blaze's sandbox to what it \
                     runs: a blaze the sandbox launched waits with direct system calls when its environment has \
                     the launcher's `__BLAZE_SANDBOXED=1`, which this process's has not)"
                }
                _ => "io_uring_setup",
            };
            refused(step, io::Error::from_raw_os_error(i32::from(error.raw())))
        })?;
        let (sq, cq) = (&params.sq_off, &params.cq_off);
        let sq_len = sq.array as usize + params.sq_entries as usize * size_of::<u32>();
        let cq_len = cq.cqes as usize + params.cq_entries as usize * size_of::<Cqe>();
        let rings = Map::new(fd.fd().raw(), sq_len.max(cq_len), OFF_SQ_RING)
            .map_err(|error| refused("mapping its rings", error))?;
        let sqe_map =
            Map::new(fd.fd().raw(), params.sq_entries as usize * size_of::<Sqe>(), OFF_SQES)
                .map_err(|error| refused("mapping its requests", error))?;
        let array: *mut u32 = rings.at(sq.array as usize);
        for index in 0..params.sq_entries {
            // SAFETY: the kernel's array has `sq_entries` slots in `rings`, not yet read by it.
            unsafe { array.add(index as usize).write(index) };
        }
        let region = Map::new(-1, REGION, 0).map_err(|error| refused("its wait region", error))?;
        let mask: *mut u64 = region.at(MASK_AT);
        // SAFETY: in the region, aligned, and no one else's.
        unsafe { mask.write(WAITING_MASK) };
        let wait: *mut linux::RegWait = region.at(0);
        // SAFETY: as above; the kernel reads it at each waiting enter.
        unsafe {
            wait.write(linux::RegWait {
                sigmask: mask as u64,
                sigmask_sz: KERNEL_SIGSET,
                ..linux::RegWait::ZERO
            });
        };
        let mut desc = linux::RegionDesc {
            user_addr: region.at.as_ptr() as u64,
            size: REGION as u64,
            flags: linux::MEM_REGION_TYPE_USER,
            ..linux::RegionDesc::default()
        };
        let reg = linux::MemRegionReg {
            region_uptr: ptr::from_mut(&mut desc) as u64,
            flags: linux::MEM_REGION_REG_WAIT_ARG,
            resv: [0; 2],
        };
        // SAFETY: `desc` is a live writable local for the call, and `region` stays mapped in
        // `WaitRing::_region` until after `fd` is closed.
        unsafe { linux::io_uring_register(fd.fd(), linux::Register::MemRegion(&reg)) }.map_err(
            |error| {
                refused(
                    "registering its wait region",
                    io::Error::from_raw_os_error(i32::from(error.raw())),
                )
            },
        )?;
        // Enabled by the thread that waits on it, its one issuer.
        // SAFETY: no submission entries are queued yet; `fd` is a valid ring owned here.
        unsafe { linux::io_uring_register(fd.fd(), linux::Register::EnableRings) }.map_err(
            |error| refused("enabling it", io::Error::from_raw_os_error(i32::from(error.raw()))),
        )?;
        // SAFETY: the kernel put each ring's mask, a `u32` it never changes, at its offset.
        let sq_mask = unsafe { *rings.at::<u32>(sq.ring_mask as usize) };
        // SAFETY: as above.
        let cq_mask = unsafe { *rings.at::<u32>(cq.ring_mask as usize) };
        Ok(WaitRing {
            sq_head: rings.at(sq.head as usize),
            sq_tail: rings.at(sq.tail as usize),
            sq_mask,
            sq_entries: params.sq_entries,
            sqes: sqe_map.at(0),
            cq_head: rings.at(cq.head as usize),
            cq_tail: rings.at(cq.tail as usize),
            cq_mask,
            cqes: rings.at(cq.cqes as usize),
            tail: 0,
            wait,
            info: Box::new(siginfo_t::ZERO), // alloc: once per thread's ring.
            sleep: Box::new(Timespec::ZERO), // alloc: once per thread's ring.
            lost: false,
            fd,
            _rings: rings,
            _sqe_map: sqe_map,
            _region: region,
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
        unsafe { self.sqes.add((self.tail & self.sq_mask) as usize).write(sqe) };
        self.tail = self.tail.wrapping_add(1);
        // SAFETY: only this thread writes the tail; the release publishes the request.
        unsafe { (*self.sq_tail).store(self.tail, Ordering::Release) };
        true
    }

    /// One `io_uring_enter`: submits what was pushed and, with `wait`, waits for a completion
    /// for up to `left` (no limit for `None`), the absolute time written to the region.
    fn enter(&mut self, wait: bool, left: Option<Duration>) -> io::Result<Once<()>> {
        // SAFETY: the kernel's counter, as in `push`.
        let head = unsafe { (*self.sq_head).load(Ordering::Acquire) };
        let submit = self.tail.wrapping_sub(head);
        let entered = if wait {
            let (ts, ts_flags, flags) = match left {
                Some(left) => (
                    Timespec::from_duration(monotonic()?.saturating_add(left)),
                    linux::REG_WAIT_TS,
                    linux::EnterFlags::GET_EVENTS | linux::EnterFlags::ABS_TIMER,
                ),
                None => (Timespec::ZERO, 0, linux::EnterFlags::GET_EVENTS),
            };
            // SAFETY: the region's wait argument; the kernel reads it only inside an enter,
            // and this thread is its only writer.
            unsafe {
                (&raw mut (*self.wait).ts).write(ts);
                (&raw mut (*self.wait).flags).write(ts_flags);
            }
            // SAFETY: the ring's submissions stay live through completion; offset 0 in the
            // registered wait region was written above and is not modified during the call.
            unsafe { linux::io_uring_enter_reg_wait(self.fd.fd(), submit, 1, flags, 0) }
        } else {
            // SAFETY: the ring's submissions stay live through completion.
            unsafe { linux::io_uring_enter(self.fd.fd(), submit, 0, linux::EnterFlags::NONE, None) }
        };
        match entered {
            Ok(_) => Ok(Once::Ready(())),
            Err(Errno::Intr) => Ok(Once::Interrupted),
            Err(linux::ETIME) => Ok(Once::TimedOut),
            Err(Errno::Busy | Errno::Again) => Ok(Once::Ready(())),
            Err(error) => Err(io::Error::from_raw_os_error(i32::from(error.raw()))),
        }
    }

    /// Takes every completion posted: the result of the wait's own request, if it ended.
    fn take(&mut self) -> Option<i32> {
        // SAFETY: only this thread writes the head.
        let mut head = unsafe { (*self.cq_head).load(Ordering::Relaxed) };
        // SAFETY: the kernel moves the tail; the acquire pairs with its release of entries.
        let tail = unsafe { (*self.cq_tail).load(Ordering::Acquire) };
        let mut waited = None;
        while head != tail {
            // SAFETY: masked below the completion ring's entries; posted (the acquire above)
            // and not reused until the head moves past it.
            let Cqe { user_data, res, .. } =
                unsafe { self.cqes.add((head & self.cq_mask) as usize).read() };
            if user_data == WAITED {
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
        _ = self.take();
        if !self.push(Sqe { user_data: WAITED, ..sqe }) {
            return Err(WaitError::io(what, io::Error::other("this thread's wait ring is full")));
        }
        let waited = until(what, clock, deadline, |left| {
            let entered = self.enter(true, left)?;
            if let Some(res) = self.take() {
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
                res if res == -i32::from(Errno::Canceled.raw()) => Ok(Waited::Deadline),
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
            if let Some(res) = self.take() {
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
            addr: word as u64,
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

    /// Wakes one waiter on `word` through the ring: false where it could not be submitted.
    fn futex_wake(&mut self, word: &crate::atomic::AtomicU32) -> bool {
        _ = self.take();
        let sqe = Sqe {
            opcode: OP_FUTEX_WAKE,
            fd: FUTEX2_U32_PRIVATE,
            addr: word.as_ptr() as u64,
            off: 1,
            addr3: FUTEX_ANY,
            user_data: WAKE,
            ..Sqe::default()
        };
        // Submitted and done inside the enter: the wake is issued inline.
        let woke = self.push(sqe) && matches!(self.enter(false, None), Ok(Once::Ready(())));
        _ = self.take();
        woke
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
            file_index: options as u32,
            off: ptr::from_mut(&mut *self.info) as u64,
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
        let sqe =
            Sqe { opcode: OP_POLL_ADD, fd, op_flags: u32::from(events as u16), ..Sqe::default() };
        match self.wait_for(what, sqe, deadline, clock)? {
            Waited::Deadline => Ok(Waited::Deadline),
            Waited::Ready(res) if res >= 0 => Ok(Waited::Ready(res as c_short)),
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
            addr: ptr::from_ref(&*self.sleep) as u64,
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
#[inline(never)]
fn with_ring<T>(
    what: &'static str,
    f: impl FnOnce(&mut WaitRing) -> Result<T, WaitError>,
) -> Result<T, WaitError> {
    RING.with(|cell| {
        let mut held = cell.try_borrow_mut().map_err(|_| {
            WaitError::io(
                what,
                io::Error::other("this thread's wait ring is held by a wait it is inside"),
            )
        })?;
        if held.is_none() {
            *held = Some(WaitRing::new().map_err(|error| WaitError::io(what, error))?);
        }
        let Some(ring) = held.as_mut() else { unreachable!("made above") };
        let done = f(ring);
        if ring.lost {
            *held = None;
        }
        done
    })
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
        with_ring(what, |ring| {
            ring.futex_wait(what, word.as_ptr(), FUTEX2_U32_PRIVATE, expected, deadline, clock)
        })
    }

    #[inline(never)]
    fn wake(&self, word: &crate::atomic::AtomicU32) {
        let woke = RING
            .try_with(|cell| match cell.try_borrow_mut() {
                Ok(mut held) => held.as_mut().is_some_and(|ring| ring.futex_wake(word)),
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
    with_ring(what, |ring| {
        ring.futex_wait(what, low, FUTEX2_U32_SHARED, expected, Some(deadline), clock)
    })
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
        with_ring(what, |ring| ring.waitid(what, pid, keep, deadline, clock))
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
    with_ring(what, |ring| ring.poll(what, fd, events, deadline, clock))
}

/// Sleeps until `deadline` on `clock` on a ring timeout.
pub(crate) fn sleep_until(
    what: &'static str,
    deadline: Deadline,
    clock: &impl Clock,
) -> Result<(), WaitError> {
    with_ring(what, |ring| ring.sleep_until(what, deadline, clock))
}
