//! Descriptors, memory maps, waits on descriptors, clocks and randomness: the part of the C
//! library's surface (D180) that `libc::mmap`, `libc::poll`, `libc::fcntl`, `libc::kevent`,
//! `libc::clock_gettime` and their constants and structs stood for.
//!
//! One path for both systems where the concept is the same: `posix::io::mmap`,
//! `posix::io::OpenFlags`, `posix::io::poll` name the same operation on Linux and macOS, with
//! each system's own numbers behind them. On Linux, where [`crate::linux`] already has the call
//! by raw system call, the item here IS that one (`pub use`), so nothing is declared twice
//! (rule 30); on macOS it is declared here over libSystem, through the [`crate::macos::cold`]
//! table where the symbol is in it. A call one system lacks (`kqueue` on Linux, `memfd_create`
//! on macOS) is under that system's `cfg` only, and a caller names the system it is for.
//!
//! On Linux this module names no C-library symbol (D180): every item is a raw system call of
//! [`crate::linux`] (`fcntl`, `dup`, `dup2`, `ioctl`, `preadv`, `fallocate`, `memfd_create`,
//! `mincore` and `msync` in `linux::fdctl`), re-exported. `localtime` has no kernel form (the
//! zone database is the C library's reading) and is macOS-only.
//!
//! Every item says what it replaces (`/// replaces libc::mmap`); a re-export says it for the
//! item it re-exports. Errors are [`crate::Errno`]: from the raw call's result on Linux, from
//! `errno` (`posix::signal::errno`, macOS) after a C call that said -1.

mod event;
mod fd;
mod mem;
mod random;
mod real;
mod time;

/// Process descriptors always request atomic close-on-exec. The policy covers
/// the final component only. Follow permits traversal subject to other flags.
#[must_use]
pub enum PrivateOpen {
    Follow(OpenFlags),
    NoFollow(OpenFlags),
}

impl PrivateOpen {
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub(crate) fn flags(self) -> OpenFlags {
        let flags = match self {
            Self::Follow(flags) => flags,
            Self::NoFollow(flags) => flags.with(OpenFlags::NO_FOLLOW),
        };
        flags.with(OpenFlags::CLOSE_ON_EXEC)
    }

    /// Linux O_PATH with NoFollow can open the link itself.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn open_at(self, dir: crate::Fd, path: crate::Path<'_>, mode: u32) -> Result<OwnedFd, crate::Errno> {
        let flags = self.flags();
        super::retry_intr(|| openat(dir, path, flags, mode))
    }
}

pub use event::{PollEvents, PollFd, poll};
#[cfg(target_os = "linux")]
pub use event::{
    EventFlags, FUTEX_ANY, InotifyEvent, InotifyEvents, InotifyFlags, InotifyMask, Watch, eventfd2,
    futex_wait_bitset, futex_wake, inotify_add_watch, inotify_init1, inotify_rm_watch,
};
#[cfg(target_os = "macos")]
pub use event::{
    Filter, Kevent, KeventFlags, KeventFlagsDomain, NoteFlags, NoteFlagsDomain, PollEventsDomain,
    kevent, kevent_uninit, kqueue,
};
pub use fd::{
    CWD, FIONBIO, IoSlice, IoSliceMut, LockOp, O_ACCMODE, OpenFlags, OwnedFd, Whence, close,
    close_on_exec, dup, dup2, dup_at_least, fflush, fionbio, flock, fsync, ftruncate, ioctl, lseek,
    mkdirat, open, openat, pipe, pread, pread_uninit, preadv, pwrite, pwritev, read, read_uninit, readlink,
    set_close_on_exec, set_nonblocking, set_status_flags, status_flags, write,
};
#[cfg(target_os = "linux")]
pub use fd::{
    FallocateFlags, MemfdExec, MemfdFlags, PipeFlags, Seals, add_seals, dup3, fallocate, ficlone,
    memfd_create, pipe2, probe_memfd_exec,
};
#[cfg(target_os = "macos")]
pub use fd::{
    AllocateFlags, AllocateFlagsDomain, F_GETPATH, Fstore, IoPolicy, IoScope, LockOpDomain,
    OpenFlagsDomain, PosMode, Radvisory, barrier_fsync, fcntl_getpath, full_fsync, get_io_policy,
    preallocate, punch_hole, read_advise, set_global_no_cache, set_io_policy, set_no_cache,
    set_read_ahead,
};
pub use mem::{
    Advice, MapFlags, MsyncFlags, Prot, madvise, mincore, mmap, mmap_anonymous, mprotect, msync,
    munmap,
};
#[cfg(target_os = "macos")]
pub use mem::{MapFlagsDomain, MsyncFlagsDomain, ProtDomain};
pub use random::{GETENTROPY_MAX, fill_os_random, getentropy};
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
pub use random::{RandomFlags, getrandom};
#[cfg(target_os = "macos")]
pub use real::{DlsymFn, ErrnoCellFn, MmapFn, MprotectFn, Real, real};
pub use time::{
    CLOCK_MONOTONIC, CLOCK_MONOTONIC_RAW, CLOCK_PROCESS_CPUTIME_ID, CLOCK_REALTIME,
    CLOCK_THREAD_CPUTIME_ID, ClockId, Timespec, Timeval, clock_gettime, nanosleep,
};
#[cfg(target_os = "linux")]
pub use time::{
    CLOCK_BOOTTIME, CLOCK_MONOTONIC_COARSE, TimerId, clock_nanosleep_until,
    timer_create_thread_cpu, timer_delete, timer_settime,
};
#[cfg(target_os = "macos")]
pub use time::{
    CLOCK_MONOTONIC_RAW_APPROX, CLOCK_UPTIME_RAW, CLOCK_UPTIME_RAW_APPROX, TimeValue, Tm,
    localtime,
};

#[cfg(target_os = "macos")]
use core::ffi::c_int;

#[cfg(target_os = "macos")]
use crate::Errno;

/// A C call's `int` result: the value, or the thread's `errno` where it said -1 (any negative
/// value: none of these calls returns another). macOS: Linux has no C call and no `errno`.
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub(super) fn said(result: c_int) -> Result<c_int, Errno> {
    if result < 0 { Err(super::signal::errno()) } else { Ok(result) }
}

/// A C call's `ssize_t` result: the count, or the thread's `errno` where it said -1. macOS.
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub(super) fn counted(result: isize) -> Result<usize, Errno> {
    if result < 0 { Err(super::signal::errno()) } else { Ok(result.unsigned_abs()) }
}

/// A count of items passed to a C call as its `int`: [`Errno::Inval`] past `c_int::MAX`, which
/// the call would refuse the same way. macOS.
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
fn c_count(len: usize) -> Result<c_int, Errno> {
    match c_int::try_from(len) {
        Ok(count) => Ok(count),
        Err(_) => Err(Errno::Inval),
    }
}

#[cfg(test)]
mod tests;
