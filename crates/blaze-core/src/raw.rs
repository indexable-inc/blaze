//! The raw calls blaze-core makes outside its drivers' own modules, each behind a safe function
//! that safe code cannot misuse: one system call (or one view of bytes) per function, its
//! arguments borrowed for exactly as long as the call reads or writes them, its result checked.
//! The drivers (`uring`, `kqueue`, `iocp`, `threads`, `net`, `watch`, `fanotify`, `fsevents`,
//! `process::spawn`) and `fs::mapped` keep their own unsafe; everything else in the crate is
//! safe Rust (`#![deny(unsafe_code)]` at the root).
//!
//! [`Aligned::bytes`] is 100% safe and zero-copy via [`crate::pod::bytes_of_slice`]. Each raw
//! syscall helper has no safe std equivalent that makes one system call (`File::set_times` opens
//! the file first, `std::process::Child` reaps without the `rusage`, std has no `poll`, `waitid`
//! or `clonefile`).

/// Sixteen bytes on a sixteen-byte boundary: an image's records need their buffer that aligned
/// (`blaze_format::ALIGN`), as a mapped file's page is.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
struct Block([u8; 16]);

const _: () = assert!(size_of::<Block>() == 16 && align_of::<Block>() == 16);
blaze_own::impl_pod!(Block(bytes: [u8; 16]));

/// Bytes copied into blocks of sixteen-byte alignment: a [`crate::Mapping`] made from bytes.
/// Its fields are private, so `len` is at most the blocks' bytes whatever safe code does.
pub(crate) struct Aligned {
    blocks: Box<[Block]>,
    len: usize,
}

impl Aligned {
    /// `bytes` copied, starting on a sixteen-byte boundary.
    pub(crate) fn copy(bytes: &[u8]) -> Aligned {
        // alloc: the copy, once per mapping made from bytes
        let mut blocks = vec![Block([0; 16]); crate::chunks_for(bytes.len(), 16)].into_boxed_slice();
        for (dst, src) in crate::pod::bytes_of_slice_mut(&mut blocks).iter_mut().zip(bytes) {
            *dst = *src;
        }
        Aligned { blocks, len: bytes.len() }
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        let bytes = crate::pod::bytes_of_slice(&self.blocks);
        bytes.get(..self.len).unwrap_or(bytes)
    }
}

#[cfg(unix)]
pub(crate) use unix::{
    INTERRUPTS_MOST, euid, has_exited, kill, nofile, open_dir, pipe, poll, preadv, read, retry_intr,
    retry_io, set_nonblocking, stat_at, timespec, utimens, write,
};
#[cfg(all(unix, not(target_os = "linux")))]
pub(crate) use unix::wait4;
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) use unix::{idle_io, own_footprint, statfs};
#[cfg(target_os = "linux")]
pub(crate) use unix::{eventfd, ficlone, uname};
#[cfg(target_os = "macos")]
pub(crate) use unix::{
    FrameworkImage, attrs_bulk, chmod_no_follow, fclonefileat, footprint, no_cache, touch, wait_exited,
};

#[cfg(unix)]
mod unix {
    use blaze_sys::{
        Fd,
        posix::{io as sys_io, proc, signal, types::{nfds_t, pid_t, uid_t}},
    };
    use core::ffi::c_int;
    use std::{
        ffi::CStr,
        io,
        os::fd::{AsRawFd as _, BorrowedFd, FromRawFd as _, OwnedFd},
    };

    /// Preserve the filesystem driver's bound on consecutive interruptions.
    pub(crate) const INTERRUPTS_MOST: u32 = 64;

    fn retry<T, E>(
        mut call: impl FnMut() -> Result<T, E>,
        interrupted: impl Fn(&E) -> bool,
    ) -> Result<T, E> {
        for _ in 0..INTERRUPTS_MOST {
            match call() {
                Err(error) if interrupted(&error) => {}
                done => return done,
            }
        }
        call()
    }

    /// For restartable calls only. Never replay close, a partial transfer or a timed wait.
    pub(crate) fn retry_intr<T>(
        call: impl FnMut() -> Result<T, blaze_sys::Errno>,
    ) -> Result<T, blaze_sys::Errno> {
        retry(call, |error| *error == blaze_sys::Errno::Intr)
    }

    /// As in `retry_intr`, for calls returning std I/O errors.
    pub(crate) fn retry_io<T>(call: impl FnMut() -> io::Result<T>) -> io::Result<T> {
        retry(call, |error| error.kind() == io::ErrorKind::Interrupted)
    }

    /// One dlopen reference. Keep it with the resolved symbols, including during setup.
    #[cfg(target_os = "macos")]
    pub(crate) struct FrameworkImage(*mut core::ffi::c_void);

    #[cfg(target_os = "macos")]
    impl FrameworkImage {
        pub(crate) fn open(path: &'static CStr) -> Option<Self> {
            use blaze_sys::posix::thread::{self, RtldFlags};
            // SAFETY: the path is NUL-terminated and the loader flags are valid.
            let handle = unsafe { thread::dlopen(path.as_ptr(), (RtldFlags::LAZY | RtldFlags::LOCAL).bits()) };
            if handle.is_null() { None } else { Some(Self(handle)) }
        }

        pub(crate) fn handle(&self) -> *mut core::ffi::c_void {
            self.0
        }
    }

    #[cfg(target_os = "macos")]
    impl Drop for FrameworkImage {
        fn drop(&mut self) {
            // SAFETY: this object owns exactly one successful dlopen reference.
            unsafe { blaze_sys::posix::thread::dlclose(self.0) };
        }
    }

    /// `n` of a call that returns -1 and sets `errno` on failure.
    #[cfg(target_os = "macos")]
    fn checked(n: c_int) -> io::Result<c_int> {
        match n {
            -1 => Err(io::Error::last_os_error()),
            n => Ok(n),
        }
    }

    /// The user the process runs as, for what it trusts as its own.
    pub(crate) fn euid() -> uid_t {
        blaze_sys::posix::thread::geteuid()
    }

    /// `SIGKILL` to `pid`. Memory-safe for any pid; the caller names a child it has not reaped,
    /// so that the pid is no one else's.
    pub(crate) fn kill(pid: pid_t) {
        let _ = signal::kill(pid, signal::SIGKILL);
    }

    /// Linux waits for a child on its wait ring (`blaze_core::wait::reap`).
    #[cfg(not(target_os = "linux"))]
    /// One `wait4` of `pid`, blocking until it exits: its status and what it used. `EINTR` is
    /// the caller's to retry.
    pub(crate) fn wait4(pid: pid_t) -> io::Result<(c_int, blaze_sys::posix::thread::rusage)> {
        let mut status = 0;
        let mut rusage = blaze_sys::posix::thread::rusage::default();
        // SAFETY: `status` and `rusage` are live locals the call writes and does not keep; a
        // pid that is not a child fails with `ECHILD`, touching neither.
        let reaped = unsafe { proc::wait4(pid, &mut status, 0, (&raw mut rusage).cast()) };
        match reaped == pid {
            true => Ok((status, rusage)),
            false => Err(io::Error::last_os_error()),
        }
    }

    /// Linux waits for a child on its wait ring (`blaze_core::wait::exited`).
    #[cfg(target_os = "macos")]
    /// One `waitid(WEXITED | WNOWAIT)` of `pid`: returns once it has exited, leaving it
    /// unreaped. `EINTR` is the caller's to retry.
    pub(crate) fn wait_exited(pid: pid_t) -> io::Result<()> {
        proc::wait_id(pid, proc::WaitFlags::EXITED | proc::WaitFlags::NO_WAIT)
            .map(drop)
            .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))
    }

    /// One `waitid(WEXITED | WNOHANG | WNOWAIT)` of `pid`: whether it has exited, leaving it
    /// unreaped either way. `ECHILD` (no child `pid`: reaped already) is the caller's to read.
    pub(crate) fn has_exited(pid: pid_t) -> io::Result<bool> {
        let options = proc::WaitFlags::EXITED | proc::WaitFlags::NO_HANG | proc::WaitFlags::NO_WAIT;
        retry_intr(|| proc::wait_id(pid, options))
            .map(|child| child.is_some())
            .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))
    }

    /// `O_NONBLOCK` added to `fd`'s status flags.
    pub(crate) fn set_nonblocking(fd: BorrowedFd<'_>) -> io::Result<()> {
        let fd = Fd::new(fd.as_raw_fd());
        let flags = retry_intr(|| sys_io::status_flags(fd))
            .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))?;
        retry_intr(|| sys_io::set_status_flags(fd, flags | sys_io::OpenFlags::NONBLOCK))
            .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))
    }

    /// Waits for one of `fds` to be ready, up to `ms` milliseconds from now (negative: no
    /// limit; 0: a look that does not wait): how many are ready, 0 when the time ran out.
    /// Memory-safe for any descriptor numbers (a closed one reports `POLLNVAL`). A wait goes
    /// through `crate::wait::readable` on a deadline made here, so an interrupted wait goes on
    /// for what is left of `ms`, never anew; a caller that waits again in a loop holds its own
    /// `Deadline` and calls `wait::readable` itself.
    pub(crate) fn poll(fds: &mut [sys_io::PollFd], ms: c_int) -> io::Result<usize> {
        use crate::wait::{self, Clock as _, Deadline, Monotonic, Waited};
        if ms == 0 {
            return ready_now(fds);
        }
        let clock = Monotonic::new();
        let deadline = u64::try_from(ms)
            .ok()
            .map(|ms| Deadline::after(clock.now(), core::time::Duration::from_millis(ms)));
        match wait::readable("the descriptors of a blaze-core poll", fds, deadline, &clock) {
            Ok(Waited::Ready(ready)) => Ok(ready),
            Ok(Waited::Deadline) => Ok(0),
            Err(error) => Err(io::Error::other(error)),
        }
    }

    /// Which of `fds` are ready now: one `poll` with a timeout of 0, which never blocks.
    fn ready_now(fds: &mut [sys_io::PollFd]) -> io::Result<usize> {
        nfds_t::try_from(fds.len())
            .map_err(|_| io::Error::from(io::ErrorKind::InvalidInput))?;
        retry_intr(|| sys_io::poll(fds, Some(blaze_sys::Timespec::ZERO)))
            .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))
    }

    /// One `read` of `fd` into `into`: how many bytes, 0 at its end.
    pub(crate) fn read(fd: BorrowedFd<'_>, into: &mut [u8]) -> io::Result<usize> {
        retry_intr(|| sys_io::read(Fd::new(fd.as_raw_fd()), into))
            .map_err(|error| io::Error::from_raw_os_error(i32::from(error.raw())))
    }

    /// One `preadv` of `fd` at `at` into `into`, in order: how many bytes, fewer at the file's
    /// end. A run of adjacent ranges of one file is one call.
    pub(crate) fn preadv(
        fd: BorrowedFd<'_>,
        into: &mut [io::IoSliceMut<'_>],
        at: u64,
    ) -> io::Result<usize> {
        core::ffi::c_int::try_from(into.len()).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidInput, "a preadv of more buffers than an int counts")
        })?;
        blaze_sys::posix::types::off_t::try_from(at).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidInput, "a preadv at an offset past off_t")
        })?;
        // SAFETY: both IoSliceMut types have the Unix iovec ABI. The exclusive borrow covers
        // every descriptor and its writable buffer for this call, which retains neither.
        let slices =
            unsafe { core::slice::from_raw_parts_mut(into.as_mut_ptr().cast(), into.len()) };
        retry_intr(|| blaze_sys::posix::io::preadv(blaze_sys::Fd::new(fd.as_raw_fd()), slices, at))
            .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))
    }

    /// The process's soft limit of open descriptors (`RLIMIT_NOFILE`), `u64::MAX` where it
    /// has none.
    pub(crate) fn nofile() -> io::Result<u64> {
        use blaze_sys::posix::thread;
        let limit = thread::resource_limit(thread::RLIMIT_NOFILE)
            .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))?;
        Ok(match limit.rlim_cur == thread::RLIM_INFINITY {
            true => u64::MAX,
            false => limit.rlim_cur,
        })
    }

    /// One `write` of `bytes` to `fd`: how many it took.
    pub(crate) fn write(fd: BorrowedFd<'_>, bytes: &[u8]) -> io::Result<usize> {
        // Stop pipes and eventfds can have a single writer and no later wake.
        // Retry until a byte was accepted or the error is definitive.
        loop {
            match sys_io::write(Fd::new(fd.as_raw_fd()), bytes) {
                Err(blaze_sys::Errno::Intr) => {}
                Err(error) => return Err(io::Error::from_raw_os_error(i32::from(error.raw()))),
                Ok(written) => return Ok(written),
            }
        }
    }

    /// The `timespec` of `seconds` and `nanos` (below 10^9).
    pub(crate) fn timespec(seconds: blaze_sys::posix::types::time_t, nanos: u32) -> blaze_sys::Timespec {
        // Keep out-of-range values invalid and away from UTIME_NOW and UTIME_OMIT.
        blaze_sys::Timespec { sec: seconds, nsec: i64::from(nanos.min(1_000_000_000)) }
    }

    /// The access and modification times of `path` (relative to the working directory, a link
    /// followed) set to `times`, in that order: one `utimensat`.
    pub(crate) fn utimens(path: &CStr, times: &[blaze_sys::Timespec; 2]) -> io::Result<()> {
        #[cfg(target_os = "linux")]
        {
            use blaze_sys::linux::{AtFlags, CWD, FileTime};
            let [access, modified] = times.map(FileTime::At);
            blaze_sys::linux::utimensat(
                CWD, blaze_sys::Path::new(path), access, modified, AtFlags::NONE,
            )
            .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))
        }
        #[cfg(target_os = "macos")]
        {
            // SAFETY: the path and both C timespecs are live and readable for the call.
            checked(unsafe {
                blaze_sys::posix::proc::utimensat(
                    blaze_sys::posix::thread::AT_FDCWD, path.as_ptr(), times.as_ptr().cast(), 0,
                )
            }).map(drop)
        }
    }

    /// The directory at `path` opened read-only, close-on-exec, as a descriptor of its own.
    pub(crate) fn open_dir(path: &CStr) -> io::Result<OwnedFd> {
        use blaze_sys::posix::io::OpenFlags;
        let flags = OpenFlags::READ | OpenFlags::DIRECTORY | OpenFlags::CLOSE_ON_EXEC;
        let fd = retry_intr(|| blaze_sys::posix::io::open(blaze_sys::Path::new(path), flags, 0))
            .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))?;
        // SAFETY: into_raw transfers sole ownership of the newly opened directory.
        Ok(unsafe { OwnedFd::from_raw_fd(fd.into_raw()) })
    }

    /// The `stat` of `name` relative to the directory `dir`, not followed through a symlink.
    #[inline]
    pub(crate) fn stat_at(dir: BorrowedFd<'_>, name: &CStr) -> io::Result<proc::stat> {
        #[cfg(target_os = "linux")]
        let flags = i32::try_from(blaze_sys::linux::AtFlags::NO_FOLLOW.bits())
            .map_err(|_| io::Error::from(io::ErrorKind::InvalidInput))?;
        #[cfg(target_os = "macos")]
        let flags = blaze_sys::posix::thread::AT_SYMLINK_NOFOLLOW;
        retry_intr(|| proc::stat_at(
            blaze_sys::Fd::new(dir.as_raw_fd()), blaze_sys::Path::new(name), flags,
        ))
        .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))
    }

    /// `target`, a new empty file, made to share `source`'s blocks: `FICLONE`.
    #[cfg(target_os = "linux")]
    pub(crate) fn ficlone(target: BorrowedFd<'_>, source: BorrowedFd<'_>) -> io::Result<()> {
        blaze_sys::linux::ficlone(
            blaze_sys::Fd::new(target.as_raw_fd()), blaze_sys::Fd::new(source.as_raw_fd()),
        )
        .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))
    }

    /// The `statfs` of the file system that holds `path`.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    pub(crate) fn statfs(path: &CStr) -> io::Result<proc::statfs> {
        #[cfg(target_os = "linux")]
        {
            blaze_sys::linux::task::statfs(blaze_sys::Path::new(path))
                .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))
        }
        #[cfg(target_os = "macos")]
        {
            let mut stat = proc::statfs::zeroed();
            // SAFETY: path is NUL-terminated and stat is writable for one C statfs.
            checked(unsafe { proc::statfs(path.as_ptr(), (&raw mut stat).cast()) })?;
            Ok(stat)
        }
    }

    /// `to` made a clone of the open file `from` (`fclonefileat`, no flags).
    #[cfg(target_os = "macos")]
    pub(crate) fn fclonefileat(from: BorrowedFd<'_>, to: &CStr) -> io::Result<()> {
        proc::fclonefile_at(
            Fd::new(from.as_raw_fd()),
            sys_io::CWD,
            blaze_sys::Path::new(to),
            proc::CloneFlags::NONE,
        )
        .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))
    }

    /// `path`'s permission bits set to `mode`, a symbolic link not followed (`fchmodat` with
    /// `AT_SYMLINK_NOFOLLOW`, which sets a link's own bits). macOS only: glibc makes this call
    /// `fchmodat2`, which some seccomp filters refuse.
    #[cfg(target_os = "macos")]
    pub(crate) fn chmod_no_follow(path: &CStr, mode: u32) -> io::Result<()> {
        let mode = blaze_sys::posix::types::mode_t::try_from(mode)
            .map_err(|_| io::Error::from(io::ErrorKind::InvalidInput))?;
        // SAFETY: a NUL-terminated path borrowed across the call.
        checked(unsafe {
            blaze_sys::posix::proc::fchmodat(
                blaze_sys::posix::thread::AT_FDCWD, path.as_ptr(), mode,
                blaze_sys::posix::thread::AT_SYMLINK_NOFOLLOW,
            )
        })
        .map(drop)
    }

    /// The access and modification times of `path` set to now, a symbolic link not followed
    /// (`utimensat` with no times).
    #[cfg(target_os = "macos")]
    pub(crate) fn touch(path: &CStr) -> io::Result<()> {
        // SAFETY: a NUL-terminated path borrowed across the call; a null `times` means now.
        checked(unsafe {
            blaze_sys::posix::proc::utimensat(
                blaze_sys::posix::thread::AT_FDCWD, path.as_ptr(), core::ptr::null(),
                blaze_sys::posix::thread::AT_SYMLINK_NOFOLLOW,
            )
        })
        .map(drop)
    }

    /// One `getattrlistbulk` of the open directory `dir` (rule macos-private-apis;
    /// docs/macos.md, "File operations"): the next entries of it packed into `into`, each with
    /// the attributes `common` names, a directory's data length and a file's, as many as fit;
    /// how many, 0 once none is left. `getattrlistbulk(2)`, in libSystem from macOS 10.10: it
    /// wins over `readdir` and an `fstatat` per name by being one system call for a buffer of
    /// entries where those are one per name. blaze-sys resolves the libSystem symbol on its
    /// first call. The test below checks the symbol at run time.
    #[cfg(target_os = "macos")]
    pub(crate) fn attrs_bulk(
        dir: BorrowedFd<'_>,
        common: u32,
        into: &mut [u8],
    ) -> io::Result<usize> {
        use blaze_sys::posix::proc;
        let mut list = proc::attrlist {
            bitmapcount: proc::ATTR_BIT_MAP_COUNT,
            reserved: 0,
            commonattr: common,
            volattr: 0,
            dirattr: proc::ATTR_DIR_DATALENGTH,
            fileattr: proc::ATTR_FILE_DATALENGTH,
            forkattr: 0,
        };
        // SAFETY: `dir` is borrowed open, `list` a live `attrlist` the call reads, and `into`
        // room for `into.len()` bytes the call writes and does not keep. No option is set:
        // an entry holds only the attributes its returned set names.
        let count = retry_io(|| checked(unsafe {
            proc::getattrlistbulk(
                dir.as_raw_fd(), (&raw mut list).cast(), into.as_mut_ptr().cast(), into.len(), 0,
            )
        }))?;
        usize::try_from(count).map_err(|_| io::Error::from(io::ErrorKind::InvalidData))
    }

    /// `F_NOCACHE` on `fd`: its reads and writes stay out of the unified buffer cache.
    #[cfg(target_os = "macos")]
    pub(crate) fn no_cache(fd: BorrowedFd<'_>) -> io::Result<()> {
        retry_intr(|| blaze_sys::posix::io::set_no_cache(blaze_sys::Fd::new(fd.as_raw_fd()), true))
            .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))
    }

    /// `f` run with the calling thread's disk IO at idle priority, which is put back after: a
    /// read of [`crate::Priority::Idle`]. Linux: `ioprio_set` of the thread to
    /// `IOPRIO_CLASS_IDLE` (`who` 0 is the calling thread).
    #[cfg(target_os = "linux")]
    pub(crate) fn idle_io<R>(f: impl FnOnce() -> io::Result<R>) -> io::Result<R> {
        use blaze_sys::linux::task::{IoPriority, ioprio_get, ioprio_set};
        let os = |errno: blaze_sys::Errno| io::Error::from_raw_os_error(i32::from(errno.raw()));
        // The calling thread's IO priority, put back exactly after.
        let was = ioprio_get().map_err(os)?;
        ioprio_set(IoPriority::IDLE).map_err(os)?;
        let result = f();
        // Back to what it was; as before, a refusal of the restore is not looked at.
        _ = ioprio_set(was);
        result
    }

    /// `f` run with the calling thread's disk IO throttled, its policy put back after: a read of
    /// [`crate::Priority::Idle`]. macOS: `setiopolicy_np(IOPOL_TYPE_DISK, IOPOL_SCOPE_THREAD,
    /// IOPOL_THROTTLE)` (`<sys/resource.h>`, public), what the store's prefetch threads read with.
    #[cfg(target_os = "macos")]
    pub(crate) fn idle_io<R>(f: impl FnOnce() -> io::Result<R>) -> io::Result<R> {
        use sys_io::{IoPolicy, IoScope, get_io_policy, set_io_policy};
        let os = |errno: blaze_sys::Errno| io::Error::from_raw_os_error(i32::from(errno.raw()));
        let was = get_io_policy(IoScope::Thread).map_err(os)?;
        set_io_policy(IoScope::Thread, IoPolicy::Throttle).map_err(os)?;
        let result = f();
        let _ = set_io_policy(IoScope::Thread, was);
        result
    }

    /// A new eventfd, count 0, close-on-exec and nonblocking.
    #[cfg(target_os = "linux")]
    pub(crate) fn eventfd() -> io::Result<OwnedFd> {
        use blaze_sys::linux::{EventFlags, eventfd2};
        let fd = eventfd2(0, EventFlags::CLOSE_ON_EXEC | EventFlags::NONBLOCK)
            .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))?;
        // SAFETY: into_raw transfers sole ownership of the new descriptor.
        Ok(unsafe { OwnedFd::from_raw_fd(fd.into_raw()) })
    }

    /// A pipe, its read end first, both ends close-on-exec: on Linux at once (`pipe2`), on the
    /// other Unixes, which have no `pipe2` everywhere, by `FD_CLOEXEC` straight after (a spawn
    /// of another thread's in between could inherit them; blaze's spawns close what they are
    /// not given).
    pub(crate) fn pipe() -> io::Result<(OwnedFd, OwnedFd)> {
        #[cfg(target_os = "linux")]
        let ends = retry_intr(|| blaze_sys::linux::pipe2(blaze_sys::linux::PipeFlags::CLOSE_ON_EXEC));
        #[cfg(not(target_os = "linux"))]
        let ends = retry_intr(sys_io::pipe);
        let (read, write) = ends.map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))?;
        #[cfg(not(target_os = "linux"))]
        for fd in [&read, &write] {
            retry_intr(|| blaze_sys::posix::io::set_close_on_exec(fd.fd(), true))
                .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))?;
        }
        // SAFETY: each into_raw transfers sole ownership of one open pipe end.
        Ok(unsafe { (OwnedFd::from_raw_fd(read.into_raw()), OwnedFd::from_raw_fd(write.into_raw())) })
    }

    /// The running kernel's `uname`.
    #[cfg(target_os = "linux")]
    pub(crate) fn uname() -> io::Result<blaze_sys::linux::host::Utsname> {
        blaze_sys::linux::host::uname()
            .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))
    }

    /// `pid`'s physical footprint now and the most it has been: `proc_pid_rusage`'s
    /// `RUSAGE_INFO_V4`.
    #[cfg(target_os = "macos")]
    pub(crate) fn footprint(pid: blaze_sys::posix::types::pid_t) -> io::Result<(u64, u64)> {
        use blaze_sys::posix::thread::{RUSAGE_INFO_V4, proc_pid_rusage, rusage_info_v4};
        let mut info = rusage_info_v4 { uuid: [0; 16], words: [0; 35] };
        // SAFETY: info is writable for the full RUSAGE_INFO_V4 structure.
        let read = unsafe { proc_pid_rusage(pid, RUSAGE_INFO_V4, (&raw mut info).cast()) };
        checked(read)?;
        let invalid = || io::Error::from(io::ErrorKind::InvalidData);
        let now = info.words.get(rusage_info_v4::FOOTPRINT).ok_or_else(invalid)?;
        let most = info.words.get(rusage_info_v4::MOST_FOOTPRINT).ok_or_else(invalid)?;
        Ok((*now, *most))
    }

    /// This process's physical footprint now and at most ([`footprint`] of itself).
    #[cfg(target_os = "macos")]
    pub(crate) fn own_footprint() -> io::Result<(u64, u64)> {
        footprint(blaze_sys::posix::thread::getpid())
    }

    /// This process's resident set now (`/proc/self/statm`'s second field, in pages, read into
    /// a buffer on the stack) and the most it has been (`getrusage`'s `ru_maxrss`, in KiB on
    /// Linux).
    #[cfg(target_os = "linux")]
    pub(crate) fn own_footprint() -> io::Result<(u64, u64)> {
        use std::io::Read as _;
        let invalid = || io::Error::from(io::ErrorKind::InvalidData);
        let mut bytes = [0u8; 256];
        let mut file = std::fs::File::open("/proc/self/statm")?;
        let read = retry_io(|| file.read(&mut bytes))?;
        let text = core::str::from_utf8(bytes.get(..read).ok_or_else(invalid)?)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
        let pages: u64 = text.split_ascii_whitespace().nth(1).ok_or_else(invalid)?
            .parse::<u64>().map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
        let page = crate::wide_len(blaze_mem::page_size());
        let usage = blaze_sys::linux::getrusage(blaze_sys::linux::Who::Process)
            .map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))?;
        let most = u64::try_from(usage.max_rss_kb).unwrap_or(0).saturating_mul(1024);
        let now = pages.saturating_mul(page);
        Ok((now, most.max(now)))
    }
}

#[cfg(test)]
mod tests {
    use blaze_sim::Config;

    use super::Aligned;

    /// The aligned view against the safe reference, the bytes themselves.
    #[test]
    fn aligned_bytes_are_the_bytes_copied() {
        blaze_sim::check(Config::DEFAULT, |tape| {
            let bytes: Vec<u8> = tape.bytes(0..=299, "bytes");
            let aligned = Aligned::copy(&bytes);
            assert_eq!(aligned.bytes(), &bytes[..]);
            assert_eq!(aligned.bytes().as_ptr().align_offset(16), 0);
        })
    }

    #[cfg(unix)]
    #[test]
    fn a_pipe_reads_back_what_was_written_and_polls_ready() {
        use std::os::fd::AsFd as _;
        let (reader, writer) = crate::ok(std::io::pipe());
        assert_eq!(crate::ok(super::write(writer.as_fd(), b"blaze")), 5);
        let mut fds = [blaze_sys::posix::io::PollFd::new(
            blaze_sys::Fd::new(std::os::fd::AsRawFd::as_raw_fd(&reader)),
            blaze_sys::posix::io::PollEvents::IN,
        )];
        assert_eq!(crate::ok(super::poll(&mut fds, 0)), 1);
        let mut into = [0; 16];
        assert_eq!(crate::ok(super::read(reader.as_fd(), &mut into)), 5);
        assert_eq!(&into[..5], b"blaze");
        drop(writer);
        assert_eq!(crate::ok(super::read(reader.as_fd(), &mut into)), 0);
    }

    /// `getattrlistbulk`, which `Effect::Entries` lists a directory with on macOS, resolves
    /// at run time (rule macos-private-apis): a system that drops it fails here, naming it.
    #[cfg(target_os = "macos")]
    #[test]
    fn getattrlistbulk_is_in_libsystem() {
        use blaze_sys::posix::thread::{RTLD_DEFAULT, symbol};
        // SAFETY: RTLD_DEFAULT is the documented handle for a lookup in every loaded image.
        let found = unsafe { symbol(RTLD_DEFAULT, c"getattrlistbulk") };
        assert!(
            found.is_some(),
            "getattrlistbulk is gone from this macOS (it is there from 10.10): \
             Effect::Entries needs it, and there is no other listing"
        );
    }

    /// One call fills the buffer with the root's first entries, and says how many.
    #[cfg(target_os = "macos")]
    #[test]
    fn a_bulk_call_packs_entries_of_the_root() {
        use std::os::fd::AsFd as _;
        let dir = crate::ok(super::open_dir(c"/"));
        let mut into = vec![0_u8; 8 << 10];
        use blaze_sys::posix::proc::{ATTR_CMN_NAME, ATTR_CMN_RETURNED_ATTRS};
        let common = ATTR_CMN_RETURNED_ATTRS | ATTR_CMN_NAME;
        let count = crate::ok(super::attrs_bulk(dir.as_fd(), common, &mut into));
        assert!(count > 0, "the root lists nothing");
        let first = crate::ok(usize::try_from(u32::from_ne_bytes(crate::ok(into[..4].try_into()))));
        assert!((24..=into.len()).contains(&first), "the first entry is {first} bytes");
    }

    #[cfg(unix)]
    #[test]
    fn a_missing_name_stats_as_not_found() {
        use std::os::fd::AsFd as _;
        let dir = crate::ok(super::open_dir(c"/"));
        assert!(super::stat_at(dir.as_fd(), c"tmp").is_ok());
        let missing = super::stat_at(dir.as_fd(), c"blaze-no-such-name-at-the-root").unwrap_err();
        assert_eq!(missing.raw_os_error(), Some(i32::from(blaze_sys::Errno::NoEnt.raw())));
    }
}
