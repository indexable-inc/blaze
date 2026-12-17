//! The comparison of this area with the `libc` crate: every layout, constant and declared C
//! signature here against libc's, once, and a few calls made for real. Deleted with the
//! `libc` dev-dependency (D180).

use core::ffi::{c_int, c_void};
use core::mem::offset_of;
use std::vec::Vec;

use super::*;
use crate::Fd;
use crate::posix::{abi_number, same_shape};

/// The flag sets' members and constants are libc's numbers.
#[test]
fn the_constants_are_libcs() {
    let pairs: &[(&str, i64, i64)] = &[
        ("PROT_READ", abi_number(Prot::READ.bits()), abi_number(libc::PROT_READ)),
        ("PROT_WRITE", abi_number(Prot::WRITE.bits()), abi_number(libc::PROT_WRITE)),
        ("PROT_EXEC", abi_number(Prot::EXEC.bits()), abi_number(libc::PROT_EXEC)),
        ("PROT_NONE", abi_number(Prot::NONE.bits()), abi_number(libc::PROT_NONE)),
        ("MAP_SHARED", abi_number(MapFlags::SHARED.bits()), abi_number(libc::MAP_SHARED)),
        ("MAP_PRIVATE", abi_number(MapFlags::PRIVATE.bits()), abi_number(libc::MAP_PRIVATE)),
        ("MAP_FIXED", abi_number(MapFlags::FIXED.bits()), abi_number(libc::MAP_FIXED)),
        ("MAP_ANON", abi_number(MapFlags::ANONYMOUS.bits()), abi_number(libc::MAP_ANON)),
        ("MAP_ANONYMOUS", abi_number(MapFlags::ANONYMOUS.bits()), abi_number(libc::MAP_ANONYMOUS)),
        ("MAP_NORESERVE", abi_number(MapFlags::NO_RESERVE.bits()), abi_number(libc::MAP_NORESERVE)),
        ("MS_ASYNC", abi_number(MsyncFlags::ASYNC.bits()), abi_number(libc::MS_ASYNC)),
        ("MS_INVALIDATE", abi_number(MsyncFlags::INVALIDATE.bits()), abi_number(libc::MS_INVALIDATE)),
        ("MS_SYNC", abi_number(MsyncFlags::SYNC.bits()), abi_number(libc::MS_SYNC)),
        ("POLLIN", abi_number(PollEvents::IN.bits()), abi_number(libc::POLLIN)),
        ("POLLPRI", abi_number(PollEvents::PRI.bits()), abi_number(libc::POLLPRI)),
        ("POLLOUT", abi_number(PollEvents::OUT.bits()), abi_number(libc::POLLOUT)),
        ("POLLERR", abi_number(PollEvents::ERR.bits()), abi_number(libc::POLLERR)),
        ("POLLHUP", abi_number(PollEvents::HUP.bits()), abi_number(libc::POLLHUP)),
        ("POLLNVAL", abi_number(PollEvents::NVAL.bits()), abi_number(libc::POLLNVAL)),
        ("O_RDONLY", abi_number(OpenFlags::READ.bits()), abi_number(libc::O_RDONLY)),
        ("O_WRONLY", abi_number(OpenFlags::WRITE.bits()), abi_number(libc::O_WRONLY)),
        ("O_RDWR", abi_number(OpenFlags::READ_WRITE.bits()), abi_number(libc::O_RDWR)),
        ("O_CREAT", abi_number(OpenFlags::CREATE.bits()), abi_number(libc::O_CREAT)),
        ("O_EXCL", abi_number(OpenFlags::EXCLUSIVE.bits()), abi_number(libc::O_EXCL)),
        ("O_NOCTTY", abi_number(OpenFlags::NO_CONTROLLING_TTY.bits()), abi_number(libc::O_NOCTTY)),
        ("O_APPEND", abi_number(OpenFlags::APPEND.bits()), abi_number(libc::O_APPEND)),
        ("O_NONBLOCK", abi_number(OpenFlags::NONBLOCK.bits()), abi_number(libc::O_NONBLOCK)),
        ("O_DIRECTORY", abi_number(OpenFlags::DIRECTORY.bits()), abi_number(libc::O_DIRECTORY)),
        ("O_NOFOLLOW", abi_number(OpenFlags::NO_FOLLOW.bits()), abi_number(libc::O_NOFOLLOW)),
        ("O_CLOEXEC", abi_number(OpenFlags::CLOSE_ON_EXEC.bits()), abi_number(libc::O_CLOEXEC)),
        ("O_ACCMODE", abi_number(O_ACCMODE), abi_number(libc::O_ACCMODE)),
        ("AT_FDCWD", abi_number(CWD.raw()), abi_number(libc::AT_FDCWD)),
        ("F_DUPFD", abi_number(fd::F_DUPFD), abi_number(libc::F_DUPFD)),
        ("F_GETFD", abi_number(fd::F_GETFD), abi_number(libc::F_GETFD)),
        ("F_SETFD", abi_number(fd::F_SETFD), abi_number(libc::F_SETFD)),
        ("F_GETFL", abi_number(fd::F_GETFL), abi_number(libc::F_GETFL)),
        ("F_SETFL", abi_number(fd::F_SETFL), abi_number(libc::F_SETFL)),
        ("F_DUPFD_CLOEXEC", abi_number(fd::F_DUPFD_CLOEXEC), abi_number(libc::F_DUPFD_CLOEXEC)),
        ("FD_CLOEXEC", abi_number(fd::FD_CLOEXEC), abi_number(libc::FD_CLOEXEC)),
        ("FIONBIO", abi_number(FIONBIO), abi_number(libc::FIONBIO)),
        ("SEEK_DATA", abi_number(Whence::Data.raw()), abi_number(libc::SEEK_DATA)),
        ("SEEK_HOLE", abi_number(Whence::Hole.raw()), abi_number(libc::SEEK_HOLE)),
        ("GETENTROPY_MAX", abi_number(GETENTROPY_MAX), 256),
    ];
    for &(name, ours, libcs) in pairs {
        assert_eq!(ours, libcs, "{name}");
    }
    let os: &[(&str, i64, i64)] = &os_constants();
    for &(name, ours, libcs) in os {
        assert_eq!(ours, libcs, "{name}");
    }
}

#[cfg(target_os = "linux")]
fn os_constants() -> Vec<(&'static str, i64, i64)> {
    vec![
        ("MAP_POPULATE", abi_number(MapFlags::POPULATE.bits()), abi_number(libc::MAP_POPULATE)),
        ("O_DIRECT", abi_number(OpenFlags::DIRECT.bits()), abi_number(libc::O_DIRECT)),
        ("O_PATH", abi_number(OpenFlags::PATH.bits()), abi_number(libc::O_PATH)),
        ("EFD_CLOEXEC", abi_number(EventFlags::CLOSE_ON_EXEC.bits()), abi_number(libc::EFD_CLOEXEC)),
        ("EFD_NONBLOCK", abi_number(EventFlags::NONBLOCK.bits()), abi_number(libc::EFD_NONBLOCK)),
        ("MFD_CLOEXEC", abi_number(MemfdFlags::CLOSE_ON_EXEC.bits()), abi_number(libc::MFD_CLOEXEC)),
        ("MFD_ALLOW_SEALING", abi_number(MemfdFlags::ALLOW_SEALING.bits()), abi_number(libc::MFD_ALLOW_SEALING)),
        ("F_ADD_SEALS", abi_number(fd::F_ADD_SEALS), abi_number(libc::F_ADD_SEALS)),
        ("F_SEAL_SHRINK", abi_number(Seals::SHRINK.bits()), abi_number(libc::F_SEAL_SHRINK)),
        ("F_SEAL_GROW", abi_number(Seals::GROW.bits()), abi_number(libc::F_SEAL_GROW)),
        ("F_SEAL_SEAL", abi_number(Seals::SEAL.bits()), abi_number(libc::F_SEAL_SEAL)),
        ("F_SEAL_WRITE", abi_number(Seals::WRITE.bits()), abi_number(libc::F_SEAL_WRITE)),
        ("FALLOC_FL_KEEP_SIZE", abi_number(FallocateFlags::KEEP_SIZE.bits()), abi_number(libc::FALLOC_FL_KEEP_SIZE)),
        ("FALLOC_FL_PUNCH_HOLE", abi_number(FallocateFlags::PUNCH_HOLE.bits()), abi_number(libc::FALLOC_FL_PUNCH_HOLE)),
        ("IN_CLOEXEC", abi_number(InotifyFlags::CLOSE_ON_EXEC.bits()), abi_number(libc::IN_CLOEXEC)),
        ("IN_NONBLOCK", abi_number(InotifyFlags::NONBLOCK.bits()), abi_number(libc::IN_NONBLOCK)),
        ("IN_CREATE", abi_number(InotifyMask::CREATE.bits()), abi_number(libc::IN_CREATE)),
        ("IN_MOVED_TO", abi_number(InotifyMask::MOVED_TO.bits()), abi_number(libc::IN_MOVED_TO)),
        ("IN_MOVED_FROM", abi_number(InotifyMask::MOVED_FROM.bits()), abi_number(libc::IN_MOVED_FROM)),
        ("IN_DELETE", abi_number(InotifyMask::DELETE.bits()), abi_number(libc::IN_DELETE)),
        ("IN_DELETE_SELF", abi_number(InotifyMask::DELETE_SELF.bits()), abi_number(libc::IN_DELETE_SELF)),
        ("IN_MOVE_SELF", abi_number(InotifyMask::MOVE_SELF.bits()), abi_number(libc::IN_MOVE_SELF)),
        ("IN_MODIFY", abi_number(InotifyMask::MODIFY.bits()), abi_number(libc::IN_MODIFY)),
        ("IN_CLOSE_WRITE", abi_number(InotifyMask::CLOSE_WRITE.bits()), abi_number(libc::IN_CLOSE_WRITE)),
        ("IN_ATTRIB", abi_number(InotifyMask::ATTRIB.bits()), abi_number(libc::IN_ATTRIB)),
        ("IN_EXCL_UNLINK", abi_number(InotifyMask::EXCLUDE_UNLINKED.bits()), abi_number(libc::IN_EXCL_UNLINK)),
        ("IN_Q_OVERFLOW", abi_number(InotifyMask::OVERFLOW.bits()), abi_number(libc::IN_Q_OVERFLOW)),
        ("IN_IGNORED", abi_number(InotifyMask::IGNORED.bits()), abi_number(libc::IN_IGNORED)),
        ("IN_ISDIR", abi_number(InotifyMask::IS_DIR.bits()), abi_number(libc::IN_ISDIR)),
        ("CLOCK_REALTIME", abi_number(CLOCK_REALTIME), abi_number(libc::CLOCK_REALTIME)),
        ("CLOCK_MONOTONIC", abi_number(CLOCK_MONOTONIC), abi_number(libc::CLOCK_MONOTONIC)),
        ("CLOCK_PROCESS_CPUTIME_ID", abi_number(CLOCK_PROCESS_CPUTIME_ID), abi_number(libc::CLOCK_PROCESS_CPUTIME_ID)),
        ("CLOCK_THREAD_CPUTIME_ID", abi_number(CLOCK_THREAD_CPUTIME_ID), abi_number(libc::CLOCK_THREAD_CPUTIME_ID)),
        ("CLOCK_MONOTONIC_RAW", abi_number(CLOCK_MONOTONIC_RAW), abi_number(libc::CLOCK_MONOTONIC_RAW)),
        ("CLOCK_MONOTONIC_COARSE", abi_number(CLOCK_MONOTONIC_COARSE), abi_number(libc::CLOCK_MONOTONIC_COARSE)),
        ("CLOCK_BOOTTIME", abi_number(CLOCK_BOOTTIME), abi_number(libc::CLOCK_BOOTTIME)),
    ]
}

#[cfg(target_os = "macos")]
fn os_constants() -> Vec<(&'static str, i64, i64)> {
    vec![
        ("MAP_NOCACHE", abi_number(MapFlags::NO_CACHE.bits()), abi_number(libc::MAP_NOCACHE)),
        ("MAP_JIT", abi_number(MapFlags::JIT.bits()), abi_number(libc::MAP_JIT)),
        ("MADV_RANDOM", abi_number(Advice::Random.raw()), abi_number(libc::MADV_RANDOM)),
        ("MADV_SEQUENTIAL", abi_number(Advice::Sequential.raw()), abi_number(libc::MADV_SEQUENTIAL)),
        ("MADV_WILLNEED", abi_number(Advice::WillNeed.raw()), abi_number(libc::MADV_WILLNEED)),
        ("MADV_DONTNEED", abi_number(Advice::DontNeed.raw()), abi_number(libc::MADV_DONTNEED)),
        ("MADV_FREE", abi_number(Advice::Free.raw()), abi_number(libc::MADV_FREE)),
        ("MADV_FREE_REUSABLE", abi_number(Advice::FreeReusable.raw()), abi_number(libc::MADV_FREE_REUSABLE)),
        ("MADV_FREE_REUSE", abi_number(Advice::FreeReuse.raw()), abi_number(libc::MADV_FREE_REUSE)),
        ("MADV_PAGEOUT", abi_number(Advice::PageOut.raw()), 10),
        ("O_SHLOCK", abi_number(OpenFlags::SHLOCK.bits()), abi_number(libc::O_SHLOCK)),
        ("O_EXLOCK", abi_number(OpenFlags::EXLOCK.bits()), abi_number(libc::O_EXLOCK)),
        ("O_RESOLVE_BENEATH", abi_number(OpenFlags::RESOLVE_BENEATH.bits()), 0x0000_1000),
        ("O_SYMLINK", abi_number(OpenFlags::SYMLINK.bits()), abi_number(libc::O_SYMLINK)),
        ("O_DSYNC", abi_number(OpenFlags::DATA_SYNC.bits()), abi_number(libc::O_DSYNC)),
        ("O_EVTONLY", abi_number(OpenFlags::EVTONLY.bits()), abi_number(libc::O_EVTONLY)),
        ("EVFILT_READ", abi_number(Filter::READ.0), abi_number(libc::EVFILT_READ)),
        ("EVFILT_WRITE", abi_number(Filter::WRITE.0), abi_number(libc::EVFILT_WRITE)),
        ("EVFILT_VNODE", abi_number(Filter::VNODE.0), abi_number(libc::EVFILT_VNODE)),
        ("EVFILT_PROC", abi_number(Filter::PROC.0), abi_number(libc::EVFILT_PROC)),
        ("EVFILT_TIMER", abi_number(Filter::TIMER.0), abi_number(libc::EVFILT_TIMER)),
        ("EVFILT_USER", abi_number(Filter::USER.0), abi_number(libc::EVFILT_USER)),
        ("EV_ADD", abi_number(KeventFlags::ADD.bits()), abi_number(libc::EV_ADD)),
        ("EV_DELETE", abi_number(KeventFlags::DELETE.bits()), abi_number(libc::EV_DELETE)),
        ("EV_ENABLE", abi_number(KeventFlags::ENABLE.bits()), abi_number(libc::EV_ENABLE)),
        ("EV_DISABLE", abi_number(KeventFlags::DISABLE.bits()), abi_number(libc::EV_DISABLE)),
        ("EV_ONESHOT", abi_number(KeventFlags::ONESHOT.bits()), abi_number(libc::EV_ONESHOT)),
        ("EV_CLEAR", abi_number(KeventFlags::CLEAR.bits()), abi_number(libc::EV_CLEAR)),
        ("EV_RECEIPT", abi_number(KeventFlags::RECEIPT.bits()), abi_number(libc::EV_RECEIPT)),
        ("EV_DISPATCH", abi_number(KeventFlags::DISPATCH.bits()), abi_number(libc::EV_DISPATCH)),
        ("EV_ERROR", abi_number(KeventFlags::ERROR.bits()), abi_number(libc::EV_ERROR)),
        ("EV_EOF", abi_number(KeventFlags::EOF.bits()), abi_number(libc::EV_EOF)),
        ("NOTE_DELETE", abi_number(NoteFlags::DELETE.bits()), abi_number(libc::NOTE_DELETE)),
        ("NOTE_WRITE", abi_number(NoteFlags::WRITE.bits()), abi_number(libc::NOTE_WRITE)),
        ("NOTE_EXTEND", abi_number(NoteFlags::EXTEND.bits()), abi_number(libc::NOTE_EXTEND)),
        ("NOTE_ATTRIB", abi_number(NoteFlags::ATTRIB.bits()), abi_number(libc::NOTE_ATTRIB)),
        ("NOTE_LINK", abi_number(NoteFlags::LINK.bits()), abi_number(libc::NOTE_LINK)),
        ("NOTE_RENAME", abi_number(NoteFlags::RENAME.bits()), abi_number(libc::NOTE_RENAME)),
        ("NOTE_REVOKE", abi_number(NoteFlags::REVOKE.bits()), abi_number(libc::NOTE_REVOKE)),
        ("NOTE_TRIGGER", abi_number(NoteFlags::TRIGGER.bits()), abi_number(libc::NOTE_TRIGGER)),
        ("NOTE_EXITSTATUS", abi_number(NoteFlags::EXIT_STATUS.bits()), abi_number(libc::NOTE_EXITSTATUS)),
        ("NOTE_EXIT", abi_number(NoteFlags::EXIT.bits()), abi_number(libc::NOTE_EXIT)),
        ("F_PREALLOCATE", abi_number(fd::F_PREALLOCATE), abi_number(libc::F_PREALLOCATE)),
        ("F_RDADVISE", abi_number(fd::F_RDADVISE), abi_number(libc::F_RDADVISE)),
        ("F_RDAHEAD", abi_number(fd::F_RDAHEAD), abi_number(libc::F_RDAHEAD)),
        ("F_NOCACHE", abi_number(fd::F_NOCACHE), abi_number(libc::F_NOCACHE)),
        ("F_GETPATH", abi_number(F_GETPATH), abi_number(libc::F_GETPATH)),
        ("F_FULLFSYNC", abi_number(fd::F_FULLFSYNC), abi_number(libc::F_FULLFSYNC)),
        ("F_GLOBAL_NOCACHE", abi_number(fd::F_GLOBAL_NOCACHE), abi_number(libc::F_GLOBAL_NOCACHE)),
        ("F_BARRIERFSYNC", abi_number(fd::F_BARRIERFSYNC), abi_number(libc::F_BARRIERFSYNC)),
        ("F_PUNCHHOLE", abi_number(fd::F_PUNCHHOLE), abi_number(libc::F_PUNCHHOLE)),
        ("F_ALLOCATECONTIG", abi_number(AllocateFlags::CONTIGUOUS.bits()), abi_number(libc::F_ALLOCATECONTIG)),
        ("F_ALLOCATEALL", abi_number(AllocateFlags::ALL.bits()), abi_number(libc::F_ALLOCATEALL)),
        ("F_ALLOCATEPERSIST", abi_number(AllocateFlags::PERSIST.bits()), abi_number(libc::F_ALLOCATEPERSIST)),
        ("F_PEOFPOSMODE", abi_number(PosMode::PHYSICAL_END.0), abi_number(libc::F_PEOFPOSMODE)),
        ("F_VOLPOSMODE", abi_number(PosMode::VOLUME.0), abi_number(libc::F_VOLPOSMODE)),
        ("CLOCK_REALTIME", abi_number(CLOCK_REALTIME), abi_number(libc::CLOCK_REALTIME)),
        ("CLOCK_MONOTONIC", abi_number(CLOCK_MONOTONIC), abi_number(libc::CLOCK_MONOTONIC)),
        ("CLOCK_MONOTONIC_RAW", abi_number(CLOCK_MONOTONIC_RAW), abi_number(libc::CLOCK_MONOTONIC_RAW)),
        ("CLOCK_MONOTONIC_RAW_APPROX", abi_number(CLOCK_MONOTONIC_RAW_APPROX), abi_number(libc::CLOCK_MONOTONIC_RAW_APPROX)),
        ("CLOCK_UPTIME_RAW", abi_number(CLOCK_UPTIME_RAW), abi_number(libc::CLOCK_UPTIME_RAW)),
        ("CLOCK_UPTIME_RAW_APPROX", abi_number(CLOCK_UPTIME_RAW_APPROX), abi_number(libc::CLOCK_UPTIME_RAW_APPROX)),
        ("CLOCK_PROCESS_CPUTIME_ID", abi_number(CLOCK_PROCESS_CPUTIME_ID), abi_number(libc::CLOCK_PROCESS_CPUTIME_ID)),
        ("CLOCK_THREAD_CPUTIME_ID", abi_number(CLOCK_THREAD_CPUTIME_ID), abi_number(libc::CLOCK_THREAD_CPUTIME_ID)),
    ]
}

/// Every `#[repr(C)]` type here is laid out as libc's.
#[test]
fn the_layouts_are_libcs() {
    same_shape::<PollFd, libc::pollfd>();
    same_shape::<Timespec, libc::timespec>();
    assert_eq!(offset_of!(Timespec, sec), offset_of!(libc::timespec, tv_sec), "Timespec.sec");
    assert_eq!(offset_of!(Timespec, nsec), offset_of!(libc::timespec, tv_nsec), "Timespec.nsec");
    same_shape::<Timeval, libc::timeval>();
    assert_eq!(offset_of!(Timeval, sec), offset_of!(libc::timeval, tv_sec), "Timeval.sec");
    assert_eq!(offset_of!(Timeval, usec), offset_of!(libc::timeval, tv_usec), "Timeval.usec");
    same_shape::<IoSlice<'static>, libc::iovec>();
    same_shape::<IoSliceMut<'static>, libc::iovec>();
    #[cfg(target_os = "macos")]
    {
        same_shape::<Tm, libc::tm>();
        assert_eq!(offset_of!(Tm, sec), offset_of!(libc::tm, tm_sec), "Tm.sec");
        assert_eq!(offset_of!(Tm, mday), offset_of!(libc::tm, tm_mday), "Tm.mday");
        assert_eq!(offset_of!(Tm, year), offset_of!(libc::tm, tm_year), "Tm.year");
        assert_eq!(offset_of!(Tm, isdst), offset_of!(libc::tm, tm_isdst), "Tm.isdst");
        assert_eq!(offset_of!(Tm, gmtoff), offset_of!(libc::tm, tm_gmtoff), "Tm.gmtoff");
        assert_eq!(offset_of!(Tm, zone), offset_of!(libc::tm, tm_zone), "Tm.zone");
        same_shape::<Kevent, libc::kevent>();
        assert_eq!(offset_of!(Kevent, ident), offset_of!(libc::kevent, ident), "Kevent.ident");
        assert_eq!(offset_of!(Kevent, filter), offset_of!(libc::kevent, filter), "Kevent.filter");
        assert_eq!(offset_of!(Kevent, flags), offset_of!(libc::kevent, flags), "Kevent.flags");
        assert_eq!(offset_of!(Kevent, fflags), offset_of!(libc::kevent, fflags), "Kevent.fflags");
        assert_eq!(offset_of!(Kevent, data), offset_of!(libc::kevent, data), "Kevent.data");
        assert_eq!(offset_of!(Kevent, udata), offset_of!(libc::kevent, udata), "Kevent.udata");
        same_shape::<TimeValue, libc::time_value_t>();
        assert_eq!(offset_of!(TimeValue, seconds), offset_of!(libc::time_value_t, seconds), "TimeValue.seconds");
        assert_eq!(
            offset_of!(TimeValue, microseconds),
            offset_of!(libc::time_value_t, microseconds),
            "TimeValue.microseconds",
        );
        same_shape::<Radvisory, libc::radvisory>();
        assert_eq!(offset_of!(Radvisory, offset), offset_of!(libc::radvisory, ra_offset), "Radvisory.offset");
        assert_eq!(offset_of!(Radvisory, count), offset_of!(libc::radvisory, ra_count), "Radvisory.count");
        assert_eq!(size_of::<Fstore>(), 32);
        same_shape::<Fstore, libc::fstore_t>();
        assert_eq!(offset_of!(Fstore, flags), offset_of!(libc::fstore_t, fst_flags), "Fstore.flags");
        assert_eq!(offset_of!(Fstore, posmode), offset_of!(libc::fstore_t, fst_posmode), "Fstore.posmode");
        assert_eq!(offset_of!(Fstore, offset), offset_of!(libc::fstore_t, fst_offset), "Fstore.offset");
        assert_eq!(offset_of!(Fstore, length), offset_of!(libc::fstore_t, fst_length), "Fstore.length");
        assert_eq!(offset_of!(Fstore, bytes_alloc), offset_of!(libc::fstore_t, fst_bytesalloc), "Fstore.bytes_alloc");
    }
}

/// The C functions declared here have libc's signatures (a coercion of both to one type).
/// macOS: on Linux nothing here is declared against the C library (D180).
#[cfg(target_os = "macos")]
#[test]
fn the_declarations_are_libcs() {
    {
        let _: [unsafe extern "C" fn(c_int) -> c_int; 2] = [sys_fd::close, libc::close];
        let _: [unsafe extern "C" fn(c_int) -> c_int; 2] = [sys_fd::dup, libc::dup];
        let _: [unsafe extern "C" fn(c_int, c_int) -> c_int; 2] = [sys_fd::dup2, libc::dup2];
        let _: [unsafe extern "C" fn(*mut c_int) -> c_int; 2] = [sys_fd::pipe, libc::pipe];
        let _: [unsafe extern "C" fn(c_int, *const c_void, usize) -> isize; 2] = [sys_fd::write, libc::write];
        let _: [unsafe extern "C" fn(*mut c_void, usize, c_int, c_int, c_int, i64) -> *mut c_void; 2] = [sys_mem::mmap, libc::mmap];
        let _: [unsafe extern "C" fn(*mut c_void, usize) -> c_int; 2] = [sys_mem::munmap, libc::munmap];
        let _: [unsafe extern "C" fn(*mut c_void, usize, c_int) -> c_int; 2] = [sys_mem::mprotect, libc::mprotect];
        let _: [unsafe extern "C" fn(*mut c_void, usize, c_int) -> c_int; 2] = [sys_mem::msync, libc::msync];
    }
}

/// A pipe's ends: non-blocking set and cleared, close-on-exec set and read, a byte written
/// and polled for and read, a copy above 10.
#[test]
fn a_pipe_takes_the_fcntl_operations() {
    let (read_end, write_end) = pipe().expect("a pipe");
    let (r, w) = (read_end.fd(), write_end.fd());
    assert!(!status_flags(r).unwrap().contains(OpenFlags::NONBLOCK));
    set_nonblocking(r, true).unwrap();
    assert!(status_flags(r).unwrap().contains(OpenFlags::NONBLOCK));
    // SAFETY: an open descriptor; F_GETFL takes nothing.
    assert_ne!(unsafe { libc::fcntl(r.raw(), libc::F_GETFL) } & libc::O_NONBLOCK, 0, "libc sees it too");
    let mut nothing = [0u8; 1];
    assert_eq!(read(r, &mut nothing), Err(crate::Errno::Again));
    set_nonblocking(r, false).unwrap();
    assert!(!close_on_exec(w).unwrap());
    set_close_on_exec(w, true).unwrap();
    assert!(close_on_exec(w).unwrap());
    assert_eq!(write(w, b"x"), Ok(1));
    let mut fds = [PollFd::new(r, PollEvents::IN)];
    assert_eq!(poll(&mut fds, Some(Timespec { sec: 1, nsec: 0 })), Ok(1));
    assert!(fds[0].found().contains(PollEvents::IN));
    let mut byte = [0u8; 1];
    assert_eq!(read(r, &mut byte), Ok(1));
    assert_eq!(&byte, b"x");
    let copy = dup_at_least(w, 10, true).unwrap();
    assert!(copy.fd().raw() >= 10 && close_on_exec(copy.fd()).unwrap());
    fionbio(copy.fd(), true).unwrap();
    assert!(status_flags(w).unwrap().contains(OpenFlags::NONBLOCK), "one open file, one status");
    close(copy).unwrap();
    // A number no descriptor has: the check of whether one is open.
    assert_eq!(close_on_exec(Fd::new(1 << 20)), Err(crate::Errno::BadF));
    // An empty poll times out: 0 ready.
    let mut fds = [PollFd::new(r, PollEvents::IN)];
    assert_eq!(poll(&mut fds, Some(Timespec::ZERO)), Ok(0));
}

/// A page mapped, written, resident, protected and unmapped.
#[test]
fn a_mapping_maps_and_unmaps() {
    let len = 1 << 16;
    let flags = MapFlags::SHARED.with(MapFlags::NO_RESERVE);
    assert_eq!(
        flags.private_anonymous(),
        MapFlags::PRIVATE.with(MapFlags::ANONYMOUS).with(MapFlags::NO_RESERVE),
    );
    // SAFETY: a new private anonymous mapping, not fixed.
    let at = unsafe { mmap_anonymous(None, len, Prot::READ.with(Prot::WRITE), flags) }.unwrap();
    // SAFETY: the mapping is `len` bytes, writable.
    unsafe { at.as_ptr().write(7) };
    let mut held = [0u8; 64];
    // SAFETY: 64 bytes cover 64 KiB at the smallest page of either system (4 KiB: 16 pages).
    unsafe { mincore(at, len, &mut held) }.unwrap();
    assert_eq!(held[0] & 1, 1, "the page written is resident");
    // SAFETY: nothing else uses the mapping; read-only is taken away below by the unmap.
    unsafe { mprotect(at, len, Prot::READ) }.unwrap();
    // SAFETY: this page-aligned mapping is still live and private to the test.
    unsafe { madvise(at, len, Advice::WillNeed) }.unwrap();
    // SAFETY: nothing uses the mapping after.
    unsafe { munmap(at, len) }.unwrap();
}

/// The clock goes forward across a sleep; entropy fills and refuses more than 256 bytes; the
/// epoch's local time is in 1969 or 1970.
#[test]
fn clocks_sleeps_and_entropy() {
    let before = clock_gettime(ClockId::Monotonic).unwrap();
    nanosleep(Timespec { sec: 0, nsec: 2_000_000 }).unwrap();
    let after = clock_gettime(ClockId::Monotonic).unwrap();
    assert!(after > before);
    assert_eq!(nanosleep(Timespec { sec: 0, nsec: 1_000_000_000 }), Err(crate::Errno::Inval));
    let mut seed = [0u8; 32];
    getentropy(&mut seed).unwrap();
    assert_ne!(seed, [0u8; 32]);
    assert_eq!(getentropy(&mut [0u8; 257]), Err(crate::Errno::Inval));
    #[cfg(target_os = "macos")]
    {
        let epoch = localtime(0).unwrap();
        assert!(epoch.year == 69 || epoch.year == 70);
    }
}

/// Linux's raw `dup`, `dup2`, `preadv`, `fallocate`, `msync` and `mincore` answer as libc's
/// do on the same descriptors: `dup2(a, a)` is `a` for an open `a` and `EBADF` for a closed
/// one (where `dup3` would say `EINVAL`), and `preadv` from an offset fills its slices in order.
#[cfg(target_os = "linux")]
#[test]
fn the_raw_descriptor_calls_answer_as_libcs() {
    let file = memfd_create(crate::Path::new(c"blaze-sys-fdctl"), MemfdFlags::CLOSE_ON_EXEC).unwrap();
    let fd = file.fd();
    let raw: c_int = fd.raw();
    assert_eq!(pwrite(fd, b"hello world", 0), Ok(11));

    // dup2 onto itself: the number back, nothing changed; a closed number: EBADF, as libc.
    assert_eq!(dup2(fd, fd).map(Fd::raw), Ok(raw));
    // SAFETY: an open descriptor onto itself: no change.
    assert_eq!(unsafe { libc::dup2(raw, raw) }, raw);
    let closed = Fd::new(1 << 20);
    assert_eq!(dup2(closed, closed), Err(crate::Errno::BadF));
    // SAFETY: a number no descriptor has; the call only fails.
    assert_eq!(unsafe { libc::dup2(closed.raw(), closed.raw()) }, -1);
    assert_eq!(dup3(fd, fd, false), Err(crate::Errno::Inval), "dup3 refuses the same number");

    // dup, then dup2 onto that copy's number: the copy is of the same open file.
    let copy = dup(fd).unwrap();
    assert!(!close_on_exec(copy.fd()).unwrap());
    assert_eq!(dup2(fd, copy.fd()).map(Fd::raw), Ok(copy.fd().raw()));
    close(copy).unwrap();

    // preadv from offset 2 into 3 + 5 bytes, against libc's on the same file.
    let (mut a, mut b) = ([0u8; 3], [0u8; 5]);
    let read = preadv(fd, &mut [IoSliceMut::new(&mut a), IoSliceMut::new(&mut b)], 2).unwrap();
    let (mut la, mut lb) = ([0u8; 3], [0u8; 5]);
    let iov = [
        libc::iovec { iov_base: la.as_mut_ptr().cast::<c_void>(), iov_len: la.len() },
        libc::iovec { iov_base: lb.as_mut_ptr().cast::<c_void>(), iov_len: lb.len() },
    ];
    // SAFETY: the two iovecs cover distinct writable arrays kept live through preadv.
    let libcs = unsafe { libc::preadv(raw, iov.as_ptr(), 2, 2) };
    assert_eq!(isize::try_from(read).expect("read count"), libcs);
    assert_eq!((&a, &b), (&la, &lb));
    assert_eq!((&a, &b), (b"llo", b" worl"));
    assert_eq!(preadv(fd, &mut [IoSliceMut::new(&mut a)], u64::MAX), Err(crate::Errno::Inval));

    // fallocate keeping the size, then a shared mapping written, synced and resident.
    fallocate(fd, FallocateFlags::KEEP_SIZE, 0, 8192).unwrap();
    let len = 4096;
    // SAFETY: the test owns the memfd and maps it without MAP_FIXED or concurrent access.
    let at = unsafe { mmap(None, len, Prot::READ.with(Prot::WRITE), MapFlags::SHARED, Some(fd), 0) }.unwrap();
    // SAFETY: byte zero is writable and within the 11 bytes stored before KEEP_SIZE.
    unsafe { at.as_ptr().write(b'H') };
    // SAFETY: the range is this mapping, page-aligned.
    unsafe { msync(at, len, MsyncFlags::SYNC) }.unwrap();
    let mut held = [0u8; 1];
    // SAFETY: one byte covers one page.
    unsafe { mincore(at, len, &mut held) }.unwrap();
    assert_eq!(held[0] & 1, 1, "the page written is resident");
    // SAFETY: nothing uses the mapping after.
    unsafe { munmap(at, len) }.unwrap();
    let mut first = [0u8; 1];
    assert_eq!(pread(fd, &mut first, 0), Ok(1));
    assert_eq!(&first, b"H", "the mapping's write reached the file");
}

/// The kqueue answers a user event it is asked to fire.
#[cfg(target_os = "macos")]
#[test]
fn a_kqueue_fires_a_user_event() {
    let kq = kqueue().unwrap();
    let add = Kevent { ident: 7, filter: Filter::USER, flags: KeventFlags::ADD.with(KeventFlags::CLEAR), fflags: NoteFlags::NONE, data: 0, udata: 42 };
    assert_eq!(kevent(kq.fd(), &[add], &mut [], None), Ok(0));
    let fire = Kevent { flags: KeventFlags::NONE, fflags: NoteFlags::TRIGGER, ..add };
    let mut out = [add; 1];
    assert_eq!(kevent(kq.fd(), &[fire], &mut out, Some(Timespec { sec: 1, nsec: 0 })), Ok(1));
    let got = out[0];
    let (ident, udata) = (got.ident, got.udata);
    assert_eq!((ident, udata), (7, 42));
    assert_eq!(kevent(kq.fd(), &[], &mut out, Some(Timespec::ZERO)), Ok(0), "cleared once reported");
}

/// `O_EVTONLY` opens a vnode descriptor purely for `EVFILT_VNODE` watching and delivers
/// `NOTE_WRITE`, `NOTE_EXTEND`, and `NOTE_DELETE` synchronously on a zero-timeout `kevent`.
#[cfg(target_os = "macos")]
#[test]
fn evtonly_vnode_watch_reports_mutations() {
    let dir = std::env::temp_dir().join(format!("blaze-sys-evtonly-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("watched.txt");
    std::fs::write(&path, b"a").unwrap();
    let cpath = std::ffi::CString::new(path.to_str().unwrap()).unwrap();

    let vnode = openat(CWD, crate::Path::new(&cpath), OpenFlags::EVTONLY.with(OpenFlags::CLOSE_ON_EXEC), 0).unwrap();
    let kq = kqueue().unwrap();
    let all_notes = NoteFlags::DELETE
        .with(NoteFlags::WRITE)
        .with(NoteFlags::EXTEND)
        .with(NoteFlags::ATTRIB)
        .with(NoteFlags::LINK)
        .with(NoteFlags::RENAME)
        .with(NoteFlags::REVOKE);
    let add = Kevent {
        ident: usize::try_from(vnode.fd().raw()).expect("fd"),
        filter: Filter::VNODE,
        flags: KeventFlags::ADD.with(KeventFlags::CLEAR),
        fflags: all_notes,
        data: 0,
        udata: 99,
    };
    assert_eq!(kevent(kq.fd(), &[add], &mut [], None), Ok(0));

    // Extending the file synchronously triggers WRITE | EXTEND.
    std::fs::write(&path, b"abcdef").unwrap();
    let mut out = [add; 1];
    assert_eq!(kevent(kq.fd(), &[], &mut out, Some(Timespec::ZERO)), Ok(1));
    let got = out[0];
    let (fflags, udata) = (got.fflags, got.udata);
    assert_eq!(udata, 99);
    assert!(fflags.contains(NoteFlags::WRITE), "expected NOTE_WRITE, got {fflags:?}");
    assert!(fflags.contains(NoteFlags::EXTEND), "expected NOTE_EXTEND, got {fflags:?}");

    // Unlinking the file synchronously triggers DELETE.
    std::fs::remove_file(&path).unwrap();
    assert_eq!(kevent(kq.fd(), &[], &mut out, Some(Timespec::ZERO)), Ok(1));
    let fflags = out[0].fflags;
    assert!(fflags.contains(NoteFlags::DELETE), "expected NOTE_DELETE, got {fflags:?}");

    std::fs::remove_dir_all(&dir).expect("clean test directory");
}

/// `poll`'s milliseconds round up and cap.
#[cfg(target_os = "macos")]
#[test]
fn poll_millis_rounds_up() {
    assert_eq!(event::poll_millis(None), -1);
    assert_eq!(event::poll_millis(Some(Timespec { sec: 0, nsec: 1 })), 1);
    assert_eq!(event::poll_millis(Some(Timespec { sec: 2, nsec: 0 })), 2_000);
    assert_eq!(event::poll_millis(Some(Timespec { sec: -1, nsec: 0 })), 0);
    assert_eq!(event::poll_millis(Some(Timespec { sec: i64::MAX, nsec: 0 })), c_int::MAX);
}

/// A memfd takes seals: it can no longer grow.
#[cfg(target_os = "linux")]
#[test]
fn a_memfd_takes_seals() {
    let file = memfd_create(crate::Path::new(c"blaze-sys-io"), MemfdFlags::CLOSE_ON_EXEC.with(MemfdFlags::ALLOW_SEALING)).unwrap();
    ftruncate(file.fd(), 4096).unwrap();
    add_seals(file.fd(), Seals::GROW.with(Seals::SHRINK)).unwrap();
    assert_eq!(ftruncate(file.fd(), 8192), Err(crate::Errno::Perm));
}

/// `fcntl_getpath` resolves the path of an open descriptor on macOS.
#[cfg(target_os = "macos")]
#[test]
fn fcntl_getpath_reads_open_file_path() {
    let file = openat(CWD, crate::Path::new(c"/bin/sh"), OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0).unwrap();
    let mut buf = [0u8; crate::u32_to_usize(crate::posix::proc::PATH_MAX.unsigned_abs())];
    let len = fcntl_getpath(file.fd(), &mut buf).unwrap();
    assert!(len > 0 && buf[len] == 0);
    assert!(buf[..len].ends_with(b"/bin/sh"), "unexpected path: {:?}", core::str::from_utf8(&buf[..len]));
}

/// `pread_uninit` reads the same bytes as `pread` into an uninitialized buffer.
#[test]
fn pread_uninit_reads_into_uninit_buffer() {
    let file = openat(CWD, crate::Path::new(c"/bin/sh"), OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0).unwrap();
    let mut init_buf = [0u8; 16];
    let n_init = pread(file.fd(), &mut init_buf, 0).unwrap();
    let mut uninit_buf = [core::mem::MaybeUninit::<u8>::uninit(); 16];
    let n_uninit = pread_uninit(file.fd(), &mut uninit_buf, 0).unwrap();
    assert_eq!(n_init, n_uninit);
    assert!(n_uninit > 0);
    for i in 0..n_uninit {
        // SAFETY: `pread_uninit` initialized the first `n_uninit` bytes of `uninit_buf`.
        assert_eq!(unsafe { uninit_buf[i].assume_init() }, init_buf[i]);
    }
}

fn reset_test_dir(dir: &std::path::Path) {
    if let Err(error) = std::fs::remove_dir_all(dir) {
        assert_eq!(error.kind(), std::io::ErrorKind::NotFound, "{error}");
    }
    std::fs::create_dir_all(dir).expect("create test directory");
}

/// `pwritev` and `preadv` round-trip scattered buffers at explicit offsets on both macOS and Linux.
#[test]
fn pwritev_and_preadv_round_trip() {
    let dir = std::env::temp_dir().join(format!("blaze-sys-pwritev-{}", std::process::id()));
    reset_test_dir(&dir);
    let path = dir.join("vec.bin");
    let cpath = std::ffi::CString::new(path.to_str().unwrap()).unwrap();

    let flags = OpenFlags::READ_WRITE
        .with(OpenFlags::CREATE)
        .with(OpenFlags::TRUNCATE)
        .with(OpenFlags::CLOSE_ON_EXEC);
    let file = openat(CWD, crate::Path::new(&cpath), flags, 0o600).unwrap();

    assert_eq!(pwritev(file.fd(), &[IoSlice::new(b"hello "), IoSlice::new(b"world!")], 0), Ok(12));
    assert_eq!(pwritev(file.fd(), &[IoSlice::new(b"bl"), IoSlice::new(b"aze!")], 6), Ok(6));
    assert_eq!(pwritev(file.fd(), &[IoSlice::new(b"x")], u64::MAX), Err(crate::Errno::Inval));

    let (mut a, mut b) = ([0u8; 6], [0u8; 6]);
    assert_eq!(preadv(file.fd(), &mut [IoSliceMut::new(&mut a), IoSliceMut::new(&mut b)], 0), Ok(12));
    assert_eq!((&a, &b), (b"hello ", b"blaze!"));

    drop(file);
    std::fs::remove_dir_all(&dir).expect("clean test directory");
}

/// `rename_at_ex` enforces `EXCL` (refusing an existing target) and atomically swaps with `SWAP`.
#[test]
fn rename_at_ex_excl_and_swap() {
    use crate::posix::proc::{RenameFlags, rename_at_ex};

    let dir = std::env::temp_dir().join(format!("blaze-sys-rename-ex-{}", std::process::id()));
    reset_test_dir(&dir);
    let a = dir.join("a");
    let b = dir.join("b");
    let c = dir.join("c");
    std::fs::write(&a, b"alpha").unwrap();
    std::fs::write(&b, b"beta").unwrap();

    let cdir = std::ffi::CString::new(dir.to_str().unwrap()).unwrap();
    let dir_fd = openat(
        CWD,
        crate::Path::new(&cdir),
        OpenFlags::READ.with(OpenFlags::DIRECTORY).with(OpenFlags::CLOSE_ON_EXEC),
        0,
    )
    .unwrap();

    // EXCL refuses to overwrite an existing destination.
    assert_eq!(
        rename_at_ex(dir_fd.fd(), crate::Path::new(c"a"), dir_fd.fd(), crate::Path::new(c"b"), RenameFlags::EXCL),
        Err(crate::Errno::Exist)
    );
    assert_eq!(std::fs::read(&a).unwrap(), b"alpha");
    assert_eq!(std::fs::read(&b).unwrap(), b"beta");

    // SWAP atomically exchanges both names.
    rename_at_ex(dir_fd.fd(), crate::Path::new(c"a"), dir_fd.fd(), crate::Path::new(c"b"), RenameFlags::SWAP).unwrap();
    assert_eq!(std::fs::read(&a).unwrap(), b"beta");
    assert_eq!(std::fs::read(&b).unwrap(), b"alpha");

    // EXCL succeeds when the destination does not exist.
    rename_at_ex(dir_fd.fd(), crate::Path::new(c"a"), dir_fd.fd(), crate::Path::new(c"c"), RenameFlags::EXCL).unwrap();
    assert!(!a.exists());
    assert_eq!(std::fs::read(&c).unwrap(), b"beta");

    drop(dir_fd);
    std::fs::remove_dir_all(&dir).expect("clean test directory");
}

/// macOS `set_read_ahead`, `set_global_no_cache`, `read_advise`, `get_io_policy`/`set_io_policy`,
/// and `fclonefile_at` work on real descriptors and threads.
#[cfg(target_os = "macos")]
#[test]
fn macos_fcntl_cache_read_ahead_and_io_policy() {
    use crate::posix::proc::{CloneFlags, fclonefile_at};

    let dir = std::env::temp_dir().join(format!("blaze-sys-macos-io-{}", std::process::id()));
    reset_test_dir(&dir);
    let src = dir.join("src.bin");
    let csrc = std::ffi::CString::new(src.to_str().unwrap()).unwrap();
    let cdir = std::ffi::CString::new(dir.to_str().unwrap()).unwrap();

    let flags = OpenFlags::READ_WRITE
        .with(OpenFlags::CREATE)
        .with(OpenFlags::TRUNCATE)
        .with(OpenFlags::CLOSE_ON_EXEC);
    let file = openat(CWD, crate::Path::new(&csrc), flags, 0o600).unwrap();
    let payload = [0x5au8; 4096];
    assert_eq!(pwrite(file.fd(), &payload, 0), Ok(payload.len()));

    set_read_ahead(file.fd(), false).unwrap();
    set_read_ahead(file.fd(), true).unwrap();
    set_global_no_cache(file.fd(), true).unwrap();
    set_global_no_cache(file.fd(), false).unwrap();
    read_advise(file.fd(), 0, u32::try_from(payload.len()).expect("payload size")).unwrap();

    let prev = get_io_policy(IoScope::Thread).unwrap();
    set_io_policy(IoScope::Thread, IoPolicy::Throttle).unwrap();
    assert_eq!(get_io_policy(IoScope::Thread), Ok(IoPolicy::Throttle));
    set_io_policy(IoScope::Thread, prev).unwrap();
    assert_eq!(get_io_policy(IoScope::Thread), Ok(prev));

    let dir_fd = openat(
        CWD,
        crate::Path::new(&cdir),
        OpenFlags::READ.with(OpenFlags::DIRECTORY).with(OpenFlags::CLOSE_ON_EXEC),
        0,
    )
    .unwrap();
    match fclonefile_at(file.fd(), dir_fd.fd(), crate::Path::new(c"cloned.bin"), CloneFlags::NONE) {
        Ok(()) => assert_eq!(std::fs::read(dir.join("cloned.bin")).unwrap(), payload),
        Err(crate::Errno::NotSup | crate::Errno::OpNotSupp) => {}
        Err(other) => panic!("fclonefile_at failed unexpectedly: {other}"),
    }

    drop(dir_fd);
    drop(file);
    std::fs::remove_dir_all(&dir).expect("clean test directory");
}
