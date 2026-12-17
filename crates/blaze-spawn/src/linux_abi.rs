//! Linux AArch64 (`asm-generic/unistd.h`) ABI definitions, exhaustive syscall table,
//! POSIX errno encoding, and binary struct encoders/decoders (`#![no_std]`, `#![forbid(unsafe_code)]`,
//! `#![blaze::sans_io]`).
//!
//! Every struct layout matches Linux AArch64 UAPI (`include/uapi/asm-generic/*` and
//! `include/uapi/linux/*`), verified by compile-time `const` size and field-offset assertions:
//! - `struct stat` (AArch64 `asm-generic/stat.h`): **128 bytes**
//! - `struct statx` (`linux/stat.h`): **256 bytes**
//! - `struct epoll_event` (AArch64 non-packed `linux/eventpoll.h`): **16 bytes** (`data` at offset 8)
//! - `struct new_utsname` (`linux/utsname.h`): **390 bytes** (6 x 65 bytes)
//! - `struct sysinfo` (64-bit `linux/sysinfo.h`): **112 bytes**
//! - `struct clone_args` (`linux/sched.h`): **88 bytes**
//! - `struct termios` (`asm-generic/termbits.h`, `NCCS = 19`): **36 bytes**
//! - `struct winsize` (`asm-generic/termios.h`): **8 bytes**
//! - `struct msghdr` (`linux/socket.h`, 64-bit): **56 bytes**
//! - `struct rt_sigaction` / `kernel_sigaction`: **32 bytes**

#![forbid(unsafe_code)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::mem::{align_of, offset_of, size_of};

use blaze_own::Alloc;

use crate::guarded::GuardedVec;

// ---------------------------------------------------------------------------
// Linux AArch64 Syscall Numbers (`include/uapi/asm-generic/unistd.h`)
// ---------------------------------------------------------------------------

pub const SYS_GETCWD: u64 = 17;
pub const SYS_EVENTFD2: u64 = 19;
pub const SYS_EPOLL_CREATE1: u64 = 20;
pub const SYS_EPOLL_CTL: u64 = 21;
pub const SYS_EPOLL_PWAIT: u64 = 22;
pub const SYS_DUP: u64 = 23;
pub const SYS_DUP3: u64 = 24;
pub const SYS_FCNTL: u64 = 25;
pub const SYS_INOTIFY_INIT1: u64 = 26;
pub const SYS_IOCTL: u64 = 29;
pub const SYS_FLOCK: u64 = 32;
pub const SYS_MKNODAT: u64 = 33;
pub const SYS_MKDIRAT: u64 = 34;
pub const SYS_UNLINKAT: u64 = 35;
pub const SYS_SYMLINKAT: u64 = 36;
pub const SYS_LINKAT: u64 = 37;
pub const SYS_RENAMEAT: u64 = 38;
pub const SYS_STATFS: u64 = 43;
pub const SYS_FSTATFS: u64 = 44;
pub const SYS_TRUNCATE: u64 = 45;
pub const SYS_FTRUNCATE: u64 = 46;
pub const SYS_FALLOCATE: u64 = 47;
pub const SYS_FACCESSAT: u64 = 48;
pub const SYS_CHDIR: u64 = 49;
pub const SYS_FCHDIR: u64 = 50;
pub const SYS_FCHMOD: u64 = 52;
pub const SYS_FCHMODAT: u64 = 53;
pub const SYS_FCHOWNAT: u64 = 54;
pub const SYS_FCHOWN: u64 = 55;
pub const SYS_OPENAT: u64 = 56;
pub const SYS_CLOSE: u64 = 57;
pub const SYS_PIPE2: u64 = 59;
pub const SYS_GETDENTS64: u64 = 61;
pub const SYS_LSEEK: u64 = 62;
pub const SYS_READ: u64 = 63;
pub const SYS_WRITE: u64 = 64;
pub const SYS_READV: u64 = 65;
pub const SYS_WRITEV: u64 = 66;
pub const SYS_PREAD64: u64 = 67;
pub const SYS_PWRITE64: u64 = 68;
pub const SYS_PREADV: u64 = 69;
pub const SYS_PWRITEV: u64 = 70;
pub const SYS_SENDFILE: u64 = 71;
pub const SYS_PSELECT6: u64 = 72;
pub const SYS_PPOLL: u64 = 73;
pub const SYS_READLINKAT: u64 = 78;
pub const SYS_NEWFSTATAT: u64 = 79;
pub const SYS_FSTAT: u64 = 80;
pub const SYS_SYNC: u64 = 81;
pub const SYS_FSYNC: u64 = 82;
pub const SYS_FDATASYNC: u64 = 83;
pub const SYS_TIMERFD_CREATE: u64 = 85;
pub const SYS_TIMERFD_SETTIME: u64 = 86;
pub const SYS_TIMERFD_GETTIME: u64 = 87;
pub const SYS_UTIMENSAT: u64 = 88;
pub const SYS_CAPGET: u64 = 90;
pub const SYS_EXIT: u64 = 93;
pub const SYS_EXIT_GROUP: u64 = 94;
pub const SYS_WAITID: u64 = 95;
pub const SYS_SET_TID_ADDRESS: u64 = 96;
pub const SYS_FUTEX: u64 = 98;
pub const SYS_SET_ROBUST_LIST: u64 = 99;
pub const SYS_GET_ROBUST_LIST: u64 = 100;
pub const SYS_NANOSLEEP: u64 = 101;
pub const SYS_CLOCK_GETTIME: u64 = 113;
pub const SYS_CLOCK_GETRES: u64 = 114;
pub const SYS_CLOCK_NANOSLEEP: u64 = 115;
pub const SYS_SCHED_SETAFFINITY: u64 = 122;
pub const SYS_SCHED_GETAFFINITY: u64 = 123;
pub const SYS_SCHED_YIELD: u64 = 124;
pub const SYS_KILL: u64 = 129;
pub const SYS_TKILL: u64 = 130;
pub const SYS_TGKILL: u64 = 131;
pub const SYS_SIGALTSTACK: u64 = 132;
pub const SYS_RT_SIGSUSPEND: u64 = 133;
pub const SYS_RT_SIGACTION: u64 = 134;
pub const SYS_RT_SIGPROCMASK: u64 = 135;
pub const SYS_RT_SIGPENDING: u64 = 136;
pub const SYS_RT_SIGRETURN: u64 = 139;
pub const SYS_SETPGID: u64 = 154;
pub const SYS_GETPGID: u64 = 155;
pub const SYS_GETSID: u64 = 156;
pub const SYS_SETSID: u64 = 157;
pub const SYS_GETGROUPS: u64 = 158;
pub const SYS_UNAME: u64 = 160;
pub const SYS_GETRUSAGE: u64 = 165;
pub const SYS_UMASK: u64 = 166;
pub const SYS_PRCTL: u64 = 167;
pub const SYS_GETCPU: u64 = 168;
pub const SYS_GETTIMEOFDAY: u64 = 169;
pub const SYS_GETPID: u64 = 172;
pub const SYS_GETPPID: u64 = 173;
pub const SYS_GETUID: u64 = 174;
pub const SYS_GETEUID: u64 = 175;
pub const SYS_GETGID: u64 = 176;
pub const SYS_GETEGID: u64 = 177;
pub const SYS_GETTID: u64 = 178;
pub const SYS_SYSINFO: u64 = 179;
pub const SYS_SOCKET: u64 = 198;
pub const SYS_SOCKETPAIR: u64 = 199;
pub const SYS_BIND: u64 = 200;
pub const SYS_LISTEN: u64 = 201;
pub const SYS_ACCEPT: u64 = 202;
pub const SYS_CONNECT: u64 = 203;
pub const SYS_GETSOCKNAME: u64 = 204;
pub const SYS_GETPEERNAME: u64 = 205;
pub const SYS_SENDTO: u64 = 206;
pub const SYS_RECVFROM: u64 = 207;
pub const SYS_SETSOCKOPT: u64 = 208;
pub const SYS_GETSOCKOPT: u64 = 209;
pub const SYS_SHUTDOWN: u64 = 210;
pub const SYS_SENDMSG: u64 = 211;
pub const SYS_RECVMSG: u64 = 212;
pub const SYS_BRK: u64 = 214;
pub const SYS_MUNMAP: u64 = 215;
pub const SYS_MREMAP: u64 = 216;
pub const SYS_CLONE: u64 = 220;
pub const SYS_EXECVE: u64 = 221;
pub const SYS_MMAP: u64 = 222;
pub const SYS_FADVISE64: u64 = 223;
pub const SYS_MPROTECT: u64 = 226;
pub const SYS_MSYNC: u64 = 227;
pub const SYS_MADVISE: u64 = 233;
pub const SYS_ACCEPT4: u64 = 242;
pub const SYS_WAIT4: u64 = 260;
pub const SYS_PRLIMIT64: u64 = 261;
pub const SYS_RENAMEAT2: u64 = 276;
pub const SYS_GETRANDOM: u64 = 278;
pub const SYS_MEMFD_CREATE: u64 = 279;
pub const SYS_EXECVEAT: u64 = 281;
pub const SYS_COPY_FILE_RANGE: u64 = 285;
pub const SYS_STATX: u64 = 291;
pub const SYS_RSEQ: u64 = 293;
pub const SYS_CLONE3: u64 = 435;
pub const SYS_CLOSE_RANGE: u64 = 436;
pub const SYS_OPENAT2: u64 = 437;
pub const SYS_FACCESSAT2: u64 = 439;
pub const SYS_EPOLL_PWAIT2: u64 = 441;

/// Exhaustive set of Linux AArch64 syscalls handled by [`crate::linux_sentry::LinuxSentry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Aarch64Syscall {
    Getcwd,
    Eventfd2,
    EpollCreate1,
    EpollCtl,
    EpollPwait,
    Dup,
    Dup3,
    Fcntl,
    InotifyInit1,
    Ioctl,
    Flock,
    Mknodat,
    Mkdirat,
    Unlinkat,
    Symlinkat,
    Linkat,
    Renameat,
    Statfs,
    Fstatfs,
    Truncate,
    Ftruncate,
    Fallocate,
    Faccessat,
    Chdir,
    Fchdir,
    Fchmod,
    Fchmodat,
    Fchownat,
    Fchown,
    Openat,
    Close,
    Pipe2,
    Getdents64,
    Lseek,
    Read,
    Write,
    Readv,
    Writev,
    Pread64,
    Pwrite64,
    Preadv,
    Pwritev,
    Sendfile,
    Pselect6,
    Ppoll,
    Readlinkat,
    Newfstatat,
    Fstat,
    Sync,
    Fsync,
    Fdatasync,
    TimerfdCreate,
    TimerfdSettime,
    TimerfdGettime,
    Utimensat,
    Capget,
    Exit,
    ExitGroup,
    Waitid,
    SetTidAddress,
    Futex,
    SetRobustList,
    GetRobustList,
    Nanosleep,
    ClockGettime,
    ClockGetres,
    ClockNanosleep,
    SchedSetaffinity,
    SchedGetaffinity,
    SchedYield,
    Kill,
    Tkill,
    Tgkill,
    Sigaltstack,
    RtSigsuspend,
    RtSigaction,
    RtSigprocmask,
    RtSigpending,
    RtSigreturn,
    Setpgid,
    Getpgid,
    Getsid,
    Setsid,
    Getgroups,
    Uname,
    Getrusage,
    Umask,
    Prctl,
    Getcpu,
    Gettimeofday,
    Getpid,
    Getppid,
    Getuid,
    Geteuid,
    Getgid,
    Getegid,
    Gettid,
    Sysinfo,
    Socket,
    Socketpair,
    Bind,
    Listen,
    Accept,
    Connect,
    Getsockname,
    Getpeername,
    Sendto,
    Recvfrom,
    Setsockopt,
    Getsockopt,
    Shutdown,
    Sendmsg,
    Recvmsg,
    Brk,
    Munmap,
    Mremap,
    Clone,
    Execve,
    Mmap,
    Fadvise64,
    Mprotect,
    Msync,
    Madvise,
    Accept4,
    Wait4,
    Prlimit64,
    Renameat2,
    Getrandom,
    MemfdCreate,
    Execveat,
    CopyFileRange,
    Statx,
    Rseq,
    Clone3,
    CloseRange,
    Openat2,
    Faccessat2,
    EpollPwait2,
}

/// Exact number of Linux AArch64 syscalls explicitly recognized and dispatched by `LinuxSentry`.
pub const SUPPORTED_SYSCALL_COUNT: usize = 138;

impl Aarch64Syscall {
    /// Complete table of all recognized Linux AArch64 syscalls.
    pub const ALL: [Aarch64Syscall; SUPPORTED_SYSCALL_COUNT] = [
        Aarch64Syscall::Getcwd,
        Aarch64Syscall::Eventfd2,
        Aarch64Syscall::EpollCreate1,
        Aarch64Syscall::EpollCtl,
        Aarch64Syscall::EpollPwait,
        Aarch64Syscall::Dup,
        Aarch64Syscall::Dup3,
        Aarch64Syscall::Fcntl,
        Aarch64Syscall::InotifyInit1,
        Aarch64Syscall::Ioctl,
        Aarch64Syscall::Flock,
        Aarch64Syscall::Mknodat,
        Aarch64Syscall::Mkdirat,
        Aarch64Syscall::Unlinkat,
        Aarch64Syscall::Symlinkat,
        Aarch64Syscall::Linkat,
        Aarch64Syscall::Renameat,
        Aarch64Syscall::Statfs,
        Aarch64Syscall::Fstatfs,
        Aarch64Syscall::Truncate,
        Aarch64Syscall::Ftruncate,
        Aarch64Syscall::Fallocate,
        Aarch64Syscall::Faccessat,
        Aarch64Syscall::Chdir,
        Aarch64Syscall::Fchdir,
        Aarch64Syscall::Fchmod,
        Aarch64Syscall::Fchmodat,
        Aarch64Syscall::Fchownat,
        Aarch64Syscall::Fchown,
        Aarch64Syscall::Openat,
        Aarch64Syscall::Close,
        Aarch64Syscall::Pipe2,
        Aarch64Syscall::Getdents64,
        Aarch64Syscall::Lseek,
        Aarch64Syscall::Read,
        Aarch64Syscall::Write,
        Aarch64Syscall::Readv,
        Aarch64Syscall::Writev,
        Aarch64Syscall::Pread64,
        Aarch64Syscall::Pwrite64,
        Aarch64Syscall::Preadv,
        Aarch64Syscall::Pwritev,
        Aarch64Syscall::Sendfile,
        Aarch64Syscall::Pselect6,
        Aarch64Syscall::Ppoll,
        Aarch64Syscall::Readlinkat,
        Aarch64Syscall::Newfstatat,
        Aarch64Syscall::Fstat,
        Aarch64Syscall::Sync,
        Aarch64Syscall::Fsync,
        Aarch64Syscall::Fdatasync,
        Aarch64Syscall::TimerfdCreate,
        Aarch64Syscall::TimerfdSettime,
        Aarch64Syscall::TimerfdGettime,
        Aarch64Syscall::Utimensat,
        Aarch64Syscall::Capget,
        Aarch64Syscall::Exit,
        Aarch64Syscall::ExitGroup,
        Aarch64Syscall::Waitid,
        Aarch64Syscall::SetTidAddress,
        Aarch64Syscall::Futex,
        Aarch64Syscall::SetRobustList,
        Aarch64Syscall::GetRobustList,
        Aarch64Syscall::Nanosleep,
        Aarch64Syscall::ClockGettime,
        Aarch64Syscall::ClockGetres,
        Aarch64Syscall::ClockNanosleep,
        Aarch64Syscall::SchedSetaffinity,
        Aarch64Syscall::SchedGetaffinity,
        Aarch64Syscall::SchedYield,
        Aarch64Syscall::Kill,
        Aarch64Syscall::Tkill,
        Aarch64Syscall::Tgkill,
        Aarch64Syscall::Sigaltstack,
        Aarch64Syscall::RtSigsuspend,
        Aarch64Syscall::RtSigaction,
        Aarch64Syscall::RtSigprocmask,
        Aarch64Syscall::RtSigpending,
        Aarch64Syscall::RtSigreturn,
        Aarch64Syscall::Setpgid,
        Aarch64Syscall::Getpgid,
        Aarch64Syscall::Getsid,
        Aarch64Syscall::Setsid,
        Aarch64Syscall::Getgroups,
        Aarch64Syscall::Uname,
        Aarch64Syscall::Getrusage,
        Aarch64Syscall::Umask,
        Aarch64Syscall::Prctl,
        Aarch64Syscall::Getcpu,
        Aarch64Syscall::Gettimeofday,
        Aarch64Syscall::Getpid,
        Aarch64Syscall::Getppid,
        Aarch64Syscall::Getuid,
        Aarch64Syscall::Geteuid,
        Aarch64Syscall::Getgid,
        Aarch64Syscall::Getegid,
        Aarch64Syscall::Gettid,
        Aarch64Syscall::Sysinfo,
        Aarch64Syscall::Socket,
        Aarch64Syscall::Socketpair,
        Aarch64Syscall::Bind,
        Aarch64Syscall::Listen,
        Aarch64Syscall::Accept,
        Aarch64Syscall::Connect,
        Aarch64Syscall::Getsockname,
        Aarch64Syscall::Getpeername,
        Aarch64Syscall::Sendto,
        Aarch64Syscall::Recvfrom,
        Aarch64Syscall::Setsockopt,
        Aarch64Syscall::Getsockopt,
        Aarch64Syscall::Shutdown,
        Aarch64Syscall::Sendmsg,
        Aarch64Syscall::Recvmsg,
        Aarch64Syscall::Brk,
        Aarch64Syscall::Munmap,
        Aarch64Syscall::Mremap,
        Aarch64Syscall::Clone,
        Aarch64Syscall::Execve,
        Aarch64Syscall::Mmap,
        Aarch64Syscall::Fadvise64,
        Aarch64Syscall::Mprotect,
        Aarch64Syscall::Msync,
        Aarch64Syscall::Madvise,
        Aarch64Syscall::Accept4,
        Aarch64Syscall::Wait4,
        Aarch64Syscall::Prlimit64,
        Aarch64Syscall::Renameat2,
        Aarch64Syscall::Getrandom,
        Aarch64Syscall::MemfdCreate,
        Aarch64Syscall::Execveat,
        Aarch64Syscall::CopyFileRange,
        Aarch64Syscall::Statx,
        Aarch64Syscall::Rseq,
        Aarch64Syscall::Clone3,
        Aarch64Syscall::CloseRange,
        Aarch64Syscall::Openat2,
        Aarch64Syscall::Faccessat2,
        Aarch64Syscall::EpollPwait2,
    ];

    /// Decodes a Linux AArch64 `x8` syscall number into an exhaustive [`Aarch64Syscall`].
    pub const fn from_nr(nr: u64) -> Option<Aarch64Syscall> {
        match nr {
            SYS_GETCWD => Some(Aarch64Syscall::Getcwd),
            SYS_EVENTFD2 => Some(Aarch64Syscall::Eventfd2),
            SYS_EPOLL_CREATE1 => Some(Aarch64Syscall::EpollCreate1),
            SYS_EPOLL_CTL => Some(Aarch64Syscall::EpollCtl),
            SYS_EPOLL_PWAIT => Some(Aarch64Syscall::EpollPwait),
            SYS_DUP => Some(Aarch64Syscall::Dup),
            SYS_DUP3 => Some(Aarch64Syscall::Dup3),
            SYS_FCNTL => Some(Aarch64Syscall::Fcntl),
            SYS_INOTIFY_INIT1 => Some(Aarch64Syscall::InotifyInit1),
            SYS_IOCTL => Some(Aarch64Syscall::Ioctl),
            SYS_FLOCK => Some(Aarch64Syscall::Flock),
            SYS_MKNODAT => Some(Aarch64Syscall::Mknodat),
            SYS_MKDIRAT => Some(Aarch64Syscall::Mkdirat),
            SYS_UNLINKAT => Some(Aarch64Syscall::Unlinkat),
            SYS_SYMLINKAT => Some(Aarch64Syscall::Symlinkat),
            SYS_LINKAT => Some(Aarch64Syscall::Linkat),
            SYS_RENAMEAT => Some(Aarch64Syscall::Renameat),
            SYS_STATFS => Some(Aarch64Syscall::Statfs),
            SYS_FSTATFS => Some(Aarch64Syscall::Fstatfs),
            SYS_TRUNCATE => Some(Aarch64Syscall::Truncate),
            SYS_FTRUNCATE => Some(Aarch64Syscall::Ftruncate),
            SYS_FALLOCATE => Some(Aarch64Syscall::Fallocate),
            SYS_FACCESSAT => Some(Aarch64Syscall::Faccessat),
            SYS_CHDIR => Some(Aarch64Syscall::Chdir),
            SYS_FCHDIR => Some(Aarch64Syscall::Fchdir),
            SYS_FCHMOD => Some(Aarch64Syscall::Fchmod),
            SYS_FCHMODAT => Some(Aarch64Syscall::Fchmodat),
            SYS_FCHOWNAT => Some(Aarch64Syscall::Fchownat),
            SYS_FCHOWN => Some(Aarch64Syscall::Fchown),
            SYS_OPENAT => Some(Aarch64Syscall::Openat),
            SYS_CLOSE => Some(Aarch64Syscall::Close),
            SYS_PIPE2 => Some(Aarch64Syscall::Pipe2),
            SYS_GETDENTS64 => Some(Aarch64Syscall::Getdents64),
            SYS_LSEEK => Some(Aarch64Syscall::Lseek),
            SYS_READ => Some(Aarch64Syscall::Read),
            SYS_WRITE => Some(Aarch64Syscall::Write),
            SYS_READV => Some(Aarch64Syscall::Readv),
            SYS_WRITEV => Some(Aarch64Syscall::Writev),
            SYS_PREAD64 => Some(Aarch64Syscall::Pread64),
            SYS_PWRITE64 => Some(Aarch64Syscall::Pwrite64),
            SYS_PREADV => Some(Aarch64Syscall::Preadv),
            SYS_PWRITEV => Some(Aarch64Syscall::Pwritev),
            SYS_SENDFILE => Some(Aarch64Syscall::Sendfile),
            SYS_PSELECT6 => Some(Aarch64Syscall::Pselect6),
            SYS_PPOLL => Some(Aarch64Syscall::Ppoll),
            SYS_READLINKAT => Some(Aarch64Syscall::Readlinkat),
            SYS_NEWFSTATAT => Some(Aarch64Syscall::Newfstatat),
            SYS_FSTAT => Some(Aarch64Syscall::Fstat),
            SYS_SYNC => Some(Aarch64Syscall::Sync),
            SYS_FSYNC => Some(Aarch64Syscall::Fsync),
            SYS_FDATASYNC => Some(Aarch64Syscall::Fdatasync),
            SYS_TIMERFD_CREATE => Some(Aarch64Syscall::TimerfdCreate),
            SYS_TIMERFD_SETTIME => Some(Aarch64Syscall::TimerfdSettime),
            SYS_TIMERFD_GETTIME => Some(Aarch64Syscall::TimerfdGettime),
            SYS_UTIMENSAT => Some(Aarch64Syscall::Utimensat),
            SYS_CAPGET => Some(Aarch64Syscall::Capget),
            SYS_EXIT => Some(Aarch64Syscall::Exit),
            SYS_EXIT_GROUP => Some(Aarch64Syscall::ExitGroup),
            SYS_WAITID => Some(Aarch64Syscall::Waitid),
            SYS_SET_TID_ADDRESS => Some(Aarch64Syscall::SetTidAddress),
            SYS_FUTEX => Some(Aarch64Syscall::Futex),
            SYS_SET_ROBUST_LIST => Some(Aarch64Syscall::SetRobustList),
            SYS_GET_ROBUST_LIST => Some(Aarch64Syscall::GetRobustList),
            SYS_NANOSLEEP => Some(Aarch64Syscall::Nanosleep),
            SYS_CLOCK_GETTIME => Some(Aarch64Syscall::ClockGettime),
            SYS_CLOCK_GETRES => Some(Aarch64Syscall::ClockGetres),
            SYS_CLOCK_NANOSLEEP => Some(Aarch64Syscall::ClockNanosleep),
            SYS_SCHED_SETAFFINITY => Some(Aarch64Syscall::SchedSetaffinity),
            SYS_SCHED_GETAFFINITY => Some(Aarch64Syscall::SchedGetaffinity),
            SYS_SCHED_YIELD => Some(Aarch64Syscall::SchedYield),
            SYS_KILL => Some(Aarch64Syscall::Kill),
            SYS_TKILL => Some(Aarch64Syscall::Tkill),
            SYS_TGKILL => Some(Aarch64Syscall::Tgkill),
            SYS_SIGALTSTACK => Some(Aarch64Syscall::Sigaltstack),
            SYS_RT_SIGSUSPEND => Some(Aarch64Syscall::RtSigsuspend),
            SYS_RT_SIGACTION => Some(Aarch64Syscall::RtSigaction),
            SYS_RT_SIGPROCMASK => Some(Aarch64Syscall::RtSigprocmask),
            SYS_RT_SIGPENDING => Some(Aarch64Syscall::RtSigpending),
            SYS_RT_SIGRETURN => Some(Aarch64Syscall::RtSigreturn),
            SYS_SETPGID => Some(Aarch64Syscall::Setpgid),
            SYS_GETPGID => Some(Aarch64Syscall::Getpgid),
            SYS_GETSID => Some(Aarch64Syscall::Getsid),
            SYS_SETSID => Some(Aarch64Syscall::Setsid),
            SYS_GETGROUPS => Some(Aarch64Syscall::Getgroups),
            SYS_UNAME => Some(Aarch64Syscall::Uname),
            SYS_GETRUSAGE => Some(Aarch64Syscall::Getrusage),
            SYS_UMASK => Some(Aarch64Syscall::Umask),
            SYS_PRCTL => Some(Aarch64Syscall::Prctl),
            SYS_GETCPU => Some(Aarch64Syscall::Getcpu),
            SYS_GETTIMEOFDAY => Some(Aarch64Syscall::Gettimeofday),
            SYS_GETPID => Some(Aarch64Syscall::Getpid),
            SYS_GETPPID => Some(Aarch64Syscall::Getppid),
            SYS_GETUID => Some(Aarch64Syscall::Getuid),
            SYS_GETEUID => Some(Aarch64Syscall::Geteuid),
            SYS_GETGID => Some(Aarch64Syscall::Getgid),
            SYS_GETEGID => Some(Aarch64Syscall::Getegid),
            SYS_GETTID => Some(Aarch64Syscall::Gettid),
            SYS_SYSINFO => Some(Aarch64Syscall::Sysinfo),
            SYS_SOCKET => Some(Aarch64Syscall::Socket),
            SYS_SOCKETPAIR => Some(Aarch64Syscall::Socketpair),
            SYS_BIND => Some(Aarch64Syscall::Bind),
            SYS_LISTEN => Some(Aarch64Syscall::Listen),
            SYS_ACCEPT => Some(Aarch64Syscall::Accept),
            SYS_CONNECT => Some(Aarch64Syscall::Connect),
            SYS_GETSOCKNAME => Some(Aarch64Syscall::Getsockname),
            SYS_GETPEERNAME => Some(Aarch64Syscall::Getpeername),
            SYS_SENDTO => Some(Aarch64Syscall::Sendto),
            SYS_RECVFROM => Some(Aarch64Syscall::Recvfrom),
            SYS_SETSOCKOPT => Some(Aarch64Syscall::Setsockopt),
            SYS_GETSOCKOPT => Some(Aarch64Syscall::Getsockopt),
            SYS_SHUTDOWN => Some(Aarch64Syscall::Shutdown),
            SYS_SENDMSG => Some(Aarch64Syscall::Sendmsg),
            SYS_RECVMSG => Some(Aarch64Syscall::Recvmsg),
            SYS_BRK => Some(Aarch64Syscall::Brk),
            SYS_MUNMAP => Some(Aarch64Syscall::Munmap),
            SYS_MREMAP => Some(Aarch64Syscall::Mremap),
            SYS_CLONE => Some(Aarch64Syscall::Clone),
            SYS_EXECVE => Some(Aarch64Syscall::Execve),
            SYS_MMAP => Some(Aarch64Syscall::Mmap),
            SYS_FADVISE64 => Some(Aarch64Syscall::Fadvise64),
            SYS_MPROTECT => Some(Aarch64Syscall::Mprotect),
            SYS_MSYNC => Some(Aarch64Syscall::Msync),
            SYS_MADVISE => Some(Aarch64Syscall::Madvise),
            SYS_ACCEPT4 => Some(Aarch64Syscall::Accept4),
            SYS_WAIT4 => Some(Aarch64Syscall::Wait4),
            SYS_PRLIMIT64 => Some(Aarch64Syscall::Prlimit64),
            SYS_RENAMEAT2 => Some(Aarch64Syscall::Renameat2),
            SYS_GETRANDOM => Some(Aarch64Syscall::Getrandom),
            SYS_MEMFD_CREATE => Some(Aarch64Syscall::MemfdCreate),
            SYS_EXECVEAT => Some(Aarch64Syscall::Execveat),
            SYS_COPY_FILE_RANGE => Some(Aarch64Syscall::CopyFileRange),
            SYS_STATX => Some(Aarch64Syscall::Statx),
            SYS_RSEQ => Some(Aarch64Syscall::Rseq),
            SYS_CLONE3 => Some(Aarch64Syscall::Clone3),
            SYS_CLOSE_RANGE => Some(Aarch64Syscall::CloseRange),
            SYS_OPENAT2 => Some(Aarch64Syscall::Openat2),
            SYS_FACCESSAT2 => Some(Aarch64Syscall::Faccessat2),
            SYS_EPOLL_PWAIT2 => Some(Aarch64Syscall::EpollPwait2),
            _ => None,
        }
    }

    /// Returns the Linux AArch64 syscall number for `self`.
    pub const fn nr(self) -> u64 {
        match self {
            Aarch64Syscall::Getcwd => SYS_GETCWD,
            Aarch64Syscall::Eventfd2 => SYS_EVENTFD2,
            Aarch64Syscall::EpollCreate1 => SYS_EPOLL_CREATE1,
            Aarch64Syscall::EpollCtl => SYS_EPOLL_CTL,
            Aarch64Syscall::EpollPwait => SYS_EPOLL_PWAIT,
            Aarch64Syscall::Dup => SYS_DUP,
            Aarch64Syscall::Dup3 => SYS_DUP3,
            Aarch64Syscall::Fcntl => SYS_FCNTL,
            Aarch64Syscall::InotifyInit1 => SYS_INOTIFY_INIT1,
            Aarch64Syscall::Ioctl => SYS_IOCTL,
            Aarch64Syscall::Flock => SYS_FLOCK,
            Aarch64Syscall::Mknodat => SYS_MKNODAT,
            Aarch64Syscall::Mkdirat => SYS_MKDIRAT,
            Aarch64Syscall::Unlinkat => SYS_UNLINKAT,
            Aarch64Syscall::Symlinkat => SYS_SYMLINKAT,
            Aarch64Syscall::Linkat => SYS_LINKAT,
            Aarch64Syscall::Renameat => SYS_RENAMEAT,
            Aarch64Syscall::Statfs => SYS_STATFS,
            Aarch64Syscall::Fstatfs => SYS_FSTATFS,
            Aarch64Syscall::Truncate => SYS_TRUNCATE,
            Aarch64Syscall::Ftruncate => SYS_FTRUNCATE,
            Aarch64Syscall::Fallocate => SYS_FALLOCATE,
            Aarch64Syscall::Faccessat => SYS_FACCESSAT,
            Aarch64Syscall::Chdir => SYS_CHDIR,
            Aarch64Syscall::Fchdir => SYS_FCHDIR,
            Aarch64Syscall::Fchmod => SYS_FCHMOD,
            Aarch64Syscall::Fchmodat => SYS_FCHMODAT,
            Aarch64Syscall::Fchownat => SYS_FCHOWNAT,
            Aarch64Syscall::Fchown => SYS_FCHOWN,
            Aarch64Syscall::Openat => SYS_OPENAT,
            Aarch64Syscall::Close => SYS_CLOSE,
            Aarch64Syscall::Pipe2 => SYS_PIPE2,
            Aarch64Syscall::Getdents64 => SYS_GETDENTS64,
            Aarch64Syscall::Lseek => SYS_LSEEK,
            Aarch64Syscall::Read => SYS_READ,
            Aarch64Syscall::Write => SYS_WRITE,
            Aarch64Syscall::Readv => SYS_READV,
            Aarch64Syscall::Writev => SYS_WRITEV,
            Aarch64Syscall::Pread64 => SYS_PREAD64,
            Aarch64Syscall::Pwrite64 => SYS_PWRITE64,
            Aarch64Syscall::Preadv => SYS_PREADV,
            Aarch64Syscall::Pwritev => SYS_PWRITEV,
            Aarch64Syscall::Sendfile => SYS_SENDFILE,
            Aarch64Syscall::Pselect6 => SYS_PSELECT6,
            Aarch64Syscall::Ppoll => SYS_PPOLL,
            Aarch64Syscall::Readlinkat => SYS_READLINKAT,
            Aarch64Syscall::Newfstatat => SYS_NEWFSTATAT,
            Aarch64Syscall::Fstat => SYS_FSTAT,
            Aarch64Syscall::Sync => SYS_SYNC,
            Aarch64Syscall::Fsync => SYS_FSYNC,
            Aarch64Syscall::Fdatasync => SYS_FDATASYNC,
            Aarch64Syscall::TimerfdCreate => SYS_TIMERFD_CREATE,
            Aarch64Syscall::TimerfdSettime => SYS_TIMERFD_SETTIME,
            Aarch64Syscall::TimerfdGettime => SYS_TIMERFD_GETTIME,
            Aarch64Syscall::Utimensat => SYS_UTIMENSAT,
            Aarch64Syscall::Capget => SYS_CAPGET,
            Aarch64Syscall::Exit => SYS_EXIT,
            Aarch64Syscall::ExitGroup => SYS_EXIT_GROUP,
            Aarch64Syscall::Waitid => SYS_WAITID,
            Aarch64Syscall::SetTidAddress => SYS_SET_TID_ADDRESS,
            Aarch64Syscall::Futex => SYS_FUTEX,
            Aarch64Syscall::SetRobustList => SYS_SET_ROBUST_LIST,
            Aarch64Syscall::GetRobustList => SYS_GET_ROBUST_LIST,
            Aarch64Syscall::Nanosleep => SYS_NANOSLEEP,
            Aarch64Syscall::ClockGettime => SYS_CLOCK_GETTIME,
            Aarch64Syscall::ClockGetres => SYS_CLOCK_GETRES,
            Aarch64Syscall::ClockNanosleep => SYS_CLOCK_NANOSLEEP,
            Aarch64Syscall::SchedSetaffinity => SYS_SCHED_SETAFFINITY,
            Aarch64Syscall::SchedGetaffinity => SYS_SCHED_GETAFFINITY,
            Aarch64Syscall::SchedYield => SYS_SCHED_YIELD,
            Aarch64Syscall::Kill => SYS_KILL,
            Aarch64Syscall::Tkill => SYS_TKILL,
            Aarch64Syscall::Tgkill => SYS_TGKILL,
            Aarch64Syscall::Sigaltstack => SYS_SIGALTSTACK,
            Aarch64Syscall::RtSigsuspend => SYS_RT_SIGSUSPEND,
            Aarch64Syscall::RtSigaction => SYS_RT_SIGACTION,
            Aarch64Syscall::RtSigprocmask => SYS_RT_SIGPROCMASK,
            Aarch64Syscall::RtSigpending => SYS_RT_SIGPENDING,
            Aarch64Syscall::RtSigreturn => SYS_RT_SIGRETURN,
            Aarch64Syscall::Setpgid => SYS_SETPGID,
            Aarch64Syscall::Getpgid => SYS_GETPGID,
            Aarch64Syscall::Getsid => SYS_GETSID,
            Aarch64Syscall::Setsid => SYS_SETSID,
            Aarch64Syscall::Getgroups => SYS_GETGROUPS,
            Aarch64Syscall::Uname => SYS_UNAME,
            Aarch64Syscall::Getrusage => SYS_GETRUSAGE,
            Aarch64Syscall::Umask => SYS_UMASK,
            Aarch64Syscall::Prctl => SYS_PRCTL,
            Aarch64Syscall::Getcpu => SYS_GETCPU,
            Aarch64Syscall::Gettimeofday => SYS_GETTIMEOFDAY,
            Aarch64Syscall::Getpid => SYS_GETPID,
            Aarch64Syscall::Getppid => SYS_GETPPID,
            Aarch64Syscall::Getuid => SYS_GETUID,
            Aarch64Syscall::Geteuid => SYS_GETEUID,
            Aarch64Syscall::Getgid => SYS_GETGID,
            Aarch64Syscall::Getegid => SYS_GETEGID,
            Aarch64Syscall::Gettid => SYS_GETTID,
            Aarch64Syscall::Sysinfo => SYS_SYSINFO,
            Aarch64Syscall::Socket => SYS_SOCKET,
            Aarch64Syscall::Socketpair => SYS_SOCKETPAIR,
            Aarch64Syscall::Bind => SYS_BIND,
            Aarch64Syscall::Listen => SYS_LISTEN,
            Aarch64Syscall::Accept => SYS_ACCEPT,
            Aarch64Syscall::Connect => SYS_CONNECT,
            Aarch64Syscall::Getsockname => SYS_GETSOCKNAME,
            Aarch64Syscall::Getpeername => SYS_GETPEERNAME,
            Aarch64Syscall::Sendto => SYS_SENDTO,
            Aarch64Syscall::Recvfrom => SYS_RECVFROM,
            Aarch64Syscall::Setsockopt => SYS_SETSOCKOPT,
            Aarch64Syscall::Getsockopt => SYS_GETSOCKOPT,
            Aarch64Syscall::Shutdown => SYS_SHUTDOWN,
            Aarch64Syscall::Sendmsg => SYS_SENDMSG,
            Aarch64Syscall::Recvmsg => SYS_RECVMSG,
            Aarch64Syscall::Brk => SYS_BRK,
            Aarch64Syscall::Munmap => SYS_MUNMAP,
            Aarch64Syscall::Mremap => SYS_MREMAP,
            Aarch64Syscall::Clone => SYS_CLONE,
            Aarch64Syscall::Execve => SYS_EXECVE,
            Aarch64Syscall::Mmap => SYS_MMAP,
            Aarch64Syscall::Fadvise64 => SYS_FADVISE64,
            Aarch64Syscall::Mprotect => SYS_MPROTECT,
            Aarch64Syscall::Msync => SYS_MSYNC,
            Aarch64Syscall::Madvise => SYS_MADVISE,
            Aarch64Syscall::Accept4 => SYS_ACCEPT4,
            Aarch64Syscall::Wait4 => SYS_WAIT4,
            Aarch64Syscall::Prlimit64 => SYS_PRLIMIT64,
            Aarch64Syscall::Renameat2 => SYS_RENAMEAT2,
            Aarch64Syscall::Getrandom => SYS_GETRANDOM,
            Aarch64Syscall::MemfdCreate => SYS_MEMFD_CREATE,
            Aarch64Syscall::Execveat => SYS_EXECVEAT,
            Aarch64Syscall::CopyFileRange => SYS_COPY_FILE_RANGE,
            Aarch64Syscall::Statx => SYS_STATX,
            Aarch64Syscall::Rseq => SYS_RSEQ,
            Aarch64Syscall::Clone3 => SYS_CLONE3,
            Aarch64Syscall::CloseRange => SYS_CLOSE_RANGE,
            Aarch64Syscall::Openat2 => SYS_OPENAT2,
            Aarch64Syscall::Faccessat2 => SYS_FACCESSAT2,
            Aarch64Syscall::EpollPwait2 => SYS_EPOLL_PWAIT2,
        }
    }

    /// Canonical Linux syscall name for diagnostics and traces.
    pub const fn name(self) -> &'static str {
        match self {
            Aarch64Syscall::Getcwd => "getcwd",
            Aarch64Syscall::Eventfd2 => "eventfd2",
            Aarch64Syscall::EpollCreate1 => "epoll_create1",
            Aarch64Syscall::EpollCtl => "epoll_ctl",
            Aarch64Syscall::EpollPwait => "epoll_pwait",
            Aarch64Syscall::Dup => "dup",
            Aarch64Syscall::Dup3 => "dup3",
            Aarch64Syscall::Fcntl => "fcntl",
            Aarch64Syscall::InotifyInit1 => "inotify_init1",
            Aarch64Syscall::Ioctl => "ioctl",
            Aarch64Syscall::Flock => "flock",
            Aarch64Syscall::Mknodat => "mknodat",
            Aarch64Syscall::Mkdirat => "mkdirat",
            Aarch64Syscall::Unlinkat => "unlinkat",
            Aarch64Syscall::Symlinkat => "symlinkat",
            Aarch64Syscall::Linkat => "linkat",
            Aarch64Syscall::Renameat => "renameat",
            Aarch64Syscall::Statfs => "statfs",
            Aarch64Syscall::Fstatfs => "fstatfs",
            Aarch64Syscall::Truncate => "truncate",
            Aarch64Syscall::Ftruncate => "ftruncate",
            Aarch64Syscall::Fallocate => "fallocate",
            Aarch64Syscall::Faccessat => "faccessat",
            Aarch64Syscall::Chdir => "chdir",
            Aarch64Syscall::Fchdir => "fchdir",
            Aarch64Syscall::Fchmod => "fchmod",
            Aarch64Syscall::Fchmodat => "fchmodat",
            Aarch64Syscall::Fchownat => "fchownat",
            Aarch64Syscall::Fchown => "fchown",
            Aarch64Syscall::Openat => "openat",
            Aarch64Syscall::Close => "close",
            Aarch64Syscall::Pipe2 => "pipe2",
            Aarch64Syscall::Getdents64 => "getdents64",
            Aarch64Syscall::Lseek => "lseek",
            Aarch64Syscall::Read => "read",
            Aarch64Syscall::Write => "write",
            Aarch64Syscall::Readv => "readv",
            Aarch64Syscall::Writev => "writev",
            Aarch64Syscall::Pread64 => "pread64",
            Aarch64Syscall::Pwrite64 => "pwrite64",
            Aarch64Syscall::Preadv => "preadv",
            Aarch64Syscall::Pwritev => "pwritev",
            Aarch64Syscall::Sendfile => "sendfile",
            Aarch64Syscall::Pselect6 => "pselect6",
            Aarch64Syscall::Ppoll => "ppoll",
            Aarch64Syscall::Readlinkat => "readlinkat",
            Aarch64Syscall::Newfstatat => "newfstatat",
            Aarch64Syscall::Fstat => "fstat",
            Aarch64Syscall::Sync => "sync",
            Aarch64Syscall::Fsync => "fsync",
            Aarch64Syscall::Fdatasync => "fdatasync",
            Aarch64Syscall::TimerfdCreate => "timerfd_create",
            Aarch64Syscall::TimerfdSettime => "timerfd_settime",
            Aarch64Syscall::TimerfdGettime => "timerfd_gettime",
            Aarch64Syscall::Utimensat => "utimensat",
            Aarch64Syscall::Capget => "capget",
            Aarch64Syscall::Exit => "exit",
            Aarch64Syscall::ExitGroup => "exit_group",
            Aarch64Syscall::Waitid => "waitid",
            Aarch64Syscall::SetTidAddress => "set_tid_address",
            Aarch64Syscall::Futex => "futex",
            Aarch64Syscall::SetRobustList => "set_robust_list",
            Aarch64Syscall::GetRobustList => "get_robust_list",
            Aarch64Syscall::Nanosleep => "nanosleep",
            Aarch64Syscall::ClockGettime => "clock_gettime",
            Aarch64Syscall::ClockGetres => "clock_getres",
            Aarch64Syscall::ClockNanosleep => "clock_nanosleep",
            Aarch64Syscall::SchedSetaffinity => "sched_setaffinity",
            Aarch64Syscall::SchedGetaffinity => "sched_getaffinity",
            Aarch64Syscall::SchedYield => "sched_yield",
            Aarch64Syscall::Kill => "kill",
            Aarch64Syscall::Tkill => "tkill",
            Aarch64Syscall::Tgkill => "tgkill",
            Aarch64Syscall::Sigaltstack => "sigaltstack",
            Aarch64Syscall::RtSigsuspend => "rt_sigsuspend",
            Aarch64Syscall::RtSigaction => "rt_sigaction",
            Aarch64Syscall::RtSigprocmask => "rt_sigprocmask",
            Aarch64Syscall::RtSigpending => "rt_sigpending",
            Aarch64Syscall::RtSigreturn => "rt_sigreturn",
            Aarch64Syscall::Setpgid => "setpgid",
            Aarch64Syscall::Getpgid => "getpgid",
            Aarch64Syscall::Getsid => "getsid",
            Aarch64Syscall::Setsid => "setsid",
            Aarch64Syscall::Getgroups => "getgroups",
            Aarch64Syscall::Uname => "uname",
            Aarch64Syscall::Getrusage => "getrusage",
            Aarch64Syscall::Umask => "umask",
            Aarch64Syscall::Prctl => "prctl",
            Aarch64Syscall::Getcpu => "getcpu",
            Aarch64Syscall::Gettimeofday => "gettimeofday",
            Aarch64Syscall::Getpid => "getpid",
            Aarch64Syscall::Getppid => "getppid",
            Aarch64Syscall::Getuid => "getuid",
            Aarch64Syscall::Geteuid => "geteuid",
            Aarch64Syscall::Getgid => "getgid",
            Aarch64Syscall::Getegid => "getegid",
            Aarch64Syscall::Gettid => "gettid",
            Aarch64Syscall::Sysinfo => "sysinfo",
            Aarch64Syscall::Socket => "socket",
            Aarch64Syscall::Socketpair => "socketpair",
            Aarch64Syscall::Bind => "bind",
            Aarch64Syscall::Listen => "listen",
            Aarch64Syscall::Accept => "accept",
            Aarch64Syscall::Connect => "connect",
            Aarch64Syscall::Getsockname => "getsockname",
            Aarch64Syscall::Getpeername => "getpeername",
            Aarch64Syscall::Sendto => "sendto",
            Aarch64Syscall::Recvfrom => "recvfrom",
            Aarch64Syscall::Setsockopt => "setsockopt",
            Aarch64Syscall::Getsockopt => "getsockopt",
            Aarch64Syscall::Shutdown => "shutdown",
            Aarch64Syscall::Sendmsg => "sendmsg",
            Aarch64Syscall::Recvmsg => "recvmsg",
            Aarch64Syscall::Brk => "brk",
            Aarch64Syscall::Munmap => "munmap",
            Aarch64Syscall::Mremap => "mremap",
            Aarch64Syscall::Clone => "clone",
            Aarch64Syscall::Execve => "execve",
            Aarch64Syscall::Mmap => "mmap",
            Aarch64Syscall::Fadvise64 => "fadvise64",
            Aarch64Syscall::Mprotect => "mprotect",
            Aarch64Syscall::Msync => "msync",
            Aarch64Syscall::Madvise => "madvise",
            Aarch64Syscall::Accept4 => "accept4",
            Aarch64Syscall::Wait4 => "wait4",
            Aarch64Syscall::Prlimit64 => "prlimit64",
            Aarch64Syscall::Renameat2 => "renameat2",
            Aarch64Syscall::Getrandom => "getrandom",
            Aarch64Syscall::MemfdCreate => "memfd_create",
            Aarch64Syscall::Execveat => "execveat",
            Aarch64Syscall::CopyFileRange => "copy_file_range",
            Aarch64Syscall::Statx => "statx",
            Aarch64Syscall::Rseq => "rseq",
            Aarch64Syscall::Clone3 => "clone3",
            Aarch64Syscall::CloseRange => "close_range",
            Aarch64Syscall::Openat2 => "openat2",
            Aarch64Syscall::Faccessat2 => "faccessat2",
            Aarch64Syscall::EpollPwait2 => "epoll_pwait2",
        }
    }
}

// ---------------------------------------------------------------------------
// Linux AArch64 POSIX Errno Constants
// ---------------------------------------------------------------------------

pub const EPERM: u16 = 1;
pub const ENOENT: u16 = 2;
pub const ESRCH: u16 = 3;
pub const EINTR: u16 = 4;
pub const EIO: u16 = 5;
pub const ENXIO: u16 = 6;
pub const E2BIG: u16 = 7;
pub const ENOEXEC: u16 = 8;
pub const EBADF: u16 = 9;
pub const ECHILD: u16 = 10;
pub const EAGAIN: u16 = 11;
pub const ENOMEM: u16 = 12;
pub const EACCES: u16 = 13;
pub const EFAULT: u16 = 14;
pub const EBUSY: u16 = 16;
pub const EEXIST: u16 = 17;
pub const EXDEV: u16 = 18;
pub const ENODEV: u16 = 19;
pub const ENOTDIR: u16 = 20;
pub const EISDIR: u16 = 21;
pub const EINVAL: u16 = 22;
pub const ENFILE: u16 = 23;
pub const EMFILE: u16 = 24;
pub const ENOTTY: u16 = 25;
pub const EFBIG: u16 = 27;
pub const ENOSPC: u16 = 28;
pub const ESPIPE: u16 = 29;
pub const EROFS: u16 = 30;
pub const EPIPE: u16 = 32;
pub const ERANGE: u16 = 34;
pub const ENAMETOOLONG: u16 = 36;
pub const ENOSYS: u16 = 38;
pub const ENOTEMPTY: u16 = 39;
pub const ELOOP: u16 = 40;
pub const EOVERFLOW: u16 = 75;
pub const ENOTSOCK: u16 = 88;
pub const EDESTADDRREQ: u16 = 89;
pub const EMSGSIZE: u16 = 90;
pub const ENOPROTOOPT: u16 = 92;
pub const EPROTONOSUPPORT: u16 = 93;
pub const EOPNOTSUPP: u16 = 95;
pub const EAFNOSUPPORT: u16 = 97;
pub const EADDRINUSE: u16 = 98;
pub const ECONNRESET: u16 = 104;
pub const EISCONN: u16 = 106;
pub const ENOTCONN: u16 = 107;
pub const ETIMEDOUT: u16 = 110;
pub const ECONNREFUSED: u16 = 111;
pub const EINPROGRESS: u16 = 115;

/// Encodes a positive Linux errno as the AArch64 kernel syscall return register value `-errno`.
pub const fn neg_errno(errno: u16) -> u64 {
    let [lo, hi] = errno.to_le_bytes();
    let wide = u64::from_le_bytes([lo, hi, 0, 0, 0, 0, 0, 0]);
    wide.wrapping_neg()
}

/// Converts a two's-complement `i64` into its bit-identical `u64` register representation.
pub const fn i64_to_u64(v: i64) -> u64 {
    u64::from_le_bytes(v.to_le_bytes())
}

/// Converts a `u64` register representation into its bit-identical two's-complement `i64`.
pub const fn u64_to_i64(v: u64) -> i64 {
    i64::from_le_bytes(v.to_le_bytes())
}

/// Truncates a `u64` to its low 32 bits (`u32`) without `as` casts.
pub const fn low_u32(v: u64) -> u32 {
    let b = v.to_le_bytes();
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

/// Truncates a `u64` to its low 32 bits interpreted as signed `i32` (for Linux `fd` / `pid` args).
pub const fn low_i32(v: u64) -> i32 {
    let b = v.to_le_bytes();
    i32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

/// Zero-extends a `u32` to `u64` in `const` contexts.
pub const fn u32_to_u64(v: u32) -> u64 {
    let b = v.to_le_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], 0, 0, 0, 0])
}

// ---------------------------------------------------------------------------
// Linux AArch64 Constants (File, Memory, Clone, Futex, Epoll, Socket, Signal)
// ---------------------------------------------------------------------------

/// `AT_FDCWD` (-100): resolve relative path against process cwd.
pub const AT_FDCWD: i32 = -100;
pub const AT_SYMLINK_NOFOLLOW: u32 = 0x0100;
pub const AT_REMOVEDIR: u32 = 0x0200;
pub const AT_SYMLINK_FOLLOW: u32 = 0x0400;
pub const AT_EMPTY_PATH: u32 = 0x1000;

/// Linux AArch64 `openat` flags (`O_DIRECTORY`/`O_NOFOLLOW`/`O_DIRECT` differ from x86-64!).
pub const O_ACCMODE: u32 = 0o3;
pub const O_RDONLY: u32 = 0;
pub const O_WRONLY: u32 = 1;
pub const O_RDWR: u32 = 2;
pub const O_CREAT: u32 = 0o100;
pub const O_EXCL: u32 = 0o200;
pub const O_NOCTTY: u32 = 0o400;
pub const O_TRUNC: u32 = 0o1000;
pub const O_APPEND: u32 = 0o2000;
pub const O_NONBLOCK: u32 = 0o4000;
pub const O_DIRECTORY: u32 = 0o40000;
pub const O_NOFOLLOW: u32 = 0o100000;
pub const O_DIRECT: u32 = 0o200000;
pub const O_LARGEFILE: u32 = 0o400000;
pub const O_CLOEXEC: u32 = 0o2000000;
pub const O_PATH: u32 = 0o10000000;

/// File type bits (`S_IFMT`).
pub const S_IFMT: u32 = 0o170000;
pub const S_IFIFO: u32 = 0o010000;
pub const S_IFCHR: u32 = 0o020000;
pub const S_IFDIR: u32 = 0o040000;
pub const S_IFREG: u32 = 0o100000;
pub const S_IFLNK: u32 = 0o120000;
pub const S_IFSOCK: u32 = 0o140000;

/// `getdents64` `d_type` values.
pub const DT_UNKNOWN: u8 = 0;
pub const DT_FIFO: u8 = 1;
pub const DT_CHR: u8 = 2;
pub const DT_DIR: u8 = 4;
pub const DT_REG: u8 = 8;
pub const DT_LNK: u8 = 10;
pub const DT_SOCK: u8 = 12;

/// `lseek` whence values.
pub const SEEK_SET: u32 = 0;
pub const SEEK_CUR: u32 = 1;
pub const SEEK_END: u32 = 2;

/// `fcntl` commands.
pub const F_DUPFD: u32 = 0;
pub const F_GETFD: u32 = 1;
pub const F_SETFD: u32 = 2;
pub const F_GETFL: u32 = 3;
pub const F_SETFL: u32 = 4;
pub const F_GETLK: u32 = 5;
pub const F_SETLK: u32 = 6;
pub const F_SETLKW: u32 = 7;
pub const F_DUPFD_CLOEXEC: u32 = 1030;
pub const F_SETPIPE_SZ: u32 = 1031;
pub const F_GETPIPE_SZ: u32 = 1032;
pub const FD_CLOEXEC: u32 = 1;

/// `ioctl` requests (`asm-generic/ioctls.h`).
pub const TCGETS: u64 = 0x5401;
pub const TCSETS: u64 = 0x5402;
pub const TCSETSW: u64 = 0x5403;
pub const TCSETSF: u64 = 0x5404;
pub const TIOCGPGRP: u64 = 0x540F;
pub const TIOCSPGRP: u64 = 0x5410;
pub const TIOCGWINSZ: u64 = 0x5413;
pub const TIOCSWINSZ: u64 = 0x5414;
pub const FIONREAD: u64 = 0x541B;
pub const FIONBIO: u64 = 0x5421;
pub const FIONCLEX: u64 = 0x5450;
pub const FIOCLEX: u64 = 0x5451;

/// `mmap` / `mprotect` protections & flags.
pub const PROT_NONE: u32 = 0x0;
pub const PROT_READ: u32 = 0x1;
pub const PROT_WRITE: u32 = 0x2;
pub const PROT_EXEC: u32 = 0x4;

pub const MAP_SHARED: u32 = 0x01;
pub const MAP_PRIVATE: u32 = 0x02;
pub const MAP_FIXED: u32 = 0x10;
pub const MAP_ANONYMOUS: u32 = 0x20;
pub const MAP_DENYWRITE: u32 = 0x0800;
pub const MAP_EXECUTABLE: u32 = 0x1000;
pub const MAP_NORESERVE: u32 = 0x4000;
pub const MAP_STACK: u32 = 0x20000;
pub const MAP_FIXED_NOREPLACE: u32 = 0x10_0000;

/// `madvise` advice values.
pub const MADV_NORMAL: u32 = 0;
pub const MADV_RANDOM: u32 = 1;
pub const MADV_SEQUENTIAL: u32 = 2;
pub const MADV_WILLNEED: u32 = 3;
pub const MADV_DONTNEED: u32 = 4;
pub const MADV_FREE: u32 = 8;
pub const MADV_DONTFORK: u32 = 10;
pub const MADV_HUGEPAGE: u32 = 14;
pub const MADV_NOHUGEPAGE: u32 = 15;
pub const MADV_DONTDUMP: u32 = 16;

/// `clone` / `clone3` flags.
pub const CLONE_VM: u64 = 0x0000_0100;
pub const CLONE_FS: u64 = 0x0000_0200;
pub const CLONE_FILES: u64 = 0x0000_0400;
pub const CLONE_SIGHAND: u64 = 0x0000_0800;
pub const CLONE_PIDFD: u64 = 0x0000_1000;
pub const CLONE_VFORK: u64 = 0x0000_4000;
pub const CLONE_PARENT: u64 = 0x0000_8000;
pub const CLONE_THREAD: u64 = 0x0001_0000;
pub const CLONE_SETTLS: u64 = 0x0008_0000;
pub const CLONE_PARENT_SETTID: u64 = 0x0010_0000;
pub const CLONE_CHILD_CLEARTID: u64 = 0x0020_0000;
pub const CLONE_CHILD_SETTID: u64 = 0x0100_0000;

/// `wait4` options.
pub const WNOHANG: u32 = 1;
pub const WUNTRACED: u32 = 2;

/// `futex` operations (`linux/futex.h`).
pub const FUTEX_WAIT: u32 = 0;
pub const FUTEX_WAKE: u32 = 1;
pub const FUTEX_REQUEUE: u32 = 3;
pub const FUTEX_CMP_REQUEUE: u32 = 4;
pub const FUTEX_WAKE_OP: u32 = 5;
pub const FUTEX_WAIT_BITSET: u32 = 9;
pub const FUTEX_WAKE_BITSET: u32 = 10;
pub const FUTEX_PRIVATE_FLAG: u32 = 128;
pub const FUTEX_CLOCK_REALTIME: u32 = 256;
pub const FUTEX_CMD_MASK: u32 = !(FUTEX_PRIVATE_FLAG | FUTEX_CLOCK_REALTIME);
pub const FUTEX_BITSET_MATCH_ANY: u32 = 0xFFFF_FFFF;

/// `epoll` operations & event masks (`linux/eventpoll.h`).
pub const EPOLL_CLOEXEC: u32 = O_CLOEXEC;
pub const EPOLL_CTL_ADD: u32 = 1;
pub const EPOLL_CTL_DEL: u32 = 2;
pub const EPOLL_CTL_MOD: u32 = 3;
pub const EPOLLIN: u32 = 0x0001;
pub const EPOLLPRI: u32 = 0x0002;
pub const EPOLLOUT: u32 = 0x0004;
pub const EPOLLERR: u32 = 0x0008;
pub const EPOLLHUP: u32 = 0x0010;
pub const EPOLLRDHUP: u32 = 0x2000;
pub const EPOLLONESHOT: u32 = 1 << 30;
pub const EPOLLET: u32 = 1 << 31;

/// `poll` event flags (`asm-generic/poll.h`).
pub const POLLIN: i16 = 0x0001;
pub const POLLPRI: i16 = 0x0002;
pub const POLLOUT: i16 = 0x0004;
pub const POLLERR: i16 = 0x0008;
pub const POLLHUP: i16 = 0x0010;
pub const POLLNVAL: i16 = 0x0020;

/// `eventfd2` flags.
pub const EFD_SEMAPHORE: u32 = 1;
pub const EFD_CLOEXEC: u32 = O_CLOEXEC;
pub const EFD_NONBLOCK: u32 = O_NONBLOCK;

/// `timerfd` flags.
pub const TFD_CLOEXEC: u32 = O_CLOEXEC;
pub const TFD_NONBLOCK: u32 = O_NONBLOCK;
pub const TFD_TIMER_ABSTIME: u32 = 1;

/// `clock_*` IDs.
pub const CLOCK_REALTIME: u32 = 0;
pub const CLOCK_MONOTONIC: u32 = 1;
pub const CLOCK_PROCESS_CPUTIME_ID: u32 = 2;
pub const CLOCK_THREAD_CPUTIME_ID: u32 = 3;
pub const CLOCK_MONOTONIC_RAW: u32 = 4;
pub const CLOCK_REALTIME_COARSE: u32 = 5;
pub const CLOCK_MONOTONIC_COARSE: u32 = 6;
pub const CLOCK_BOOTTIME: u32 = 7;

/// Signals (`asm-generic/signal.h`).
pub const SIGHUP: u32 = 1;
pub const SIGINT: u32 = 2;
pub const SIGQUIT: u32 = 3;
pub const SIGILL: u32 = 4;
pub const SIGTRAP: u32 = 5;
pub const SIGABRT: u32 = 6;
pub const SIGBUS: u32 = 7;
pub const SIGFPE: u32 = 8;
pub const SIGKILL: u32 = 9;
pub const SIGUSR1: u32 = 10;
pub const SIGSEGV: u32 = 11;
pub const SIGUSR2: u32 = 12;
pub const SIGPIPE: u32 = 13;
pub const SIGALRM: u32 = 14;
pub const SIGTERM: u32 = 15;
pub const SIGCHLD: u32 = 17;
pub const SIGCONT: u32 = 18;
pub const SIGSTOP: u32 = 19;
pub const SIG_BLOCK: u32 = 0;
pub const SIG_UNBLOCK: u32 = 1;
pub const SIG_SETMASK: u32 = 2;
pub const SIG_DFL: u64 = 0;
pub const SIG_IGN: u64 = 1;

/// `prctl` options.
pub const PR_SET_PDEATHSIG: u32 = 1;
pub const PR_GET_PDEATHSIG: u32 = 2;
pub const PR_GET_DUMPABLE: u32 = 3;
pub const PR_SET_DUMPABLE: u32 = 4;
pub const PR_SET_NAME: u32 = 15;
pub const PR_GET_NAME: u32 = 16;
pub const PR_SET_NO_NEW_PRIVS: u32 = 38;
pub const PR_GET_NO_NEW_PRIVS: u32 = 39;
pub const PR_SET_VMA: u32 = 0x5356_4D41;

/// Socket families, types, and shutdown modes.
pub const AF_UNIX: u32 = 1;
pub const AF_INET: u32 = 2;
pub const AF_INET6: u32 = 10;
pub const SOCK_STREAM: u32 = 1;
pub const SOCK_DGRAM: u32 = 2;
pub const SOCK_TYPE_MASK: u32 = 0x0F;
pub const SOCK_NONBLOCK: u32 = O_NONBLOCK;
pub const SOCK_CLOEXEC: u32 = O_CLOEXEC;
pub const SHUT_RD: u32 = 0;
pub const SHUT_WR: u32 = 1;
pub const SHUT_RDWR: u32 = 2;

/// `statx` mask bits.
pub const STATX_BASIC_STATS: u32 = 0x0000_07FF;

/// Auxiliary vector (`auxv`) tag constants (`linux/auxvec.h`).
pub const AT_NULL: u64 = 0;
pub const AT_PHDR: u64 = 3;
pub const AT_PHENT: u64 = 4;
pub const AT_PHNUM: u64 = 5;
pub const AT_PAGESZ: u64 = 6;
pub const AT_BASE: u64 = 7;
pub const AT_FLAGS: u64 = 8;
pub const AT_ENTRY: u64 = 9;
pub const AT_UID: u64 = 11;
pub const AT_EUID: u64 = 12;
pub const AT_GID: u64 = 13;
pub const AT_EGID: u64 = 14;
pub const AT_PLATFORM: u64 = 15;
pub const AT_HWCAP: u64 = 16;
pub const AT_CLKTCK: u64 = 17;
pub const AT_SECURE: u64 = 23;
pub const AT_RANDOM: u64 = 25;
pub const AT_HWCAP2: u64 = 26;
pub const AT_EXECFN: u64 = 31;

/// Baseline AArch64 `AT_HWCAP` bits exposed deterministically to V8 / glibc (`FP | ASIMD | CRC32 | ATOMICS`).
pub const AARCH64_DETERMINISTIC_HWCAP: u64 =
    (1 << 0) | (1 << 1) | (1 << 7) | (1 << 8);

// ---------------------------------------------------------------------------
// Verified Linux AArch64 ABI Binary Structs & Safe Byte Codecs
// ---------------------------------------------------------------------------

/// Linux AArch64 `struct stat` (`include/uapi/asm-generic/stat.h`, 64-bit): exactly 128 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(C)]
pub struct LinuxStat {
    pub st_dev: u64,
    pub st_ino: u64,
    pub st_mode: u32,
    pub st_nlink: u32,
    pub st_uid: u32,
    pub st_gid: u32,
    pub st_rdev: u64,
    pub _pad1: u64,
    pub st_size: i64,
    pub st_blksize: i32,
    pub _pad2: i32,
    pub st_blocks: i64,
    pub st_atime: i64,
    pub st_atime_nsec: i64,
    pub st_mtime: i64,
    pub st_mtime_nsec: i64,
    pub st_ctime: i64,
    pub st_ctime_nsec: i64,
    pub _unused: [u32; 2],
}

const _: () = {
    assert!(size_of::<LinuxStat>() == 128);
    assert!(align_of::<LinuxStat>() == 8);
    assert!(offset_of!(LinuxStat, st_dev) == 0);
    assert!(offset_of!(LinuxStat, st_ino) == 8);
    assert!(offset_of!(LinuxStat, st_mode) == 16);
    assert!(offset_of!(LinuxStat, st_nlink) == 20);
    assert!(offset_of!(LinuxStat, st_uid) == 24);
    assert!(offset_of!(LinuxStat, st_gid) == 28);
    assert!(offset_of!(LinuxStat, st_rdev) == 32);
    assert!(offset_of!(LinuxStat, st_size) == 48);
    assert!(offset_of!(LinuxStat, st_blksize) == 56);
    assert!(offset_of!(LinuxStat, st_blocks) == 64);
    assert!(offset_of!(LinuxStat, st_atime) == 72);
    assert!(offset_of!(LinuxStat, st_mtime) == 88);
    assert!(offset_of!(LinuxStat, st_ctime) == 104);
};

impl LinuxStat {
    /// Serializes into the exact 128-byte little-endian AArch64 `struct stat` layout.
    pub fn to_le_bytes(&self) -> [u8; 128] {
        let mut buf = [0u8; 128];
        buf[0..8].copy_from_slice(&self.st_dev.to_le_bytes());
        buf[8..16].copy_from_slice(&self.st_ino.to_le_bytes());
        buf[16..20].copy_from_slice(&self.st_mode.to_le_bytes());
        buf[20..24].copy_from_slice(&self.st_nlink.to_le_bytes());
        buf[24..28].copy_from_slice(&self.st_uid.to_le_bytes());
        buf[28..32].copy_from_slice(&self.st_gid.to_le_bytes());
        buf[32..40].copy_from_slice(&self.st_rdev.to_le_bytes());
        buf[40..48].copy_from_slice(&self._pad1.to_le_bytes());
        buf[48..56].copy_from_slice(&self.st_size.to_le_bytes());
        buf[56..60].copy_from_slice(&self.st_blksize.to_le_bytes());
        buf[60..64].copy_from_slice(&self._pad2.to_le_bytes());
        buf[64..72].copy_from_slice(&self.st_blocks.to_le_bytes());
        buf[72..80].copy_from_slice(&self.st_atime.to_le_bytes());
        buf[80..88].copy_from_slice(&self.st_atime_nsec.to_le_bytes());
        buf[88..96].copy_from_slice(&self.st_mtime.to_le_bytes());
        buf[96..104].copy_from_slice(&self.st_mtime_nsec.to_le_bytes());
        buf[104..112].copy_from_slice(&self.st_ctime.to_le_bytes());
        buf[112..120].copy_from_slice(&self.st_ctime_nsec.to_le_bytes());
        buf[120..124].copy_from_slice(&self._unused[0].to_le_bytes());
        buf[124..128].copy_from_slice(&self._unused[1].to_le_bytes());
        buf
    }

    /// Serializes `self` into the exact 256-byte `struct statx` representation.
    pub fn to_statx_le_bytes(&self) -> [u8; 256] {
        let mut buf = [0u8; 256];
        buf[0..4].copy_from_slice(&STATX_BASIC_STATS.to_le_bytes());
        let blksize = u32::try_from(self.st_blksize).unwrap_or(4096);
        buf[4..8].copy_from_slice(&blksize.to_le_bytes());
        // attributes [8..16] = 0
        buf[16..20].copy_from_slice(&self.st_nlink.to_le_bytes());
        buf[20..24].copy_from_slice(&self.st_uid.to_le_bytes());
        buf[24..28].copy_from_slice(&self.st_gid.to_le_bytes());
        let mode_bytes = self.st_mode.to_le_bytes();
        buf[28..30].copy_from_slice(&[mode_bytes[0], mode_bytes[1]]);
        // spare0 [30..32] = 0
        buf[32..40].copy_from_slice(&self.st_ino.to_le_bytes());
        let size = u64::try_from(self.st_size).unwrap_or(0);
        buf[40..48].copy_from_slice(&size.to_le_bytes());
        let blocks = u64::try_from(self.st_blocks).unwrap_or(0);
        buf[48..56].copy_from_slice(&blocks.to_le_bytes());
        // attributes_mask [56..64] = 0
        // STATX_BASIC_STATS excludes birth time. Leave [80..96] zero.
        buf[64..80].copy_from_slice(&statx_ts(self.st_atime, self.st_atime_nsec));
        buf[96..112].copy_from_slice(&statx_ts(self.st_ctime, self.st_ctime_nsec));
        buf[112..128].copy_from_slice(&statx_ts(self.st_mtime, self.st_mtime_nsec));
        buf[128..136].copy_from_slice(&statx_device(self.st_rdev));
        buf[136..144].copy_from_slice(&statx_device(self.st_dev));
        buf
    }
}

fn statx_device(dev: u64) -> [u8; 8] {
    // Linux dev_t packs major[0..12] between minor[0..8] and minor[8..32].
    let major = (low_u32(dev >> 8) & 0xfff) | (low_u32(dev >> 32) & 0xffff_f000);
    let minor = (low_u32(dev) & 0xff) | (low_u32(dev >> 12) & 0xffff_ff00);
    (u64::from(major) | (u64::from(minor) << 32)).to_le_bytes()
}

fn statx_ts(sec: i64, nsec: i64) -> [u8; 16] {
    let mut dst = [0u8; 16];
    dst[0..8].copy_from_slice(&sec.to_le_bytes());
    let nsec_u32 = u32::try_from(nsec).unwrap_or(0);
    dst[8..12].copy_from_slice(&nsec_u32.to_le_bytes());
    dst
}

/// Linux AArch64 `struct epoll_event` (`include/uapi/linux/eventpoll.h`): 16 bytes!
///
/// Crucially, unlike x86-64 (where `EPOLL_PACKED` makes it 12 bytes), on AArch64
/// `struct epoll_event` is naturally aligned to 8 bytes with 4 bytes of padding before `data`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(C)]
pub struct LinuxEpollEvent {
    pub events: u32,
    pub _pad: u32,
    pub data: u64,
}

const _: () = {
    assert!(size_of::<LinuxEpollEvent>() == 16);
    assert!(align_of::<LinuxEpollEvent>() == 8);
    assert!(offset_of!(LinuxEpollEvent, events) == 0);
    assert!(offset_of!(LinuxEpollEvent, data) == 8);
};

impl LinuxEpollEvent {
    pub fn to_le_bytes(&self) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..4].copy_from_slice(&self.events.to_le_bytes());
        out[8..16].copy_from_slice(&self.data.to_le_bytes());
        out
    }

    pub fn from_le_bytes(src: &[u8; 16]) -> LinuxEpollEvent {
        LinuxEpollEvent {
            events: u32::from_le_bytes([src[0], src[1], src[2], src[3]]),
            _pad: 0,
            data: u64::from_le_bytes([
                src[8], src[9], src[10], src[11], src[12], src[13], src[14], src[15],
            ]),
        }
    }
}

/// Linux `struct new_utsname`: 6 x 65 = 390 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct LinuxUtsname {
    pub sysname: [u8; 65],
    pub nodename: [u8; 65],
    pub release: [u8; 65],
    pub version: [u8; 65],
    pub machine: [u8; 65],
    pub domainname: [u8; 65],
}

const _: () = {
    assert!(size_of::<LinuxUtsname>() == 390);
    assert!(offset_of!(LinuxUtsname, sysname) == 0);
    assert!(offset_of!(LinuxUtsname, nodename) == 65);
    assert!(offset_of!(LinuxUtsname, release) == 130);
    assert!(offset_of!(LinuxUtsname, version) == 195);
    assert!(offset_of!(LinuxUtsname, machine) == 260);
    assert!(offset_of!(LinuxUtsname, domainname) == 325);
};

impl LinuxUtsname {
    pub fn from_fields(
        sysname: &str,
        nodename: &str,
        release: &str,
        version: &str,
        machine: &str,
        domainname: &str,
    ) -> LinuxUtsname {
        LinuxUtsname {
            sysname: copy_uts_field(sysname),
            nodename: copy_uts_field(nodename),
            release: copy_uts_field(release),
            version: copy_uts_field(version),
            machine: copy_uts_field(machine),
            domainname: copy_uts_field(domainname),
        }
    }

    pub fn to_le_bytes(&self) -> [u8; 390] {
        let mut out = [0u8; 390];
        out[0..65].copy_from_slice(&self.sysname);
        out[65..130].copy_from_slice(&self.nodename);
        out[130..195].copy_from_slice(&self.release);
        out[195..260].copy_from_slice(&self.version);
        out[260..325].copy_from_slice(&self.machine);
        out[325..390].copy_from_slice(&self.domainname);
        out
    }
}

fn copy_uts_field(s: &str) -> [u8; 65] {
    let mut out = [0u8; 65];
    for (byte, value) in out.iter_mut().take(64).zip(s.bytes()) {
        *byte = value;
    }
    out
}

/// Linux 64-bit `struct sysinfo`: 112 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(C)]
pub struct LinuxSysinfo {
    pub uptime: i64,
    pub loads: [u64; 3],
    pub totalram: u64,
    pub freeram: u64,
    pub sharedram: u64,
    pub bufferram: u64,
    pub totalswap: u64,
    pub freeswap: u64,
    pub procs: u16,
    pub _pad: u16,
    pub totalhigh: u64,
    pub freehigh: u64,
    pub mem_unit: u32,
}

const _: () = {
    assert!(size_of::<LinuxSysinfo>() == 112);
    assert!(align_of::<LinuxSysinfo>() == 8);
    assert!(offset_of!(LinuxSysinfo, uptime) == 0);
    assert!(offset_of!(LinuxSysinfo, loads) == 8);
    assert!(offset_of!(LinuxSysinfo, totalram) == 32);
    assert!(offset_of!(LinuxSysinfo, procs) == 80);
    assert!(offset_of!(LinuxSysinfo, totalhigh) == 88);
    assert!(offset_of!(LinuxSysinfo, mem_unit) == 104);
};

impl LinuxSysinfo {
    pub fn to_le_bytes(&self) -> [u8; 112] {
        let mut buf = [0u8; 112];
        buf[0..8].copy_from_slice(&self.uptime.to_le_bytes());
        buf[8..16].copy_from_slice(&self.loads[0].to_le_bytes());
        buf[16..24].copy_from_slice(&self.loads[1].to_le_bytes());
        buf[24..32].copy_from_slice(&self.loads[2].to_le_bytes());
        buf[32..40].copy_from_slice(&self.totalram.to_le_bytes());
        buf[40..48].copy_from_slice(&self.freeram.to_le_bytes());
        buf[48..56].copy_from_slice(&self.sharedram.to_le_bytes());
        buf[56..64].copy_from_slice(&self.bufferram.to_le_bytes());
        buf[64..72].copy_from_slice(&self.totalswap.to_le_bytes());
        buf[72..80].copy_from_slice(&self.freeswap.to_le_bytes());
        buf[80..82].copy_from_slice(&self.procs.to_le_bytes());
        buf[88..96].copy_from_slice(&self.totalhigh.to_le_bytes());
        buf[96..104].copy_from_slice(&self.freehigh.to_le_bytes());
        buf[104..108].copy_from_slice(&self.mem_unit.to_le_bytes());
        buf
    }
}

/// Linux `struct timespec` (64-bit): 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(C)]
pub struct LinuxTimespec {
    pub tv_sec: i64,
    pub tv_nsec: i64,
}

const _: () = {
    assert!(size_of::<LinuxTimespec>() == 16);
    assert!(offset_of!(LinuxTimespec, tv_sec) == 0);
    assert!(offset_of!(LinuxTimespec, tv_nsec) == 8);
};

impl LinuxTimespec {
    pub fn to_le_bytes(&self) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&self.tv_sec.to_le_bytes());
        out[8..16].copy_from_slice(&self.tv_nsec.to_le_bytes());
        out
    }

    pub fn from_le_bytes(src: &[u8; 16]) -> LinuxTimespec {
        LinuxTimespec {
            tv_sec: i64::from_le_bytes([
                src[0], src[1], src[2], src[3], src[4], src[5], src[6], src[7],
            ]),
            tv_nsec: i64::from_le_bytes([
                src[8], src[9], src[10], src[11], src[12], src[13], src[14], src[15],
            ]),
        }
    }

    pub fn to_total_ns(self) -> Option<u64> {
        if self.tv_sec < 0 || self.tv_nsec < 0 || self.tv_nsec >= 1_000_000_000 {
            return None;
        }
        let sec = i64_to_u64(self.tv_sec);
        let nsec = i64_to_u64(self.tv_nsec);
        sec.checked_mul(1_000_000_000)?.checked_add(nsec)
    }

    pub fn from_total_ns(ns: u64) -> LinuxTimespec {
        // Both quotient and remainder fit in i64 even at u64::MAX.
        LinuxTimespec {
            tv_sec: u64_to_i64(ns / 1_000_000_000),
            tv_nsec: u64_to_i64(ns % 1_000_000_000),
        }
    }
}

/// Linux `struct itimerspec` (64-bit): 32 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(C)]
pub struct LinuxItimerspec {
    pub it_interval: LinuxTimespec,
    pub it_value: LinuxTimespec,
}

const _: () = {
    assert!(size_of::<LinuxItimerspec>() == 32);
    assert!(offset_of!(LinuxItimerspec, it_interval) == 0);
    assert!(offset_of!(LinuxItimerspec, it_value) == 16);
};

impl LinuxItimerspec {
    pub fn to_le_bytes(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[0..16].copy_from_slice(&self.it_interval.to_le_bytes());
        out[16..32].copy_from_slice(&self.it_value.to_le_bytes());
        out
    }

    pub fn from_le_bytes(src: &[u8; 32]) -> LinuxItimerspec {
        let mut a = [0u8; 16];
        let mut b = [0u8; 16];
        a.copy_from_slice(&src[0..16]);
        b.copy_from_slice(&src[16..32]);
        LinuxItimerspec {
            it_interval: LinuxTimespec::from_le_bytes(&a),
            it_value: LinuxTimespec::from_le_bytes(&b),
        }
    }
}

/// Linux `struct iovec` (64-bit): 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(C)]
pub struct LinuxIovec {
    pub iov_base: u64,
    pub iov_len: u64,
}

const _: () = {
    assert!(size_of::<LinuxIovec>() == 16);
    assert!(offset_of!(LinuxIovec, iov_base) == 0);
    assert!(offset_of!(LinuxIovec, iov_len) == 8);
};

impl LinuxIovec {
    pub fn from_le_bytes(src: &[u8; 16]) -> LinuxIovec {
        LinuxIovec {
            iov_base: u64::from_le_bytes([
                src[0], src[1], src[2], src[3], src[4], src[5], src[6], src[7],
            ]),
            iov_len: u64::from_le_bytes([
                src[8], src[9], src[10], src[11], src[12], src[13], src[14], src[15],
            ]),
        }
    }
}

/// Linux `struct pollfd`: 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(C)]
pub struct LinuxPollfd {
    pub fd: i32,
    pub events: i16,
    pub revents: i16,
}

const _: () = {
    assert!(size_of::<LinuxPollfd>() == 8);
    assert!(offset_of!(LinuxPollfd, fd) == 0);
    assert!(offset_of!(LinuxPollfd, events) == 4);
    assert!(offset_of!(LinuxPollfd, revents) == 6);
};

impl LinuxPollfd {
    pub fn from_le_bytes(src: &[u8; 8]) -> LinuxPollfd {
        LinuxPollfd {
            fd: i32::from_le_bytes([src[0], src[1], src[2], src[3]]),
            events: i16::from_le_bytes([src[4], src[5]]),
            revents: i16::from_le_bytes([src[6], src[7]]),
        }
    }

    pub fn to_le_bytes(&self) -> [u8; 8] {
        let mut out = [0u8; 8];
        out[0..4].copy_from_slice(&self.fd.to_le_bytes());
        out[4..6].copy_from_slice(&self.events.to_le_bytes());
        out[6..8].copy_from_slice(&self.revents.to_le_bytes());
        out
    }
}

/// Linux `struct clone_args`: 88 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(C)]
pub struct LinuxCloneArgs {
    pub flags: u64,
    pub pidfd: u64,
    pub child_tid: u64,
    pub parent_tid: u64,
    pub exit_signal: u64,
    pub stack: u64,
    pub stack_size: u64,
    pub tls: u64,
    pub set_tid: u64,
    pub set_tid_size: u64,
    pub cgroup: u64,
}

const _: () = {
    assert!(size_of::<LinuxCloneArgs>() == 88);
    assert!(offset_of!(LinuxCloneArgs, flags) == 0);
    assert!(offset_of!(LinuxCloneArgs, exit_signal) == 32);
    assert!(offset_of!(LinuxCloneArgs, stack) == 40);
    assert!(offset_of!(LinuxCloneArgs, stack_size) == 48);
    assert!(offset_of!(LinuxCloneArgs, tls) == 56);
    assert!(offset_of!(LinuxCloneArgs, cgroup) == 80);
};

impl LinuxCloneArgs {
    pub fn from_le_bytes(src: &[u8]) -> Option<LinuxCloneArgs> {
        if src.len() < 64 {
            return None;
        }
        // clone3 zero-extends shorter versions bytewise and requires any
        // bytes beyond the last known field to be zero.
        let mut bytes = [0u8; size_of::<LinuxCloneArgs>()];
        let len = src.len().min(bytes.len());
        if src.get(len..)?.iter().any(|&byte| byte != 0) {
            return None;
        }
        bytes.get_mut(..len)?.copy_from_slice(src.get(..len)?);
        let mut words = bytes.chunks_exact(8);
        let mut read_u64 = || -> Option<u64> {
            let mut word = [0u8; 8];
            word.copy_from_slice(words.next()?);
            Some(u64::from_le_bytes(word))
        };
        Some(LinuxCloneArgs {
            flags: read_u64()?,
            pidfd: read_u64()?,
            child_tid: read_u64()?,
            parent_tid: read_u64()?,
            exit_signal: read_u64()?,
            stack: read_u64()?,
            stack_size: read_u64()?,
            tls: read_u64()?,
            set_tid: read_u64()?,
            set_tid_size: read_u64()?,
            cgroup: read_u64()?,
        })
    }
}

/// Linux AArch64 `struct kernel_sigaction`: 32 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(C)]
pub struct LinuxSigAction {
    pub sa_handler: u64,
    pub sa_flags: u64,
    pub sa_restorer: u64,
    pub sa_mask: u64,
}

const _: () = {
    assert!(size_of::<LinuxSigAction>() == 32);
    assert!(offset_of!(LinuxSigAction, sa_handler) == 0);
    assert!(offset_of!(LinuxSigAction, sa_flags) == 8);
    assert!(offset_of!(LinuxSigAction, sa_restorer) == 16);
    assert!(offset_of!(LinuxSigAction, sa_mask) == 24);
};

impl LinuxSigAction {
    pub fn to_le_bytes(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&self.sa_handler.to_le_bytes());
        out[8..16].copy_from_slice(&self.sa_flags.to_le_bytes());
        out[16..24].copy_from_slice(&self.sa_restorer.to_le_bytes());
        out[24..32].copy_from_slice(&self.sa_mask.to_le_bytes());
        out
    }

    pub fn from_le_bytes(src: &[u8; 32]) -> LinuxSigAction {
        LinuxSigAction {
            sa_handler: u64::from_le_bytes([
                src[0], src[1], src[2], src[3], src[4], src[5], src[6], src[7],
            ]),
            sa_flags: u64::from_le_bytes([
                src[8], src[9], src[10], src[11], src[12], src[13], src[14], src[15],
            ]),
            sa_restorer: u64::from_le_bytes([
                src[16], src[17], src[18], src[19], src[20], src[21], src[22], src[23],
            ]),
            sa_mask: u64::from_le_bytes([
                src[24], src[25], src[26], src[27], src[28], src[29], src[30], src[31],
            ]),
        }
    }
}

/// Linux `struct winsize`: 8 bytes (`TIOCGWINSZ`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct LinuxWinsize {
    pub ws_row: u16,
    pub ws_col: u16,
    pub ws_xpixel: u16,
    pub ws_ypixel: u16,
}

const _: () = {
    assert!(size_of::<LinuxWinsize>() == 8);
};

impl LinuxWinsize {
    pub const DEFAULT_80X24: LinuxWinsize = LinuxWinsize {
        ws_row: 24,
        ws_col: 80,
        ws_xpixel: 0,
        ws_ypixel: 0,
    };

    pub fn to_le_bytes(&self) -> [u8; 8] {
        let mut out = [0u8; 8];
        out[0..2].copy_from_slice(&self.ws_row.to_le_bytes());
        out[2..4].copy_from_slice(&self.ws_col.to_le_bytes());
        out[4..6].copy_from_slice(&self.ws_xpixel.to_le_bytes());
        out[6..8].copy_from_slice(&self.ws_ypixel.to_le_bytes());
        out
    }

    pub fn from_le_bytes(src: &[u8; 8]) -> LinuxWinsize {
        LinuxWinsize {
            ws_row: u16::from_le_bytes([src[0], src[1]]),
            ws_col: u16::from_le_bytes([src[2], src[3]]),
            ws_xpixel: u16::from_le_bytes([src[4], src[5]]),
            ws_ypixel: u16::from_le_bytes([src[6], src[7]]),
        }
    }
}

/// Linux asm-generic `struct termios` (`NCCS = 19`): 36 bytes (`TCGETS`/`TCSETS`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct LinuxTermios {
    pub c_iflag: u32,
    pub c_oflag: u32,
    pub c_cflag: u32,
    pub c_lflag: u32,
    pub c_line: u8,
    pub c_cc: [u8; 19],
}

const _: () = {
    assert!(size_of::<LinuxTermios>() == 36);
    assert!(offset_of!(LinuxTermios, c_iflag) == 0);
    assert!(offset_of!(LinuxTermios, c_line) == 16);
    assert!(offset_of!(LinuxTermios, c_cc) == 17);
};

impl LinuxTermios {
    pub const DEFAULT_CANONICAL: LinuxTermios = LinuxTermios {
        c_iflag: 0x0500, // ICRNL | IXON
        c_oflag: 0x0005, // OPOST | ONLCR
        c_cflag: 0x00BF, // B38400 | CS8 | CREAD
        c_lflag: 0x8A3B, // ISIG | ICANON | ECHO | ECHOE | ECHOK | IEXTEN
        c_line: 0,
        c_cc: [
            0x03, 0x1C, 0x7F, 0x15, 0x04, 0x00, 0x01, 0x00, 0x11, 0x13, 0x1A, 0x00, 0x12, 0x0F,
            0x17, 0x16, 0x00, 0x00, 0x00,
        ],
    };

    pub fn to_le_bytes(&self) -> [u8; 36] {
        let mut out = [0u8; 36];
        out[0..4].copy_from_slice(&self.c_iflag.to_le_bytes());
        out[4..8].copy_from_slice(&self.c_oflag.to_le_bytes());
        out[8..12].copy_from_slice(&self.c_cflag.to_le_bytes());
        out[12..16].copy_from_slice(&self.c_lflag.to_le_bytes());
        out[16] = self.c_line;
        out[17..36].copy_from_slice(&self.c_cc);
        out
    }

    pub fn from_le_bytes(src: &[u8; 36]) -> LinuxTermios {
        let mut c_cc = [0u8; 19];
        c_cc.copy_from_slice(&src[17..36]);
        LinuxTermios {
            c_iflag: u32::from_le_bytes([src[0], src[1], src[2], src[3]]),
            c_oflag: u32::from_le_bytes([src[4], src[5], src[6], src[7]]),
            c_cflag: u32::from_le_bytes([src[8], src[9], src[10], src[11]]),
            c_lflag: u32::from_le_bytes([src[12], src[13], src[14], src[15]]),
            c_line: src[16],
            c_cc,
        }
    }
}

/// Linux 64-bit `struct msghdr`: 56 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(C)]
pub struct LinuxMsghdr {
    pub msg_name: u64,
    pub msg_namelen: u32,
    pub _pad0: u32,
    pub msg_iov: u64,
    pub msg_iovlen: u64,
    pub msg_control: u64,
    pub msg_controllen: u64,
    pub msg_flags: i32,
    pub _pad1: u32,
}

const _: () = {
    assert!(size_of::<LinuxMsghdr>() == 56);
    assert!(offset_of!(LinuxMsghdr, msg_name) == 0);
    assert!(offset_of!(LinuxMsghdr, msg_namelen) == 8);
    assert!(offset_of!(LinuxMsghdr, msg_iov) == 16);
    assert!(offset_of!(LinuxMsghdr, msg_iovlen) == 24);
    assert!(offset_of!(LinuxMsghdr, msg_control) == 32);
    assert!(offset_of!(LinuxMsghdr, msg_controllen) == 40);
    assert!(offset_of!(LinuxMsghdr, msg_flags) == 48);
};

impl LinuxMsghdr {
    pub fn from_le_bytes(src: &[u8; 56]) -> LinuxMsghdr {
        LinuxMsghdr {
            msg_name: u64::from_le_bytes([
                src[0], src[1], src[2], src[3], src[4], src[5], src[6], src[7],
            ]),
            msg_namelen: u32::from_le_bytes([src[8], src[9], src[10], src[11]]),
            _pad0: 0,
            msg_iov: u64::from_le_bytes([
                src[16], src[17], src[18], src[19], src[20], src[21], src[22], src[23],
            ]),
            msg_iovlen: u64::from_le_bytes([
                src[24], src[25], src[26], src[27], src[28], src[29], src[30], src[31],
            ]),
            msg_control: u64::from_le_bytes([
                src[32], src[33], src[34], src[35], src[36], src[37], src[38], src[39],
            ]),
            msg_controllen: u64::from_le_bytes([
                src[40], src[41], src[42], src[43], src[44], src[45], src[46], src[47],
            ]),
            msg_flags: i32::from_le_bytes([src[48], src[49], src[50], src[51]]),
            _pad1: 0,
        }
    }
}

/// Encodes one 8-byte-aligned `struct linux_dirent64` entry.
///
/// Returns `None` for an invalid filename component or an oversized record.
pub fn encode_linux_dirent64<'a>(
    ino: u64,
    next_off: i64,
    d_type: u8,
    name: &str,
) -> Option<GuardedVec<'a, u8>> using alloc: Alloc<'a> {
    let name_bytes = name.as_bytes();
    let raw_len = 19usize.checked_add(name_bytes.len())?.checked_add(1)?;
    let aligned_len = raw_len.checked_add(7)? & !7usize;
    let Ok(reclen) = u16::try_from(aligned_len) else {
        return None;
    };
    if name_bytes.is_empty() || name_bytes.contains(&0) || name_bytes.contains(&b'/') {
        return None;
    }
    let mut out = GuardedVec::with_capacity(aligned_len);
    out.extend_from_slice(&ino.to_le_bytes());
    out.extend_from_slice(&next_off.to_le_bytes());
    out.extend_from_slice(&reclen.to_le_bytes());
    out.push(d_type);
    out.extend_from_slice(name_bytes);
    out.push(0);
    while out.len() < aligned_len {
        out.push(0);
    }
    Some(out)
}
