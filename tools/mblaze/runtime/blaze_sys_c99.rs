//! Portable ISO C99 Stage-0/Stage-1 bootstrap PAL for `blaze-sys`.
//!
//! Backed by real POSIX/C99 OS primitives in `tools/mblaze/runtime/mblaze_sys_pal.h`
//! (`mmap`, `munmap`, `mprotect`, `madvise`, `sysconf(_SC_PAGESIZE)`, `clock_gettime`,
//! `sched_yield`, `uname`, `abort`) so `blaze-spin`, `blaze-mem`, `blaze-ids`,
//! `blaze-format-core`, `parser`, and all downstream `blaze-bootstrap` crates compile
//! cleanly to strict ISO C99 with zero inline assembly and zero `libc` crate dependency.
//! The Windows thread yield and performance counter use `mblaze_sys_bridge.c`.

#![no_std]

use core::fmt;

#[cfg(windows)]
pub mod windows {
    pub mod threading {
        extern "C" {
            fn mb_sys_thread_yield();
        }

        pub fn switch_to_thread() {
            // SAFETY: the bridge yields this thread without accessing Rust memory.
            unsafe { mb_sys_thread_yield() };
        }
    }

    pub mod system {
        use core::fmt;

        extern "C" {
            fn mb_sys_qpc_sample(ticks: *mut i64, frequency: *mut i64) -> u32;
        }

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct WinError(pub u32);

        impl fmt::Display for WinError {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "Win32 error {}", self.0)
            }
        }

        pub fn monotonic_nanos() -> Result<u64, WinError> {
            let mut ticks = 0i64;
            let mut frequency = 0i64;
            // SAFETY: both arguments point to live writable i64 values.
            let error = unsafe { mb_sys_qpc_sample(&mut ticks, &mut frequency) };
            if error != 0 {
                return Err(WinError(error));
            }
            // The bridge guarantees nonnegative ticks and a positive frequency.
            Ok(((ticks as u128 * 1_000_000_000u128) / frequency as u128) as u64)
        }
    }
}

extern "C" {
    fn mb_sys_page_size() -> usize;
    fn mb_sys_mmap_at(
        addr: *mut u8, len: usize, prot_bits: u32, flags_bits: u32,
        fd: i32, offset: i64, err_out: *mut i32,
    ) -> *mut u8;
    fn mb_sys_errno() -> i32;
    fn mb_sys_open_ro(path: *const u8, path_len: usize, err_out: *mut i32) -> i32;
    fn mb_sys_read_fd(fd: i32, buf: *mut u8, len: usize, err_out: *mut i32) -> isize;
    fn mb_sys_close_fd(fd: i32) -> i32;
    fn mb_sys_munmap(addr: *mut u8, len: usize) -> i32;
    fn mb_sys_mprotect(addr: *mut u8, len: usize, prot_bits: u32) -> i32;
    fn mb_sys_madvise(addr: *mut u8, len: usize, advice_code: u32) -> i32;
    fn mb_sys_clock_gettime(clk_id: u32, sec_out: *mut i64, nsec_out: *mut i64) -> i32;
    fn mb_sys_sched_yield() -> i32;
    fn mb_sys_uname_copy(sysname_out: *mut i8, sys_cap: usize, release_out: *mut i8, rel_cap: usize) -> i32;
    fn mb_sys_abort() -> !;
}

// These accessors use mblaze's C99 Duration representation.
#[allow(improper_ctypes, non_snake_case)]
extern "C" {
    fn MbDuration__as_secs(d: core::time::Duration) -> u64;
    fn MbDuration__subsec_nanos(d: core::time::Duration) -> u32;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Errno {
    Perm,
    NoEnt,
    Srch,
    Intr,
    Io,
    Badf,
    Again,
    NoMem,
    Acces,
    Fault,
    Exist,
    NotDir,
    IsDir,
    Inval,
    Pipe,
    NoSys,
    TimedOut,
    Other(u16),
}

impl Errno {
    pub const fn from_raw(raw: i32) -> Errno {
        match raw {
            1 => Errno::Perm,
            2 => Errno::NoEnt,
            3 => Errno::Srch,
            4 => Errno::Intr,
            5 => Errno::Io,
            9 => Errno::Badf,
            11 | 35 => Errno::Again,
            12 => Errno::NoMem,
            13 => Errno::Acces,
            14 => Errno::Fault,
            17 => Errno::Exist,
            20 => Errno::NotDir,
            21 => Errno::IsDir,
            22 => Errno::Inval,
            32 => Errno::Pipe,
            38 | 78 => Errno::NoSys,
            60 | 110 => Errno::TimedOut,
            other => Errno::Other(other as u16),
        }
    }

    pub const fn raw(self) -> u16 {
        match self {
            Errno::Perm => 1,
            Errno::NoEnt => 2,
            Errno::Srch => 3,
            Errno::Intr => 4,
            Errno::Io => 5,
            Errno::Badf => 9,
            Errno::Again => 11,
            Errno::NoMem => 12,
            Errno::Acces => 13,
            Errno::Fault => 14,
            Errno::Exist => 17,
            Errno::NotDir => 20,
            Errno::IsDir => 21,
            Errno::Inval => 22,
            Errno::Pipe => 32,
            Errno::NoSys => 38,
            Errno::TimedOut => 110,
            Errno::Other(v) => v,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Errno::Perm => "EPERM",
            Errno::NoEnt => "ENOENT",
            Errno::Srch => "ESRCH",
            Errno::Intr => "EINTR",
            Errno::Io => "EIO",
            Errno::Badf => "EBADF",
            Errno::Again => "EAGAIN",
            Errno::NoMem => "ENOMEM",
            Errno::Acces => "EACCES",
            Errno::Fault => "EFAULT",
            Errno::Exist => "EEXIST",
            Errno::NotDir => "ENOTDIR",
            Errno::IsDir => "EISDIR",
            Errno::Inval => "EINVAL",
            Errno::Pipe => "EPIPE",
            Errno::NoSys => "ENOSYS",
            Errno::TimedOut => "ETIMEDOUT",
            Errno::Other(_) => "EOTHER",
        }
    }
}

impl fmt::Display for Errno {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("errno")
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fd(pub i32);

impl Fd {
    pub const fn new(raw: i32) -> Fd {
        Fd(raw)
    }

    pub const fn raw(self) -> i32 {
        self.0
    }
    pub const fn from_raw(raw: i32) -> Fd {
        Fd::new(raw)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Timespec {
    pub sec: i64,
    pub nsec: i64,
}

impl Timespec {
    pub fn from_duration(d: core::time::Duration) -> Timespec {
        // SAFETY: mblaze lowers Duration and both accessors to the same C99 ABI.
        let secs = unsafe { MbDuration__as_secs(d) };
        let sec = if secs > i64::MAX as u64 { i64::MAX } else { secs as i64 };
        let nsec = unsafe { MbDuration__subsec_nanos(d) } as i64;
        Timespec { sec, nsec }
    }
}

#[derive(Clone, Copy)]
pub struct Path<'a> {
    bytes: &'a [u8],
}

impl<'a> Path<'a> {
    pub const fn new(bytes: &'a [u8]) -> Path<'a> {
        Path { bytes }
    }
    pub const fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }
}

pub mod facts {
    use core::fmt;
    use super::{Errno, mb_sys_page_size};

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum AuxError {
        Prctl(Errno),
        Proc(Errno),
        Sysconf(Errno),
        Invalid,
    }

    impl fmt::Display for AuxError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("aux error")
        }
    }

    #[derive(Clone, Copy, Debug)]
    pub struct Aux {
        page: usize,
    }

    impl Aux {
        pub fn from_proc() -> Result<Aux, AuxError> {
            Self::from_system()
        }

        pub fn from_system() -> Result<Aux, AuxError> {
            let p = unsafe { mb_sys_page_size() };
            if p == 0 || !p.is_power_of_two() {
                return Err(AuxError::Invalid);
            }
            Ok(Aux { page: p })
        }

        pub const fn page_size(&self) -> usize {
            self.page
        }
    }
}

pub mod power {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum PowerSource {
        Ac,
        Battery,
        Unknown,
    }
}

pub use power::PowerSource;

pub mod posix {
    #[allow(non_camel_case_types)]
    pub mod types {
        pub type pid_t = i32;
        pub type uid_t = u32;
        pub type socklen_t = u32;
        pub type sighandler_t = usize;

        #[cfg(target_os = "macos")]
        pub type dev_t = i32;

        #[cfg(target_os = "macos")]
        pub type sa_family_t = u8;
    }

    pub mod io {
        use core::ops::BitOr;
        use core::ptr::NonNull;
        use super::super::{
            Errno, Fd, Path, Timespec, mb_sys_clock_gettime, mb_sys_close_fd,
            mb_sys_madvise, mb_sys_mmap_at, mb_sys_mprotect, mb_sys_munmap,
            mb_sys_open_ro, mb_sys_read_fd,
        };

        /// Darwin `struct iovec` (sys/_types/_iovec_t.h): exactly two words.
        /// Unlike `Path`, this raw descriptor stores no reference. mblaze emits
        /// PhantomData as a C field, so it cannot carry the borrow here.
        #[cfg(target_os = "macos")]
        #[repr(C)]
        pub struct IoSliceMutRepr {
            base: *mut u8,
            len: usize,
        }

        /// The PAL lifetime spelling is erased; callers must keep the buffer
        /// live and exclusively borrowed while an OS call uses the descriptor.
        /// A lifetime alias avoids an invalid unused lifetime on the struct.
        #[cfg(target_os = "macos")]
        pub type IoSliceMut<'a> = IoSliceMutRepr;

        #[cfg(target_os = "macos")]
        impl IoSliceMutRepr {
            pub const fn new<'a>(into: &'a mut [u8]) -> IoSliceMut<'a> {
                IoSliceMutRepr { base: into.as_mut_ptr(), len: into.len() }
            }
        }

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum ClockId {
            Monotonic,
            Realtime,
        }

        pub fn clock_gettime(id: ClockId) -> Result<Timespec, Errno> {
            let mut sec: i64 = 0;
            let mut nsec: i64 = 0;
            let cid: u32 = match id {
                ClockId::Monotonic => 0,
                ClockId::Realtime => 1,
            };
            let rc = unsafe { mb_sys_clock_gettime(cid, &mut sec as *mut i64, &mut nsec as *mut i64) };
            if rc != 0 {
                return Err(Errno::from_raw(rc));
            }
            Ok(Timespec { sec, nsec })
        }

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct Prot(pub u32);

        impl Prot {
            pub const NONE: Prot = Prot(0);
            pub const READ: Prot = Prot(1);
            pub const WRITE: Prot = Prot(2);
            pub const EXEC: Prot = Prot(4);
        }

        impl BitOr for Prot {
            type Output = Prot;
            fn bitor(self, rhs: Prot) -> Prot {
                Prot(self.0 | rhs.0)
            }
        }

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct MapFlags(pub u32);

        impl MapFlags {
            pub const PRIVATE: MapFlags = MapFlags(1);
            pub const ANONYMOUS: MapFlags = MapFlags(2);
            pub const FIXED: MapFlags = MapFlags(4);
            pub const NO_RESERVE: MapFlags = MapFlags(8);
            pub const HUGETLB: MapFlags = MapFlags(16);
            pub const HUGE_2MB: MapFlags = MapFlags(32);
        }

        impl BitOr for MapFlags {
            type Output = MapFlags;
            fn bitor(self, rhs: MapFlags) -> MapFlags {
                MapFlags(self.0 | rhs.0)
            }
        }

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Advice {
            Normal,
            DontNeed,
            FreeReusable,
            FreeReuse,
            WillNeed,
            HugePage,
            NoHugePage,
            DontFork,
            PopulateWrite,
            Collapse,
        }

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct OpenFlags(pub u32);

        impl OpenFlags {
            pub const READ: OpenFlags = OpenFlags(0);
            pub const CLOSE_ON_EXEC: OpenFlags = OpenFlags(1);
        }

        impl BitOr for OpenFlags {
            type Output = OpenFlags;
            fn bitor(self, rhs: OpenFlags) -> OpenFlags {
                OpenFlags(self.0 | rhs.0)
            }
        }

        pub struct OwnedFd(pub Fd);

        impl OwnedFd {
            pub const fn as_fd(&self) -> Fd {
                self.0
            }

            #[cfg(target_os = "linux")]
            pub const fn fd(&self) -> Fd {
                self.as_fd()
            }
        }

        impl Drop for OwnedFd {
            fn drop(&mut self) {
                // Closing again after an error could close a recycled descriptor.
                let _ = unsafe { mb_sys_close_fd(self.0.raw()) };
            }
        }

        /// Map private zero pages through the bootstrap PAL.
        ///
        /// # Safety
        ///
        /// With `MapFlags::FIXED`, nothing still uses the range being replaced.
        pub unsafe fn mmap_anonymous(
            addr: Option<NonNull<u8>>,
            len: usize,
            prot: Prot,
            flags: MapFlags,
        ) -> Result<NonNull<u8>, Errno> {
            let flags = flags | MapFlags::PRIVATE | MapFlags::ANONYMOUS;
            // SAFETY: the caller owns any fixed range. No file backs this mapping.
            unsafe { mmap(addr, len, prot, flags, None, 0) }
        }

        pub unsafe fn mmap(
            addr: Option<NonNull<u8>>,
            len: usize,
            prot: Prot,
            flags: MapFlags,
            fd: Option<Fd>,
            offset: i64,
        ) -> Result<NonNull<u8>, Errno> {
            let mut err: i32 = 0;
            let raw_addr = match addr {
                Some(addr) => addr.as_ptr(),
                None => core::ptr::null_mut(),
            };
            let raw_fd = match fd {
                Some(fd) => fd.raw(),
                None => -1,
            };
            let p = unsafe {
                mb_sys_mmap_at(raw_addr, len, prot.0, flags.0, raw_fd, offset, &mut err as *mut i32)
            };
            match NonNull::new(p) {
                Some(nn) => Ok(nn),
                None => Err(Errno::from_raw(if err != 0 { err } else { 12 })),
            }
        }

        pub unsafe fn munmap(addr: NonNull<u8>, len: usize) -> Result<(), Errno> {
            let rc = mb_sys_munmap(addr.as_ptr(), len);
            if rc != 0 { Err(Errno::from_raw(rc)) } else { Ok(()) }
        }

        pub unsafe fn mprotect(addr: NonNull<u8>, len: usize, prot: Prot) -> Result<(), Errno> {
            let rc = mb_sys_mprotect(addr.as_ptr(), len, prot.0);
            if rc != 0 { Err(Errno::from_raw(rc)) } else { Ok(()) }
        }

        pub unsafe fn madvise(addr: NonNull<u8>, len: usize, advice: Advice) -> Result<(), Errno> {
            let code: u32 = match advice {
                Advice::DontNeed => 1,
                Advice::FreeReusable => 2,
                Advice::FreeReuse => 3,
                Advice::WillNeed => 4,
                _ => 0,
            };
            let rc = mb_sys_madvise(addr.as_ptr(), len, code);
            if rc != 0 { Err(Errno::from_raw(rc)) } else { Ok(()) }
        }

        pub fn open(path: Path<'_>, flags: OpenFlags, _mode: u32) -> Result<OwnedFd, Errno> {
            if flags.0 & !OpenFlags::CLOSE_ON_EXEC.0 != 0 {
                return Err(Errno::Inval);
            }
            let bytes = path.as_bytes();
            let mut err = 0;
            // SAFETY: the path slice and error slot are live during the call.
            let raw = unsafe {
                mb_sys_open_ro(bytes.as_ptr() as *const u8, bytes.len(), &mut err as *mut i32)
            };
            if raw < 0 { Err(Errno::from_raw(err)) } else { Ok(OwnedFd(Fd::new(raw))) }
        }

        pub fn read(fd: Fd, buf: &mut [u8]) -> Result<usize, Errno> {
            let mut err = 0;
            // SAFETY: the buffer is writable for its length and the error slot is live.
            let count = unsafe {
                mb_sys_read_fd(fd.raw(), buf.as_mut_ptr(), buf.len(), &mut err as *mut i32)
            };
            if count < 0 { Err(Errno::from_raw(err)) } else { Ok(count as usize) }
        }
    }

    #[cfg(target_os = "macos")]
    #[allow(non_camel_case_types)]
    pub mod net {
        use super::types::{sa_family_t, socklen_t};

        /// Darwin `struct sockaddr_storage` (sys/socket.h).
        #[derive(Clone, Copy)]
        #[repr(C)]
        pub struct sockaddr_storage {
            pub ss_len: u8,
            pub ss_family: sa_family_t,
            pad1: [u8; 6],
            align: i64,
            pad2: [u8; 112],
        }

        impl sockaddr_storage {
            pub const ZERO: sockaddr_storage = sockaddr_storage {
                ss_len: 0,
                ss_family: 0,
                pad1: [0; 6],
                align: 0,
                pad2: [0; 112],
            };
        }

        /// Address bytes embedded only in `in6_pktinfo`; this is not a
        /// stand-alone `in6_addr` ABI type (which requires alignment 4).
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        #[repr(C)]
        pub struct In6PktinfoAddr {
            pub s6_addr: [u8; 16],
        }

        /// Darwin `struct in6_pktinfo` (netinet6/in6.h). The whole packet info's
        /// alignment comes from the u32 index: size 20, alignment 4, index at 16.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        #[repr(C)]
        pub struct in6_pktinfo {
            pub ipi6_addr: In6PktinfoAddr,
            pub ipi6_ifindex: u32,
        }

        impl in6_pktinfo {
            pub const ZERO: in6_pktinfo = in6_pktinfo {
                ipi6_addr: In6PktinfoAddr { s6_addr: [0; 16] },
                ipi6_ifindex: 0,
            };
        }

        /// Darwin `struct msghdr` (sys/socket.h), with int/socklen_t lengths.
        /// The caller keeps all pointed-to buffers and descriptors live.
        #[derive(Clone, Copy)]
        #[repr(C)]
        pub struct msghdr {
            pub msg_name: *mut core::ffi::c_void,
            pub msg_namelen: socklen_t,
            pub msg_iov: *mut super::io::IoSliceMut<'static>,
            pub msg_iovlen: i32,
            pub msg_control: *mut core::ffi::c_void,
            pub msg_controllen: socklen_t,
            pub msg_flags: i32,
        }

        impl msghdr {
            pub const ZERO: msghdr = msghdr {
                msg_name: core::ptr::null_mut(),
                msg_namelen: 0,
                msg_iov: core::ptr::null_mut(),
                msg_iovlen: 0,
                msg_control: core::ptr::null_mut(),
                msg_controllen: 0,
                msg_flags: 0,
            };
        }
    }

    pub mod proc {
        use super::super::{Errno, mb_sys_sched_yield};

        // Darwin directory-entry attribute masks from sys/attr.h.
        #[cfg(target_os = "macos")]
        pub const ATTR_CMN_NAME: u32 = 0x0000_0001;
        #[cfg(target_os = "macos")]
        pub const ATTR_CMN_DEVID: u32 = 0x0000_0002;
        #[cfg(target_os = "macos")]
        pub const ATTR_CMN_OBJTYPE: u32 = 0x0000_0008;
        #[cfg(target_os = "macos")]
        pub const ATTR_CMN_MODTIME: u32 = 0x0000_0400;
        #[cfg(target_os = "macos")]
        pub const ATTR_CMN_CHGTIME: u32 = 0x0000_0800;
        #[cfg(target_os = "macos")]
        pub const ATTR_CMN_ACCESSMASK: u32 = 0x0002_0000;
        #[cfg(target_os = "macos")]
        pub const ATTR_CMN_FILEID: u32 = 0x0200_0000;
        #[cfg(target_os = "macos")]
        pub const ATTR_CMN_RETURNED_ATTRS: u32 = 0x8000_0000;

        pub fn sched_yield() -> Result<(), Errno> {
            let rc = unsafe { mb_sys_sched_yield() };
            if rc != 0 { Err(Errno::from_raw(rc)) } else { Ok(()) }
        }
    }

    pub mod signal {
        use super::super::{Errno, mb_sys_abort, mb_sys_errno};

        pub const SIGILL: i32 = 4;
        pub const SIGTRAP: i32 = 5;
        #[cfg(target_os = "macos")]
        pub const SIGBUS: i32 = 10;
        pub const SIGSEGV: i32 = 11;

        /// Darwin libSystem `struct sigaction` (sys/signal.h).
        #[cfg(target_os = "macos")]
        #[allow(non_camel_case_types)]
        #[derive(Clone, Copy, Debug)]
        #[repr(C)]
        pub struct sigaction {
            pub sa_sigaction: super::types::sighandler_t,
            pub sa_mask: u32,
            pub sa_flags: i32,
        }

        #[cfg(target_os = "macos")]
        impl sigaction {
            pub const DEFAULT: sigaction = sigaction { sa_sigaction: 0, sa_mask: 0, sa_flags: 0 };
        }

        pub fn errno() -> Errno {
            // SAFETY: the PAL reads errno for the calling thread.
            Errno::from_raw(unsafe { mb_sys_errno() })
        }

        pub fn abort() -> ! {
            unsafe { mb_sys_abort() }
        }
    }

    pub mod thread {
        use super::super::{Errno, mb_sys_uname_copy};

        #[allow(non_camel_case_types)]
        #[derive(Clone, Copy)]
        pub struct utsname {
            pub sysname: [i8; 256],
            pub release: [i8; 256],
        }

        pub fn system_name() -> Result<utsname, Errno> {
            let mut u = utsname {
                sysname: [0; 256],
                release: [0; 256],
            };
            let rc = unsafe {
                mb_sys_uname_copy(u.sysname.as_mut_ptr(), 256, u.release.as_mut_ptr(), 256)
            };
            if rc != 0 {
                return Err(Errno::from_raw(rc));
            }
            Ok(u)
        }
    }
}

pub mod macos {
    use super::Errno;

    #[cfg(target_os = "macos")]
    pub mod cold {
        use core::ffi::c_void;

        extern "C" {
            pub fn mach_absolute_time() -> u64;
            pub fn os_sync_wait_on_address(addr: *mut c_void, value: u64, size: usize, flags: u32) -> i32;
            pub fn os_sync_wait_on_address_with_deadline(
                addr: *mut c_void, value: u64, size: usize, flags: u32, clockid: u32, deadline: u64,
            ) -> i32;
            pub fn os_sync_wake_by_address_any(addr: *mut c_void, size: usize, flags: u32) -> i32;
            pub fn os_sync_wake_by_address_all(addr: *mut c_void, size: usize, flags: u32) -> i32;
        }
    }

    #[derive(Clone, Copy, Debug)]
    pub struct ThreadCounts {
        pub user_mach: u64,
        pub system_mach: u64,
        pub instructions: u64,
        pub cycles: u64,
    }

    #[derive(Clone, Copy, Debug)]
    pub struct Timeval {
        pub sec: i64,
        pub usec: i64,
    }

    #[derive(Clone, Copy, Debug)]
    pub struct Rusage {
        pub user: Timeval,
        pub system: Timeval,
        pub minflt: i64,
        pub majflt: i64,
    }

    #[derive(Clone, Copy, Debug)]
    pub struct RusageInfoV4 {
        pub words: [u64; 37],
    }

    impl RusageInfoV4 {
        pub const MOST_FOOTPRINT: usize = 27;
        pub const INSTRUCTIONS: usize = 35;
        pub const CYCLES: usize = 36;
    }

    #[cfg(target_os = "macos")]
    pub fn timebase() -> (u32, u32) {
        match super::macos_proc::mach_timebase() {
            Ok(info) => (info.numer, info.denom),
            Err(_) => panic!("mblaze: mach_timebase_info failed or returned an invalid ratio"),
        }
    }

    pub fn thread_counts() -> Result<ThreadCounts, Errno> {
        Err(Errno::NoSys)
    }

    pub fn process_usage() -> Result<(Rusage, RusageInfoV4), Errno> {
        Err(Errno::NoSys)
    }
}

#[cfg(target_os = "macos")]
pub mod macos_proc {
    use super::Errno;

    extern "C" {
        fn mb_sys_mach_timebase(numer_out: *mut u32, denom_out: *mut u32) -> i32;
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Timebase {
        pub numer: u32,
        pub denom: u32,
    }

    pub fn mach_timebase() -> Result<Timebase, Errno> {
        let mut numer = 0;
        let mut denom = 0;
        // SAFETY: both output slots are live and writable.
        let rc = unsafe { mb_sys_mach_timebase(&mut numer as *mut u32, &mut denom as *mut u32) };
        if rc != 0 {
            return Err(Errno::from_raw(rc));
        }
        if numer == 0 || denom == 0 {
            return Err(Errno::Inval);
        }
        Ok(Timebase { numer, denom })
    }
}

#[cfg(target_os = "linux")]
pub mod linux {
    use core::sync::atomic::AtomicU32;
    use super::{Errno, Fd, Timespec};
    use super::posix::io::OwnedFd;

    pub use super::posix::io::{ClockId, clock_gettime};

    extern "C" {
        fn mb_atomic_u32_as_ptr(word: *const AtomicU32) -> *mut u32;
        fn mb_sys_futex_wait_bitset(
            word: *const u32, expected: u32, sec: *const i64, nsec: *const i64, bitset: u32,
        ) -> i32;
        fn mb_sys_futex_wake(word: *const u32, most: u32, count_out: *mut u32) -> i32;
    }

    pub const FUTEX_ANY: u32 = u32::MAX;

    pub fn futex_wait_bitset(
        word: &AtomicU32, expected: u32, at: Option<Timespec>, bitset: u32,
    ) -> Result<(), Errno> {
        let mut sec: *const i64 = core::ptr::null();
        let mut nsec: *const i64 = core::ptr::null();
        if let Some(ref deadline) = at {
            sec = &deadline.sec as *const i64;
            nsec = &deadline.nsec as *const i64;
        }
        // SAFETY: the atomic and optional deadline stay live during the call.
        let rc = unsafe {
            let addr = mb_atomic_u32_as_ptr(word as *const AtomicU32);
            mb_sys_futex_wait_bitset(addr as *const u32, expected, sec, nsec, bitset)
        };
        if rc != 0 { Err(Errno::from_raw(rc)) } else { Ok(()) }
    }

    pub fn futex_wake(word: &AtomicU32, most: u32) -> Result<u32, Errno> {
        let mut count = 0u32;
        // SAFETY: the atomic names a live word and the output slot is writable.
        let rc = unsafe {
            let addr = mb_atomic_u32_as_ptr(word as *const AtomicU32);
            mb_sys_futex_wake(addr as *const u32, most, &mut count as *mut u32)
        };
        if rc != 0 { Err(Errno::from_raw(rc)) } else { Ok(count) }
    }

    // The bootstrap bridge exposes neither perf groups nor complete rusage
    // snapshots. Report unavailable readings, as on macOS, never zero counts.
    pub struct PerfCounters {
        pub instructions: OwnedFd,
        pub cycles: OwnedFd,
    }

    pub fn perf_counters_open() -> Result<PerfCounters, Errno> {
        Err(Errno::NoSys)
    }

    pub fn perf_counters_read(_leader: Fd) -> Result<(u64, u64), Errno> {
        Err(Errno::NoSys)
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Who {
        Process,
        Thread,
    }

    #[derive(Clone, Copy, Debug)]
    #[repr(C)]
    pub struct Rusage {
        pub user: [i64; 2],
        pub system: [i64; 2],
        pub max_rss_kb: i64,
        pub rest: [i64; 13],
    }

    pub fn getrusage(_who: Who) -> Result<Rusage, Errno> {
        Err(Errno::NoSys)
    }
}
