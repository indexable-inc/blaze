//! C-library GOT/PLT interposition forwarding targets.
//!
//! Guest code placed by `blaze-launch-rt` is compiled against the platform C library's ABI
//! (`glibc` on Linux, `libSystem` on macOS). When `run_mode::bin_remap`, `run_mode::bind`,
//! `observe`, or Linux `signals` interposes a C symbol to remap paths, observe I/O/clocks/allocs,
//! or intercept `SIGSEGV`/`SIGBUS`, the interposed wrapper must forward directly to the host C
//! library's symbol with the exact C ABI and `errno` semantics.
//!
//! Real OS/POSIX/pthread/dl/clock/errno/signal calls belong in `blaze-sys` — this module holds
//! **only** the C-library interposition forwarding declarations and opaque pointer-only C structs
//! that those wrappers forward to.

#![allow(
    non_camel_case_types,
    reason = "C-library ABI type names matching POSIX/glibc/libSystem headers"
)]

use core::ffi::{c_char, c_int, c_void};
#[cfg(target_os = "linux")]
use core::ffi::{c_uint, c_ulong};

use blaze_sys::Timespec;
use blaze_sys::posix::net::sockaddr;
use blaze_sys::posix::proc::stat;
#[cfg(target_os = "linux")]
use blaze_sys::posix::types::sighandler_t;
use blaze_sys::posix::types::{clockid_t, mode_t, pid_t, socklen_t};

// ---- Opaque pointer-only C structs (forwarded as raw pointers by interposition shims) ----

/// Opaque C `FILE` (`stdio.h`): only passed through as `*mut FILE` by `fopen`/`popen` shims.
#[repr(C)]
pub struct FILE {
    _private: [u8; 0],
}

/// Opaque C `DIR` (`dirent.h`): only passed through as `*mut DIR` by `opendir`/`readdir`/`closedir` shims.
#[repr(C)]
pub struct DIR {
    _private: [u8; 0],
}

/// Opaque C `struct dirent` (`dirent.h`): only passed through as `*mut dirent` by `readdir` shims.
#[repr(C)]
pub struct dirent {
    _private: [u8; 0],
}

/// Opaque Linux `struct stat64` (`sys/stat.h`): only passed through as `*mut stat64` by `stat64`/`lstat64`/`fstatat64` shims.
#[cfg(target_os = "linux")]
#[repr(C)]
pub struct stat64 {
    _private: [u8; 0],
}

/// Opaque Linux `struct statx` (`linux/stat.h`): only passed through as `*mut statx` by `statx` shims.
#[cfg(target_os = "linux")]
#[repr(C)]
pub struct statx {
    _private: [u8; 0],
}

/// Opaque Linux `posix_spawn_file_actions_t` (`spawn.h`): only passed through as a pointer by `posix_spawn*` shims.
#[cfg(target_os = "linux")]
#[repr(C)]
pub struct posix_spawn_file_actions_t {
    _private: [u8; 0],
}

/// Opaque Linux `posix_spawnattr_t` (`spawn.h`): only passed through as a pointer by `posix_spawn*` shims.
#[cfg(target_os = "linux")]
#[repr(C)]
pub struct posix_spawnattr_t {
    _private: [u8; 0],
}

#[cfg(target_os = "macos")]
pub use blaze_sys::posix::proc::{posix_spawn_file_actions_t, posix_spawnattr_t};

// ---- Linux glibc `sigset_t` and `struct sigaction` ABI ----
//
// `blaze_sys::posix::signal::{sigset_t, sigaction}` use the Linux kernel's 8-byte `SigSet` and
// 32-byte `SigAction` (because `blaze-sys` makes raw `rt_sigaction` syscalls). Guest code
// calling C `sigaction(2)` passes glibc's 128-byte `sigset_t` and 152-byte `struct sigaction`
// (`sysdeps/unix/sysv/linux/bits/sigaction.h`, identical on Linux x86_64 and aarch64).

/// glibc's 1024-bit `sigset_t` (`bits/types/__sigset_t.h`): 16 `unsigned long` words (128 bytes).
#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
#[repr(C)]
pub struct LibcSigset {
    __val: [c_ulong; 16],
}

/// glibc's `struct sigaction` (`bits/sigaction.h`, Linux x86_64 and aarch64):
/// `sa_sigaction` (offset 0), `sa_mask` (offset 8, 128 bytes), `sa_flags` (offset 136, 4 bytes +
/// 4 pad), `sa_restorer` (offset 144, 8 bytes); total 152 bytes, align 8.
#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
#[repr(C)]
pub struct LibcSigaction {
    pub sa_sigaction: sighandler_t,
    pub sa_mask: LibcSigset,
    pub sa_flags: c_int,
    pub sa_restorer: Option<unsafe extern "C" fn()>,
}

#[cfg(target_os = "linux")]
const _: () = {
    assert!(core::mem::size_of::<LibcSigset>() == 128);
    assert!(core::mem::align_of::<LibcSigset>() == 8);
    assert!(core::mem::size_of::<LibcSigaction>() == 152);
    assert!(core::mem::align_of::<LibcSigaction>() == 8);
    assert!(core::mem::offset_of!(LibcSigaction, sa_sigaction) == 0);
    assert!(core::mem::offset_of!(LibcSigaction, sa_mask) == 8);
    assert!(core::mem::offset_of!(LibcSigaction, sa_flags) == 136);
    assert!(core::mem::offset_of!(LibcSigaction, sa_restorer) == 144);
};

// ---- C-library GOT/PLT forwarding targets ----

// SAFETY: These declarations bind the host libc ABI. Callers must supply the
// target's struct layouts, valid buffers and C strings, and the promoted mode
// argument when open flags require it. Registered callbacks must remain callable
// with their associated context for the full registration and all in-flight calls.
unsafe extern "C" {
    // -- Heap allocators (`bind.rs` traced allocators, `bin_remap.rs` `MallocBuf`) --
    pub fn malloc(size: usize) -> *mut c_void;
    pub fn calloc(nmemb: usize, size: usize) -> *mut c_void;
    pub fn realloc(ptr: *mut c_void, size: usize) -> *mut c_void;
    pub fn free(ptr: *mut c_void);
    pub fn posix_memalign(memptr: *mut *mut c_void, alignment: usize, size: usize) -> c_int;

    // -- Raw POSIX I/O, filesystem, net, and clock forwarding (exact C ABI + `errno`) --
    pub fn open(path: *const c_char, oflag: c_int, ...) -> c_int;
    pub fn openat(dirfd: c_int, path: *const c_char, oflag: c_int, ...) -> c_int;
    pub fn read(fd: c_int, buf: *mut c_void, count: usize) -> isize;
    pub fn write(fd: c_int, buf: *const c_void, count: usize) -> isize;
    pub fn close(fd: c_int) -> c_int;
    pub fn connect(fd: c_int, addr: *const sockaddr, len: socklen_t) -> c_int;
    // Note: on macOS arm64 (the only Darwin arch `blaze-launch-rt` builds on), `stat`, `lstat`,
    // `fstatat`, `opendir`, and `readdir` use 64-bit inodes under their plain symbol names (no
    // `$INODE64` suffix). Only `realpath` uses `$DARWIN_EXTSN`.
    pub fn stat(path: *const c_char, buf: *mut stat) -> c_int;
    pub fn lstat(path: *const c_char, buf: *mut stat) -> c_int;
    pub fn fstatat(dirfd: c_int, path: *const c_char, buf: *mut stat, flags: c_int) -> c_int;
    pub fn access(path: *const c_char, amode: c_int) -> c_int;
    pub fn faccessat(dirfd: c_int, path: *const c_char, amode: c_int, flags: c_int) -> c_int;
    pub fn readlink(path: *const c_char, buf: *mut c_char, bufsiz: usize) -> isize;
    pub fn readlinkat(dirfd: c_int, path: *const c_char, buf: *mut c_char, bufsiz: usize) -> isize;
    #[cfg_attr(target_os = "macos", link_name = "realpath$DARWIN_EXTSN")]
    pub fn realpath(path: *const c_char, resolved: *mut c_char) -> *mut c_char;
    pub fn chdir(path: *const c_char) -> c_int;
    pub fn getcwd(buf: *mut c_char, size: usize) -> *mut c_char;
    pub fn clock_gettime(clk_id: clockid_t, tp: *mut Timespec) -> c_int;

    // -- Stdio & directory streams (`bin_remap.rs`, `observe.rs`) --
    pub fn fopen(path: *const c_char, mode: *const c_char) -> *mut FILE;
    pub fn popen(cmd: *const c_char, mode: *const c_char) -> *mut FILE;
    pub fn system(cmd: *const c_char) -> c_int;
    pub fn opendir(name: *const c_char) -> *mut DIR;
    pub fn readdir(dirp: *mut DIR) -> *mut dirent;
    pub fn closedir(dirp: *mut DIR) -> c_int;

    // -- Process exec & spawn (`bin_remap.rs`) --
    pub fn execve(path: *const c_char, argv: *const *const c_char, envp: *const *const c_char) -> c_int;
    pub fn execv(path: *const c_char, argv: *const *const c_char) -> c_int;
    pub fn execvp(file: *const c_char, argv: *const *const c_char) -> c_int;
    #[cfg(target_os = "linux")]
    pub fn execvpe(file: *const c_char, argv: *const *const c_char, envp: *const *const c_char) -> c_int;
    #[cfg(target_os = "macos")]
    #[allow(non_snake_case, reason = "matches Darwin libSystem symbol name `execvP`")]
    pub fn execvP(file: *const c_char, search_path: *const c_char, argv: *const *const c_char) -> c_int;
    pub fn posix_spawn(
        pid: *mut pid_t,
        path: *const c_char,
        file_actions: *const posix_spawn_file_actions_t,
        attrp: *const posix_spawnattr_t,
        argv: *const *mut c_char,
        envp: *const *mut c_char,
    ) -> c_int;
    pub fn posix_spawnp(
        pid: *mut pid_t,
        file: *const c_char,
        file_actions: *const posix_spawn_file_actions_t,
        attrp: *const posix_spawnattr_t,
        argv: *const *mut c_char,
        envp: *const *mut c_char,
    ) -> c_int;
    pub fn posix_spawn_file_actions_addopen(
        file_actions: *mut posix_spawn_file_actions_t,
        fildes: c_int,
        path: *const c_char,
        oflag: c_int,
        mode: mode_t,
    ) -> c_int;
    #[cfg(target_os = "macos")]
    pub fn posix_spawn_file_actions_addchdir_np(
        file_actions: *mut posix_spawn_file_actions_t,
        path: *const c_char,
    ) -> c_int;

    // -- Linux glibc 64-bit stat & signal interposition targets --
    #[cfg(target_os = "linux")]
    pub fn stat64(path: *const c_char, buf: *mut stat64) -> c_int;
    #[cfg(target_os = "linux")]
    pub fn lstat64(path: *const c_char, buf: *mut stat64) -> c_int;
    #[cfg(target_os = "linux")]
    pub fn fstatat64(dirfd: c_int, path: *const c_char, buf: *mut stat64, flags: c_int) -> c_int;
    #[cfg(target_os = "linux")]
    pub fn statx(
        dirfd: c_int,
        pathname: *const c_char,
        flags: c_int,
        mask: c_uint,
        statxbuf: *mut statx,
    ) -> c_int;
    #[cfg(target_os = "linux")]
    pub fn sigaction(signum: c_int, act: *const LibcSigaction, oldact: *mut LibcSigaction) -> c_int;
    #[cfg(target_os = "linux")]
    pub fn signal(signum: c_int, handler: sighandler_t) -> sighandler_t;
    #[cfg(target_os = "linux")]
    pub(crate) fn __cxa_atexit(
        func: Option<unsafe extern "C" fn(*mut c_void)>,
        arg: *mut c_void,
        dso_handle: *mut c_void,
    ) -> c_int;
}
