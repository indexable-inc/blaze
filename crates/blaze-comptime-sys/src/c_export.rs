//! OPT-IN STATIC C-ABI EXPORT (feature `export-c-abi`): linked ONLY into `VerifiedSafe` native
//! `build.rs` and proc-macro binaries compiled by Blaze (never in default features or normal
//! `blaze` builds).
//!
//! Exports `#[unsafe(no_mangle)]` (and `#[unsafe(export_name = ...)]` for Darwin `$DARWIN_EXTSN`
//! symbols) C-ABI shims covering every `Local`, `Asks`, `Refused`, and `OwnChecked` row in
//! [`crate::NAMES`] for the active host OS, delegating each call to [`crate::child`].
//!
//! Two host transports are supported:
//! - Out-of-process (`build.rs` executables): [`__blaze_comptime_early_init`] installs the child
//!   layer over inherited descriptor [`HOST_FD`] (4) via [`Pipe`], matching
//!   `crates/blaze-launcher/src/comptime.rs`.
//! - In-process (`VerifiedSafe` proc-macro dylibs): [`install_inproc_callback`] (and its C-ABI
//!   entry [`__blaze_comptime_install_inproc`]) installs the child layer over a synchronous host
//!   frame callback [`InprocFrameFn`].
//!
//! Every raw host OS call inside [`raw_os`] avoids our own `#[unsafe(no_mangle)]` symbols so the
//! transport and `Real` hooks never recurse into the layer:
//! - macOS: libSystem's non-overridden entry points (`read$NOCANCEL`, `write$NOCANCEL`,
//!   `poll$NOCANCEL`, `fcntl$NOCANCEL`, `clock_gettime_nsec_np`, `_Exit`, `getpagesize`,
//!   `__error`, `mach_vm_allocate`, `mach_vm_protect`, `mach_vm_deallocate`).
//! - Linux: direct raw kernel syscalls (`svc 0` on aarch64, `syscall` on x86-64) plus
//!   `__errno_location` (`How::Own`) and `getpagesize`.

#![expect(
    unsafe_code,
    reason = "static C-ABI shims, raw OS pipe transport, and C allocator bridge for VerifiedSafe comptime children"
)]

use core::alloc::{AllocError, Allocator, Layout};
use core::ffi::{c_char, c_int, c_long, c_uint, c_void};
use core::ptr::NonNull;
use core::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

use blaze_comptime::wire::split_frame;
use blaze_comptime::{Nanos, WireLimits};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap::Vec};

use crate::child::{self, ChildFault, InstallError, Real, Transport, TransportError, TransportSlot};
use crate::errno::Os;
use crate::sys::{Limits, consts};

pub use crate::{
    EXPORTED_C_NAMES, EXPORTED_C_NAMES_LINUX, EXPORTED_C_NAMES_MAC, UNEXPORTED_NON_OWN_NAMES,
    UNEXPORTED_NON_OWN_NAMES_LINUX, UNEXPORTED_NON_OWN_NAMES_MAC, exported_c_names, is_exported_c_name,
};

/// Active host OS for this compiled binary.
pub const HOST_OS: Os = if cfg!(target_os = "macos") { Os::Mac } else { Os::Linux };

/// Inherited compile-time host protocol pipe descriptor (matches `blaze-launcher/src/comptime.rs`).
pub const HOST_FD: c_int = 4;

/// Bounded wait for one host reply frame on [`HOST_FD`] (Rule 18; matches `comptime.rs`).
const ANSWER_WITHIN_NS: u64 = 120 * 1_000_000_000;

/// Bytes read per raw `read` off [`HOST_FD`].
const CHUNK: usize = 16 << 10;

/// Exit status when the compile-time child stops due to a layer fault or failed init.
const STOPPED_EXIT_CODE: c_int = 125;

/// `EINTR` on both macOS and Linux.
const EINTR: c_int = 4;

/// `ETIMEDOUT` on the active host OS.
const ETIMEDOUT: c_int = if cfg!(target_os = "macos") { 60 } else { 110 };

// ---- no_std C-library allocator (`How::Own` symbols only) ----------------------------------

unsafe extern "C" {
    #[link_name = "posix_memalign"]
    fn libc_posix_memalign(memptr: *mut *mut c_void, alignment: usize, size: usize) -> c_int;
    #[link_name = "free"]
    fn libc_free(ptr: *mut c_void);
}

/// `#![no_std]` allocator backed by the process's own `posix_memalign`/`free` (`How::Own`, never
/// exported by this module) so the layer's internal state lives in a named `Alloc<'static>`.
struct LibcAlloc;

// SAFETY: `posix_memalign` and `free` uphold the `Allocator` contract for arbitrary layouts.
unsafe impl Allocator for LibcAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            let ptr = NonNull::new(core::ptr::without_provenance_mut(layout.align())).ok_or(AllocError)?;
            return Ok(NonNull::slice_from_raw_parts(ptr, 0));
        }
        let align = layout.align().max(core::mem::size_of::<*mut c_void>());
        let mut raw: *mut c_void = core::ptr::null_mut();
        // SAFETY: `raw` is a valid out-pointer; `align` is a power of two >= `sizeof(void *)`.
        let rc = unsafe { libc_posix_memalign(&mut raw, align, layout.size()) };
        if rc != 0 {
            return Err(AllocError);
        }
        let ptr = NonNull::new(raw.cast::<u8>()).ok_or(AllocError)?;
        Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() != 0 {
            // SAFETY: caller guarantees `ptr` came from `allocate` with `layout` and is live.
            unsafe { libc_free(ptr.as_ptr().cast()) };
        }
    }
}

static LAYER_ALLOC: Erased<LibcAlloc> = Erased::new(LibcAlloc);

fn layer_alloc() -> Alloc<'static> {
    LAYER_ALLOC.handle()
}

// ---- recursion-free raw host OS calls ------------------------------------------------------

#[cfg(target_os = "macos")]
mod raw_os {
    use core::ffi::{c_char, c_int, c_uint, c_void};

    use crate::child::Real;
    use crate::errno::{Errno, Os};
    use crate::sys::{PROT_READ, PROT_WRITE};

    const POLLIN: i16 = 0x0001;
    const F_GETFD: c_int = 1;
    const CLOCK_MONOTONIC: c_int = 6;
    const KERN_SUCCESS: c_int = 0;
    const VM_FLAGS_ANYWHERE: c_int = 1;
    const RTLD_DEFAULT: *mut c_void = (-2isize) as *mut c_void;

    #[repr(C)]
    struct RawPollFd {
        fd: c_int,
        events: i16,
        revents: i16,
    }

    unsafe extern "C" {
        fn __error() -> *mut c_int;
        #[link_name = "read$NOCANCEL"]
        fn raw_read(fd: c_int, buf: *mut c_void, count: usize) -> isize;
        #[link_name = "write$NOCANCEL"]
        fn raw_write(fd: c_int, buf: *const c_void, count: usize) -> isize;
        #[link_name = "poll$NOCANCEL"]
        fn raw_poll(fds: *mut RawPollFd, nfds: c_uint, timeout: c_int) -> c_int;
        #[link_name = "fcntl$NOCANCEL"]
        fn raw_fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
        fn clock_gettime_nsec_np(clock_id: c_int) -> u64;
        fn _Exit(status: c_int) -> !;
        fn getpagesize() -> c_int;
        static mach_task_self_: c_uint;
        fn mach_vm_allocate(target: c_uint, address: *mut u64, size: u64, flags: c_int) -> c_int;
        fn mach_vm_protect(target: c_uint, address: u64, size: u64, set_maximum: c_int, new_prot: c_int) -> c_int;
        fn mach_vm_deallocate(target: c_uint, address: u64, size: u64) -> c_int;
    }

    fn last_errno() -> c_int {
        // SAFETY: `__error` is libSystem's thread-local errno pointer (`How::Own`).
        let cell = unsafe { __error() };
        // SAFETY: `__error` always returns a valid pointer to the current thread's `errno`.
        unsafe { *cell }
    }

    fn set_errno(code: c_int) {
        // SAFETY: `__error` is libSystem's thread-local errno pointer (`How::Own`).
        let cell = unsafe { __error() };
        // SAFETY: `__error` always returns a valid writable pointer to the current thread's `errno`.
        unsafe { *cell = code };
    }

    pub(super) fn fd_is_open(fd: c_int) -> bool {
        // SAFETY: `fcntl$NOCANCEL(fd, F_GETFD)` queries descriptor validity without side effects.
        unsafe { raw_fcntl(fd, F_GETFD) >= 0 }
    }

    pub(super) fn read(fd: c_int, buf: &mut [u8]) -> Result<usize, c_int> {
        // SAFETY: `buf` is valid for `buf.len()` writable bytes; `read$NOCANCEL` bypasses our `read`.
        let n = unsafe { raw_read(fd, buf.as_mut_ptr().cast(), buf.len()) };
        if n < 0 { Err(last_errno()) } else { Ok(n as usize) }
    }

    pub(super) fn write(fd: c_int, buf: &[u8]) -> Result<usize, c_int> {
        // SAFETY: `buf` is valid for `buf.len()` readable bytes; `write$NOCANCEL` bypasses our `write`.
        let n = unsafe { raw_write(fd, buf.as_ptr().cast(), buf.len()) };
        if n < 0 { Err(last_errno()) } else { Ok(n as usize) }
    }

    pub(super) fn poll_in(fd: c_int, timeout_ns: u64) -> Result<c_int, c_int> {
        let mut pfd = RawPollFd { fd, events: POLLIN, revents: 0 };
        let timeout_ms = timeout_ns.div_ceil(1_000_000).min(c_int::MAX as u64) as c_int;
        // SAFETY: `pfd` is a valid 1-element `struct pollfd`; `poll$NOCANCEL` bypasses our `poll`.
        let rc = unsafe { raw_poll(&mut pfd, 1, timeout_ms) };
        if rc < 0 { Err(last_errno()) } else { Ok(rc) }
    }

    pub(super) fn mono_ns() -> Result<u64, c_int> {
        set_errno(0);
        // SAFETY: `CLOCK_MONOTONIC` (6) is a valid macOS clock id for `clock_gettime_nsec_np`.
        let ns = unsafe { clock_gettime_nsec_np(CLOCK_MONOTONIC) };
        if ns == 0 {
            let err = last_errno();
            if err != 0 {
                return Err(err);
            }
        }
        Ok(ns)
    }

    pub(super) fn exit_now(code: c_int) -> ! {
        // SAFETY: `_Exit` terminates the process immediately without running atexit handlers or our `_exit`.
        unsafe { _Exit(code) }
    }

    pub(super) fn page_size() -> u64 {
        // SAFETY: `getpagesize` is a pure libSystem query returning the host page size in bytes.
        let p = unsafe { getpagesize() };
        if p > 0 { p as u64 } else { 16384 }
    }

    unsafe extern "C" fn real_mmap(
        _addr: *mut c_void,
        len: usize,
        prot: c_int,
        _flags: c_int,
        _fd: c_int,
        _off: i64,
    ) -> *mut c_void {
        if len == 0 {
            set_errno(Errno::Inval.code(Os::Mac));
            return usize::MAX as *mut c_void;
        }
        // SAFETY: `mach_task_self_` is libSystem's immutable process-lifetime task port global.
        let task = unsafe { mach_task_self_ };
        let mut address: u64 = 0;
        let size = len as u64;
        // SAFETY: `child::c_mmap` already verified `MAP_PRIVATE | MAP_ANON` without `MAP_FIXED` or
        // `PROT_EXEC`; `VM_FLAGS_ANYWHERE` allocates fresh anonymous private memory freed by `munmap`.
        let kr = unsafe { mach_vm_allocate(task, &mut address, size, VM_FLAGS_ANYWHERE) };
        if kr != KERN_SUCCESS {
            set_errno(Errno::NoMem.code(Os::Mac));
            return usize::MAX as *mut c_void;
        }
        if prot != (PROT_READ | PROT_WRITE) {
            // SAFETY: `[address, address + size)` was freshly allocated by `mach_vm_allocate`.
            let pkr = unsafe { mach_vm_protect(task, address, size, 0, prot) };
            if pkr != KERN_SUCCESS {
                // SAFETY: reclaim the fresh allocation before reporting failure.
                let _ = unsafe { mach_vm_deallocate(task, address, size) };
                set_errno(Errno::Acces.code(Os::Mac));
                return usize::MAX as *mut c_void;
            }
        }
        core::ptr::with_exposed_provenance_mut(address as usize)
    }

    unsafe extern "C" fn real_mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int {
        // SAFETY: `mach_task_self_` is libSystem's immutable process-lifetime task port global.
        let task = unsafe { mach_task_self_ };
        // SAFETY: caller upholds POSIX `mprotect`; `child::c_mprotect` already rejected `PROT_EXEC`.
        let kr = unsafe { mach_vm_protect(task, addr as usize as u64, len as u64, 0, prot) };
        if kr == KERN_SUCCESS {
            0
        } else {
            set_errno(Errno::Acces.code(Os::Mac));
            -1
        }
    }

    /// Weak `dlsym` lookup for `How::Own` symbols when `dlsym` itself is statically overridden:
    /// returns `NULL` (symbol not dynamically loaded) rather than recursing into our `dlsym`.
    unsafe extern "C" fn noop_dlsym(_handle: *mut c_void, _name: *const c_char) -> *mut c_void {
        core::ptr::null_mut()
    }

    pub(super) fn host_real() -> Real {
        Real {
            errno: __error,
            mmap: real_mmap,
            mprotect: real_mprotect,
            dlsym: noop_dlsym,
            default_handle: RTLD_DEFAULT,
        }
    }
}

#[cfg(target_os = "linux")]
mod raw_os {
    use core::arch::asm;
    use core::ffi::{c_char, c_int, c_void};

    use crate::child::Real;

    const LAST_OK: usize = usize::MAX - 4095;
    const POLLIN: i16 = 0x0001;
    const F_GETFD: usize = 1;
    const CLOCK_MONOTONIC: usize = 1;

    #[cfg(target_arch = "aarch64")]
    const SYS_FCNTL: usize = 25;
    #[cfg(target_arch = "aarch64")]
    const SYS_READ: usize = 63;
    #[cfg(target_arch = "aarch64")]
    const SYS_WRITE: usize = 64;
    #[cfg(target_arch = "aarch64")]
    const SYS_PPOLL: usize = 73;
    #[cfg(target_arch = "aarch64")]
    const SYS_EXIT_GROUP: usize = 94;
    #[cfg(target_arch = "aarch64")]
    const SYS_CLOCK_GETTIME: usize = 113;
    #[cfg(target_arch = "aarch64")]
    const SYS_MMAP: usize = 222;
    #[cfg(target_arch = "aarch64")]
    const SYS_MPROTECT: usize = 226;

    #[cfg(target_arch = "x86_64")]
    const SYS_READ: usize = 0;
    #[cfg(target_arch = "x86_64")]
    const SYS_WRITE: usize = 1;
    #[cfg(target_arch = "x86_64")]
    const SYS_MMAP: usize = 9;
    #[cfg(target_arch = "x86_64")]
    const SYS_MPROTECT: usize = 10;
    #[cfg(target_arch = "x86_64")]
    const SYS_FCNTL: usize = 72;
    #[cfg(target_arch = "x86_64")]
    const SYS_CLOCK_GETTIME: usize = 228;
    #[cfg(target_arch = "x86_64")]
    const SYS_EXIT_GROUP: usize = 231;
    #[cfg(target_arch = "x86_64")]
    const SYS_PPOLL: usize = 271;

    #[repr(C)]
    struct RawPollFd {
        fd: c_int,
        events: i16,
        revents: i16,
    }

    #[repr(C)]
    struct RawTimespec {
        sec: i64,
        nsec: i64,
    }

    unsafe extern "C" {
        fn __errno_location() -> *mut c_int;
        fn getpagesize() -> c_int;
    }

    fn set_errno(code: c_int) {
        // SAFETY: `__errno_location` is glibc/musl's thread-local errno pointer (`How::Own`).
        let cell = unsafe { __errno_location() };
        // SAFETY: `__errno_location` returns a valid writable pointer to the current thread's `errno`.
        unsafe { *cell = code };
    }

    fn check(ret: usize) -> Result<usize, c_int> {
        if ret > LAST_OK { Err(ret.wrapping_neg() as c_int) } else { Ok(ret) }
    }

    #[cfg(target_arch = "aarch64")]
    unsafe fn syscall1(nr: usize, a0: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux aarch64 syscall ABI (`svc 0`, number in `x8`, arg in `x0`, result in `x0`).
        unsafe { asm!("svc 0", in("x8") nr, inlateout("x0") a0 => ret, options(nostack)) };
        ret
    }

    #[cfg(target_arch = "aarch64")]
    unsafe fn syscall2(nr: usize, a0: usize, a1: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux aarch64 syscall ABI (`svc 0`, number in `x8`, args in `x0..=x1`).
        unsafe { asm!("svc 0", in("x8") nr, inlateout("x0") a0 => ret, in("x1") a1, options(nostack)) };
        ret
    }

    #[cfg(target_arch = "aarch64")]
    unsafe fn syscall3(nr: usize, a0: usize, a1: usize, a2: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux aarch64 syscall ABI (`svc 0`, number in `x8`, args in `x0..=x2`).
        unsafe { asm!("svc 0", in("x8") nr, inlateout("x0") a0 => ret, in("x1") a1, in("x2") a2, options(nostack)) };
        ret
    }

    #[cfg(target_arch = "aarch64")]
    unsafe fn syscall5(nr: usize, a0: usize, a1: usize, a2: usize, a3: usize, a4: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux aarch64 syscall ABI (`svc 0`, number in `x8`, args in `x0..=x4`).
        unsafe {
            asm!(
                "svc 0",
                in("x8") nr,
                inlateout("x0") a0 => ret,
                in("x1") a1,
                in("x2") a2,
                in("x3") a3,
                in("x4") a4,
                options(nostack),
            )
        };
        ret
    }

    #[cfg(target_arch = "aarch64")]
    unsafe fn syscall6(nr: usize, a0: usize, a1: usize, a2: usize, a3: usize, a4: usize, a5: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux aarch64 syscall ABI (`svc 0`, number in `x8`, args in `x0..=x5`).
        unsafe {
            asm!(
                "svc 0",
                in("x8") nr,
                inlateout("x0") a0 => ret,
                in("x1") a1,
                in("x2") a2,
                in("x3") a3,
                in("x4") a4,
                in("x5") a5,
                options(nostack),
            )
        };
        ret
    }

    #[cfg(target_arch = "x86_64")]
    unsafe fn syscall1(nr: usize, a0: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux x86-64 syscall ABI (`syscall`, number in `rax`, arg in `rdi`).
        unsafe {
            asm!(
                "syscall",
                inlateout("rax") nr => ret,
                in("rdi") a0,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack, preserves_flags),
            )
        };
        ret
    }

    #[cfg(target_arch = "x86_64")]
    unsafe fn syscall2(nr: usize, a0: usize, a1: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux x86-64 syscall ABI (`syscall`, number in `rax`, args in `rdi`, `rsi`).
        unsafe {
            asm!(
                "syscall",
                inlateout("rax") nr => ret,
                in("rdi") a0,
                in("rsi") a1,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack, preserves_flags),
            )
        };
        ret
    }

    #[cfg(target_arch = "x86_64")]
    unsafe fn syscall3(nr: usize, a0: usize, a1: usize, a2: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux x86-64 syscall ABI (`syscall`, number in `rax`, args in `rdi`, `rsi`, `rdx`).
        unsafe {
            asm!(
                "syscall",
                inlateout("rax") nr => ret,
                in("rdi") a0,
                in("rsi") a1,
                in("rdx") a2,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack, preserves_flags),
            )
        };
        ret
    }

    #[cfg(target_arch = "x86_64")]
    unsafe fn syscall5(nr: usize, a0: usize, a1: usize, a2: usize, a3: usize, a4: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux x86-64 syscall ABI (`syscall`, args in `rdi`, `rsi`, `rdx`, `r10`, `r8`).
        unsafe {
            asm!(
                "syscall",
                inlateout("rax") nr => ret,
                in("rdi") a0,
                in("rsi") a1,
                in("rdx") a2,
                in("r10") a3,
                in("r8") a4,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack, preserves_flags),
            )
        };
        ret
    }

    #[cfg(target_arch = "x86_64")]
    unsafe fn syscall6(nr: usize, a0: usize, a1: usize, a2: usize, a3: usize, a4: usize, a5: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux x86-64 syscall ABI (`syscall`, args in `rdi`, `rsi`, `rdx`, `r10`, `r8`, `r9`).
        unsafe {
            asm!(
                "syscall",
                inlateout("rax") nr => ret,
                in("rdi") a0,
                in("rsi") a1,
                in("rdx") a2,
                in("r10") a3,
                in("r8") a4,
                in("r9") a5,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack, preserves_flags),
            )
        };
        ret
    }

    pub(super) fn fd_is_open(fd: c_int) -> bool {
        // SAFETY: `SYS_fcntl(fd, F_GETFD, 0)` queries descriptor flags with no side effects.
        let ret = unsafe { syscall3(SYS_FCNTL, fd as usize, F_GETFD, 0) };
        check(ret).is_ok()
    }

    pub(super) fn read(fd: c_int, buf: &mut [u8]) -> Result<usize, c_int> {
        // SAFETY: `buf` is valid for `buf.len()` writable bytes.
        let ret = unsafe { syscall3(SYS_READ, fd as usize, buf.as_mut_ptr() as usize, buf.len()) };
        check(ret)
    }

    pub(super) fn write(fd: c_int, buf: &[u8]) -> Result<usize, c_int> {
        // SAFETY: `buf` is valid for `buf.len()` readable bytes.
        let ret = unsafe { syscall3(SYS_WRITE, fd as usize, buf.as_ptr() as usize, buf.len()) };
        check(ret)
    }

    pub(super) fn poll_in(fd: c_int, timeout_ns: u64) -> Result<c_int, c_int> {
        let mut pfd = RawPollFd { fd, events: POLLIN, revents: 0 };
        let ts = RawTimespec {
            sec: (timeout_ns / 1_000_000_000) as i64,
            nsec: (timeout_ns % 1_000_000_000) as i64,
        };
        // SAFETY: `pfd` is a valid 1-element `pollfd` and `ts` is a valid `timespec`; null sigmask.
        let ret = unsafe {
            syscall5(
                SYS_PPOLL,
                (&mut pfd as *mut RawPollFd) as usize,
                1,
                (&ts as *const RawTimespec) as usize,
                0,
                8,
            )
        };
        check(ret).map(|n| n as c_int)
    }

    pub(super) fn mono_ns() -> Result<u64, c_int> {
        let mut ts = RawTimespec { sec: 0, nsec: 0 };
        // SAFETY: `ts` is a valid writable `timespec` for `CLOCK_MONOTONIC`.
        let ret = unsafe { syscall2(SYS_CLOCK_GETTIME, CLOCK_MONOTONIC, (&mut ts as *mut RawTimespec) as usize) };
        check(ret)?;
        Ok((ts.sec.max(0) as u64).saturating_mul(1_000_000_000).saturating_add(ts.nsec.max(0) as u64))
    }

    pub(super) fn exit_now(code: c_int) -> ! {
        loop {
            // SAFETY: `SYS_exit_group` terminates all threads in the process.
            let _ = unsafe { syscall1(SYS_EXIT_GROUP, code as usize) };
        }
    }

    pub(super) fn page_size() -> u64 {
        // SAFETY: `getpagesize` is a pure libc query not overridden by this module.
        let p = unsafe { getpagesize() };
        if p > 0 { p as u64 } else { 4096 }
    }

    unsafe extern "C" fn real_mmap(
        addr: *mut c_void,
        len: usize,
        prot: c_int,
        flags: c_int,
        fd: c_int,
        off: i64,
    ) -> *mut c_void {
        // SAFETY: `child::c_mmap` already validated anonymous private non-exec arguments.
        let ret = unsafe { syscall6(SYS_MMAP, addr as usize, len, prot as usize, flags as usize, fd as usize, off as usize) };
        match check(ret) {
            Ok(ptr) => core::ptr::with_exposed_provenance_mut(ptr),
            Err(errno) => {
                set_errno(errno);
                usize::MAX as *mut c_void
            }
        }
    }

    unsafe extern "C" fn real_mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int {
        // SAFETY: caller upholds POSIX `mprotect`; `child::c_mprotect` already rejected `PROT_EXEC`.
        let ret = unsafe { syscall3(SYS_MPROTECT, addr as usize, len, prot as usize) };
        match check(ret) {
            Ok(_) => 0,
            Err(errno) => {
                set_errno(errno);
                -1
            }
        }
    }

    unsafe extern "C" fn noop_dlsym(_handle: *mut c_void, _name: *const c_char) -> *mut c_void {
        core::ptr::null_mut()
    }

    pub(super) fn host_real() -> Real {
        Real {
            errno: __errno_location,
            mmap: real_mmap,
            mprotect: real_mprotect,
            dlsym: noop_dlsym,
            default_handle: core::ptr::null_mut(),
        }
    }
}

struct StackBuf {
    buf: [u8; 256],
    len: usize,
}

impl StackBuf {
    const fn new() -> Self {
        Self { buf: [0; 256], len: 0 }
    }

    fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.len]
    }

    fn push_fmt(&mut self, args: core::fmt::Arguments<'_>) {
        // `StackBuf::write_str` is infallible (truncates at buffer capacity), so `Err` is impossible.
        if core::fmt::Write::write_fmt(self, args).is_err() {}
    }
}

impl core::fmt::Write for StackBuf {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let avail = self.buf.len().saturating_sub(self.len);
        let take = s.len().min(avail);
        self.buf[self.len..self.len + take].copy_from_slice(&s.as_bytes()[..take]);
        self.len += take;
        Ok(())
    }
}

fn write_stderr(mut bytes: &[u8]) {
    while !bytes.is_empty() {
        match raw_os::write(2, bytes) {
            Ok(0) => break,
            Ok(n) => bytes = &bytes[n..],
            Err(EINTR) => {}
            Err(_) => break,
        }
    }
}

// ---- FD 4 pipe transport (matches `blaze-launcher/src/comptime.rs`) ------------------------

/// Both transports consume a prefix at a time. Compact only after consuming at
/// least half the buffer so each copied byte is charged to a consumed byte.
struct Pending {
    bytes: LinearGuard<Vec<u8>, fn(Vec<u8>)>,
    start: usize,
}

fn release_bytes(bytes: Vec<u8>) {
    bytes.drop_with(layer_alloc());
}

impl Pending {
    fn new() -> Self {
        Self { bytes: LinearGuard::new(Vec::new(), release_bytes as fn(_)), start: 0 }
    }

    fn append(&mut self, bytes: &[u8]) using alloc: Alloc<'_> {
        self.bytes.extend_from_slice(bytes);
    }

    fn consume(&mut self, took: usize) {
        self.start += took;
        let remaining = self.bytes.len() - self.start;
        if remaining <= self.start {
            self.bytes.copy_within(self.start.., 0);
            self.bytes.truncate(remaining);
            self.start = 0;
        }
    }
}

pub(crate) struct Pipe {
    fd: c_int,
    pending: Pending,
    chunk: LinearGuard<Vec<u8>, fn(Vec<u8>)>,
}

impl Transport for Pipe {
    fn send(&mut self, frame: &[u8]) -> Result<(), TransportError> {
        let mut left = frame;
        while !left.is_empty() {
            match raw_os::write(self.fd, left) {
                Ok(0) => return Err(TransportError::Closed),
                Ok(wrote) => left = &left[wrote..],
                Err(EINTR) => {}
                Err(errno) => return Err(TransportError::Io { errno }),
            }
        }
        Ok(())
    }

    fn receive(&mut self, into: &mut Vec<u8>) -> Result<(), TransportError> using alloc: Alloc<'_> {
        into.clear();
        let deadline = raw_os::mono_ns().map_err(|errno| TransportError::Io { errno })? + ANSWER_WITHIN_NS;
        loop {
            match split_frame(&self.pending.bytes[self.pending.start..], WireLimits::SHIPPED) {
                Err(_) => return Err(TransportError::Frame),
                Ok(Some((body, took))) => {
                    into.extend_from_slice(body);
                    self.pending.consume(took);
                    return Ok(());
                }
                Ok(None) => {}
            }
            let now = raw_os::mono_ns().map_err(|errno| TransportError::Io { errno })?;
            let Some(left) = deadline.checked_sub(now).filter(|&l| l > 0) else {
                return Err(TransportError::Io { errno: ETIMEDOUT });
            };
            match raw_os::poll_in(self.fd, left) {
                Ok(0) | Err(EINTR) => continue,
                Ok(_) => {}
                Err(errno) => return Err(TransportError::Io { errno }),
            }
            match raw_os::read(self.fd, &mut self.chunk) {
                Ok(0) => return Err(TransportError::Closed),
                Ok(got) => with alloc = layer_alloc() { self.pending.append(&self.chunk[..got]); },
                Err(EINTR) => {}
                Err(errno) => return Err(TransportError::Io { errno }),
            }
        }
    }

    fn now(&mut self) -> Nanos {
        match raw_os::mono_ns() {
            Ok(ns) => Nanos(ns),
            Err(errno) => self.fault(ChildFault::Transport(TransportError::Io { errno })),
        }
    }

    fn end(&mut self, code: i32) -> ! {
        raw_os::exit_now(code)
    }

    fn fault(&mut self, fault: ChildFault) -> ! {
        let mut msg = StackBuf::new();
        msg.push_fmt(format_args!("blaze-comptime-sys: the compile-time program stopped: {fault:?}\n"));
        write_stderr(msg.as_bytes());
        raw_os::exit_now(STOPPED_EXIT_CODE)
    }
}

// ---- in-process callback transport (`VerifiedSafe` proc macros) ----------------------------

/// C-ABI frame exchange callback for an in-process `VerifiedSafe` proc-macro host.
///
/// Invoked synchronously whenever the child sends a length-prefixed `blaze-comptime` wire frame
/// (`req_ptr[..req_len]`). The host handles the request, writes a length-prefixed answer frame
/// into a host-owned buffer, stores its pointer and length in `*reply_ptr_out` and
/// `*reply_len_out`, and returns `0` on success (or `< 0` for closed / `> 0` for an OS errno).
/// The reply buffer only needs to stay valid until this callback returns: the transport copies it
/// immediately. For terminal `Exit` frames with no reply, the host sets `*reply_len_out = 0` and
/// returns `0`.
pub type InprocFrameFn = unsafe extern "C" fn(
    ctx: *mut u8,
    req_ptr: *const u8,
    req_len: usize,
    reply_ptr_out: *mut *const u8,
    reply_len_out: *mut usize,
) -> c_int;

struct InprocHook {
    cb: AtomicPtr<c_void>,
    ctx: AtomicPtr<u8>,
    installed: AtomicBool,
    ended: AtomicBool,
}

static INPROC_HOOK: InprocHook = InprocHook {
    cb: AtomicPtr::new(core::ptr::null_mut()),
    ctx: AtomicPtr::new(core::ptr::null_mut()),
    installed: AtomicBool::new(false),
    ended: AtomicBool::new(false),
};

pub(crate) struct InprocTransport {
    pending: Pending,
}

impl Transport for InprocTransport {
    fn send(&mut self, frame: &[u8]) -> Result<(), TransportError> {
        let cb_ptr = INPROC_HOOK.cb.load(Ordering::Acquire);
        let ctx = INPROC_HOOK.ctx.load(Ordering::Acquire);
        if cb_ptr.is_null() {
            return Err(TransportError::Closed);
        }
        // SAFETY: `INPROC_HOOK.cb` is only ever populated from an `InprocFrameFn` function pointer.
        let cb: InprocFrameFn = unsafe { core::mem::transmute(cb_ptr) };
        let mut reply_ptr: *const u8 = core::ptr::null();
        let mut reply_len: usize = 0;
        // SAFETY: caller of `install_inproc_callback` guarantees `cb` and `ctx` remain valid for
        // the lifetime of active in-process invocations and uphold the `InprocFrameFn` contract.
        let rc = unsafe { cb(ctx, frame.as_ptr(), frame.len(), &mut reply_ptr, &mut reply_len) };
        if rc < 0 {
            return Err(TransportError::Closed);
        }
        if rc > 0 {
            return Err(TransportError::Io { errno: rc });
        }
        if reply_len > 0 {
            if reply_ptr.is_null() {
                return Err(TransportError::Frame);
            }
            // SAFETY: `cb` returned `0` and promised `reply_ptr[..reply_len]` is readable until return.
            let reply = unsafe { core::slice::from_raw_parts(reply_ptr, reply_len) };
            with alloc = layer_alloc() { self.pending.append(reply); }
        }
        Ok(())
    }

    fn receive(&mut self, into: &mut Vec<u8>) -> Result<(), TransportError> using alloc: Alloc<'_> {
        into.clear();
        match split_frame(&self.pending.bytes[self.pending.start..], WireLimits::SHIPPED) {
            Err(_) => {
                self.pending.bytes.clear();
                self.pending.start = 0;
                Err(TransportError::Frame)
            }
            Ok(Some((body, took))) => {
                into.extend_from_slice(body);
                self.pending.consume(took);
                Ok(())
            }
            Ok(None) => Err(TransportError::Closed),
        }
    }

    fn now(&mut self) -> Nanos {
        match raw_os::mono_ns() {
            Ok(ns) => Nanos(ns),
            Err(errno) => self.fault(ChildFault::Transport(TransportError::Io { errno })),
        }
    }

    fn end(&mut self, code: i32) -> ! {
        INPROC_HOOK.ended.store(true, Ordering::Release);
        // In-process proc macro or build script: panic so the host's `catch_unwind` turns exit
        // into a job result (Rule 20) instead of killing the host `blaze` process.
        panic!("blaze-comptime-sys: in-process compile-time child exited with status {code}")
    }

    fn fault(&mut self, fault: ChildFault) -> ! {
        INPROC_HOOK.ended.store(true, Ordering::Release);
        panic!("blaze-comptime-sys: in-process compile-time child faulted: {fault:?}")
    }
}

// ---- early init & in-process hook installers -----------------------------------------------

/// Installs [`crate::child`] over inherited protocol descriptor [`HOST_FD`] (4) for out-of-process
/// `VerifiedSafe` native `build.rs` binaries before `main` runs.
///
/// # Safety
///
/// Must be called on the process's single main thread before user code calls any overridden C-ABI
/// function. Descriptor 4 must be the host's `blaze-comptime` protocol pipe. If descriptor 4 is
/// closed or the initial `Hello`/`Cwd`/`Args` handshake fails, prints a diagnostic to stderr and
/// terminates the process with [`STOPPED_EXIT_CODE`] (Rule 3: no fallback to real libc).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn __blaze_comptime_early_init() {
    if !raw_os::fd_is_open(HOST_FD) {
        write_stderr(
            b"blaze-comptime-sys: __blaze_comptime_early_init: descriptor 4 (compile-time host) is not open\n",
        );
        raw_os::exit_now(STOPPED_EXIT_CODE);
    }
    let alloc = layer_alloc();
    let chunk = with alloc = alloc { Vec::from_elem(0, CHUNK) };
    let pipe = Pipe {
        fd: HOST_FD,
        pending: Pending::new(),
        chunk: LinearGuard::new(chunk, release_bytes as fn(_)),
    };
    let limits = Limits { page: raw_os::page_size(), .. };
    match child::install_layer(HOST_OS, limits, alloc, TransportSlot::Pipe(pipe), raw_os::host_real()) {
        Ok(()) | Err(InstallError::Twice) => {}
        Err(why) => {
            let mut msg = StackBuf::new();
            msg.push_fmt(format_args!("blaze-comptime-sys: __blaze_comptime_early_init failed: {why:?}\n"));
            write_stderr(msg.as_bytes());
            raw_os::exit_now(STOPPED_EXIT_CODE);
        }
    }
}

/// Installs (or retargets) the in-process frame callback hook for `VerifiedSafe` proc-macro
/// and build-script shared libraries loaded directly into Blaze.
///
/// On the first call, installs [`crate::child`] backed by [`InprocTransport`] and performs the
/// initial `Hello`/`Cwd`/`Args` handshake through `cb`. On subsequent calls in the same loaded
/// dylib (while the child layer has not ended or faulted), atomically updates the active
/// `(cb, ctx)` pair so consecutive invocations can route to distinct host contexts without
/// leaking transport state. Returns `Err(InstallError::Twice)` if the layer was already
/// installed in out-of-process [`Pipe`] mode or if a prior in-process run ended/faulted.
///
/// # Safety
///
/// `cb` and `ctx` must remain valid for every `blaze-comptime` frame emitted while this hook is
/// active, and calls must be serialized on one thread per [`crate::child`]'s single-thread
/// contract.
pub unsafe fn install_inproc_callback(cb: InprocFrameFn, ctx: *mut u8) -> Result<(), InstallError> {
    if INPROC_HOOK.ended.load(Ordering::Acquire) {
        return Err(InstallError::Twice);
    }
    INPROC_HOOK.ctx.store(ctx, Ordering::Release);
    INPROC_HOOK.cb.store(cb as *const () as *mut c_void, Ordering::Release);
    if INPROC_HOOK.installed.load(Ordering::Acquire) {
        return Ok(());
    }
    let alloc = layer_alloc();
    let transport = TransportSlot::Inproc(InprocTransport { pending: Pending::new() });
    let limits = Limits { page: raw_os::page_size(), .. };
    match child::install_layer(HOST_OS, limits, alloc, transport, raw_os::host_real()) {
        Ok(()) => {
            INPROC_HOOK.installed.store(true, Ordering::Release);
            Ok(())
        }
        Err(err) => {
            INPROC_HOOK.cb.store(core::ptr::null_mut(), Ordering::Release);
            INPROC_HOOK.ctx.store(core::ptr::null_mut(), Ordering::Release);
            Err(err)
        }
    }
}

/// C-ABI entry point for [`install_inproc_callback`], returning `0` on success and `-1` on error.
///
/// # Safety
///
/// Same safety contract as [`install_inproc_callback`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn __blaze_comptime_install_inproc(cb: InprocFrameFn, ctx: *mut u8) -> c_int {
    // SAFETY: caller upholds `install_inproc_callback`'s safety contract.
    match unsafe { install_inproc_callback(cb, ctx) } {
        Ok(()) => 0,
        Err(_) => -1,
    }
}

/// Clears the active in-process `(cb, ctx)` host callback pair after an invocation returns or
/// unwinds so no dangling host context pointer can outlive one in-process run.
///
/// # Safety
///
/// Must be called on the same serialized thread after the in-process invocation has returned or
/// been caught by `catch_unwind`.
pub unsafe fn clear_inproc_callback() {
    INPROC_HOOK.cb.store(core::ptr::null_mut(), Ordering::Release);
    INPROC_HOOK.ctx.store(core::ptr::null_mut(), Ordering::Release);
}

/// C-ABI entry point for [`clear_inproc_callback`].
///
/// # Safety
///
/// Same safety contract as [`clear_inproc_callback`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn __blaze_comptime_clear_inproc() {
    // SAFETY: caller upholds `clear_inproc_callback`'s safety contract.
    unsafe { clear_inproc_callback() };
}

// ---- shim dispatch helpers -----------------------------------------------------------------

#[inline]
fn resolve(name: &'static str) -> usize {
    match child::function(name) {
        Some(addr) => addr,
        None => panic!("blaze-comptime-sys: missing child binding for exported C symbol `{name}`"),
    }
}

macro_rules! export_direct {
    ($($(#[$attr:meta])* $name:ident($($arg:ident: $ty:ty),* $(,)?) $(-> $ret:ty)?;)*) => {
        $(
            $(#[$attr])*
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($($arg: $ty),*) $(-> $ret)? {
                let addr = resolve(stringify!($name));
                // SAFETY: `child::function` returns the address of `child.rs`'s `extern "C"`
                // implementation for this exact symbol with matching C-ABI signature.
                let target: unsafe extern "C" fn($($ty),*) $(-> $ret)? = unsafe { core::mem::transmute(addr) };
                // SAFETY: caller upholds the POSIX C-ABI contract for this symbol.
                unsafe { target($($arg),*) }
            }
        )*
    };
}

macro_rules! export_refused {
    ($($name:ident($($arg:ident: $ty:ty),* $(,)?);)*) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($($arg: $ty),*) -> c_int {
                let addr = resolve(stringify!($name));
                // SAFETY: every `refused!` entry in `child.rs` has signature `unsafe extern "C" fn() -> c_int`.
                let target: unsafe extern "C" fn() -> c_int = unsafe { core::mem::transmute(addr) };
                // SAFETY: `child.rs`'s refusal shim records `Call::Denied` and sets `errno`.
                unsafe { target() }
            }
        )*
    };
}

macro_rules! export_sock_fd {
    ($($name:ident($fd:ident: c_int $(, $arg:ident: $ty:ty)* $(,)?);)*) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($fd: c_int $(, $arg: $ty)*) -> c_int {
                let addr = resolve(stringify!($name));
                // SAFETY: `child::sock_fd` has signature `unsafe extern "C" fn(c_int) -> c_int`.
                let target: unsafe extern "C" fn(c_int) -> c_int = unsafe { core::mem::transmute(addr) };
                // SAFETY: `child::sock_fd` checks `fd` in the layer and returns `-1` with `ENOTSOCK`/`EBADF`.
                unsafe { target($fd) }
            }
        )*
    };
}

macro_rules! export_sock_fd_l {
    ($($name:ident($fd:ident: c_int $(, $arg:ident: $ty:ty)* $(,)?);)*) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($fd: c_int $(, $arg: $ty)*) -> isize {
                let addr = resolve(stringify!($name));
                // SAFETY: `child::sock_fd_l` has signature `unsafe extern "C" fn(c_int) -> isize`.
                let target: unsafe extern "C" fn(c_int) -> isize = unsafe { core::mem::transmute(addr) };
                // SAFETY: `child::sock_fd_l` checks `fd` in the layer and returns `-1` with `ENOTSOCK`/`EBADF`.
                unsafe { target($fd) }
            }
        )*
    };
}

macro_rules! export_zero1 {
    ($($name:ident($a:ident: $ty:ty);)*) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($a: $ty) -> c_int {
                let addr = resolve(stringify!($name));
                // SAFETY: `child::zero1` has signature `unsafe extern "C" fn(usize) -> c_int`.
                let target: unsafe extern "C" fn(usize) -> c_int = unsafe { core::mem::transmute(addr) };
                // SAFETY: `child::zero1` ignores its argument and returns `0`.
                unsafe { target($a as usize) }
            }
        )*
    };
}

macro_rules! export_zero2 {
    ($($name:ident($a:ident: $ta:ty, $b:ident: $tb:ty);)*) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($a: $ta, $b: $tb) -> c_int {
                let addr = resolve(stringify!($name));
                // SAFETY: `child::zero2` has signature `unsafe extern "C" fn(usize, usize) -> c_int`.
                let target: unsafe extern "C" fn(usize, usize) -> c_int = unsafe { core::mem::transmute(addr) };
                // SAFETY: `child::zero2` ignores its arguments and returns `0`.
                unsafe { target($a as usize, $b as usize) }
            }
        )*
    };
}

// ---- On::Both exported C-ABI shims (118 symbols) -------------------------------------------

export_direct! {
    _exit(code: c_int) -> !;
    abort() -> !;
    chdir(path: *const c_char) -> c_int;
    clock_gettime(id: c_int, ts: *mut c_void) -> c_int;
    close(fd: c_int) -> c_int;
    closedir(dir: *mut c_void) -> c_int;
    dirfd(dir: *mut c_void) -> c_int;
    dlerror() -> *const c_char;
    dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
    dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    dup(fd: c_int) -> c_int;
    dup2(fd: c_int, to: c_int) -> c_int;
    exit(code: c_int) -> !;
    fdopendir(fd: c_int) -> *mut c_void;
    flock(fd: c_int, op: c_int) -> c_int;
    fstat(fd: c_int, st: *mut c_void) -> c_int;
    fstatat(at: c_int, path: *const c_char, st: *mut c_void, flags: c_int) -> c_int;
    ftruncate(fd: c_int, len: i64) -> c_int;
    getaddrinfo(node: *const c_char, service: *const c_char, hints: *const c_void, res: *mut *mut c_void) -> c_int;
    getcwd(buf: *mut c_char, size: usize) -> *mut c_char;
    getentropy(buf: *mut c_void, len: usize) -> c_int;
    getenv(name: *const c_char) -> *const c_char;
    gethostname(buf: *mut c_char, len: usize) -> c_int;
    getpid() -> c_int;
    getppid() -> c_int;
    getpwuid_r(uid: c_uint, pwd: *mut c_void, buf: *mut c_char, buflen: usize, result: *mut *mut c_void) -> c_int;
    gettimeofday(tv: *mut c_void, tz: *mut c_void) -> c_int;
    getuid() -> c_uint;
    kill(pid: c_int, signal: c_int) -> c_int;
    killpg(pgrp: c_int, signal: c_int) -> c_int;
    lseek(fd: c_int, by: i64, whence: c_int) -> i64;
    lstat(path: *const c_char, st: *mut c_void) -> c_int;
    mkdir(path: *const c_char, mode: c_uint) -> c_int;
    mkdirat(at: c_int, path: *const c_char, mode: c_uint) -> c_int;
    mmap(addr: *mut c_void, len: usize, prot: c_int, flags: c_int, fd: c_int, off: i64) -> *mut c_void;
    mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int;
    nanosleep(req: *const c_void, rem: *mut c_void) -> c_int;
    opendir(path: *const c_char) -> *mut c_void;
    poll(fds: *mut c_void, count: u32, timeout: c_int) -> c_int;
    posix_spawn(
        pid: *mut c_int,
        program: *const c_char,
        actions: *const u64,
        attrp: *const c_void,
        argv: *const *const c_char,
        envp: *const *const c_char,
    ) -> c_int;
    posix_spawn_file_actions_addchdir_np(actions: *mut u64, path: *const c_char) -> c_int;
    posix_spawn_file_actions_adddup2(actions: *mut u64, fd: c_int, to: c_int) -> c_int;
    posix_spawn_file_actions_destroy(actions: *mut u64) -> c_int;
    posix_spawn_file_actions_init(actions: *mut u64) -> c_int;
    posix_spawnp(
        pid: *mut c_int,
        program: *const c_char,
        actions: *const u64,
        attrp: *const c_void,
        argv: *const *const c_char,
        envp: *const *const c_char,
    ) -> c_int;
    pread(fd: c_int, buf: *mut c_void, len: usize, at: i64) -> isize;
    preadv(fd: c_int, iov: *const c_void, count: c_int, at: i64) -> isize;
    pthread_create(thread: *mut c_void, attr: *const c_void, start: *const c_void, arg: *mut c_void) -> c_int;
    pwrite(fd: c_int, buf: *const c_void, len: usize, at: i64) -> isize;
    pwritev(fd: c_int, iov: *const c_void, count: c_int, at: i64) -> isize;
    read(fd: c_int, buf: *mut c_void, len: usize) -> isize;
    readdir(dir: *mut c_void) -> *mut c_void;
    readdir_r(dir: *mut c_void, entry: *mut c_void, result: *mut *mut c_void) -> c_int;
    readlink(path: *const c_char, buf: *mut c_char, bufsiz: usize) -> isize;
    readv(fd: c_int, iov: *const c_void, count: c_int) -> isize;
    rename(from: *const c_char, to: *const c_char) -> c_int;
    renameat(from_at: c_int, from: *const c_char, to_at: c_int, to: *const c_char) -> c_int;
    rewinddir(dir: *mut c_void);
    rmdir(path: *const c_char) -> c_int;
    sched_yield() -> c_int;
    setenv(name: *const c_char, value: *const c_char, overwrite: c_int) -> c_int;
    sigaction(sig: c_int, act: *const c_void, old: *mut u8) -> c_int;
    sigaltstack(ss: *const c_void, old: *mut u8) -> c_int;
    signal(sig: c_int, handler: usize) -> usize;
    socket(domain: c_int, kind: c_int, protocol: c_int) -> c_int;
    stat(path: *const c_char, st: *mut c_void) -> c_int;
    sysconf(name: c_int) -> c_long;
    unlink(path: *const c_char) -> c_int;
    unlinkat(at: c_int, path: *const c_char, flags: c_int) -> c_int;
    unsetenv(name: *const c_char) -> c_int;
    waitpid(pid: c_int, status: *mut c_int, options: c_int) -> c_int;
    write(fd: c_int, buf: *const c_void, len: usize) -> isize;
    writev(fd: c_int, iov: *const c_void, count: c_int) -> isize;
}

export_refused! {
    chmod(_path: *const c_char, _mode: c_uint);
    chown(_path: *const c_char, _uid: c_uint, _gid: c_uint);
    chroot(_path: *const c_char);
    execve(_path: *const c_char, _argv: *const *const c_char, _envp: *const *const c_char);
    execvp(_file: *const c_char, _argv: *const *const c_char);
    fchmod(_fd: c_int, _mode: c_uint);
    fchmodat(_dirfd: c_int, _path: *const c_char, _mode: c_uint, _flags: c_int);
    fchown(_fd: c_int, _uid: c_uint, _gid: c_uint);
    fork();
    lchown(_path: *const c_char, _uid: c_uint, _gid: c_uint);
    linkat(_olddirfd: c_int, _oldpath: *const c_char, _newdirfd: c_int, _newpath: *const c_char, _flags: c_int);
    mkfifo(_path: *const c_char, _mode: c_uint);
    setgid(_gid: c_uint);
    setgroups(_size: c_int, _list: *const c_uint);
    setpgid(_pid: c_int, _pgid: c_int);
    setsid();
    setuid(_uid: c_uint);
    symlink(_target: *const c_char, _linkpath: *const c_char);
}

export_sock_fd! {
    accept(fd: c_int, _addr: *mut c_void, _addrlen: *mut c_uint);
    bind(fd: c_int, _addr: *const c_void, _len: c_uint);
    connect(fd: c_int, _addr: *const c_void, _len: c_uint);
    getpeername(fd: c_int, _addr: *mut c_void, _len: *mut c_uint);
    getsockname(fd: c_int, _addr: *mut c_void, _len: *mut c_uint);
    getsockopt(fd: c_int, _level: c_int, _optname: c_int, _optval: *mut c_void, _optlen: *mut c_uint);
    listen(fd: c_int, _backlog: c_int);
    setsockopt(fd: c_int, _level: c_int, _optname: c_int, _optval: *const c_void, _optlen: c_uint);
    shutdown(fd: c_int, _how: c_int);
}

export_sock_fd_l! {
    recv(fd: c_int, _buf: *mut c_void, _len: usize, _flags: c_int);
    recvfrom(fd: c_int, _buf: *mut c_void, _len: usize, _flags: c_int, _addr: *mut c_void, _addrlen: *mut c_uint);
    send(fd: c_int, _buf: *const c_void, _len: usize, _flags: c_int);
    sendto(fd: c_int, _buf: *const c_void, _len: usize, _flags: c_int, _addr: *const c_void, _addrlen: c_uint);
}

export_zero1! {
    dlclose(handle: *mut c_void);
    posix_spawnattr_destroy(attr: *mut c_void);
    posix_spawnattr_init(attr: *mut c_void);
}

export_zero2! {
    posix_spawnattr_setflags(attr: *mut c_void, flags: c_int);
    posix_spawnattr_setpgroup(attr: *mut c_void, pgroup: c_int);
    posix_spawnattr_setsigdefault(attr: *mut c_void, sigdefault: *const c_void);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn open(path: *const c_char, flags: c_int, _args: ...) -> c_int {
    let addr = resolve("open");
    // SAFETY: `child::c_open` has signature `unsafe extern "C" fn(*const c_char, c_int) -> c_int`.
    let target: unsafe extern "C" fn(*const c_char, c_int) -> c_int = unsafe { core::mem::transmute(addr) };
    // SAFETY: caller upholds POSIX `open`; optional variadic `mode` is intentionally unused by the layer.
    unsafe { target(path, flags) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn openat(at: c_int, path: *const c_char, flags: c_int, _args: ...) -> c_int {
    let addr = resolve("openat");
    // SAFETY: `child::openat` has signature `unsafe extern "C" fn(c_int, *const c_char, c_int) -> c_int`.
    let target: unsafe extern "C" fn(c_int, *const c_char, c_int) -> c_int = unsafe { core::mem::transmute(addr) };
    // SAFETY: caller upholds POSIX `openat`; optional variadic `mode` is intentionally unused by the layer.
    unsafe { target(at, path, flags) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn fcntl(fd: c_int, cmd: c_int, mut args: ...) -> c_int {
    let addr = resolve("fcntl");
    // SAFETY: `child::fcntl` has variadic signature `unsafe extern "C" fn(c_int, c_int, ...) -> c_int`.
    let target: unsafe extern "C" fn(c_int, c_int, ...) -> c_int = unsafe { core::mem::transmute(addr) };
    let k = consts(HOST_OS);
    if cmd == 0 || cmd == k.f_dupfd_cloexec {
        // SAFETY: `F_DUPFD` and `F_DUPFD_CLOEXEC` take a `c_int` third argument per POSIX `fcntl`.
        let min_fd = unsafe { args.next_arg::<c_int>() };
        // SAFETY: forwards `(fd, cmd, min_fd)` using the C variadic convention expected by `child::fcntl`.
        unsafe { target(fd, cmd, min_fd) }
    } else if HOST_OS == Os::Mac && cmd == 50 {
        // SAFETY: macOS `F_GETPATH` (50) takes a `*mut c_char` (`MAXPATHLEN`) third argument.
        let buf = unsafe { args.next_arg::<*mut c_char>() };
        // SAFETY: forwards `(fd, cmd, buf)` using the C variadic convention expected by `child::fcntl`.
        unsafe { target(fd, cmd, buf) }
    } else {
        // SAFETY: all other `fcntl` commands handled by `child::fcntl` inspect no variadic argument.
        unsafe { target(fd, cmd) }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ioctl(fd: c_int, request: u64, _args: ...) -> c_int {
    let addr = resolve("ioctl");
    // SAFETY: `child::ioctl` has signature `unsafe extern "C" fn(c_int, u64) -> c_int`.
    let target: unsafe extern "C" fn(c_int, u64) -> c_int = unsafe { core::mem::transmute(addr) };
    // SAFETY: `child::ioctl` only inspects `(fd, request)`.
    unsafe { target(fd, request) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn freeaddrinfo(res: *mut c_void) {
    let addr = resolve("freeaddrinfo");
    // SAFETY: `child::void1` has signature `unsafe extern "C" fn(usize)`.
    let target: unsafe extern "C" fn(usize) = unsafe { core::mem::transmute(addr) };
    // SAFETY: `child::void1` is a no-op because `getaddrinfo` never allocates an address list.
    unsafe { target(res as usize) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn pthread_detach(thread: usize) -> c_int {
    let addr = resolve("pthread_detach");
    // SAFETY: `child::esrch1` has signature `unsafe extern "C" fn(usize, usize) -> c_int`.
    let target: unsafe extern "C" fn(usize, usize) -> c_int = unsafe { core::mem::transmute(addr) };
    // SAFETY: `child::esrch1` returns `ESRCH` for any thread handle.
    unsafe { target(thread, 0) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn pthread_join(thread: usize, retval: *mut *mut c_void) -> c_int {
    let addr = resolve("pthread_join");
    // SAFETY: `child::esrch1` has signature `unsafe extern "C" fn(usize, usize) -> c_int`.
    let target: unsafe extern "C" fn(usize, usize) -> c_int = unsafe { core::mem::transmute(addr) };
    // SAFETY: `child::esrch1` returns `ESRCH` for any thread handle.
    unsafe { target(thread, retval as usize) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn socketpair(domain: c_int, kind: c_int, protocol: c_int, _sv: *mut c_int) -> c_int {
    let addr = resolve("socketpair");
    // SAFETY: `child::c_socket` has signature `unsafe extern "C" fn(c_int, c_int, c_int) -> c_int`.
    let target: unsafe extern "C" fn(c_int, c_int, c_int) -> c_int = unsafe { core::mem::transmute(addr) };
    // SAFETY: `child::c_socket` refuses socket creation with `EPERM` and records a `Call::Socket`.
    unsafe { target(domain, kind, protocol) }
}

// ---- On::Mac exported C-ABI shims (30 symbols) ---------------------------------------------

#[cfg(target_os = "macos")]
pub mod macos_exports {
    use core::ffi::{c_char, c_int, c_uint, c_void};

    use super::resolve;

    export_direct! {
        #[expect(non_snake_case, reason = "C ABI symbol name from Apple CommonCrypto")]
        CCRandomGenerateBytes(buf: *mut c_void, len: usize) -> c_int;
        #[expect(non_snake_case, reason = "C ABI symbol name from Apple crt_externs")]
        _NSGetArgc() -> *mut c_int;
        #[expect(non_snake_case, reason = "C ABI symbol name from Apple crt_externs")]
        _NSGetArgv() -> *mut *const *const c_char;
        #[expect(non_snake_case, reason = "C ABI symbol name from Apple crt_externs")]
        _NSGetEnviron() -> *mut *const *const c_char;
        #[expect(non_snake_case, reason = "C ABI symbol name from Apple mach-o/dyld")]
        _NSGetExecutablePath(buf: *mut c_char, size: *mut u32) -> c_int;
        _dyld_get_image_header(idx: c_uint) -> *const c_void;
        _dyld_get_image_name(idx: c_uint) -> *const c_void;
        _dyld_get_image_vmaddr_slide(idx: c_uint) -> isize;
        arc4random_buf(buf: *mut c_void, len: usize);
        confstr(name: c_int, buf: *mut c_char, len: usize) -> usize;
        copyfile_state_alloc() -> *mut c_void;
        copyfile_state_get(state: *mut c_void, flag: c_uint, to: *mut c_void) -> c_int;
        fclonefileat(srcfd: c_int, dst_dirfd: c_int, dst: *const c_char, flags: c_uint) -> c_int;
        fcopyfile(from: c_int, to: c_int, state: *mut c_void, flags: c_uint) -> c_int;
        mach_absolute_time() -> u64;
        mach_timebase_info(info: *mut u32) -> c_int;
        mach_wait_until(deadline: u64) -> c_int;
        pipe(fds: *mut c_int) -> c_int;
        pthread_threadid_np(thread: usize, id: *mut u64) -> c_int;
        renamex_np(from: *const c_char, to: *const c_char, flags: c_uint) -> c_int;
        sysctlbyname(name: *const c_char, oldp: *mut c_void, oldlenp: *mut usize, newp: *mut c_void, newlen: usize) -> c_int;
    }

    export_refused! {
        fsetattrlist(_fd: c_int, _attrlist: *mut c_void, _attrbuf: *mut c_void, _bufsize: usize, _options: c_uint);
        pause();
        setattrlist(_path: *const c_char, _attrlist: *mut c_void, _attrbuf: *mut c_void, _bufsize: usize, _options: c_uint);
    }

    export_sock_fd! {
        getpeereid(fd: c_int, _euid: *mut c_uint, _egid: *mut c_uint);
    }

    export_zero1! {
        copyfile_state_free(state: *mut c_void);
    }

    export_zero2! {
        sysdir_get_next_search_path_enumeration(state: u32, path: *mut c_char);
        sysdir_start_search_path_enumeration(dir: c_int, domain: c_int);
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn _dyld_image_count() -> u32 {
        let addr = resolve("_dyld_image_count");
        // SAFETY: `child::zero0` has signature `unsafe extern "C" fn() -> c_int`.
        let target: unsafe extern "C" fn() -> c_int = unsafe { core::mem::transmute(addr) };
        // SAFETY: `child::zero0` returns `0` (no dyld images exposed to compile-time code).
        let count = unsafe { target() };
        count as u32
    }

    #[unsafe(export_name = "realpath$DARWIN_EXTSN")]
    pub unsafe extern "C" fn c_realpath_darwin_extsn(path: *const c_char, resolved: *mut c_char) -> *mut c_char {
        let addr = resolve("realpath$DARWIN_EXTSN");
        // SAFETY: `child::c_realpath` has signature `unsafe extern "C" fn(*const c_char, *mut c_char) -> *mut c_char`.
        let target: unsafe extern "C" fn(*const c_char, *mut c_char) -> *mut c_char = unsafe { core::mem::transmute(addr) };
        // SAFETY: caller upholds Darwin `realpath$DARWIN_EXTSN` contract (`PATH_MAX` buffer).
        unsafe { target(path, resolved) }
    }
}

// ---- On::Linux exported C-ABI shims (39 function symbols; `environ` is `How::Data`) --------

#[cfg(target_os = "linux")]
pub mod linux_exports {
    use core::ffi::{c_char, c_int, c_long, c_uint, c_void};

    use super::resolve;

    export_direct! {
        clock_getres(id: c_int, ts: *mut c_void) -> c_int;
        clock_nanosleep(id: c_int, flags: c_int, req: *const c_void, rem: *mut c_void) -> c_int;
        fdatasync(fd: c_int) -> c_int;
        fstat64(fd: c_int, st: *mut c_void) -> c_int;
        fstatat64(at: c_int, path: *const c_char, st: *mut c_void, flags: c_int) -> c_int;
        fsync(fd: c_int) -> c_int;
        ftruncate64(fd: c_int, len: i64) -> c_int;
        getauxval(kind: u64) -> u64;
        getgid() -> c_uint;
        getrandom(buf: *mut c_void, len: usize, flags: c_uint) -> isize;
        gettid() -> c_int;
        gnu_get_libc_version() -> *const c_char;
        isatty(fd: c_int) -> c_int;
        lseek64(fd: c_int, by: i64, whence: c_int) -> i64;
        lstat64(path: *const c_char, st: *mut c_void) -> c_int;
        mmap64(addr: *mut c_void, len: usize, prot: c_int, flags: c_int, fd: c_int, off: i64) -> *mut c_void;
        pipe2(fds: *mut c_int, flags: c_int) -> c_int;
        pread64(fd: c_int, buf: *mut c_void, len: usize, at: i64) -> isize;
        preadv64(fd: c_int, iov: *const c_void, count: c_int, at: i64) -> isize;
        pwrite64(fd: c_int, buf: *const c_void, len: usize, at: i64) -> isize;
        pwritev64(fd: c_int, iov: *const c_void, count: c_int, at: i64) -> isize;
        readdir64(dir: *mut c_void) -> *mut c_void;
        realpath(path: *const c_char, resolved: *mut c_char) -> *mut c_char;
        sched_getaffinity(pid: c_int, size: usize, mask: *mut u8) -> c_int;
        stat64(path: *const c_char, st: *mut c_void) -> c_int;
        statx(dirfd: c_int, path: *const c_char, flags: c_int, mask: c_uint, buf: *mut c_void) -> c_int;
        waitid(idtype: c_int, id: c_uint, infop: *mut c_void, options: c_int) -> c_int;
    }

    export_refused! {
        futimens(_fd: c_int, _times: *const c_void);
        link(_oldpath: *const c_char, _newpath: *const c_char);
        utimensat(_dirfd: c_int, _path: *const c_char, _times: *const c_void, _flags: c_int);
    }

    export_sock_fd! {
        accept4(fd: c_int, _addr: *mut c_void, _addrlen: *mut c_uint, _flags: c_int);
    }

    export_sock_fd_l! {
        recvmsg(fd: c_int, _msg: *mut c_void, _flags: c_int);
        sendmsg(fd: c_int, _msg: *const c_void, _flags: c_int);
    }

    export_zero2! {
        dl_iterate_phdr(cb: *const c_void, data: *mut c_void);
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn getpgid(_pid: c_int) -> c_int {
        let addr = resolve("getpgid");
        // SAFETY: `child::pid0` has signature `unsafe extern "C" fn() -> c_int`.
        let target: unsafe extern "C" fn() -> c_int = unsafe { core::mem::transmute(addr) };
        // SAFETY: `child::pid0` returns the fixed synthetic process id `2`.
        unsafe { target() }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn open64(path: *const c_char, flags: c_int, _args: ...) -> c_int {
        let addr = resolve("open64");
        // SAFETY: `child::c_open` has signature `unsafe extern "C" fn(*const c_char, c_int) -> c_int`.
        let target: unsafe extern "C" fn(*const c_char, c_int) -> c_int = unsafe { core::mem::transmute(addr) };
        // SAFETY: caller upholds Linux `open64`; optional variadic `mode` is unused by the layer.
        unsafe { target(path, flags) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn openat64(at: c_int, path: *const c_char, flags: c_int, _args: ...) -> c_int {
        let addr = resolve("openat64");
        // SAFETY: `child::openat` has signature `unsafe extern "C" fn(c_int, *const c_char, c_int) -> c_int`.
        let target: unsafe extern "C" fn(c_int, *const c_char, c_int) -> c_int = unsafe { core::mem::transmute(addr) };
        // SAFETY: caller upholds Linux `openat64`; optional variadic `mode` is unused by the layer.
        unsafe { target(at, path, flags) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn prctl(option: c_int, _args: ...) -> c_int {
        let addr = resolve("prctl");
        // SAFETY: `child::prctl` has signature `unsafe extern "C" fn(c_int, u64, u64, u64, u64) -> c_int`.
        let target: unsafe extern "C" fn(c_int, u64, u64, u64, u64) -> c_int = unsafe { core::mem::transmute(addr) };
        // SAFETY: `child::prctl` only inspects `option` (`PR_SET_NAME == 15` succeeds, others `EINVAL`).
        unsafe { target(option, 0, 0, 0, 0) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn syscall(number: c_long, mut args: ...) -> c_long {
        let (a1, a2, a3, a4) = match number {
            // SYS_futex on Linux aarch64: `(uaddr, futex_op, val, timeout)`.
            98 => {
                // SAFETY: caller passed `uaddr` as first variadic arg of `SYS_futex`.
                let a1 = unsafe { args.next_arg::<u64>() };
                // SAFETY: caller passed `futex_op` as second variadic arg of `SYS_futex`.
                let a2 = unsafe { args.next_arg::<u64>() };
                // SAFETY: caller passed `val` as third variadic arg of `SYS_futex`.
                let a3 = unsafe { args.next_arg::<u64>() };
                // SAFETY: caller passed `timeout` (pointer or 0) as fourth variadic arg of `SYS_futex`.
                let a4 = unsafe { args.next_arg::<u64>() };
                (a1, a2, a3, a4)
            }
            // SYS_getrandom on Linux aarch64: `(buf, buflen, flags)`.
            278 => {
                // SAFETY: caller passed `buf` as first variadic arg of `SYS_getrandom`.
                let a1 = unsafe { args.next_arg::<u64>() };
                // SAFETY: caller passed `buflen` as second variadic arg of `SYS_getrandom`.
                let a2 = unsafe { args.next_arg::<u64>() };
                (a1, a2, 0, 0)
            }
            _ => (0, 0, 0, 0),
        };
        let addr = resolve("syscall");
        // SAFETY: `child::syscall` has signature `unsafe extern "C" fn(c_long, u64, u64, u64, u64, u64) -> c_long`.
        let target: unsafe extern "C" fn(c_long, u64, u64, u64, u64, u64) -> c_long = unsafe { core::mem::transmute(addr) };
        // SAFETY: forwards the extracted Linux syscall arguments to `child::syscall`.
        unsafe { target(number, a1, a2, a3, a4, 0) }
    }
}

#[cfg(target_os = "macos")]
const _: () = assert!(EXPORTED_C_NAMES.len() == 148);
#[cfg(target_os = "linux")]
const _: () = assert!(EXPORTED_C_NAMES.len() == 157);
