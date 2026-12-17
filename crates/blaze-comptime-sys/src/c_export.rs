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
//!
//! All shims use the non-unwinding C ABI. A Rust panic reaching a shim boundary
//! aborts the process. Foreign callbacks must return normally, without throwing
//! or jumping over Rust frames. Call only on the installing thread, outside
//! signal handlers, with the native ABI and live, correctly aligned argument
//! storage. Inputs must be initialized and stable during use, outputs writable
//! and disjoint from live Rust borrows, and C strings terminated in one allocation.

#![expect(
    unsafe_code,
    reason = "static C-ABI shims, raw OS pipe transport, and C allocator bridge for VerifiedSafe comptime children"
)]

use core::alloc::{AllocError, Allocator, Layout};
use core::ffi::{c_char, c_int, c_long, c_uint, c_void};
use core::ptr::NonNull;
use core::sync::atomic::{AtomicBool, Ordering};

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

// SAFETY: the host POSIX allocator takes size_t lengths and a writable void **.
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

    /// # Safety
    /// `ptr` must be a live allocation from this allocator with a fitting
    /// layout. No outstanding access may survive the call.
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
    const RTLD_DEFAULT: *mut c_void = core::ptr::without_provenance_mut((-2isize).cast_unsigned());

    #[repr(C)]
    struct RawPollFd {
        fd: c_int,
        events: i16,
        revents: i16,
    }

    // SAFETY: Darwin LP64 libSystem prototypes use 32-bit ports and nfds_t,
    // 64-bit Mach VM addresses/sizes, and the C pollfd layout above.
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
        if n < 0 { Err(last_errno()) } else { Ok(n.cast_unsigned()) }
    }

    pub(super) fn write(fd: c_int, buf: &[u8]) -> Result<usize, c_int> {
        // SAFETY: `buf` is valid for `buf.len()` readable bytes; `write$NOCANCEL` bypasses our `write`.
        let n = unsafe { raw_write(fd, buf.as_ptr().cast(), buf.len()) };
        if n < 0 { Err(last_errno()) } else { Ok(n.cast_unsigned()) }
    }

    pub(super) fn poll_in(fd: c_int, timeout_ns: u64) -> Result<c_int, c_int> {
        let mut pfd = RawPollFd { fd, events: POLLIN, revents: 0 };
        let timeout_ms = c_int::try_from(timeout_ns.div_ceil(1_000_000)).unwrap_or(c_int::MAX);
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
        if p > 0 { u64::from(p.cast_unsigned()) } else { 16384 }
    }

    /// # Safety
    /// Pass the checked anonymous private mapping arguments of `child::c_mmap`.
    /// Use only successful mappings, within their extent and permissions.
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
            return core::ptr::without_provenance_mut(usize::MAX);
        }
        // SAFETY: `mach_task_self_` is libSystem's immutable process-lifetime task port global.
        let task = unsafe { mach_task_self_ };
        let mut address: u64 = 0;
        let size = u64::from_ne_bytes(len.to_ne_bytes());
        // SAFETY: `child::c_mmap` already verified `MAP_PRIVATE | MAP_ANON` without `MAP_FIXED` or
        // `PROT_EXEC`; `VM_FLAGS_ANYWHERE` allocates fresh anonymous private memory freed by `munmap`.
        let kr = unsafe { mach_vm_allocate(task, &mut address, size, VM_FLAGS_ANYWHERE) };
        if kr != KERN_SUCCESS {
            set_errno(Errno::NoMem.code(Os::Mac));
            return core::ptr::without_provenance_mut(usize::MAX);
        }
        if prot != (PROT_READ | PROT_WRITE) {
            // SAFETY: `[address, address + size)` was freshly allocated by `mach_vm_allocate`.
            let pkr = unsafe { mach_vm_protect(task, address, size, 0, prot) };
            if pkr != KERN_SUCCESS {
                // SAFETY: reclaim the fresh allocation before reporting failure.
                let _ = unsafe { mach_vm_deallocate(task, address, size) };
                set_errno(Errno::Acces.code(Os::Mac));
                return core::ptr::without_provenance_mut(usize::MAX);
            }
        }
        core::ptr::with_exposed_provenance_mut(usize::from_ne_bytes(address.to_ne_bytes()))
    }

    /// # Safety
    /// The caller controls the page range and must ensure the permission
    /// change cannot invalidate live accesses, including those of the layer.
    unsafe extern "C" fn real_mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int {
        // SAFETY: `mach_task_self_` is libSystem's immutable process-lifetime task port global.
        let task = unsafe { mach_task_self_ };
        // SAFETY: caller upholds POSIX `mprotect`; `child::c_mprotect` already rejected `PROT_EXEC`.
        let kr = unsafe {
            mach_vm_protect(task, u64::from_ne_bytes(addr.addr().to_ne_bytes()), u64::from_ne_bytes(len.to_ne_bytes()), 0, prot)
        };
        if kr == KERN_SUCCESS {
            0
        } else {
            set_errno(Errno::Acces.code(Os::Mac));
            -1
        }
    }

    /// Weak `dlsym` lookup for `How::Own` symbols when `dlsym` itself is statically overridden:
    /// returns `NULL` (symbol not dynamically loaded) rather than recursing into our `dlsym`.
    /// # Safety
    /// No pointer is accessed. The hook always returns null.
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
    use crate::errno::{Errno, Os};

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

    // SAFETY: both Linux libc queries take no arguments and return the
    // current thread's int * and an int, respectively.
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
        if ret > LAST_OK {
            // Linux reserves the final 4095 register values for negated errno.
            let [lo, hi, ..] = ret.wrapping_neg().to_le_bytes();
            Err(c_int::from(u16::from_le_bytes([lo, hi])))
        } else {
            Ok(ret)
        }
    }

    // Sign-extend int arguments into LP64 syscall registers (including fd = -1).
    fn int_arg(value: c_int) -> usize {
        usize::from_ne_bytes(i64::from(value).to_ne_bytes())
    }

    /// # Safety
    /// Use the Linux exit_group number and an integer status.
    #[cfg(target_arch = "aarch64")]
    unsafe fn syscall1(nr: usize, a0: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux aarch64 syscall ABI (`svc 0`, number in `x8`, arg in `x0`, result in `x0`).
        unsafe { asm!("svc 0", in("x8") nr, inlateout("x0") a0 => ret, options(nostack)) };
        ret
    }

    /// # Safety
    /// Use the Linux clock_gettime number and a writable native timespec.
    #[cfg(target_arch = "aarch64")]
    unsafe fn syscall2(nr: usize, a0: usize, a1: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux aarch64 syscall ABI (`svc 0`, number in `x8`, args in `x0..=x1`).
        unsafe { asm!("svc 0", in("x8") nr, inlateout("x0") a0 => ret, in("x1") a1, options(nostack)) };
        ret
    }

    /// # Safety
    /// Use a matching Linux syscall number and argument layout. Any buffer must
    /// remain live with the requested access. Protection changes must preserve
    /// all live references and accesses.
    #[cfg(target_arch = "aarch64")]
    unsafe fn syscall3(nr: usize, a0: usize, a1: usize, a2: usize) -> usize {
        let ret: usize;
        // SAFETY: Linux aarch64 syscall ABI (`svc 0`, number in `x8`, args in `x0..=x2`).
        unsafe { asm!("svc 0", in("x8") nr, inlateout("x0") a0 => ret, in("x1") a1, in("x2") a2, options(nostack)) };
        ret
    }

    /// # Safety
    /// Use Linux ppoll with a writable pollfd array and timeout matching the
    /// supplied lengths and a null signal mask.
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

    /// # Safety
    /// Use Linux mmap for a fresh anonymous region without fixed replacement.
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

    /// # Safety
    /// Use the Linux exit_group number and an integer status.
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

    /// # Safety
    /// Use the Linux clock_gettime number and a writable native timespec.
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

    /// # Safety
    /// Use a matching Linux syscall number and argument layout. Any buffer must
    /// remain live with the requested access. Protection changes must preserve
    /// all live references and accesses.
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

    /// # Safety
    /// Use Linux ppoll with a writable pollfd array and timeout matching the
    /// supplied lengths and a null signal mask.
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

    /// # Safety
    /// Use Linux mmap for a fresh anonymous region without fixed replacement.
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
        let ret = unsafe { syscall3(SYS_FCNTL, int_arg(fd), F_GETFD, 0) };
        check(ret).is_ok()
    }

    pub(super) fn read(fd: c_int, buf: &mut [u8]) -> Result<usize, c_int> {
        // SAFETY: `buf` is valid for `buf.len()` writable bytes.
        let ret = unsafe { syscall3(SYS_READ, int_arg(fd), buf.as_mut_ptr().expose_provenance(), buf.len()) };
        check(ret)
    }

    pub(super) fn write(fd: c_int, buf: &[u8]) -> Result<usize, c_int> {
        // SAFETY: `buf` is valid for `buf.len()` readable bytes.
        let ret = unsafe { syscall3(SYS_WRITE, int_arg(fd), buf.as_ptr().expose_provenance(), buf.len()) };
        check(ret)
    }

    pub(super) fn poll_in(fd: c_int, timeout_ns: u64) -> Result<c_int, c_int> {
        let mut pfd = RawPollFd { fd, events: POLLIN, revents: 0 };
        // The quotient and remainder both fit in signed 64-bit timespec fields.
        let mut ts = RawTimespec {
            sec: (timeout_ns / 1_000_000_000).cast_signed(),
            nsec: (timeout_ns % 1_000_000_000).cast_signed(),
        };
        // SAFETY: `pfd` is a valid 1-element `pollfd` and raw ppoll writes the remaining time to `ts`.
        let ret = unsafe {
            syscall5(
                SYS_PPOLL,
                core::ptr::from_mut(&mut pfd).expose_provenance(),
                1,
                core::ptr::from_mut(&mut ts).expose_provenance(),
                0,
                8,
            )
        };
        match c_int::try_from(check(ret)?) {
            Ok(count) => Ok(count),
            Err(_) => Err(Errno::Range.code(Os::Linux)),
        }
    }

    pub(super) fn mono_ns() -> Result<u64, c_int> {
        let mut ts = RawTimespec { sec: 0, nsec: 0 };
        // SAFETY: `ts` is a valid writable `timespec` for `CLOCK_MONOTONIC`.
        let ret = unsafe { syscall2(SYS_CLOCK_GETTIME, CLOCK_MONOTONIC, core::ptr::from_mut(&mut ts).expose_provenance()) };
        check(ret)?;
        Ok(ts.sec.max(0).cast_unsigned().saturating_mul(1_000_000_000).saturating_add(ts.nsec.max(0).cast_unsigned()))
    }

    pub(super) fn exit_now(code: c_int) -> ! {
        loop {
            // SAFETY: `SYS_exit_group` terminates all threads in the process.
            let _ = unsafe { syscall1(SYS_EXIT_GROUP, int_arg(code)) };
        }
    }

    pub(super) fn page_size() -> u64 {
        // SAFETY: `getpagesize` is a pure libc query not overridden by this module.
        let p = unsafe { getpagesize() };
        if p > 0 { u64::from(p.cast_unsigned()) } else { 4096 }
    }

    /// # Safety
    /// Pass the checked anonymous private mapping arguments of `child::c_mmap`.
    /// Use only successful mappings, within their extent and permissions.
    unsafe extern "C" fn real_mmap(
        addr: *mut c_void,
        len: usize,
        prot: c_int,
        flags: c_int,
        fd: c_int,
        off: i64,
    ) -> *mut c_void {
        // SAFETY: `child::c_mmap` already validated anonymous private non-exec arguments.
        let ret = unsafe {
            syscall6(SYS_MMAP, addr.addr(), len, int_arg(prot), int_arg(flags), int_arg(fd), usize::from_ne_bytes(off.to_ne_bytes()))
        };
        match check(ret) {
            Ok(ptr) => core::ptr::with_exposed_provenance_mut(ptr),
            Err(errno) => {
                set_errno(errno);
                core::ptr::without_provenance_mut(usize::MAX)
            }
        }
    }

    /// # Safety
    /// The caller controls the page range and must ensure the permission
    /// change cannot invalidate live accesses, including those of the layer.
    unsafe extern "C" fn real_mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int {
        // SAFETY: caller upholds POSIX `mprotect`; `child::c_mprotect` already rejected `PROT_EXEC`.
        let ret = unsafe { syscall3(SYS_MPROTECT, addr.addr(), len, int_arg(prot)) };
        match check(ret) {
            Ok(_) => 0,
            Err(errno) => {
                set_errno(errno);
                -1
            }
        }
    }

    /// # Safety
    /// No pointer is accessed. The hook always returns null.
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

/// The protocol has one outstanding request. Only an incomplete frame may
/// wait for another read. Bytes after the reply cannot belong to a later call.
fn reply_body(bytes: &[u8]) -> Result<Option<&[u8]>, TransportError> {
    match split_frame(bytes, WireLimits::SHIPPED) {
        Ok(None) => Ok(None),
        Ok(Some((body, took))) if took == bytes.len() => Ok(Some(body)),
        Ok(Some(_)) | Err(_) => Err(TransportError::Frame),
    }
}

struct Pending {
    bytes: LinearGuard<Vec<u8>, fn(Vec<u8>)>,
}

fn release_bytes(bytes: Vec<u8>) {
    bytes.drop_with(layer_alloc());
}

impl Pending {
    fn new() -> Self {
        Self { bytes: LinearGuard::new(Vec::new(), release_bytes) }
    }

    fn append(&mut self, bytes: &[u8]) {
        // Match release_bytes even when receive is given a different output allocator.
        with alloc = layer_alloc() { self.bytes.extend_from_slice(bytes); }
    }

    fn take_reply(&mut self, into: &mut Vec<u8>) -> Result<Option<()>, TransportError> using alloc: Alloc<'_> {
        let Some(body) = reply_body(&self.bytes)? else { return Ok(None) };
        into.extend_from_slice(body);
        self.bytes.clear();
        Ok(Some(()))
    }
}

pub(crate) struct Pipe {
    fd: c_int,
    pending: Pending,
    chunk: LinearGuard<Vec<u8>, fn(Vec<u8>)>,
}

impl Transport for Pipe {
    fn send(&mut self, frame: &[u8]) -> Result<(), TransportError> {
        // A short read or an exact CHUNK boundary can leave an unsolicited
        // reply in the kernel. Until we send, even one readable byte is invalid.
        // Bytes arriving after this check need request IDs to disambiguate.
        loop {
            match raw_os::poll_in(self.fd, 0) {
                Ok(0) => break,
                Err(EINTR) => {}
                Err(errno) => return Err(TransportError::Io { errno }),
                // A hangup also wakes poll. Distinguish it from queued data.
                Ok(_) => match raw_os::read(self.fd, &mut self.chunk[..1]) {
                    Ok(0) => return Err(TransportError::Closed),
                    Ok(_) => return Err(TransportError::Frame),
                    Err(EINTR) => {}
                    Err(errno) => return Err(TransportError::Io { errno }),
                },
            }
        }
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
        let deadline = raw_os::mono_ns().map_err(|errno| TransportError::Io { errno })?.saturating_add(ANSWER_WITHIN_NS);
        loop {
            if let Some(()) = self.pending.take_reply(into)? {
                return Ok(());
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
                Ok(0) if !self.pending.bytes.is_empty() => return Err(TransportError::Frame),
                Ok(0) => return Err(TransportError::Closed),
                Ok(got) => self.pending.append(&self.chunk[..got]),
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
/// The initialized reply must remain readable and immutable in one allocation after return,
/// until the next callback or hook removal. For terminal frames the host sets `*reply_len_out = 0` and
/// returns `0`.
///
/// # Safety
/// The caller supplies a live context, a readable request, and distinct writable
/// output slots for this call only. The callback may not retain those pointers,
/// reenter the layer, unwind, or return storage aliasing the layer or request.
pub type InprocFrameFn = unsafe extern "C" fn(
    ctx: *mut u8,
    req_ptr: *const u8,
    req_len: usize,
    reply_ptr_out: *mut *const u8,
    reply_len_out: *mut usize,
) -> c_int;

static INPROC_ENDED: AtomicBool = AtomicBool::new(false);

pub(crate) struct InprocTransport {
    // Owned by the guarded layer. A rejected nested install cannot retarget a live callback.
    hook: (InprocFrameFn, *mut u8),
    pending: Pending,
}

impl Pending {
    /// # Safety
    /// Non-null, nonempty in-range replies must satisfy the lifetime contract of `InprocFrameFn`.
    unsafe fn accept_reply(&mut self, ptr: *const u8, len: usize) -> Result<(), TransportError> {
        if !self.bytes.is_empty() {
            return Err(TransportError::Frame);
        }
        if len == 0 {
            return Ok(());
        }
        if u64::from_ne_bytes(len.to_ne_bytes()) > u64::from(WireLimits::SHIPPED.most_frame) + 4 || !child::valid_range(ptr, len) {
            return Err(TransportError::Frame);
        }
        // SAFETY: the frame cap fits isize and the callback keeps this allocation live.
        let reply = unsafe { core::slice::from_raw_parts(ptr, len) };
        reply_body(reply)?.ok_or(TransportError::Frame)?;
        self.append(reply);
        Ok(())
    }
}

impl Transport for InprocTransport {
    fn send(&mut self, frame: &[u8]) -> Result<(), TransportError> {
        let (cb, ctx) = self.hook;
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
        // SAFETY: the installed callback guarantees a live host reply after returning success.
        unsafe { self.pending.accept_reply(reply_ptr, reply_len) }
    }

    fn receive(&mut self, into: &mut Vec<u8>) -> Result<(), TransportError> using alloc: Alloc<'_> {
        into.clear();
        self.pending.take_reply(into)?.ok_or(TransportError::Closed)
    }

    fn now(&mut self) -> Nanos {
        match raw_os::mono_ns() {
            Ok(ns) => Nanos(ns),
            Err(errno) => self.fault(ChildFault::Transport(TransportError::Io { errno })),
        }
    }

    fn end(&mut self, code: i32) -> ! {
        INPROC_ENDED.store(true, Ordering::Release);
        // A panic through a non-unwinding C entry point aborts the process.
        panic!("blaze-comptime-sys: in-process compile-time child exited with status {code}")
    }

    fn fault(&mut self, fault: ChildFault) -> ! {
        INPROC_ENDED.store(true, Ordering::Release);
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
        chunk: LinearGuard::new(chunk, release_bytes),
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
/// Each invocation starts a new child session including the `Hello`/`Cwd`/`Args` handshake.
/// Prior arguments, descriptors, environment and pending replies belong to the prior host.
/// Returns `Err(InstallError::Twice)` if the layer was already installed in out-of-process [`Pipe`] mode or if a prior in-process run ended/faulted.
///
/// # Safety
///
/// `cb` and `ctx` must remain valid for every `blaze-comptime` frame emitted while this hook is
/// active, and calls must be serialized on one thread per [`crate::child`]'s single-thread
/// contract. No pointers from a previous invocation may be retained across installation.
/// The callback must uphold the full contract documented on [`InprocFrameFn`].
pub unsafe fn install_inproc_callback(cb: InprocFrameFn, ctx: *mut u8) -> Result<(), InstallError> {
    if INPROC_ENDED.load(Ordering::Acquire) {
        return Err(InstallError::Twice);
    }
    let alloc = layer_alloc();
    let transport = TransportSlot::Inproc(InprocTransport { hook: (cb, ctx), pending: Pending::new() });
    let limits = Limits { page: raw_os::page_size(), .. };
    child::install_layer(HOST_OS, limits, alloc, transport, raw_os::host_real())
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

/// Releases the active in-process layer, its host callback and pending reply.
///
/// # Safety
///
/// Must be called on the same serialized thread after the in-process invocation has returned or
/// been caught by `catch_unwind`. No layer-owned pointers may be used afterward.
pub unsafe fn clear_inproc_callback() {
    match child::clear_inproc() {
        Ok(()) | Err(ChildFault::NotInstalled) => {}
        Err(fault) => panic!("blaze-comptime-sys: cannot clear in-process callback ({fault:?})"),
    }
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
fn resolve(name: &'static str) -> *const () {
    match child::function_ptr(name) {
        Some(addr) => addr,
        None => panic!("blaze-comptime-sys: missing child binding for exported C symbol `{name}`"),
    }
}

// Keep the test runner's libc symbols intact. It has no installed child layer.
macro_rules! export_direct {
    ($($(#[$attr:meta])* $name:ident($($arg:ident: $ty:ty),* $(,)?) $(-> $ret:ty)?;)*) => {
        $(
            $(#[$attr])*
            /// # Safety
            /// Use the host C prototype and pointer, handle, and lifetime rules of
            /// the named function on the installing thread. The module's buffer
            /// and non-unwinding requirements apply to all arguments and callbacks.
            #[cfg_attr(not(test), unsafe(no_mangle))]
            pub unsafe extern "C" fn $name($($arg: $ty),*) $(-> $ret)? {
                let addr = resolve(stringify!($name));
                // SAFETY: the table preserves the function pointer's provenance.
                // Each symbol names a child implementation with matching C ABI,
                // including native scalar widths and thin pointers for C objects.
                let target: unsafe extern "C" fn($($ty),*) $(-> $ret)? = unsafe { core::mem::transmute(addr) };
                // SAFETY: caller upholds the POSIX C-ABI contract for this symbol.
                unsafe { target($($arg),*) }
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
    mmap(addr: *mut c_void, len: usize, prot: c_int, flags: c_int, fd: c_int, off: i64) -> *mut c_void;
    mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int;
    nanosleep(req: *const c_void, rem: *mut c_void) -> c_int;
    opendir(path: *const c_char) -> *mut c_void;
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

mod native_widths {
    use super::{c_int, c_uint, c_void, child::Nfds, resolve};

    #[cfg(target_os = "linux")]
    export_direct! {
        setgroups(_size: usize, _list: *const c_uint) -> c_int;
    }
    #[cfg(target_os = "macos")]
    export_direct! {
        setgroups(_size: c_int, _list: *const c_uint) -> c_int;
    }

    export_direct! {
        posix_spawnattr_setflags(attr: *mut c_void, flags: i16) -> c_int;
        poll(fds: *mut c_void, count: Nfds, timeout: c_int) -> c_int;
    }
}

/// # Safety
/// Invoke on the installing thread. The refusal never reads the group array.
pub unsafe extern "C" fn setgroups(size: c_int, list: *const c_uint) -> c_int {
    #[cfg(target_os = "linux")]
    let size = usize::from_ne_bytes(i64::from(size).to_ne_bytes());
    // SAFETY: the refusal target never reads the list.
    unsafe { native_widths::setgroups(size, list) }
}

/// # Safety
/// Invoke on the installing thread with a live spawn attribute object.
pub unsafe extern "C" fn posix_spawnattr_setflags(attr: *mut c_void, flags: c_int) -> c_int {
    // The C conversion to short retains the low 16 bits.
    let [lo, hi, ..] = flags.to_le_bytes();
    // SAFETY: caller supplies the attribute pointer, flags are passed as POSIX short.
    unsafe { native_widths::posix_spawnattr_setflags(attr, i16::from_le_bytes([lo, hi])) }
}

// Linux nfds_t is unsigned long. Preserve the existing u32 Rust API.
/// # Safety
/// On the installing thread provide `count` writable native pollfd records
/// with initialized fd and events fields. Zero count permits a null pointer.
pub unsafe extern "C" fn poll(fds: *mut c_void, count: u32, timeout: c_int) -> c_int {
    #[cfg(target_os = "linux")]
    let count = usize::from_ne_bytes(u64::from(count).to_ne_bytes());
    // SAFETY: same caller-provided array, widened count without truncation.
    unsafe { native_widths::poll(fds, count, timeout) }
}

// Preserve the Rust-facing c_uint API while exporting Darwin's 16-bit mode_t.
mod native_mode {
    use super::{c_char, c_int, child::Mode, resolve};

    export_direct! {
        mkdir(path: *const c_char, mode: Mode) -> c_int;
        mkdirat(at: c_int, path: *const c_char, mode: Mode) -> c_int;
        chmod(_path: *const c_char, _mode: Mode) -> c_int;
        fchmod(_fd: c_int, _mode: Mode) -> c_int;
        fchmodat(_dirfd: c_int, _path: *const c_char, _mode: Mode, _flags: c_int) -> c_int;
        mkfifo(_path: *const c_char, _mode: Mode) -> c_int;
    }
}

fn native_mode_bits(mode: c_uint) -> child::Mode {
    #[cfg(target_os = "macos")]
    {
        let [lo, hi, ..] = mode.to_le_bytes();
        u16::from_le_bytes([lo, hi])
    }
    #[cfg(target_os = "linux")]
    {
        mode
    }
}

/// # Safety
/// Call on the installing thread with any path readable through its
/// terminating NUL and mode representable in the native mode_t.
pub unsafe extern "C" fn mkdir(path: *const c_char, mode: c_uint) -> c_int {
    // SAFETY: the caller supplies the native arguments with mode_t widened to c_uint.
    unsafe { native_mode::mkdir(path, native_mode_bits(mode)) }
}

/// # Safety
/// Call on the installing thread with any path readable through its
/// terminating NUL and mode representable in the native mode_t.
pub unsafe extern "C" fn mkdirat(at: c_int, path: *const c_char, mode: c_uint) -> c_int {
    // SAFETY: the caller supplies the native arguments with mode_t widened to c_uint.
    unsafe { native_mode::mkdirat(at, path, native_mode_bits(mode)) }
}

/// # Safety
/// Call on the installing thread with any path readable through its
/// terminating NUL and mode representable in the native mode_t.
pub unsafe extern "C" fn chmod(path: *const c_char, mode: c_uint) -> c_int {
    // SAFETY: the caller supplies the native arguments with mode_t widened to c_uint.
    unsafe { native_mode::chmod(path, native_mode_bits(mode)) }
}

/// # Safety
/// Call on the installing thread with any path readable through its
/// terminating NUL and mode representable in the native mode_t.
pub unsafe extern "C" fn fchmod(fd: c_int, mode: c_uint) -> c_int {
    // SAFETY: the caller supplies the native arguments with mode_t widened to c_uint.
    unsafe { native_mode::fchmod(fd, native_mode_bits(mode)) }
}

/// # Safety
/// Call on the installing thread with any path readable through its
/// terminating NUL and mode representable in the native mode_t.
pub unsafe extern "C" fn fchmodat(dirfd: c_int, path: *const c_char, mode: c_uint, flags: c_int) -> c_int {
    // SAFETY: the caller supplies the native arguments with mode_t widened to c_uint.
    unsafe { native_mode::fchmodat(dirfd, path, native_mode_bits(mode), flags) }
}

/// # Safety
/// Call on the installing thread with any path readable through its
/// terminating NUL and mode representable in the native mode_t.
pub unsafe extern "C" fn mkfifo(path: *const c_char, mode: c_uint) -> c_int {
    // SAFETY: the caller supplies the native arguments with mode_t widened to c_uint.
    unsafe { native_mode::mkfifo(path, native_mode_bits(mode)) }
}

export_direct! {
    chown(_path: *const c_char, _uid: c_uint, _gid: c_uint) -> c_int;
    chroot(_path: *const c_char) -> c_int;
    execve(_path: *const c_char, _argv: *const *const c_char, _envp: *const *const c_char) -> c_int;
    execvp(_file: *const c_char, _argv: *const *const c_char) -> c_int;
    fchown(_fd: c_int, _uid: c_uint, _gid: c_uint) -> c_int;
    fork() -> c_int;
    lchown(_path: *const c_char, _uid: c_uint, _gid: c_uint) -> c_int;
    linkat(_olddirfd: c_int, _oldpath: *const c_char, _newdirfd: c_int, _newpath: *const c_char, _flags: c_int) -> c_int;
    setgid(_gid: c_uint) -> c_int;
    setpgid(_pid: c_int, _pgid: c_int) -> c_int;
    setsid() -> c_int;
    setuid(_uid: c_uint) -> c_int;
    symlink(_target: *const c_char, _linkpath: *const c_char) -> c_int;
    accept(fd: c_int, _addr: *mut c_void, _addrlen: *mut c_uint) -> c_int;
    bind(fd: c_int, _addr: *const c_void, _len: c_uint) -> c_int;
    connect(fd: c_int, _addr: *const c_void, _len: c_uint) -> c_int;
    getpeername(fd: c_int, _addr: *mut c_void, _len: *mut c_uint) -> c_int;
    getsockname(fd: c_int, _addr: *mut c_void, _len: *mut c_uint) -> c_int;
    getsockopt(fd: c_int, _level: c_int, _optname: c_int, _optval: *mut c_void, _optlen: *mut c_uint) -> c_int;
    listen(fd: c_int, _backlog: c_int) -> c_int;
    setsockopt(fd: c_int, _level: c_int, _optname: c_int, _optval: *const c_void, _optlen: c_uint) -> c_int;
    shutdown(fd: c_int, _how: c_int) -> c_int;
    recv(fd: c_int, _buf: *mut c_void, _len: usize, _flags: c_int) -> isize;
    recvfrom(fd: c_int, _buf: *mut c_void, _len: usize, _flags: c_int, _addr: *mut c_void, _addrlen: *mut c_uint) -> isize;
    send(fd: c_int, _buf: *const c_void, _len: usize, _flags: c_int) -> isize;
    sendto(fd: c_int, _buf: *const c_void, _len: usize, _flags: c_int, _addr: *const c_void, _addrlen: c_uint) -> isize;
    dlclose(handle: *mut c_void) -> c_int;
    posix_spawnattr_destroy(attr: *mut c_void) -> c_int;
    posix_spawnattr_init(attr: *mut c_void) -> c_int;
    posix_spawnattr_setpgroup(attr: *mut c_void, pgroup: c_int) -> c_int;
    posix_spawnattr_setsigdefault(attr: *mut c_void, sigdefault: *const c_void) -> c_int;
}

/// # Safety
/// Use the installing thread and a path readable through its NUL terminator.
/// The optional mode is ignored.
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn open(path: *const c_char, flags: c_int, _args: ...) -> c_int {
    let addr = resolve("open");
    // SAFETY: `child::c_open` has signature `unsafe extern "C" fn(*const c_char, c_int, ...) -> c_int`.
    let target: unsafe extern "C" fn(*const c_char, c_int, ...) -> c_int = unsafe { core::mem::transmute(addr) };
    // SAFETY: caller upholds POSIX `open`; optional variadic `mode` is intentionally unused by the layer.
    unsafe { target(path, flags) }
}

/// # Safety
/// Use the installing thread and a path readable through its NUL terminator.
/// The optional mode is ignored.
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn openat(at: c_int, path: *const c_char, flags: c_int, _args: ...) -> c_int {
    let addr = resolve("openat");
    // SAFETY: `child::openat` has signature `unsafe extern "C" fn(c_int, *const c_char, c_int, ...) -> c_int`.
    let target: unsafe extern "C" fn(c_int, *const c_char, c_int, ...) -> c_int = unsafe { core::mem::transmute(addr) };
    // SAFETY: caller upholds POSIX `openat`; optional variadic `mode` is intentionally unused by the layer.
    unsafe { target(at, path, flags) }
}

/// # Safety
/// On the installing thread pass an int for F_DUPFD, F_DUPFD_CLOEXEC and
/// F_SETFL, or a writable MAXPATHLEN char buffer for Darwin F_GETPATH.
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn fcntl(fd: c_int, cmd: c_int, mut args: ...) -> c_int {
    let addr = resolve("fcntl");
    // SAFETY: `child::fcntl` has variadic signature `unsafe extern "C" fn(c_int, c_int, ...) -> c_int`.
    let target: unsafe extern "C" fn(c_int, c_int, ...) -> c_int = unsafe { core::mem::transmute(addr) };
    let k = consts(HOST_OS);
    if cmd == 0 || cmd == 4 || cmd == k.f_dupfd_cloexec {
        // SAFETY: `F_DUPFD`, `F_SETFL` and `F_DUPFD_CLOEXEC` take a `c_int` third argument per POSIX `fcntl`.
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

/// # Safety
/// Call on the installing thread. The layer never reads the variadic arguments.
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn ioctl(fd: c_int, request: u64, _args: ...) -> c_int {
    let addr = resolve("ioctl");
    // SAFETY: `child::ioctl` has signature `unsafe extern "C" fn(c_int, u64, ...) -> c_int`.
    let target: unsafe extern "C" fn(c_int, u64, ...) -> c_int = unsafe { core::mem::transmute(addr) };
    // SAFETY: `child::ioctl` only inspects `(fd, request)`.
    unsafe { target(fd, request) }
}

export_direct! {
    freeaddrinfo(res: *mut c_void);
    pthread_detach(thread: usize) -> c_int;
    pthread_join(thread: usize, retval: *mut *mut c_void) -> c_int;
    socketpair(domain: c_int, kind: c_int, protocol: c_int, sv: *mut c_int) -> c_int;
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
        fsetattrlist(_fd: c_int, _attrlist: *mut c_void, _attrbuf: *mut c_void, _bufsize: usize, _options: c_uint) -> c_int;
        pause() -> c_int;
        setattrlist(_path: *const c_char, _attrlist: *mut c_void, _attrbuf: *mut c_void, _bufsize: usize, _options: c_uint) -> c_int;
        getpeereid(fd: c_int, _euid: *mut c_uint, _egid: *mut c_uint) -> c_int;
        copyfile_state_free(state: *mut c_void) -> c_int;
    }

    mod native_sysdir {
        use super::{c_char, c_uint, resolve};

        export_direct! {
            sysdir_get_next_search_path_enumeration(state: c_uint, path: *mut c_char) -> c_uint;
            sysdir_start_search_path_enumeration(dir: c_uint, domain: c_uint) -> c_uint;
        }
    }

    /// # Safety
    /// Call on the installing thread with the SDK's writable path buffer.
    pub unsafe extern "C" fn sysdir_get_next_search_path_enumeration(state: u32, path: *mut c_char) -> c_int {
        // SAFETY: forward the caller's writable path and preserve the unsigned state bits.
        unsafe { native_sysdir::sysdir_get_next_search_path_enumeration(state, path).cast_signed() }
    }

    /// # Safety
    /// Call on the installing thread. Both SDK arguments are passed by value.
    pub unsafe extern "C" fn sysdir_start_search_path_enumeration(dir: c_int, domain: c_int) -> c_int {
        // SAFETY: preserve all bits of the two unsigned SDK enums.
        unsafe { native_sysdir::sysdir_start_search_path_enumeration(dir.cast_unsigned(), domain.cast_unsigned()).cast_signed() }
    }

    export_direct! {
        _dyld_image_count() -> u32;
    }

    /// # Safety
    /// On the installing thread provide a readable NUL-terminated path and
    /// either null or a writable, disjoint PATH_MAX-byte destination.
    #[cfg_attr(not(test), unsafe(export_name = "realpath$DARWIN_EXTSN"))]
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
    use core::ffi::{c_char, c_int, c_uint, c_void};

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
        futimens(_fd: c_int, _times: *const c_void) -> c_int;
        link(_oldpath: *const c_char, _newpath: *const c_char) -> c_int;
        utimensat(_dirfd: c_int, _path: *const c_char, _times: *const c_void, _flags: c_int) -> c_int;
        accept4(fd: c_int, _addr: *mut c_void, _addrlen: *mut c_uint, _flags: c_int) -> c_int;
        recvmsg(fd: c_int, _msg: *mut c_void, _flags: c_int) -> isize;
        sendmsg(fd: c_int, _msg: *const c_void, _flags: c_int) -> isize;
        dl_iterate_phdr(cb: *const c_void, data: *mut c_void) -> c_int;
        getpgid(pid: c_int) -> c_int;
    }

    /// # Safety
    /// Use the installing thread and a path readable through its NUL terminator.
    /// The optional mode is ignored.
    #[cfg_attr(not(test), unsafe(no_mangle))]
    pub unsafe extern "C" fn open64(path: *const c_char, flags: c_int, _args: ...) -> c_int {
        let addr = resolve("open64");
        // SAFETY: `child::c_open` has signature `unsafe extern "C" fn(*const c_char, c_int, ...) -> c_int`.
        let target: unsafe extern "C" fn(*const c_char, c_int, ...) -> c_int = unsafe { core::mem::transmute(addr) };
        // SAFETY: caller upholds Linux `open64`; optional variadic `mode` is unused by the layer.
        unsafe { target(path, flags) }
    }

    /// # Safety
    /// Use the installing thread and a path readable through its NUL terminator.
    /// The optional mode is ignored.
    #[cfg_attr(not(test), unsafe(no_mangle))]
    pub unsafe extern "C" fn openat64(at: c_int, path: *const c_char, flags: c_int, _args: ...) -> c_int {
        let addr = resolve("openat64");
        // SAFETY: `child::openat` has signature `unsafe extern "C" fn(c_int, *const c_char, c_int, ...) -> c_int`.
        let target: unsafe extern "C" fn(c_int, *const c_char, c_int, ...) -> c_int = unsafe { core::mem::transmute(addr) };
        // SAFETY: caller upholds Linux `openat64`; optional variadic `mode` is unused by the layer.
        unsafe { target(at, path, flags) }
    }

    pub use crate::child::linux_calls::{prctl, syscall};
}

#[cfg(target_os = "macos")]
const _: () = assert!(EXPORTED_C_NAMES.len() == 148);
#[cfg(target_os = "linux")]
const _: () = assert!(EXPORTED_C_NAMES.len() == 157);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_exports_keep_platform_widths_and_variadic_types() {
        #[cfg(target_os = "macos")]
        {
            let _: unsafe extern "C" fn(*const c_char, u16) -> c_int = native_mode::mkdir;
            let _: unsafe extern "C" fn(*mut c_void, u32, c_int) -> c_int = native_widths::poll;
        }
        #[cfg(target_os = "linux")]
        {
            let _: unsafe extern "C" fn(*const c_char, c_uint) -> c_int = native_mode::mkdir;
            let _: unsafe extern "C" fn(*mut c_void, usize, c_int) -> c_int = native_widths::poll;
            let _: unsafe extern "C" fn(c_long, ...) -> c_long = linux_exports::syscall;
            let _: unsafe extern "C" fn(c_int, ...) -> c_int = linux_exports::prctl;
        }
        let _: unsafe extern "C" fn(*mut c_void, i16) -> c_int = native_widths::posix_spawnattr_setflags;
        let _: unsafe extern "C" fn(*const c_char, c_int, ...) -> c_int = open;
        let _: unsafe extern "C" fn(c_int, *const c_char, c_int, ...) -> c_int = openat;
        let _: unsafe extern "C" fn(c_int, u64, ...) -> c_int = ioctl;
    }

    #[test]
    fn pipe_rejects_queued_bytes_and_distinguishes_truncated_eof() {
        use std::io::Write;
        use std::os::fd::AsRawFd;
        use std::os::unix::net::UnixStream;

        let reply = [0, 0, 0, 2, 7, 8, 0];
        for end in 0..=reply.len() {
            let (local, mut host) = UnixStream::pair().unwrap();
            let chunk = with alloc = layer_alloc() { Vec::from_elem(0, 6) };
            let mut pipe = Pipe {
                fd: local.as_raw_fd(),
                pending: Pending::new(),
                chunk: LinearGuard::new(chunk, release_bytes),
            };
            let mut out = LinearGuard::new(Vec::new(), release_bytes);
            pipe.send(&reply[..6]).unwrap();
            let mut request = [0; 6];
            std::io::Read::read_exact(&mut host, &mut request).unwrap();
            assert_eq!(&request[..], &reply[..6]);
            host.write_all(&reply[..end]).unwrap();
            host.shutdown(std::net::Shutdown::Write).unwrap();
            let result = with alloc = layer_alloc() { pipe.receive(&mut out) };
            if end < 6 {
                let err = if end == 0 { TransportError::Closed } else { TransportError::Frame };
                assert_eq!(result, Err(err));
            } else {
                assert_eq!(result, Ok(()));
                assert_eq!(&out[..], &[7, 8]);
                let err = if end == 6 { TransportError::Closed } else { TransportError::Frame };
                assert_eq!(pipe.send(&reply[..6]), Err(err));
            }
        }
    }

    #[test]
    fn pipe_accepts_fragments_but_never_queues_a_second_reply() {
        let bytes = [0, 0, 0, 2, 7, 8, 0, 0, 0, 1, 9];
        let mut pending = Pending::new();
        let mut out = LinearGuard::new(Vec::new(), release_bytes);
        with alloc = layer_alloc() {
            for byte in &bytes[..5] {
                pending.append(core::slice::from_ref(byte));
                assert_eq!(pending.take_reply(&mut out), Ok(None));
                assert!(out.is_empty());
            }
            pending.append(&bytes[5..6]);
            assert_eq!(pending.take_reply(&mut out), Ok(Some(())));
            assert_eq!(&out[..], &[7, 8]);
            assert!(pending.bytes.is_empty());
            out.clear();
            for end in 7..=bytes.len() {
                let mut extra = Pending::new();
                extra.append(&bytes[..end]);
                assert_eq!(extra.take_reply(&mut out), Err(TransportError::Frame));
                assert!(out.is_empty());
            }
        }
    }

    #[test]
    fn synchronous_reply_boundaries_are_checked_before_copying() {
        let mut transport = Pending::new();
        let bytes = [0, 0, 0, 1, 7, 0];
        let p = bytes.as_ptr();
        // SAFETY: all in-range inputs are live slices of bytes. Invalid ranges are rejected before access.
        unsafe {
            assert_eq!(transport.accept_reply(core::ptr::null(), 0), Ok(()));
            assert_eq!(transport.accept_reply(core::ptr::null(), 1), Err(TransportError::Frame));
            assert_eq!(transport.accept_reply(p, usize::MAX), Err(TransportError::Frame));
            assert_eq!(transport.accept_reply(p, 4), Err(TransportError::Frame));
            assert_eq!(transport.accept_reply(p, 6), Err(TransportError::Frame));
            assert_eq!(transport.accept_reply(p, 5), Ok(()));
            assert_eq!(transport.accept_reply(p, 5), Err(TransportError::Frame));
        }
        assert_eq!(&transport.bytes[..], &bytes[..5]);
    }
}
