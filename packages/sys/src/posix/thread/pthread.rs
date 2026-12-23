//! pthreads on macOS: the thread handle and its opaque types, keys (a thread's value under a
//! key, with a destructor run as the thread ends), the calling thread's stack and id, names,
//! the signal mask, and the QoS classes. Declared from pthread.h (libpthread in libSystem).
//!
//! On Linux pthreads are the C library's, with no kernel form, and are not offered: blaze-sys
//! references no C-library symbol there. What a Linux caller uses instead:
//!
//! - the calling thread's id: [`thread_id`] (`gettid`, [`crate::linux::sample::gettid`]);
//! - a signal to one thread: `crate::linux::signal::tgkill` with that id and
//!   [`crate::linux::getpid`];
//! - the signal mask: [`crate::linux::rt_sigprocmask`];
//! - a thread's value under a key: the thread pointer, or blaze's own per-thread word
//!   (sys.md, "threads");
//! - a thread's stack: its bounds as the thread was made (the creator's mapping), or the
//!   mapping in `/proc/self/maps` that holds the stack pointer;
//! - a lock and a condition: the futex ([`crate::linux::futex_wait_bitset`],
//!   [`crate::linux::futex_wake`]);
//! - a thread's name: `prctl(PR_GET_NAME)` ([`crate::linux::prctl`]) or
//!   `/proc/thread-self/comm`.

#[cfg(target_os = "macos")]
use core::ffi::c_char;
use core::ffi::{c_int, c_uint, c_ulong, c_void};
use core::mem::{align_of, size_of};

use crate::Errno;
#[cfg(target_os = "macos")]
use crate::posix::signal::sigset_t;
#[cfg(target_os = "macos")]
use crate::posix::types::size_t;

/// A thread, as pthreads names it: a pointer to the library's own record
/// (`struct _opaque_pthread_t *`, sys/_pthread/_pthread_t.h).
///
/// replaces libc::pthread_t
#[cfg(target_os = "macos")]
pub type pthread_t = *mut c_void;

/// A thread, as pthreads names it on Linux (`unsigned long`, bits/pthreadtypes.h).
///
/// replaces libc::pthread_t
#[cfg(target_os = "linux")]
pub type pthread_t = c_ulong;

/// A key of thread-specific data: `unsigned long` on macOS (sys/_pthread/_pthread_key_t.h).
///
/// replaces libc::pthread_key_t
#[cfg(target_os = "macos")]
pub type pthread_key_t = c_ulong;

/// A key of thread-specific data: `unsigned int` on Linux (bits/pthreadtypes.h).
///
/// replaces libc::pthread_key_t
#[cfg(target_os = "linux")]
pub type pthread_key_t = c_uint;

/// A key's destructor: run with the thread's non-null value as the thread ends.
pub type pthread_key_destructor = Option<unsafe extern "C" fn(*mut c_void)>;

/// A thread's entry: `void *(*)(void *)`.
pub type pthread_start = extern "C" fn(*mut c_void) -> *mut c_void;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const LINUX_PTHREAD_ATTR_WORDS: usize = 7;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const LINUX_PTHREAD_ATTR_WORDS: usize = 8;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const LINUX_SIZEOF_PTHREAD_MUTEX_T: usize = 40;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const LINUX_SIZEOF_PTHREAD_MUTEX_T: usize = 48;

/// `pthread_attr_t` (bits/pthreadtypes.h, Linux glibc: 56 bytes on x86-64, 64 bytes on aarch64,
/// aligned to 8).
///
/// replaces libc::pthread_attr_t
#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
#[repr(C)]
pub struct pthread_attr_t {
    __size: [u64; LINUX_PTHREAD_ATTR_WORDS],
}

#[cfg(target_os = "linux")]
impl pthread_attr_t {
    /// All zero: the out-parameter `pthread_attr_init` fills.
    pub const ZERO: pthread_attr_t = pthread_attr_t { __size: [0; LINUX_PTHREAD_ATTR_WORDS] };
}

/// `pthread_mutex_t` (bits/pthreadtypes.h, Linux glibc: 40 bytes on x86-64, 48 bytes on aarch64,
/// aligned to 8).
///
/// replaces libc::pthread_mutex_t
#[cfg(target_os = "linux")]
#[repr(C, align(8))]
pub struct pthread_mutex_t {
    size: [u8; LINUX_SIZEOF_PTHREAD_MUTEX_T],
}

/// `pthread_cond_t` (bits/pthreadtypes.h, Linux glibc: 48 bytes on x86-64 and aarch64,
/// aligned to 8).
///
/// replaces libc::pthread_cond_t
#[cfg(target_os = "linux")]
#[repr(C, align(8))]
pub struct pthread_cond_t {
    size: [u8; 48],
}

/// `PTHREAD_MUTEX_INITIALIZER` (pthread.h, Linux glibc): all zeros.
///
/// replaces libc::PTHREAD_MUTEX_INITIALIZER
#[cfg(target_os = "linux")]
pub const PTHREAD_MUTEX_INITIALIZER: pthread_mutex_t =
    pthread_mutex_t { size: [0; LINUX_SIZEOF_PTHREAD_MUTEX_T] };

/// `PTHREAD_COND_INITIALIZER` (pthread.h, Linux glibc): all zeros.
///
/// replaces libc::PTHREAD_COND_INITIALIZER
#[cfg(target_os = "linux")]
pub const PTHREAD_COND_INITIALIZER: pthread_cond_t = pthread_cond_t { size: [0; 48] };

// bits/pthreadtypes.h, Linux glibc (x86-64 and aarch64).
#[cfg(target_os = "linux")]
const _: () = {
    assert!(size_of::<pthread_t>() == 8);
    assert!(align_of::<pthread_t>() == 8);
    assert!(size_of::<pthread_key_t>() == 4);
    assert!(align_of::<pthread_key_t>() == 4);
    #[cfg(target_arch = "x86_64")]
    {
        assert!(size_of::<pthread_attr_t>() == 56);
        assert!(size_of::<pthread_mutex_t>() == 40);
    }
    #[cfg(target_arch = "aarch64")]
    {
        assert!(size_of::<pthread_attr_t>() == 64);
        assert!(size_of::<pthread_mutex_t>() == 48);
    }
    assert!(align_of::<pthread_attr_t>() == 8);
    assert!(align_of::<pthread_mutex_t>() == 8);
    assert!(size_of::<pthread_cond_t>() == 48);
    assert!(align_of::<pthread_cond_t>() == 8);
};

#[cfg(target_os = "linux")]
// SAFETY: glibc pthread.h uses the checked opaque layouts above. Only the argument-free
// pthread_self is safe. Callers own key, lock, callback and thread argument lifetimes.
unsafe extern "C" {
    /// `pthread_self` (pthread.h, glibc): the calling thread's handle. Declaration only (never
    /// called from blaze-sys itself, so `libblaze_sys.rlib` references no C-library symbol on
    /// Linux).
    ///
    /// replaces libc::pthread_self
    #[blaze::noalloc(trusted = "POSIX pthread_self C query")]
    #[blaze::nopanic(trusted = "POSIX pthread_self C query")]
    #[blaze::nonblocking(trusted = "POSIX pthread_self never blocks")]
    pub safe fn pthread_self() -> pthread_t;

    /// `pthread_create` (pthread.h, glibc): starts a thread running `start(arg)`. Declaration
    /// only (never called from blaze-sys itself, so `libblaze_sys.rlib` references no C-library
    /// symbol on Linux).
    ///
    /// replaces libc::pthread_create
    #[blaze::noalloc(trusted = "POSIX pthread_create C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_create C call")]
    pub fn pthread_create(
        thread: *mut pthread_t,
        attr: *const pthread_attr_t,
        start: pthread_start,
        arg: *mut c_void,
    ) -> c_int;

    /// `pthread_key_create` (pthread.h, glibc): a new key written to `key`, its value null in
    /// every thread; the error's number returned (`EAGAIN` when the process has no key left).
    /// Declaration only (never called from blaze-sys itself, so `libblaze_sys.rlib` references
    /// no C-library symbol on Linux).
    ///
    /// replaces libc::pthread_key_create
    #[blaze::noalloc(trusted = "POSIX pthread_key_create C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_key_create C call")]
    pub fn pthread_key_create(key: *mut pthread_key_t, destructor: pthread_key_destructor) -> c_int;

    /// `pthread_key_delete` (pthread.h, glibc): `key` given back; no destructor runs.
    /// Declaration only (never called from blaze-sys itself, so `libblaze_sys.rlib` references
    /// no C-library symbol on Linux).
    ///
    /// replaces libc::pthread_key_delete
    #[blaze::noalloc(trusted = "POSIX pthread_key_delete C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_key_delete C call")]
    pub fn pthread_key_delete(key: pthread_key_t) -> c_int;

    /// `pthread_getspecific` (pthread.h, glibc): the calling thread's value under `key`.
    /// Declaration only (never called from blaze-sys itself, so `libblaze_sys.rlib` references
    /// no C-library symbol on Linux).
    ///
    /// replaces libc::pthread_getspecific
    #[blaze::noalloc(trusted = "POSIX pthread_getspecific C query")]
    #[blaze::nopanic(trusted = "POSIX pthread_getspecific C query")]
    #[blaze::nonblocking(trusted = "POSIX pthread_getspecific never blocks")]
    pub fn pthread_getspecific(key: pthread_key_t) -> *mut c_void;

    /// `pthread_setspecific` (pthread.h, glibc): sets the calling thread's value under `key`.
    /// Declaration only (never called from blaze-sys itself, so `libblaze_sys.rlib` references
    /// no C-library symbol on Linux).
    ///
    /// replaces libc::pthread_setspecific
    #[blaze::noalloc(trusted = "POSIX pthread_setspecific C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_setspecific C call")]
    pub fn pthread_setspecific(key: pthread_key_t, value: *const c_void) -> c_int;

    /// `pthread_mutex_lock` (pthread.h, glibc). Declaration only (never called from blaze-sys
    /// itself, so `libblaze_sys.rlib` references no C-library symbol on Linux).
    ///
    /// replaces libc::pthread_mutex_lock
    #[blaze::noalloc(trusted = "POSIX pthread_mutex_lock C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_mutex_lock C call")]
    pub fn pthread_mutex_lock(mutex: *mut pthread_mutex_t) -> c_int;

    /// `pthread_mutex_unlock` (pthread.h, glibc). Declaration only (never called from blaze-sys
    /// itself, so `libblaze_sys.rlib` references no C-library symbol on Linux).
    ///
    /// replaces libc::pthread_mutex_unlock
    #[blaze::noalloc(trusted = "POSIX pthread_mutex_unlock C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_mutex_unlock C call")]
    pub fn pthread_mutex_unlock(mutex: *mut pthread_mutex_t) -> c_int;

    /// `pthread_cond_wait` (pthread.h, glibc). Declaration only (never called from blaze-sys
    /// itself, so `libblaze_sys.rlib` references no C-library symbol on Linux).
    ///
    /// replaces libc::pthread_cond_wait
    #[blaze::noalloc(trusted = "POSIX pthread_cond_wait C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_cond_wait C call")]
    pub fn pthread_cond_wait(cond: *mut pthread_cond_t, mutex: *mut pthread_mutex_t) -> c_int;

    /// `pthread_cond_signal` (pthread.h, glibc). Declaration only (never called from blaze-sys
    /// itself, so `libblaze_sys.rlib` references no C-library symbol on Linux).
    ///
    /// replaces libc::pthread_cond_signal
    #[blaze::noalloc(trusted = "POSIX pthread_cond_signal C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_cond_signal C call")]
    pub fn pthread_cond_signal(cond: *mut pthread_cond_t) -> c_int;
}

// ---------------------------------------------------------------------------------------------
// The opaque types. Only their size and alignment are the ABI; the bytes are the library's.
// ---------------------------------------------------------------------------------------------

/// `pthread_attr_t` (sys/_pthread/_pthread_types.h, macOS 64-bit: a `long` signature and 56
/// bytes).
///
/// replaces libc::pthread_attr_t
#[cfg(target_os = "macos")]
#[derive(Clone, Copy)]
#[repr(C)]
pub struct pthread_attr_t {
    sig: core::ffi::c_long,
    opaque: [u8; 56],
}

#[cfg(target_os = "macos")]
impl pthread_attr_t {
    /// All zero: the out-parameter `pthread_attr_init` fills. Not an attribute any other call
    /// may read until it has.
    pub const ZERO: pthread_attr_t = pthread_attr_t { sig: 0, opaque: [0; 56] };
}

/// `pthread_mutex_t` (sys/_pthread/_pthread_types.h, macOS 64-bit: a `long` signature and 56
/// bytes).
///
/// replaces libc::pthread_mutex_t
#[cfg(target_os = "macos")]
#[repr(C)]
pub struct pthread_mutex_t {
    sig: core::ffi::c_long,
    opaque: [u8; 56],
}

/// `pthread_cond_t` (sys/_pthread/_pthread_types.h, macOS 64-bit: a `long` signature and 40
/// bytes).
///
/// replaces libc::pthread_cond_t
#[cfg(target_os = "macos")]
#[repr(C)]
pub struct pthread_cond_t {
    sig: core::ffi::c_long,
    opaque: [u8; 40],
}

/// `PTHREAD_MUTEX_INITIALIZER` (pthread.h): the signature `_PTHREAD_MUTEX_SIG_init`
/// (0x32AAABA7) and zeros.
///
/// replaces libc::PTHREAD_MUTEX_INITIALIZER
#[cfg(target_os = "macos")]
pub const PTHREAD_MUTEX_INITIALIZER: pthread_mutex_t = pthread_mutex_t { sig: 0x32AA_ABA7, opaque: [0; 56] };

/// `PTHREAD_COND_INITIALIZER` (pthread.h): the signature `_PTHREAD_COND_SIG_init`
/// (0x3CB0B1BB) and zeros.
///
/// replaces libc::PTHREAD_COND_INITIALIZER
#[cfg(target_os = "macos")]
pub const PTHREAD_COND_INITIALIZER: pthread_cond_t = pthread_cond_t { sig: 0x3CB0_B1BB, opaque: [0; 40] };

// sys/_pthread/_pthread_types.h, macOS arm64.
#[cfg(target_os = "macos")]
const _: () = {
    assert!(size_of::<pthread_attr_t>() == 64);
    assert!(align_of::<pthread_attr_t>() == 8);
    assert!(size_of::<pthread_mutex_t>() == 64);
    assert!(align_of::<pthread_mutex_t>() == 8);
    assert!(size_of::<pthread_cond_t>() == 48);
    assert!(align_of::<pthread_cond_t>() == 8);
    assert!(size_of::<pthread_t>() == 8);
    assert!(size_of::<pthread_key_t>() == 8);
};

// ---------------------------------------------------------------------------------------------
// The declarations. Those the cold table defines are below, as calls of it with the header's
// signature.
// ---------------------------------------------------------------------------------------------

#[cfg(target_os = "macos")]
// SAFETY: Darwin pthread.h uses pointer handles and the checked opaque layouts above.
// Only pthread_self needs no live handle, valid buffers or synchronization from the caller.
unsafe extern "C" {
    /// `pthread_self` (pthread.h): the calling thread. Cannot fail.
    ///
    /// replaces libc::pthread_self
    #[blaze::noalloc(trusted = "POSIX pthread_self C query")]
    #[blaze::nopanic(trusted = "POSIX pthread_self C query")]
    #[blaze::nonblocking(trusted = "POSIX pthread_self never blocks")]
    pub safe fn pthread_self() -> pthread_t;

    /// `pthread_kill` (signal.h): `signal` sent to `thread` of this process; the error's number
    /// returned (0 for none). Linux's kernel form is `crate::linux::signal::tgkill`.
    ///
    /// replaces libc::pthread_kill
    #[blaze::noalloc(trusted = "POSIX pthread_kill C syscall")]
    #[blaze::nopanic(trusted = "POSIX pthread_kill C syscall")]
    pub fn pthread_kill(thread: pthread_t, signal: c_int) -> c_int;

    /// `pthread_sigmask` (signal.h): the calling thread's signal mask changed by `how`
    /// (`SIG_BLOCK`, `SIG_UNBLOCK`, `SIG_SETMASK`) with `set` (null: unchanged), the old one
    /// written to `old` (null: not asked); the error's number returned. Linux's kernel form is
    /// [`crate::linux::rt_sigprocmask`].
    ///
    /// replaces libc::pthread_sigmask
    #[blaze::noalloc(trusted = "POSIX pthread_sigmask C syscall")]
    #[blaze::nopanic(trusted = "POSIX pthread_sigmask C syscall")]
    pub fn pthread_sigmask(how: c_int, set: *const sigset_t, old: *mut sigset_t) -> c_int;

    /// `pthread_key_create` (pthread.h): a new key written to `key`, its value null in every
    /// thread; the error's number returned (`EAGAIN` when the process has no key left).
    ///
    /// replaces libc::pthread_key_create
    #[blaze::noalloc(trusted = "POSIX pthread_key_create C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_key_create C call")]
    pub fn pthread_key_create(key: *mut pthread_key_t, destructor: pthread_key_destructor) -> c_int;

    /// `pthread_key_delete` (pthread.h): `key` given back; no destructor runs.
    ///
    /// replaces libc::pthread_key_delete
    #[blaze::noalloc(trusted = "POSIX pthread_key_delete C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_key_delete C call")]
    pub fn pthread_key_delete(key: pthread_key_t) -> c_int;

    /// `pthread_getspecific` (pthread.h): the calling thread's value under `key` (null where
    /// none was set).
    ///
    /// replaces libc::pthread_getspecific
    #[blaze::noalloc(trusted = "POSIX pthread_getspecific C query")]
    #[blaze::nopanic(trusted = "POSIX pthread_getspecific C query")]
    #[blaze::nonblocking(trusted = "POSIX pthread_getspecific never blocks")]
    pub fn pthread_getspecific(key: pthread_key_t) -> *mut c_void;

    /// `pthread_setspecific` (pthread.h): the calling thread's value under `key` set.
    ///
    /// replaces libc::pthread_setspecific
    #[blaze::noalloc(trusted = "POSIX pthread_setspecific C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_setspecific C call")]
    pub fn pthread_setspecific(key: pthread_key_t, value: *const c_void) -> c_int;

    /// `pthread_mutex_lock` (pthread.h).
    ///
    /// replaces libc::pthread_mutex_lock
    #[blaze::noalloc(trusted = "POSIX pthread_mutex_lock C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_mutex_lock C call")]
    pub fn pthread_mutex_lock(mutex: *mut pthread_mutex_t) -> c_int;

    /// `pthread_mutex_unlock` (pthread.h).
    ///
    /// replaces libc::pthread_mutex_unlock
    #[blaze::noalloc(trusted = "POSIX pthread_mutex_unlock C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_mutex_unlock C call")]
    pub fn pthread_mutex_unlock(mutex: *mut pthread_mutex_t) -> c_int;

    /// `pthread_cond_signal` (pthread.h): one waiter of `cond` woken.
    ///
    /// replaces libc::pthread_cond_signal
    #[blaze::noalloc(trusted = "POSIX pthread_cond_signal C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_cond_signal C call")]
    pub fn pthread_cond_signal(cond: *mut pthread_cond_t) -> c_int;

    /// `pthread_cond_wait` (pthread.h): `mutex` (held) released while the thread waits on
    /// `cond`, and held again before it returns. A wake may be spurious.
    ///
    /// replaces libc::pthread_cond_wait
    #[blaze::noalloc(trusted = "POSIX pthread_cond_wait C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_cond_wait C call")]
    pub fn pthread_cond_wait(cond: *mut pthread_cond_t, mutex: *mut pthread_mutex_t) -> c_int;

    /// `pthread_attr_getstack` (pthread.h): the lowest address and the size of the stack an
    /// attribute names.
    ///
    /// replaces libc::pthread_attr_getstack
    #[blaze::noalloc(trusted = "POSIX pthread_attr_getstack C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_attr_getstack C call")]
    pub fn pthread_attr_getstack(attr: *const pthread_attr_t, low: *mut *mut c_void, size: *mut size_t) -> c_int;

    /// `pthread_getname_np` (pthread.h, macOS 10.6): `thread`'s name, NUL-terminated, into
    /// `name` of `len` bytes (`ERANGE` where it does not fit).
    ///
    /// replaces libc::pthread_getname_np
    #[blaze::noalloc(trusted = "POSIX pthread_getname_np C call")]
    #[blaze::nopanic(trusted = "POSIX pthread_getname_np C call")]
    pub fn pthread_getname_np(thread: pthread_t, name: *mut c_char, len: size_t) -> c_int;

    /// `pthread_get_stackaddr_np` (pthread.h, macOS): the top of `thread`'s stack (it grows
    /// down from it).
    ///
    /// replaces libc::pthread_get_stackaddr_np
    #[blaze::noalloc(trusted = "macOS pthread_get_stackaddr_np C query")]
    #[blaze::nopanic(trusted = "macOS pthread_get_stackaddr_np C query")]
    pub fn pthread_get_stackaddr_np(thread: pthread_t) -> *mut c_void;

    /// `pthread_get_stacksize_np` (pthread.h, macOS): its stack's size in bytes.
    ///
    /// replaces libc::pthread_get_stacksize_np
    #[blaze::noalloc(trusted = "macOS pthread_get_stacksize_np C query")]
    #[blaze::nopanic(trusted = "macOS pthread_get_stacksize_np C query")]
    pub fn pthread_get_stacksize_np(thread: pthread_t) -> size_t;

    /// `pthread_threadid_np` (pthread.h, macOS 10.6): the system-wide 64-bit id of `thread`
    /// (null: the calling thread) into `id`.
    ///
    /// replaces libc::pthread_threadid_np
    #[blaze::noalloc(trusted = "macOS pthread_threadid_np C query")]
    #[blaze::nopanic(trusted = "macOS pthread_threadid_np C query")]
    #[blaze::nonblocking(trusted = "macOS pthread_threadid_np never blocks")]
    pub fn pthread_threadid_np(thread: pthread_t, id: *mut u64) -> c_int;

    /// `pthread_mach_thread_np` (pthread.h, macOS): `thread`'s Mach port in this task.
    ///
    /// replaces libc::pthread_mach_thread_np
    #[blaze::noalloc(trusted = "macOS pthread_mach_thread_np C query")]
    #[blaze::nopanic(trusted = "macOS pthread_mach_thread_np C query")]
    #[blaze::nonblocking(trusted = "macOS pthread_mach_thread_np never blocks")]
    pub fn pthread_mach_thread_np(thread: pthread_t) -> super::mach::mach_port_t;

    /// `pthread_from_mach_thread_np` (pthread.h, macOS): the pthread of a Mach thread port of
    /// this task; null for a thread pthreads did not make.
    ///
    /// replaces libc::pthread_from_mach_thread_np
    #[blaze::noalloc(trusted = "macOS pthread_from_mach_thread_np C query")]
    #[blaze::nopanic(trusted = "macOS pthread_from_mach_thread_np C query")]
    pub fn pthread_from_mach_thread_np(port: super::mach::mach_port_t) -> pthread_t;

    /// `pthread_get_qos_class_np` (pthread/qos.h, macOS 10.10): `thread`'s QoS class (a
    /// `qos_class_t`, an `unsigned int`) and its relative priority.
    ///
    /// replaces libc::pthread_get_qos_class_np
    #[blaze::noalloc(trusted = "macOS pthread_get_qos_class_np C query")]
    #[blaze::nopanic(trusted = "macOS pthread_get_qos_class_np C query")]
    pub fn pthread_get_qos_class_np(thread: pthread_t, class: *mut c_uint, relative: *mut c_int) -> c_int;
}

/// `pthread_create` (pthread.h): a thread running `start(arg)`, its handle written to `thread`;
/// `attr` null for the defaults. The error's number returned. Through the cold table.
///
/// # Safety
///
/// `thread` is exclusively writable and disjoint from null or initialized `attr`. The new
/// thread may start before this call returns. Keep its code, stack and argument storage
/// live and synchronize all shared accesses until it finishes. Join or detach on success.
///
/// replaces libc::pthread_create
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn pthread_create(thread: *mut pthread_t, attr: *const pthread_attr_t, start: pthread_start, arg: *mut c_void) -> c_int {
    // SAFETY: the caller's contract. The cold entry is libSystem's `pthread_create`; its
    // `pthread_t *` is `*mut *mut c_void` (a `pthread_t` is a pointer) and its attribute a
    // `*const c_void`, the same pointers.
    unsafe { crate::macos::cold::pthread_create(thread, attr.cast(), start, arg) }
}

/// `pthread_attr_destroy` (pthread.h). Through the cold table.
///
/// # Safety
///
/// `attr` is exclusively writable, initialized, and never reused until reinitialized.
///
/// replaces libc::pthread_attr_destroy
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn pthread_attr_destroy(attr: *mut pthread_attr_t) -> c_int {
    // SAFETY: the caller provides exclusive access to an initialized attribute. The cast preserves its address.
    unsafe { crate::macos::cold::pthread_attr_destroy(attr.cast()) }
}

/// `pthread_set_qos_class_self_np(class, relative)` (pthread/qos.h, macOS 10.10): the calling
/// thread's QoS class (a `qos_class_t`, as its `unsigned int`) and relative priority (0 or
/// below, to `QOS_MIN_RELATIVE_PRIORITY`); the error's number returned. The cold table's
/// entry, re-exported.
///
/// replaces libc::pthread_set_qos_class_self_np
#[cfg(target_os = "macos")]
pub use crate::macos::cold::pthread_set_qos_class_self_np;

// ---------------------------------------------------------------------------------------------
// Typed wrappers.
// ---------------------------------------------------------------------------------------------

#[cfg(target_os = "macos")]
use crate::posix::returned;
#[cfg(target_os = "macos")]
use core::sync::atomic::{AtomicU64, Ordering};

// Darwin reserves low TSD indices before its 512 dynamic keys. Cover both banks,
// checking the actual index even if a future libpthread changes its allocation policy.
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
fn key_bit(key: pthread_key_t) -> Option<(&'static AtomicU64, u64)> {
    static LIVE: [AtomicU64; 16] = [const { AtomicU64::new(0) }; 16];
    let Ok(key) = u32::try_from(key) else { return None };
    let index = crate::u32_to_usize(key >> 6);
    Some((LIVE.get(index)?, 1u64.wrapping_shl(key)))
}

/// A new thread key with `destructor`: `pthread_key_create`. [`Errno::Again`] when the
/// process has used all of its keys. Used by blaze-launch-rt's thread-local tables and
/// blaze-ladder's TLS index. macOS only.
///
/// replaces libc::pthread_key_create (the typed form)
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn key_create(destructor: pthread_key_destructor) -> Result<pthread_key_t, Errno> {
    let mut key: pthread_key_t = 0;
    // SAFETY: the output is exclusive. All values start null, so only an unsafe
    // setspecific call can enable the C-ABI destructor for a thread.
    returned(unsafe { pthread_key_create(core::ptr::addr_of_mut!(key), destructor) })?;
    let Some((word, mask)) = key_bit(key) else {
        // SAFETY: this newly allocated key has never been published.
        returned(unsafe { pthread_key_delete(key) })?;
        return Err(Errno::Range);
    };
    word.fetch_or(mask, Ordering::Release);
    Ok(key)
}

/// `pthread_key_delete`: `key` given back; no destructor runs for values still set.
/// Only keys from [`key_create`] may be returned here. Use this function exclusively
/// to retire them. A reused numeric ID names the current key. macOS only.
///
/// replaces libc::pthread_key_delete (the typed form)
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn key_delete(key: pthread_key_t) -> Result<(), Errno> {
    let (word, mask) = key_bit(key).ok_or(Errno::Inval)?;
    if word.fetch_and(!mask, Ordering::Acquire) & mask == 0 {
        return Err(Errno::Inval);
    }
    // SAFETY: only one caller claims the bit published after creation. Darwin
    // does not run destructors on deletion and its sole error is an invalid key.
    returned(unsafe { pthread_key_delete(key) })
}

/// `pthread_setspecific`: the calling thread's value under `key` set. [`Errno::NoMem`] where
/// the library could not grow the thread's table. macOS only.
///
/// # Safety
///
/// `key` came from [`key_create`] and was not deleted (POSIX leaves any other key undefined),
/// exclude deletion during the call, and keep the value and destructor valid until replacement,
/// deletion or completion of all destructor calls on this thread.
///
/// replaces libc::pthread_setspecific (the typed form)
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn set_specific(key: pthread_key_t, value: *const c_void) -> Result<(), Errno> {
    // SAFETY: the caller excludes deletion and supplies a value valid through the last destructor call.
    returned(unsafe { pthread_setspecific(key, value) })
}

/// The range of a thread's stack: `[low, high)`, the stack growing down from `high`. On Linux
/// the value a thread's creator or `/proc/self/maps` gives (blaze-sys has no call for it).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StackRange {
    /// Its lowest address (the guard page is below it).
    pub low: usize,
    /// One past its highest address.
    pub high: usize,
}

/// The calling thread's stack: `pthread_get_stackaddr_np` and `pthread_get_stacksize_np`
/// (which cannot fail). Used by the fault reports, the profilers' walks and the scheduler's
/// stack checks. macOS only: on Linux a thread's stack is the C library's record, with no
/// kernel form; take it from the thread's creation or from `/proc/self/maps`.
///
/// replaces libc::pthread_get_stackaddr_np with libc::pthread_get_stacksize_np (macOS), the
/// typed form
/// replaces libc::pthread_getattr_np (with pthread_attr_getstack: blaze_sys::posix::thread::this_thread_stack on macOS; Linux has no kernel form, glibc's record of the thread)
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn this_thread_stack() -> Result<StackRange, Errno> {
    let me = pthread_self();
    // SAFETY: `me` is the calling thread, alive for the call; both read its own record.
    let (top, size) = unsafe { (pthread_get_stackaddr_np(me), pthread_get_stacksize_np(me)) };
    let high = top.addr();
    let low = high.checked_sub(size).ok_or(Errno::Range)?;
    if low == high { return Err(Errno::Range); }
    Ok(StackRange { low, high })
}

#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
fn find_byte(bytes: &[u8], needle: u8) -> Option<usize> {
    let mut index = 0usize;
    while let Some(&byte) = bytes.get(index) {
        if byte == needle {
            return Some(index);
        }
        index = index.wrapping_add(1);
    }
    None
}

#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
fn parse_hex_usize(bytes: &[u8]) -> Option<usize> {
    if bytes.is_empty() {
        return None;
    }
    let mut value = 0usize;
    for &b in bytes {
        let digit = match b {
            b'0'..=b'9' => usize::from(b.wrapping_sub(b'0')),
            b'a'..=b'f' => usize::from(b.wrapping_sub(b'a').wrapping_add(10)),
            b'A'..=b'F' => usize::from(b.wrapping_sub(b'A').wrapping_add(10)),
            _ => return None,
        };
        value = value.checked_mul(16)?.checked_add(digit)?;
    }
    Some(value)
}

#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
fn parse_maps_line(line: &[u8], sp: usize) -> Option<StackRange> {
    let dash = find_byte(line, b'-')?;
    let after_dash = line.get(dash.saturating_add(1)..)?;
    let space = find_byte(after_dash, b' ')?;
    let low = parse_hex_usize(line.get(..dash)?)?;
    let high = parse_hex_usize(after_dash.get(..space)?)?;
    (low <= sp && sp < high).then_some(StackRange { low, high })
}

/// The calling thread's stack on Linux: `[low, high)` of the mapping in `/proc/self/maps` that
/// holds the current stack pointer, read via raw `openat`/`read` syscalls with no allocation and
/// no C-library symbol. Because glibc places a `PROT_NONE` guard page directly below every thread
/// stack's `rw-p` VMA, `[low, high)` excludes the guard page just as `pthread_getattr_np` +
/// `pthread_attr_getstack` do, and for the main thread returns the actually mapped `[stack]` VMA.
///
/// replaces libc::pthread_getattr_np with libc::pthread_attr_getstack (Linux), the typed form
#[cfg(target_os = "linux")]
#[inline(never)]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn this_thread_stack() -> Result<StackRange, Errno> {
    use crate::linux::{CWD, OpenFlags, openat, read};

    let local = 0u8;
    let sp = core::hint::black_box(core::ptr::addr_of!(local)).addr();
    let file = openat(
        CWD,
        crate::Path::new(const { crate::cstr_from_nul(b"/proc/self/maps\0") }),
        OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC),
        0,
    )?;

    const BUF_LEN: usize = 4096;
    const MAX_READS: usize = 65_536;
    let mut buf = [0u8; BUF_LEN];
    let mut filled = 0usize;
    let mut skipping_long_line = false;

    for _ in 0..MAX_READS {
        let Some(dst) = buf.get_mut(filled..) else {
            return Err(Errno::Range);
        };
        let got = match read(file.fd(), dst) {
            Ok(n) => n,
            Err(Errno::Intr) => continue,
            Err(err) => return Err(err),
        };
        if got == 0 {
            if !skipping_long_line {
                if let Some(range) = buf.get(..filled).and_then(|line| parse_maps_line(line, sp)) {
                    return Ok(range);
                }
            }
            return Err(Errno::NoEnt);
        }
        filled = filled.saturating_add(got);

        let mut start = 0usize;
        while let Some(rest) = buf.get(start..filled) {
            let Some(nl_offset) = find_byte(rest, b'\n') else {
                break;
            };
            if skipping_long_line {
                skipping_long_line = false;
            } else if let Some(range) = rest.get(..nl_offset).and_then(|line| parse_maps_line(line, sp)) {
                return Ok(range);
            }
            start = start.saturating_add(nl_offset).saturating_add(1);
        }

        let remaining = filled.saturating_sub(start);
        if remaining == BUF_LEN {
            if !skipping_long_line {
                if let Some(range) = parse_maps_line(&buf, sp) {
                    return Ok(range);
                }
            }
            skipping_long_line = true;
            filled = 0;
        } else if start > 0 {
            let mut i = 0usize;
            while i < remaining {
                let byte = buf.get(start.saturating_add(i)).copied().unwrap_or(0);
                if let Some(slot) = buf.get_mut(i) {
                    *slot = byte;
                }
                i = i.saturating_add(1);
            }
            filled = remaining;
        }
    }
    Err(Errno::NoEnt)
}

/// The calling thread's stack high water: the bytes from its top ([`StackRange::high`]) down to
/// the lowest word of it that is not zero. A thread's stack is a fresh mapping on macOS (pthreads
/// maps it per thread, zero-filled, its guard page below [`StackRange::low`]), so a word below
/// every frame the thread ever had reads zero: the scan goes up from `low` to the first word
/// written. A frame's lowest words may be zero themselves, so the mark is a lower bound short by
/// at most one frame's unwritten tail. Meant for a thread made for the measurement (a test's
/// check on a thread of a stated stack): on a thread that reuses a stack it reads the reuse.
/// Reads the range below the caller's frame: `range.high - low` bytes at most, word by word.
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn stack_high_water() -> Result<usize, Errno> {
    let range = this_thread_stack()?;
    let mut words = [0usize; 256];
    let mut copied = 0u64;
    let below = words.as_ptr().addr().min(core::ptr::addr_of!(copied).addr());
    if below < range.low || below >= range.high {
        return Err(Errno::Range);
    }
    let word = size_of::<usize>();
    let mut at = range.low;
    loop {
        let remaining = below.saturating_sub(at).checked_div(word).ok_or(Errno::Range)?;
        if remaining == 0 {
            break;
        }
        let count = remaining.min(words.len());
        let bytes = crate::usize_to_u64(count.saturating_mul(word));
        copied = 0;
        // SAFETY: Mach samples numeric VM addresses, including dead or uninitialized
        // stack slots, without a Rust load. Both outputs are exclusive and above the
        // source. The bounded copy must fill every inspected word before use.
        let status = unsafe {
            crate::macos::cold::read_vm(
                super::mach_task_self(), crate::usize_to_u64(at), bytes,
                crate::usize_to_u64(words.as_mut_ptr().expose_provenance()), core::ptr::addr_of_mut!(copied),
            )
        };
        if status != 0 || copied != bytes {
            return Err(Errno::Fault);
        }
        for &value in words.get(..count).ok_or(Errno::Range)? {
            if value != 0 {
                return Ok(range.high.saturating_sub(at));
            }
            at = at.saturating_add(word);
        }
    }
    Ok(range.high.saturating_sub(below))
}

/// The calling thread's system-wide id: `gettid` on Linux ([`crate::linux::sample::gettid`],
/// a system call), `pthread_threadid_np(NULL)` on macOS. Cannot fail. Used by the profilers'
/// samples.
///
/// replaces libc::gettid (Linux) and libc::pthread_threadid_np (macOS), the typed form
#[blaze::noalloc]
#[blaze::nopanic]
#[blaze::nonblocking]
pub fn thread_id() -> u64 {
    #[cfg(target_os = "macos")]
    {
        let mut id = 0u64;
        // SAFETY: a null thread is the calling one; `id` is a live local written once.
        unsafe { pthread_threadid_np(core::ptr::null_mut(), core::ptr::addr_of_mut!(id)) };
        id
    }
    #[cfg(target_os = "linux")]
    {
        u64::from_ne_bytes(i64::from(crate::linux::sample::gettid()).to_ne_bytes())
    }
}
