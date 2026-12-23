//! Threads, the dynamic loader, and what the process asks of its host (D180): pthreads and
//! their keys, `dlopen`/`dlsym`/`dladdr` and the image lists, `sysconf`, `uname`, the user
//! database, resource limits and usage, CPU affinity, and on macOS the Mach and libproc calls
//! the profilers read.
//!
//! On Linux nothing here references a C-library symbol: every call is the kernel's, by system
//! call ([`crate::linux::host`], [`crate::linux::getpid`], [`crate::linux::sample::gettid`]);
//! the page size and clock ticks are `crate::facts::Aux`'s, handed in. What has no kernel form (pthreads, the
//! dynamic loader, `getpwuid_r` and `passwd`, `sysconf`) is offered on macOS only; each file's
//! head says what a Linux caller uses instead. On macOS the floor is libSystem, declared here
//! or through the [`crate::macos::cold`] table (`getpid`, `geteuid`, `getrlimit`,
//! `pthread_create`, `sysctlbyname`, ...), which the functions here call or re-export with the
//! header's own signature.
//!
//! Each item keeps its C name and says what it replaces (`/// replaces libc::pthread_self`), so
//! a port greps `replaces libc::<name>`.
//!
//! Four files, all re-exported here so every path is `blaze_sys::posix::thread::<name>`:
//!
//! - `pthread`: on macOS `pthread_t`, its attribute, mutex and condition types, keys, the
//!   calling thread's stack, its name, its signal mask, QoS; on both, [`thread_id`].
//! - `dl` (macOS): `dlopen`, `dlsym`, `dlerror`, `dladdr` and `Dl_info`, `_dyld_*`.
//! - `host`: ids, the process group and session, `uname`,
//!   `rlimit`, `rusage`, Linux's `cpu_set_t` and affinity; macOS's `sysconf`, `confstr`,
//!   `passwd`, `AT_*` numbers and `sysctlbyname`.
//! - `mach` (macOS): Mach ports, `thread_info`, `task_info`, `mach_task_self`, libproc's
//!   `proc_pidinfo` and `proc_pid_rusage`.
//!
//! On macOS the C library's convention is kept in the declarations (a call returns -1 and sets
//! `errno`, or a pthread call returns the error's number); the typed wrappers beside them
//! return `Result<_, Errno>`, the error read through `crate::posix::signal::errno` (macOS
//! only). On Linux the typed wrappers take the error from the system call's result.
//!
//! Not declared here, on purpose: `syscall` and the `SYS_*` numbers. blaze-sys has no
//! `syscall(n, ...)` passthrough; each call is its typed wrapper in [`crate::linux`] and its
//! number is [`crate::linux::nr`]'s.

#![expect(non_camel_case_types, reason = "public types follow their system headers")]
#![cfg_attr(target_os = "linux", expect(non_snake_case, reason = "CPU_SET follows sched.h"))]

mod dl;
mod host;
#[cfg(target_os = "macos")]
mod mach;
mod pthread;

pub use dl::{Dl_info, RTLD_DEFAULT, dladdr, dlclose, dlerror, dlopen, dlsym};
#[cfg(target_os = "linux")]
pub use dl::{
    RTLD_GLOBAL, RTLD_LAZY, RTLD_LOCAL, RTLD_NOLOAD, RTLD_NOW, dl_iterate_phdr, dl_phdr_info,
};
#[cfg(target_os = "macos")]
pub use dl::{
    RtldFlags, RtldFlagsDomain, _dyld_get_image_header, _dyld_get_image_name,
    _dyld_get_image_vmaddr_slide, _dyld_image_count, address_info, symbol,
};
pub use host::{
    RLIMIT_NOFILE, RLIM_INFINITY, RUSAGE_SELF, _SC_GETPW_R_SIZE_MAX, _SC_NPROCESSORS_ONLN,
    _SC_PAGESIZE, geteuid, getpid, getppid, getpwuid_r, getsid, getuid, new_session, passwd,
    process_rusage, resource_limit, rlim_t, rlimit, rusage, set_process_group, sysconf,
    system_name, utsname,
};
#[cfg(target_os = "linux")]
pub use host::{CPU_SET, CPU_SETSIZE, affinity, cpu_set_t, set_affinity};
#[cfg(target_os = "macos")]
pub use host::{
    AT_FDCWD, AT_REMOVEDIR, AT_SYMLINK_FOLLOW, AT_SYMLINK_NOFOLLOW, _CS_DARWIN_USER_TEMP_DIR,
    _SC_CLK_TCK, confstr, getpwuid, getrlimit, setpgid, setsid, sysctl_bytes, sysctlbyname, uname,
};
#[cfg(target_os = "macos")]
pub use mach::{
    KERN_SUCCESS, PROC_VNODE_PATH_BYTES, RUSAGE_INFO_V4, in_sockinfo, in_sockinfo_v6,
    mach_msg_type_number_t, mach_port_t, mach_task_basic_info, mach_task_self, mach_task_self_,
    proc_fd_list_capacity, proc_fd_socket_info, proc_fd_vnode_path, proc_fdinfo, proc_fileinfo,
    proc_list_fds, proc_pid_rusage, proc_pidfdinfo, proc_pidinfo, proc_task_info, proc_taskinfo,
    rusage_info_t, rusage_info_v4, sockbuf_info, socket_fdinfo, socket_info, soi_proto, task_info,
    tcp_sockinfo, thread_act_t, thread_basic_info, thread_flavor_t, thread_info, vinfo_stat,
    vnode_fdinfowithpath, vnode_info, vnode_info_path,
};
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
pub use mach::{task_basic_info_self, thread_basic_info_of};
pub use pthread::{
    PTHREAD_COND_INITIALIZER, PTHREAD_MUTEX_INITIALIZER, StackRange, pthread_attr_t,
    pthread_cond_signal, pthread_cond_t, pthread_cond_wait, pthread_create, pthread_getspecific,
    pthread_key_create, pthread_key_delete, pthread_key_destructor, pthread_key_t,
    pthread_mutex_lock, pthread_mutex_t, pthread_mutex_unlock, pthread_self, pthread_setspecific,
    pthread_start, pthread_t, this_thread_stack, thread_id,
};
#[cfg(target_os = "macos")]
pub use pthread::{
    key_create, key_delete, pthread_attr_destroy, pthread_attr_getstack,
    pthread_from_mach_thread_np, pthread_get_qos_class_np, pthread_get_stackaddr_np,
    pthread_get_stacksize_np, pthread_getname_np, pthread_kill, pthread_mach_thread_np,
    pthread_set_qos_class_self_np, pthread_sigmask, pthread_threadid_np, set_specific,
    stack_high_water,
};

/// The comparison with the `libc` crate: every type's size, alignment and read offsets, every
/// constant's value, and the signatures that are the same. Deleted with the `libc`
/// dev-dependency (D180).
#[cfg(test)]
mod tests;
