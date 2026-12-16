//! THE SYSTEM LAYER OF A COMPILE-TIME CHILD (D175; comptime-native.md, "The system layer").
//! A proc macro or build script runs natively from blaze's code records in the launcher's
//! process; its code's outside C names are bound by the launcher, and for a compile-time run
//! ONLY through this crate:
//!
//! - [`find`] (table.rs): the table of every C name such code may name and how it is answered:
//!   the process's own definition ([`How::Own`]: memory, strings, unwinding, the one thread's
//!   locks), the same after an argument check ([`How::OwnChecked`]: `mmap`, `mprotect`), the
//!   layer's state ([`How::Local`]), a protocol call ([`How::Asks`]), a refusal with the real
//!   `errno` and a finding ([`How::Refused`]), or a data word ([`How::Data`]). A name with no
//!   row is refused at bind time: the wall.
//! - [`Sys`] (sys.rs): the sans-IO core (C5) holding descriptors, directory streams, the
//!   environment, the working directory and spawned commands, over blaze-comptime's guest
//!   machine.
//! - child.rs (feature `child`): the C functions themselves, the transport trait the launcher
//!   implements over its protocol descriptor, and `binding`, which the launcher's binder
//!   calls for each outside name.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes, default_field_values)]
#![cfg_attr(feature = "child", feature(c_variadic, thread_local))]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![cfg_attr(not(feature = "child"), deny(blaze::sans_io_core))]
#![cfg_attr(not(feature = "child"), deny(blaze::process_static))]
#![cfg_attr(not(feature = "child"), forbid(unsafe_code))]
#![cfg_attr(feature = "child", deny(unsafe_code))]

#[cfg(test)]
extern crate std;

mod errno;
mod plant;
mod sys;
mod table;

#[cfg(feature = "child")]
pub mod child;

#[cfg(feature = "export-c-abi")]
pub mod c_export;

#[cfg(test)]
mod tests;

pub use errno::{Errno, Os};
pub use plant::SysPlant;
pub use sys::{
    Consts, DirEnt, Fault, Fd, Kind, LINUX, Limits, MAC, PROT_READ, PROT_WRITE, Ret, StatOut, Sys, SysOpts, SysState, consts,
    mmap_allowed, mprotect_allowed,
};
pub use table::{BindRefused, How, NAMES, Name, On, Unbound, find};

/// Every C-ABI function symbol statically exported by `c_export` (feature `export-c-abi`) on
/// macOS (`On::Both | On::Mac`, all `Local`/`Asks`/`Refused`/`OwnChecked` rows in [`NAMES`]),
/// sorted by byte order. Exposed unconditionally (zero `unsafe`, zero exported C symbols) so
/// `native_module_compile.rs` (`is_overridable_outside_symbol`) and tests can query the closed
/// set without enabling `export-c-abi` in normal `blaze` builds.
pub const EXPORTED_C_NAMES_MAC: &[&str] = &[
    "CCRandomGenerateBytes",
    "_NSGetArgc",
    "_NSGetArgv",
    "_NSGetEnviron",
    "_NSGetExecutablePath",
    "_dyld_get_image_header",
    "_dyld_get_image_name",
    "_dyld_get_image_vmaddr_slide",
    "_dyld_image_count",
    "_exit",
    "abort",
    "accept",
    "arc4random_buf",
    "bind",
    "chdir",
    "chmod",
    "chown",
    "chroot",
    "clock_gettime",
    "close",
    "closedir",
    "confstr",
    "connect",
    "copyfile_state_alloc",
    "copyfile_state_free",
    "copyfile_state_get",
    "dirfd",
    "dlclose",
    "dlerror",
    "dlopen",
    "dlsym",
    "dup",
    "dup2",
    "execve",
    "execvp",
    "exit",
    "fchmod",
    "fchmodat",
    "fchown",
    "fclonefileat",
    "fcntl",
    "fcopyfile",
    "fdopendir",
    "flock",
    "fork",
    "freeaddrinfo",
    "fsetattrlist",
    "fstat",
    "fstatat",
    "ftruncate",
    "getaddrinfo",
    "getcwd",
    "getentropy",
    "getenv",
    "gethostname",
    "getpeereid",
    "getpeername",
    "getpid",
    "getppid",
    "getpwuid_r",
    "getsockname",
    "getsockopt",
    "gettimeofday",
    "getuid",
    "ioctl",
    "kill",
    "killpg",
    "lchown",
    "linkat",
    "listen",
    "lseek",
    "lstat",
    "mach_absolute_time",
    "mach_timebase_info",
    "mach_wait_until",
    "mkdir",
    "mkdirat",
    "mkfifo",
    "mmap",
    "mprotect",
    "nanosleep",
    "open",
    "openat",
    "opendir",
    "pause",
    "pipe",
    "poll",
    "posix_spawn",
    "posix_spawn_file_actions_addchdir_np",
    "posix_spawn_file_actions_adddup2",
    "posix_spawn_file_actions_destroy",
    "posix_spawn_file_actions_init",
    "posix_spawnattr_destroy",
    "posix_spawnattr_init",
    "posix_spawnattr_setflags",
    "posix_spawnattr_setpgroup",
    "posix_spawnattr_setsigdefault",
    "posix_spawnp",
    "pread",
    "preadv",
    "pthread_create",
    "pthread_detach",
    "pthread_join",
    "pthread_threadid_np",
    "pwrite",
    "pwritev",
    "read",
    "readdir",
    "readdir_r",
    "readlink",
    "readv",
    "realpath$DARWIN_EXTSN",
    "recv",
    "recvfrom",
    "rename",
    "renameat",
    "renamex_np",
    "rewinddir",
    "rmdir",
    "sched_yield",
    "send",
    "sendto",
    "setattrlist",
    "setenv",
    "setgid",
    "setgroups",
    "setpgid",
    "setsid",
    "setsockopt",
    "setuid",
    "shutdown",
    "sigaction",
    "sigaltstack",
    "signal",
    "socket",
    "socketpair",
    "stat",
    "symlink",
    "sysconf",
    "sysctlbyname",
    "sysdir_get_next_search_path_enumeration",
    "sysdir_start_search_path_enumeration",
    "unlink",
    "unlinkat",
    "unsetenv",
    "waitpid",
    "write",
    "writev",
];

/// Every C-ABI function symbol statically exported by `c_export` (feature `export-c-abi`) on
/// Linux (`On::Both | On::Linux`, all `Local`/`Asks`/`Refused`/`OwnChecked` rows in [`NAMES`]),
/// sorted by byte order.
pub const EXPORTED_C_NAMES_LINUX: &[&str] = &[
    "_exit",
    "abort",
    "accept",
    "accept4",
    "bind",
    "chdir",
    "chmod",
    "chown",
    "chroot",
    "clock_getres",
    "clock_gettime",
    "clock_nanosleep",
    "close",
    "closedir",
    "connect",
    "dirfd",
    "dl_iterate_phdr",
    "dlclose",
    "dlerror",
    "dlopen",
    "dlsym",
    "dup",
    "dup2",
    "execve",
    "execvp",
    "exit",
    "fchmod",
    "fchmodat",
    "fchown",
    "fcntl",
    "fdatasync",
    "fdopendir",
    "flock",
    "fork",
    "freeaddrinfo",
    "fstat",
    "fstat64",
    "fstatat",
    "fstatat64",
    "fsync",
    "ftruncate",
    "ftruncate64",
    "futimens",
    "getaddrinfo",
    "getauxval",
    "getcwd",
    "getentropy",
    "getenv",
    "getgid",
    "gethostname",
    "getpeername",
    "getpgid",
    "getpid",
    "getppid",
    "getpwuid_r",
    "getrandom",
    "getsockname",
    "getsockopt",
    "gettid",
    "gettimeofday",
    "getuid",
    "gnu_get_libc_version",
    "ioctl",
    "isatty",
    "kill",
    "killpg",
    "lchown",
    "link",
    "linkat",
    "listen",
    "lseek",
    "lseek64",
    "lstat",
    "lstat64",
    "mkdir",
    "mkdirat",
    "mkfifo",
    "mmap",
    "mmap64",
    "mprotect",
    "nanosleep",
    "open",
    "open64",
    "openat",
    "openat64",
    "opendir",
    "pipe2",
    "poll",
    "posix_spawn",
    "posix_spawn_file_actions_addchdir_np",
    "posix_spawn_file_actions_adddup2",
    "posix_spawn_file_actions_destroy",
    "posix_spawn_file_actions_init",
    "posix_spawnattr_destroy",
    "posix_spawnattr_init",
    "posix_spawnattr_setflags",
    "posix_spawnattr_setpgroup",
    "posix_spawnattr_setsigdefault",
    "posix_spawnp",
    "prctl",
    "pread",
    "pread64",
    "preadv",
    "preadv64",
    "pthread_create",
    "pthread_detach",
    "pthread_join",
    "pwrite",
    "pwrite64",
    "pwritev",
    "pwritev64",
    "read",
    "readdir",
    "readdir64",
    "readdir_r",
    "readlink",
    "readv",
    "realpath",
    "recv",
    "recvfrom",
    "recvmsg",
    "rename",
    "renameat",
    "rewinddir",
    "rmdir",
    "sched_getaffinity",
    "sched_yield",
    "send",
    "sendmsg",
    "sendto",
    "setenv",
    "setgid",
    "setgroups",
    "setpgid",
    "setsid",
    "setsockopt",
    "setuid",
    "shutdown",
    "sigaction",
    "sigaltstack",
    "signal",
    "socket",
    "socketpair",
    "stat",
    "stat64",
    "statx",
    "symlink",
    "syscall",
    "sysconf",
    "unlink",
    "unlinkat",
    "unsetenv",
    "utimensat",
    "waitid",
    "waitpid",
    "write",
    "writev",
];

/// Every C-ABI function symbol exported by `c_export` for the active host OS, sorted by byte order.
#[cfg(target_os = "macos")]
pub const EXPORTED_C_NAMES: &[&str] = EXPORTED_C_NAMES_MAC;

/// Every C-ABI function symbol exported by `c_export` for the active host OS, sorted by byte order.
#[cfg(not(target_os = "macos"))]
pub const EXPORTED_C_NAMES: &[&str] = EXPORTED_C_NAMES_LINUX;

/// Non-[`How::Own`] rows in [`NAMES`] that are intentionally NOT exported as C functions on
/// macOS, with the reason for each (empty: every non-`Own` macOS row is a callable C function).
pub const UNEXPORTED_NON_OWN_NAMES_MAC: &[(&str, &str)] = &[];

/// Non-[`How::Own`] rows in [`NAMES`] that are intentionally NOT exported as C functions on
/// Linux, with the reason for each.
pub const UNEXPORTED_NON_OWN_NAMES_LINUX: &[(&str, &str)] = &[(
    "environ",
    "C global data symbol (`How::Data`, `char **environ`), not a callable C function",
)];

/// Non-[`How::Own`] rows in [`NAMES`] intentionally not exported as C functions on the active host OS.
#[cfg(target_os = "macos")]
pub const UNEXPORTED_NON_OWN_NAMES: &[(&str, &str)] = UNEXPORTED_NON_OWN_NAMES_MAC;

/// Non-[`How::Own`] rows in [`NAMES`] intentionally not exported as C functions on the active host OS.
#[cfg(not(target_os = "macos"))]
pub const UNEXPORTED_NON_OWN_NAMES: &[(&str, &str)] = UNEXPORTED_NON_OWN_NAMES_LINUX;

/// The closed set of statically exported C-ABI function names for `os`, sorted by byte order.
pub const fn exported_c_names(os: Os) -> &'static [&'static str] {
    match os {
        Os::Mac => EXPORTED_C_NAMES_MAC,
        Os::Linux => EXPORTED_C_NAMES_LINUX,
    }
}

/// Returns `true` if `name` is in the closed set of statically exported C-ABI shims for `os`.
pub fn is_exported_c_name(name: &str, os: Os) -> bool {
    exported_c_names(os).binary_search_by(|row| row.as_bytes().cmp(name.as_bytes())).is_ok()
}
