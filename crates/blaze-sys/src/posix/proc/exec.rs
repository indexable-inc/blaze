//! Making and replacing processes (on Linux by system call, `crate::linux::task`; on macOS
//! through libSystem): `fork`, the `exec` calls, `chdir`, `pause`, Linux's `CLONE_*` bits and
//! `unshare`, macOS's `posix_spawn` family and its process's arguments (`_NSGetArgc` and the
//! rest), and Linux's `process_vm_readv`.
//!
//! On Linux every call is the kernel's (`crate::linux::task`, beside
//! `crate::linux::clone3_process` and `crate::linux::execveat`); the C library's variadic
//! `clone` and `execv` (which reads `environ`) are not offered there.

#[cfg(target_os = "macos")]
use core::ffi::c_char;
use core::ffi::c_int;

#[cfg(target_os = "macos")]
use super::{returned, said};
#[cfg(target_os = "macos")]
use crate::{Errno, Path, posix::types::pid_t};

#[cfg(target_os = "macos")]
// SAFETY: Darwin unistd.h uses int pids and C pointers. Callers keep paths and argument
// strings NUL-terminated, vectors null-ended and execv's environment stable.
// The child must obey the post-fork restrictions below.
unsafe extern "C" {
    /// `pid_t fork(void)` (unistd.h): a child with a copy of this process and only the calling
    /// thread; 0 in the child, its pid in the parent, -1 and `errno`. Until it execs or exits
    /// the child may call only what is async-signal-safe.
    /// replaces libc::fork
    #[blaze::noalloc(trusted = "POSIX fork C syscall")]
    #[blaze::nopanic(trusted = "POSIX fork C syscall")]
    pub fn fork() -> pid_t;

    /// `int execve(const char *path, char *const argv[], char *const envp[])` (unistd.h): this
    /// process replaced by `path`; returns only when refused (-1 and `errno`).
    /// replaces libc::execve
    #[blaze::noalloc(trusted = "POSIX execve C syscall")]
    #[blaze::nopanic(trusted = "POSIX execve C syscall")]
    pub fn execve(path: *const c_char, argv: *const *const c_char, envp: *const *const c_char) -> c_int;

    /// `int execv(const char *path, char *const argv[])` (unistd.h): `execve` with this
    /// process's environment.
    /// replaces libc::execv
    #[blaze::noalloc(trusted = "POSIX execv C syscall")]
    #[blaze::nopanic(trusted = "POSIX execv C syscall")]
    pub fn execv(path: *const c_char, argv: *const *const c_char) -> c_int;

    /// `int chdir(const char *path)` (unistd.h): the working directory changed.
    /// replaces libc::chdir
    #[blaze::noalloc(trusted = "POSIX chdir C syscall")]
    #[blaze::nopanic(trusted = "POSIX chdir C syscall")]
    pub fn chdir(path: *const c_char) -> c_int;

    /// `int pause(void)` (unistd.h): sleeps until a signal's handler has run; always -1 with
    /// `EINTR`.
    /// replaces libc::pause
    #[blaze::noalloc(trusted = "POSIX pause C syscall")]
    #[blaze::nopanic(trusted = "POSIX pause C syscall")]
    pub fn pause() -> c_int;
}

/// The kernel's forms on Linux, by raw system call: `fork` (`clone(SIGCHLD)`: unsafe, its
/// child's limits in `crate::linux::task`'s doc), `execve` and `execve_raw` (with the environment
/// handed over: the replacement of `execv` too, as Linux has no `environ` here), `chdir`, `pause`.
/// replaces libc::fork
/// replaces libc::execve
/// replaces libc::execv
/// replaces libc::chdir
/// replaces libc::pause
#[cfg(target_os = "linux")]
pub use crate::linux::task::{chdir, execve, execve_raw, fork, pause};

/// `getenv(name)` (stdlib.h), from the table of calls found at first use on macOS: returns a
/// pointer to the environment value for `name` or null if unset, without allocating.
/// replaces libc::getenv
#[cfg(target_os = "macos")]
pub use crate::macos::cold::getenv;

/// `unsetenv(name)` (stdlib.h), from the table of calls found at first use on macOS: removes
/// `name` from the process environment; returns 0 on success or -1 and sets `errno`.
/// replaces libc::unsetenv
#[cfg(target_os = "macos")]
pub use crate::macos::cold::unsetenv;

#[cfg(target_os = "linux")]
// SAFETY: stdlib.h accepts NUL-terminated names. Callers exclude environment mutation
// while using borrowed results and all concurrent access during unsetenv.
unsafe extern "C" {
    /// `char *getenv(const char *name)` (stdlib.h): returns a pointer to the environment value
    /// for `name` or null if unset, without allocating. Declaration only (never called from
    /// blaze-sys itself, so `libblaze_sys.rlib` references no C-library symbol on Linux).
    /// replaces libc::getenv
    #[blaze::noalloc(trusted = "POSIX getenv C query")]
    #[blaze::nopanic(trusted = "POSIX getenv C query")]
    pub fn getenv(name: *const core::ffi::c_char) -> *mut core::ffi::c_char;

    /// `int unsetenv(const char *name)` (stdlib.h): removes `name` from the process environment;
    /// returns 0 on success or -1 and sets `errno`. Declaration only (never called from
    /// blaze-sys itself, so `libblaze_sys.rlib` references no C-library symbol on Linux).
    /// replaces libc::unsetenv
    #[blaze::noalloc(trusted = "POSIX unsetenv C call")]
    #[blaze::nopanic(trusted = "POSIX unsetenv C call")]
    pub fn unsetenv(name: *const core::ffi::c_char) -> c_int;
}

/// `chdir`: the working directory made `path`. Used by a spawned child between its fork and
/// its exec (async-signal-safe: one call, no memory). On Linux the system call itself.
#[cfg(target_os = "linux")]
pub use crate::linux::task::chdir as change_dir;

/// `chdir`: the working directory made `path`. Used by a spawned child between its fork and
/// its exec (async-signal-safe: one call, no memory).
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn change_dir(path: Path<'_>) -> Result<(), Errno> {
    // SAFETY: `path` is a live NUL-terminated string the call reads and does not keep.
    said(unsafe { chdir(path.as_ptr().cast()) }).map(drop)
}

/// `CLONE_VM` (sched.h): the child shares the caller's memory.
/// replaces libc::CLONE_VM
#[cfg(target_os = "linux")]
pub const CLONE_VM: c_int = 0x100;

/// `CLONE_VFORK` (sched.h): the caller sleeps until the child execs or exits.
/// replaces libc::CLONE_VFORK
#[cfg(target_os = "linux")]
pub const CLONE_VFORK: c_int = 0x4000;

/// `CLONE_PIDFD` (sched.h): a pidfd of the child written to the parent-tid argument. The same
/// bit as `crate::linux::CloneFlags::PIDFD` (clone3's 64-bit form).
/// replaces libc::CLONE_PIDFD
#[cfg(target_os = "linux")]
pub const CLONE_PIDFD: c_int = 0x1000;

/// `CLONE_NEWUSER` (sched.h): a new user namespace (for `clone` and `unshare`).
/// replaces libc::CLONE_NEWUSER
#[cfg(target_os = "linux")]
pub const CLONE_NEWUSER: c_int = 0x1000_0000;

/// `CLONE_NEWNET` (sched.h): a new network namespace (for `clone` and `unshare`).
/// replaces libc::CLONE_NEWNET
#[cfg(target_os = "linux")]
pub const CLONE_NEWNET: c_int = 0x4000_0000;

// libc::clone (the C library's variadic `clone`: a child running `entry(arg)` on its own stack)
// is not offered on Linux: it is glibc's assembly around the system call, and the kernel's
// `clone3` is the call (`crate::linux::clone3_process` for a fork that runs code before its
// exec). Its caller, blaze-core/src/process/spawn.rs:492 (a `CLONE_VM | CLONE_VFORK` child),
// needs `clone3` with `CLONE_VM` and a stack switch, which is bstd::rt's; see lane N5's report.

/// `unshare` and `process_vm_readv` by system call, typed; [`Namespaces`] the namespaces an
/// unshare makes new (`CLONE_NEWUSER`, `CLONE_NEWNET`).
/// replaces libc::unshare
/// replaces libc::process_vm_readv
#[cfg(target_os = "linux")]
pub use crate::linux::task::{Namespaces, RemoteSlice, process_vm_readv, unshare};

/// `unshare(namespaces)`: the calling thread put in new namespaces of these kinds, the name
/// this module first gave [`unshare`]. The native proc-macro sandbox's step after its fork.
#[cfg(target_os = "linux")]
pub use crate::linux::task::unshare as unshare_namespaces;

/// `posix_spawnattr_t` (spawn.h, macOS): an opaque pointer `posix_spawnattr_init` fills.
/// replaces libc::posix_spawnattr_t
#[cfg(target_os = "macos")]
#[expect(non_camel_case_types, reason = "the C type's name, so a port is a change of path")]
pub type posix_spawnattr_t = *mut core::ffi::c_void;

/// `posix_spawn_file_actions_t` (spawn.h, macOS): an opaque pointer
/// `posix_spawn_file_actions_init` fills.
/// replaces libc::posix_spawn_file_actions_t
#[cfg(target_os = "macos")]
#[expect(non_camel_case_types, reason = "the C type's name, so a port is a change of path")]
pub type posix_spawn_file_actions_t = *mut core::ffi::c_void;

/// `POSIX_SPAWN_SETSIGDEF` (spawn.h, macOS): the signals of `posix_spawnattr_setsigdefault`
/// are reset to their defaults in the child.
/// replaces libc::POSIX_SPAWN_SETSIGDEF
#[cfg(target_os = "macos")]
pub const POSIX_SPAWN_SETSIGDEF: c_int = 0x0004;

/// `POSIX_SPAWN_SETSIGMASK` (spawn.h, macOS): the child starts with
/// `posix_spawnattr_setsigmask`'s mask.
/// replaces libc::POSIX_SPAWN_SETSIGMASK
#[cfg(target_os = "macos")]
pub const POSIX_SPAWN_SETSIGMASK: c_int = 0x0008;

#[cfg(target_os = "macos")]
// SAFETY: Darwin spawn.h uses pointer-sized handles. Callers pass exclusive init,
// update and destroy slots, live initialized handles or null to spawn, a writable
// optional pid, NUL-terminated strings and null-ended argv and envp.
unsafe extern "C" {
    /// `int posix_spawn(pid_t *pid, const char *path, const posix_spawn_file_actions_t *,
    /// const posix_spawnattr_t *, char *const argv[], char *const envp[])` (spawn.h): the
    /// program `path` started as a child; returns the error (no `errno`).
    /// replaces libc::posix_spawn
    #[blaze::noalloc(trusted = "POSIX posix_spawn C syscall")]
    #[blaze::nopanic(trusted = "POSIX posix_spawn C syscall")]
    pub fn posix_spawn(
        pid: *mut pid_t,
        path: *const c_char,
        file_actions: *const posix_spawn_file_actions_t,
        attr: *const posix_spawnattr_t,
        argv: *const *mut c_char,
        envp: *const *mut c_char,
    ) -> c_int;

    /// `int posix_spawnattr_init(posix_spawnattr_t *)` (spawn.h); returns the error.
    /// replaces libc::posix_spawnattr_init
    #[blaze::noalloc(trusted = "POSIX posix_spawnattr_init C call")]
    #[blaze::nopanic(trusted = "POSIX posix_spawnattr_init C call")]
    pub fn posix_spawnattr_init(attr: *mut posix_spawnattr_t) -> c_int;

    /// `int posix_spawnattr_destroy(posix_spawnattr_t *)` (spawn.h); returns the error.
    /// replaces libc::posix_spawnattr_destroy
    #[blaze::noalloc(trusted = "POSIX posix_spawnattr_destroy C call")]
    #[blaze::nopanic(trusted = "POSIX posix_spawnattr_destroy C call")]
    pub fn posix_spawnattr_destroy(attr: *mut posix_spawnattr_t) -> c_int;

    /// `int posix_spawnattr_setflags(posix_spawnattr_t *, short)` (spawn.h): `POSIX_SPAWN_*`.
    /// replaces libc::posix_spawnattr_setflags
    #[blaze::noalloc(trusted = "POSIX posix_spawnattr_setflags C call")]
    #[blaze::nopanic(trusted = "POSIX posix_spawnattr_setflags C call")]
    pub fn posix_spawnattr_setflags(attr: *mut posix_spawnattr_t, flags: core::ffi::c_short) -> c_int;

    /// `int posix_spawnattr_setsigdefault(posix_spawnattr_t *, const sigset_t *)` (spawn.h).
    /// replaces libc::posix_spawnattr_setsigdefault
    #[blaze::noalloc(trusted = "POSIX posix_spawnattr_setsigdefault C call")]
    #[blaze::nopanic(trusted = "POSIX posix_spawnattr_setsigdefault C call")]
    pub fn posix_spawnattr_setsigdefault(attr: *mut posix_spawnattr_t, signals: *const crate::posix::signal::sigset_t) -> c_int;

    /// `int posix_spawnattr_setsigmask(posix_spawnattr_t *, const sigset_t *)` (spawn.h).
    /// replaces libc::posix_spawnattr_setsigmask
    #[blaze::noalloc(trusted = "POSIX posix_spawnattr_setsigmask C call")]
    #[blaze::nopanic(trusted = "POSIX posix_spawnattr_setsigmask C call")]
    pub fn posix_spawnattr_setsigmask(attr: *mut posix_spawnattr_t, mask: *const crate::posix::signal::sigset_t) -> c_int;

    /// `int posix_spawn_file_actions_init(posix_spawn_file_actions_t *)` (spawn.h).
    /// replaces libc::posix_spawn_file_actions_init
    #[blaze::noalloc(trusted = "POSIX posix_spawn_file_actions_init C call")]
    #[blaze::nopanic(trusted = "POSIX posix_spawn_file_actions_init C call")]
    pub fn posix_spawn_file_actions_init(actions: *mut posix_spawn_file_actions_t) -> c_int;

    /// `int posix_spawn_file_actions_destroy(posix_spawn_file_actions_t *)` (spawn.h).
    /// replaces libc::posix_spawn_file_actions_destroy
    #[blaze::noalloc(trusted = "POSIX posix_spawn_file_actions_destroy C call")]
    #[blaze::nopanic(trusted = "POSIX posix_spawn_file_actions_destroy C call")]
    pub fn posix_spawn_file_actions_destroy(actions: *mut posix_spawn_file_actions_t) -> c_int;

    /// `int posix_spawn_file_actions_adddup2(posix_spawn_file_actions_t *, int fd, int newfd)`
    /// (spawn.h): the child's `newfd` is this process's `fd`.
    /// replaces libc::posix_spawn_file_actions_adddup2
    #[blaze::noalloc(trusted = "POSIX posix_spawn_file_actions_adddup2 C call")]
    #[blaze::nopanic(trusted = "POSIX posix_spawn_file_actions_adddup2 C call")]
    pub fn posix_spawn_file_actions_adddup2(actions: *mut posix_spawn_file_actions_t, fd: c_int, new_fd: c_int) -> c_int;
}

/// A `posix_spawn_file_actions_t`, initialized, destroyed when dropped: a spawn's descriptor
/// moves. macOS.
#[cfg(target_os = "macos")]
pub struct SpawnActions(posix_spawn_file_actions_t);

#[cfg(target_os = "macos")]
impl SpawnActions {
    /// `posix_spawn_file_actions_init`: an empty list. [`Errno::NoMem`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn new() -> Result<SpawnActions, Errno> {
        let mut actions: posix_spawn_file_actions_t = core::ptr::null_mut();
        // SAFETY: `actions` is a live pointer the call fills with its own list (libSystem's
        // allocation, freed by `posix_spawn_file_actions_destroy` in `Drop`).
        returned(unsafe { posix_spawn_file_actions_init(core::ptr::addr_of_mut!(actions)) })?;
        Ok(SpawnActions(actions))
    }

    /// `posix_spawn_file_actions_adddup2`: the child's `to` made a copy of this process's
    /// `from`. [`Errno::BadF`] for a negative number.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn dup2(&mut self, from: crate::Fd, to: crate::Fd) -> Result<(), Errno> {
        // SAFETY: `self.0` is a list `init` made and `Drop` has not destroyed.
        returned(unsafe { posix_spawn_file_actions_adddup2(core::ptr::addr_of_mut!(self.0), from.raw(), to.raw()) })
    }

    /// The pointer `posix_spawn` takes.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn as_ptr(&self) -> *const posix_spawn_file_actions_t {
        core::ptr::addr_of!(self.0)
    }
}

#[cfg(target_os = "macos")]
impl Drop for SpawnActions {
    fn drop(&mut self) {
        // SAFETY: only successful init constructs this owner. Drop destroys its list once.
        if unsafe { posix_spawn_file_actions_destroy(core::ptr::addr_of_mut!(self.0)) } != 0 {
            // EINVAL means an invalid list. Drop cannot report it or safely destroy it again.
        }
    }
}

/// A `posix_spawnattr_t`, initialized, destroyed when dropped: a spawn's flags and signal
/// sets. macOS.
#[cfg(target_os = "macos")]
pub struct SpawnAttr(posix_spawnattr_t);

#[cfg(target_os = "macos")]
impl SpawnAttr {
    /// `posix_spawnattr_init`: the defaults. [`Errno::NoMem`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn new() -> Result<SpawnAttr, Errno> {
        let mut attr: posix_spawnattr_t = core::ptr::null_mut();
        // SAFETY: init writes one exclusive handle slot. Only success transfers ownership to Drop.
        returned(unsafe { posix_spawnattr_init(core::ptr::addr_of_mut!(attr)) })?;
        Ok(SpawnAttr(attr))
    }

    /// `posix_spawnattr_setflags`: `POSIX_SPAWN_*` bits (they fit a `short`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn set_flags(&mut self, flags: core::ffi::c_short) -> Result<(), Errno> {
        // SAFETY: `self.0` is an object `init` made and `Drop` has not destroyed.
        returned(unsafe { posix_spawnattr_setflags(core::ptr::addr_of_mut!(self.0), flags) })
    }

    /// `posix_spawnattr_setsigdefault`: the signals reset to their defaults in the child (with
    /// [`POSIX_SPAWN_SETSIGDEF`]).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn set_signal_defaults(&mut self, signals: &crate::posix::signal::sigset_t) -> Result<(), Errno> {
        // SAFETY: the initialized handle is exclusive and the call copies the borrowed signal set.
        returned(unsafe { posix_spawnattr_setsigdefault(core::ptr::addr_of_mut!(self.0), signals) })
    }

    /// `posix_spawnattr_setsigmask`: the child's signal mask (with [`POSIX_SPAWN_SETSIGMASK`]).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn set_signal_mask(&mut self, mask: &crate::posix::signal::sigset_t) -> Result<(), Errno> {
        // SAFETY: the initialized handle is exclusive and the call copies the borrowed mask.
        returned(unsafe { posix_spawnattr_setsigmask(core::ptr::addr_of_mut!(self.0), mask) })
    }

    /// The pointer `posix_spawn` takes.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn as_ptr(&self) -> *const posix_spawnattr_t {
        core::ptr::addr_of!(self.0)
    }
}

#[cfg(target_os = "macos")]
impl Drop for SpawnAttr {
    fn drop(&mut self) {
        // SAFETY: only successful init constructs this owner. Drop destroys its handle once.
        if unsafe { posix_spawnattr_destroy(core::ptr::addr_of_mut!(self.0)) } != 0 {
            // EINVAL means an invalid attribute handle. Retrying in Drop cannot repair it.
        }
    }
}

/// `_NSGetArgc` (crt_externs.h), from the table of calls found at first use: the address of
/// this process's `argc`.
/// replaces libc::_NSGetArgc
#[cfg(target_os = "macos")]
pub use crate::macos::cold::_NSGetArgc;

/// `_NSGetArgv` (crt_externs.h), from the table of calls found at first use: the address of
/// this process's `argv`.
/// replaces libc::_NSGetArgv
#[cfg(target_os = "macos")]
pub use crate::macos::cold::_NSGetArgv;

/// `_NSGetEnviron` (crt_externs.h), from the table of calls found at first use: the address
/// of this process's `environ`, which a zygote sets for its child.
/// replaces libc::_NSGetEnviron
#[cfg(target_os = "macos")]
pub use crate::macos::cold::_NSGetEnviron;

/// Forks an isolated child process that atomically swaps `target` to `new` (observing its
/// prior and post values), writes both `usize` words to a pipe, and terminates immediately
/// via `SIGKILL` without allocating or taking locks.
///
/// Pre-warms the normal child path before `fork()` so this works cleanly under
/// lazy slot JIT as well as AOT.
/// Both targets check the child code after `fork` returns for allocation and panic.
/// Only Linux extends those guarantees to the entire operation. Darwin's `fork` can
/// run arbitrary registered `pthread_atfork` handlers.
#[cfg_attr(target_os = "linux", blaze::noalloc, blaze::nopanic)]
pub fn fork_atomic_swap(
    target: &core::sync::atomic::AtomicUsize,
    new: usize,
) -> Result<(usize, usize), crate::Errno> {
    use core::sync::atomic::{AtomicUsize, Ordering};
    use crate::posix::{io as sys_io, proc as sys_proc, signal as sys_sig};

    const WORD: usize = core::mem::size_of::<usize>();
    const LEN: usize = WORD * 2;

    enum SwapPath<'a> {
        Warm,
        Child { target: &'a AtomicUsize, new: usize },
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn swap_and_report(path: SwapPath<'_>, wr_fd: crate::Fd) -> Result<(), crate::Errno> {
        let exit_code = |error: crate::Errno| -> core::ffi::c_int {
            // wait reports only the low byte. Reserve zero for an unknown failure.
            let code = error.raw();
            if code <= 255 { core::ffi::c_int::from(code) } else { 0 }
        };

        let warm = AtomicUsize::new(0);
        let (target, new) = match path {
            SwapPath::Warm => (&warm, 0),
            SwapPath::Child { target, new } => (target, new),
        };
        let prev = target.swap(new, Ordering::SeqCst);
        let after = target.load(Ordering::SeqCst);
        let prev_bytes = prev.to_ne_bytes();
        let after_bytes = after.to_ne_bytes();
        let mut msg = [0u8; LEN];
        let mut i = 0;
        while i < WORD {
            if let (Some(dst), Some(&b)) = (msg.get_mut(i), prev_bytes.get(i)) {
                *dst = b;
            }
            if let (Some(dst), Some(&b)) = (msg.get_mut(WORD.wrapping_add(i)), after_bytes.get(i)) {
                *dst = b;
            }
            i = i.wrapping_add(1);
        }
        let send = |bytes: &[u8]| crate::posix::retry_intr(|| sys_io::write(wr_fd, bytes));
        if let SwapPath::Warm = path {
            let _ = core::hint::black_box(exit_code(crate::Errno::Io));
            let _ = core::hint::black_box(msg.get(0..));
            let _ = core::hint::black_box(0usize.saturating_add(0));
            send(&[])?;
            // Signal zero is a probe. An implementation may reject it as a non-signal.
            return match sys_sig::raise_signal(0) {
                Ok(()) | Err(crate::Errno::Inval) => Ok(()),
                Err(error) => Err(error),
            };
        }
        let mut sent = 0;
        while sent < LEN {
            let Some(rest) = msg.get(sent..) else { break };
            match send(rest) {
                Ok(0) => sys_sig::exit_now(0),
                Ok(n) => sent = sent.saturating_add(n),
                Err(error) => sys_sig::exit_now(exit_code(error)),
            }
        }
        // A denied signal must not strand the parent waiting for the pipe or child.
        match sys_sig::raise_signal(sys_sig::SIGKILL) {
            Err(error) => sys_sig::exit_now(exit_code(error)),
            Ok(()) => sys_sig::exit_now(0),
        }
    }

    // Only the fork child needs this pipe.
    #[cfg(target_os = "linux")]
    let (rd, wr) = sys_io::pipe2(sys_io::PipeFlags::CLOSE_ON_EXEC.with(sys_io::PipeFlags::NONBLOCK))?;
    #[cfg(target_os = "macos")]
    let (rd, wr) = {
        // Darwin has no pipe2. Mark the writer first to minimize the inheritance window.
        let (rd, wr) = sys_io::pipe()?;
        sys_io::set_close_on_exec(wr.fd(), true)?;
        sys_io::set_close_on_exec(rd.fd(), true)?;
        sys_io::set_nonblocking(rd.fd(), true)?;
        sys_io::set_nonblocking(wr.fd(), true)?;
        (rd, wr)
    };
    let wr_fd = wr.fd();
    // Pre-warm the normal child path before `fork()` (lazy slot JIT) using a
    // local atomic so `target` is never written in the parent.
    swap_and_report(SwapPath::Warm, wr_fd)?;

    #[cfg(target_os = "macos")]
    let pid = {
        let fork_child = crate::macos::cold::fork();
        // SAFETY: the child uses lock-free atomics on the inherited target and async-signal-safe
        // calls (write, raise_signal and, on failure, exit_now). No destructor runs.
        let pid = unsafe { fork_child() };
        if pid < 0 {
            return Err(sys_sig::errno());
        }
        pid
    };
    #[cfg(target_os = "linux")]
    let pid = {
        // SAFETY: the child uses lock-free atomics on the inherited target and async-signal-safe
        // calls (write, raise_signal and, on failure, exit_now). No destructor runs.
        match unsafe { fork() }? {
            crate::linux::Cloned::Child => 0,
            crate::linux::Cloned::Parent(pid) => pid,
        }
    };

    if pid == 0 {
        // Only the warm path returns. Never unwind into parent descriptor cleanup.
        match swap_and_report(SwapPath::Child { target, new }, wr_fd) {
            Ok(()) | Err(_) => sys_sig::exit_now(0),
        }
    }

    drop(wr);
    // LEN fits in an empty pipe. Reap before the nonblocking read so a concurrent
    // fork retaining another writer cannot hang us if our child exits early.
    // EINTR never reaps the child. Keep the blocking wait obligation even
    // under sustained interruption, without spinning on a descheduled child.
    loop {
        match sys_proc::wait_pid(pid, sys_proc::WaitFlags::NONE) {
            Ok(Some((_, status))) => {
                if let Some(code) = status.exit_code() {
                    // The child calls exit_now if the pipe write or SIGKILL fails.
                    return Err(match u16::try_from(code) {
                        Ok(0) | Err(_) => crate::Errno::Io,
                        Ok(raw) => crate::Errno::from_raw(raw),
                    });
                }
                if status.signal().is_some() {
                    break;
                }
                // A traced child can report a stop even without WUNTRACED. It still needs reaping.
            }
            Ok(None) => return Err(crate::Errno::Io),
            Err(crate::Errno::Intr) => {}
            Err(err) => return Err(err),
        }
    }
    let mut buf = [0u8; LEN];
    let mut got = 0usize;
    while got < LEN {
        let Some(dst) = buf.get_mut(got..) else { break };
        match crate::posix::retry_intr(|| sys_io::read(rd.fd(), dst))? {
            0 => break,
            n => got = got.saturating_add(n),
        }
    }
    drop(rd);
    if got != LEN {
        return Err(crate::Errno::Io);
    }
    let mut prev_bytes = [0u8; WORD];
    let mut after_bytes = [0u8; WORD];
    let mut i = 0;
    while i < WORD {
        if let (Some(dst), Some(&b)) = (prev_bytes.get_mut(i), buf.get(i)) {
            *dst = b;
        }
        if let (Some(dst), Some(&b)) = (after_bytes.get_mut(i), buf.get(WORD.wrapping_add(i))) {
            *dst = b;
        }
        i = i.wrapping_add(1);
    }
    Ok((usize::from_ne_bytes(prev_bytes), usize::from_ne_bytes(after_bytes)))
}

#[cfg(target_os = "linux")]
pub use crate::linux::task::getcwd;

/// Writes the absolute working directory and returns its byte length excluding NUL.
#[cfg(target_os = "macos")]
pub fn getcwd(buf: &mut [u8]) -> Result<usize, Errno> {
    unsafe extern "C" {
        #[link_name = "getcwd"]
        fn darwin_getcwd(buf: *mut c_char, size: usize) -> *mut c_char;
    }
    if buf.is_empty() {
        return Err(Errno::Range);
    }
    // SAFETY: a non-null writable buffer prevents libSystem from allocating.
    if unsafe { darwin_getcwd(buf.as_mut_ptr().cast(), buf.len()) }.is_null() {
        return Err(crate::posix::signal::errno());
    }
    buf.iter().position(|&byte| byte == 0).ok_or(Errno::Io)
}
