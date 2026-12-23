//! A process's priority (`getpriority`, `setpriority`) and the machine's load
//! (`getloadavg`).

use core::ffi::c_int;

#[cfg(target_os = "macos")]
use super::said;
use crate::Errno;
#[cfg(target_os = "macos")]
use crate::posix::types::id_t;

/// The kind of id `getpriority` and `setpriority` take: glibc's `__priority_which_t`
/// (`unsigned int`), macOS's `int`.
#[cfg(target_os = "linux")]
#[expect(non_camel_case_types, reason = "the C type's name, so a port is a change of path")]
pub type priority_which_t = core::ffi::c_uint;

/// The kind of id `getpriority` and `setpriority` take: glibc's `__priority_which_t`
/// (`unsigned int`), macOS's `int`.
#[cfg(target_os = "macos")]
#[expect(non_camel_case_types, reason = "the C type's name, so a port is a change of path")]
pub type priority_which_t = c_int;

/// `PRIO_PROCESS` (sys/resource.h): the id is a process's (0, this one; on Linux, the calling
/// thread alone).
/// replaces libc::PRIO_PROCESS
pub const PRIO_PROCESS: priority_which_t = 0;

/// The kernel's forms on Linux, by raw system call: `getpriority` (the nice value, converted
/// from the kernel's `20 - nice`), `setpriority`, both taking a [`PriorityOf`]; `sysinfo`,
/// whose loads are `getloadavg`'s (see [`load_average`]).
/// replaces libc::getpriority
/// replaces libc::setpriority
/// replaces libc::getloadavg
#[cfg(target_os = "linux")]
pub use crate::linux::task::{PriorityOf, Sysinfo, getpriority, setpriority, sysinfo};

#[cfg(target_os = "macos")]
// SAFETY: Darwin priorities use integer IDs. getloadavg requires writable doubles
// for the requested count and reports the number actually filled.
unsafe extern "C" {
    /// `int getpriority(int which, id_t who)` (sys/resource.h): the nice value, -20 to 19.
    /// -1 is a value too: clear `errno` first to tell it from an error.
    /// replaces libc::getpriority
    #[blaze::noalloc(trusted = "POSIX getpriority C syscall")]
    #[blaze::nopanic(trusted = "POSIX getpriority C syscall")]
    pub fn getpriority(which: priority_which_t, who: id_t) -> c_int;

    /// `int setpriority(int which, id_t who, int prio)` (sys/resource.h): the nice value set.
    /// replaces libc::setpriority
    #[blaze::noalloc(trusted = "POSIX setpriority C syscall")]
    #[blaze::nopanic(trusted = "POSIX setpriority C syscall")]
    pub fn setpriority(which: priority_which_t, who: id_t, prio: c_int) -> c_int;

    /// `int getloadavg(double loadavg[], int nelem)` (stdlib.h): up to `nelem` (3) load
    /// averages written; how many, or -1.
    /// replaces libc::getloadavg
    #[blaze::noalloc(trusted = "POSIX getloadavg C syscall")]
    #[blaze::nopanic(trusted = "POSIX getloadavg C syscall")]
    pub fn getloadavg(loadavg: *mut f64, nelem: c_int) -> c_int;
}

/// `sched_yield`: the CPU given to another runnable thread, if one is waiting; back at once
/// otherwise. One path for both systems, the item each system's layer already has (rule 30):
/// on Linux the raw system call (`crate::linux::sched_yield`), on macOS libSystem's through
/// the cold table (`crate::macos::sched_yield`). Cost: one kernel entry, a few hundred
/// nanoseconds with nothing else runnable. On failure (Linux: a seccomp filter that refuses
/// it; macOS: the call said -1) the [`Errno`] is returned and nothing is retried.
/// replaces libc::sched_yield
/// replaces std::thread::yield_now (blaze_sys::posix::proc::sched_yield(); the result is the caller's to handle)
#[cfg(target_os = "linux")]
pub use crate::linux::sched_yield;
/// `sched_yield` (macOS): as the Linux item above.
/// replaces libc::sched_yield
#[cfg(target_os = "macos")]
pub use crate::macos::sched_yield;

/// `setpriority(PRIO_PROCESS, 0, nice)`: this process's (on Linux, this thread's) nice value
/// set. [`Errno::Acces`] for a lower value without privilege.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn set_nice(nice: c_int) -> Result<(), Errno> {
    #[cfg(target_os = "linux")]
    return setpriority(PriorityOf::Process, 0, nice);
    // SAFETY: the call takes numbers and no memory.
    #[cfg(target_os = "macos")]
    return said(unsafe { setpriority(PRIO_PROCESS, 0, nice) }).map(drop);
}

/// The machine's load averages over 1, 5 and 15 minutes: the kernel's, from `sysinfo` (no
/// file read). `None` where the call failed (a filter that refuses it).
#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn load_average() -> Option<[f64; 3]> {
    sysinfo().ok().map(|info| info.load_averages())
}

/// The machine's load averages over 1, 5 and 15 minutes: `getloadavg` into three. `None`
/// where the system could not say all three.
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn load_average() -> Option<[f64; 3]> {
    let mut averages = [0.0f64; 3];
    // SAFETY: `averages` is three live doubles; the call writes at most the three it is told.
    let got = unsafe { getloadavg(averages.as_mut_ptr(), 3) };
    (got == 3).then_some(averages)
}
