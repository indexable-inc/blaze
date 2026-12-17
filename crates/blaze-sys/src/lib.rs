//! blaze's one home for system calls (`docs/plan/design/sys.md`).
//!
//! `#![no_std]`, no dependency but `core`, and the only crate of blaze that may make a system
//! call. blaze-core's drivers and waits are written on it; bstd never calls it (bstd speaks
//! effects, and a driver turns an effect into the calls here).
//!
//! The API is typed per operation, never a `syscall(n, a, b, c)` passthrough: a function takes
//! an [`Fd`], a [`Path`] (a NUL-terminated view, never allocated here), flags as typed sets and
//! a [`Timespec`], and returns `Result<T, Errno>`. No function here allocates or panics; each
//! is marked `#[blaze::noalloc]` and `#[blaze::nopanic]`, and its doc comment says which effect
//! or wait uses it.
//!
//! | target | how | built in slice 1 |
//! |---|---|---|
//! | Linux (aarch64, x86-64) | raw system calls by `asm!` ([`linux`]), numbers in [`linux::nr`] | every call of sys.md's table |
//! | macOS | libSystem's symbols, declared here ([`macos`]); private ones where they do more | the declarations and their symbol tests |
//! | Windows | ntdll and kernel32 imports ([`windows`]) | the list of operations |
//!
//! What a target has not built is an [`Unbuilt`]: a typed refusal naming the operation and the
//! target, never another route (rule no-fallback).
//!
//! No C library on Linux: blaze-sys references no C-library symbol there (the check is
//! `scripts/src/bin/sys_imports.rs` over the rlib's undefined symbols, which must be empty).
//! The vDSO's `clock_gettime` is found from `AT_SYSINFO_EHDR` (`linux::vdso`), kernel code
//! and not the C library. On macOS the floor is libSystem: Apple keeps no stable system call
//! numbers and requires calls through libSystem, always dynamically linked, so blaze-sys
//! declares libSystem's functions itself; the imported set is the ratchet
//! `tools/ratchets/blaze-sys-libsystem.txt`.
//!
//! Is it faster? Not per call: a C wrapper costs a few nanoseconds against a system call's
//! hundred or more, and the vDSO's clock is used either way. The gains are elsewhere: a Linux
//! program built on blaze-sys alone can be a static binary with its own entry, so no dynamic
//! loader runs at start; no `errno` thread-local is touched, the error is the return value;
//! calls can be batched through the ring (io_uring) instead of one transition each; and the
//! layer between blaze and the kernel is one we control, typed per operation, with nothing
//! of the C library's state (locks, atfork handlers, cached pids) to reason about.
//!
//! No minimum kernel version, and the best form on each (D185): what the kernel offers is
//! probed once into `linux::probe::KernelFacts` (never parsed from `uname`), and each
//! operation with several forms is a slot in `linux::slot` whose form is chosen from those
//! facts, or refused by name when no form exists. The probe table, the slot table and the
//! honest floor (today set by blaze-core's wait ring, not by blaze-sys) are in
//! `linux::probe`'s docs. macOS has the same shape in `macos_facts::MacFacts`.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
// `openat` and `ioctl` of macOS's table of calls found at first use are defined here (variadic).
#![cfg_attr(target_os = "macos", feature(c_variadic))]
#![register_tool(blaze)]
#![blaze::trust(
    unsafe,
    reason = "the one home of system calls: raw `asm!` system calls on Linux and libSystem's declared symbols on macOS, each `unsafe` block stating the kernel contract it relies on"
)]
#![deny(blaze::std_use)]

// Tests compare against std and libc (files, threads, processes, clocks) and print what they
// saw; the crate itself sees `core` only.
#[cfg(test)]
#[macro_use]
extern crate std;

/// Implementation source bytes of OS process-launch and confinement syscalls, hashed into
/// content-addressed runner keys (AGENTS.md rule 69).
pub const CONFINEMENT_SOURCE: &[&[u8]] = &[
    include_bytes!("lib.rs"),
    include_bytes!("effects.rs"),
    include_bytes!("errno.rs"),
    include_bytes!("flags.rs"),
    include_bytes!("types.rs"),
    include_bytes!("posix.rs"),
    include_bytes!("linux/mod.rs"),
    include_bytes!("linux/nr.rs"),
    include_bytes!("linux/raw.rs"),
    include_bytes!("linux/confine.rs"),
    include_bytes!("linux/fdctl.rs"),
    include_bytes!("linux/landlock.rs"),
    include_bytes!("linux/mem.rs"),
    include_bytes!("linux/process.rs"),
    include_bytes!("linux/task.rs"),
    include_bytes!("linux/fs.rs"),
    include_bytes!("linux/uring.rs"),
    include_bytes!("linux/xdp.rs"),
    include_bytes!("linux/rdma.rs"),
    include_bytes!("linux/vfork.rs"),
    include_bytes!("linux_net_abi.rs"),
    include_bytes!("seatbelt.rs"),
    include_bytes!("macos.rs"),
    include_bytes!("macos_kernel.rs"),
    include_bytes!("macos_proc.rs"),
    include_bytes!("windows.rs"),
    include_bytes!("windows/confine.rs"),
    include_bytes!("win_pure.rs"),
    include_bytes!("hv_pure.rs"),
    include_bytes!("hv_guest_ram.rs"),
    include_bytes!("hv_macos.rs"),
    include_bytes!("power.rs"),
    include_bytes!("hv_linux_kvm.rs"),
    include_bytes!("hv_windows_whpx.rs"),
];

// Validate literals at compile time on Stage-0. An interior NUL rejects the
// build and cannot introduce a runtime panic or a truncated OS argument.
#[cfg(any(target_os = "linux", target_os = "macos"))]
macro_rules! cstr {
    ($text:expr) => {{
        const VALUE: &core::ffi::CStr =
            match core::ffi::CStr::from_bytes_with_nul(concat!($text, "\0").as_bytes()) {
                Ok(value) => value,
                Err(_) => panic!("interior NUL in C string literal"),
            };
        VALUE
    }};
}

// Compute ABI offsets at compile time, including in socket address calculations.
macro_rules! abi_offset {
    ($ty:ty, $field:ident) => {{
        const OFFSET: usize = {
            let storage = core::mem::MaybeUninit::<$ty>::uninit();
            let base = storage.as_ptr();
            // SAFETY: Both byte pointers are in the same object. Taking a raw
            // address neither reads uninitialized bytes nor borrows packed fields.
            unsafe {
                core::ptr::addr_of!((*base).$field)
                    .cast::<u8>()
                    .offset_from(base.cast::<u8>())
                    .unsigned_abs()
            }
        };
        OFFSET
    }};
}

mod errno;
#[macro_use]
mod flags;
pub mod bulk_io;
pub mod cpu;
pub mod effects;
pub mod fs_watch;
pub mod hv_pure;
pub mod linux_net_abi;
pub mod live_proc;
pub mod per_core;
pub mod proc_telemetry;
pub mod tty;
mod types;
pub mod win_pure;

pub use cpu::{CpuError, CpuFeatures};
pub use errno::Errno;
pub use live_proc::{
    HostMemTelemetry, current_pid_ppid, display_clock_hms, parse_linux_proc_meminfo,
    parse_linux_proc_pid_start_ns, process_identity_matches, process_is_alive,
    process_start_time_ns, sample_host_mem, sample_load_avg_x100, wall_clock_ms,
};
pub use per_core::{CoreTicks, MAX_CORES, compute_per_core_pct, parse_linux_proc_stat, sample_per_core_ticks};
pub use proc_telemetry::{
    ProcRates, ProcTelemetry, compute_proc_cpu_x10, compute_proc_rates, sample_proc_telemetry,
};
pub use types::{Fd, Path, Timespec, WindowSize};
#[cfg(unix)]
pub(crate) use types::overflow;
pub(crate) use types::{u32_to_u64, u32_to_usize, u128_from_u64, usize_to_u64};

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
pub mod linux;

#[cfg(target_os = "macos")]
pub mod macos;
/// The measured experiment of rule 45 (2026-11-20): libsystem_kernel's own entries and the raw
/// trap as strategies beside libSystem's public calls, one seam; the default stays `Public`.
#[cfg(target_os = "macos")]
pub mod macos_kernel;
/// D182: a block device's facts on macOS (`DKIOC*`), preallocation and hole punching.
#[cfg(target_os = "macos")]
pub mod macos_block;
/// macOS's facts, probed once (D185): the OS version and which private entries exist.
#[cfg(target_os = "macos")]
pub mod macos_facts;
/// macOS host telemetry and process inspection: Mach CPU/VM counters, libproc process queries,
/// `KERN_PROCARGS2` sysctl, and `kill(2)`.
#[cfg(target_os = "macos")]
pub mod macos_proc;

#[cfg(unix)]
pub mod posix;

pub mod power;
pub use power::{PowerSource, performance_cores, power_source};

/// The process's facts (page size, clock ticks, capability words, the vDSO's address): one
/// value handed in, with one source per kind of process (D185).
#[cfg(unix)]
pub mod facts;

/// D177: Seatbelt and a process group's kill, for a hermetic run.
#[cfg(target_os = "macos")]
pub mod seatbelt;

/// bstd's sampler's memory and frame-pointer walk (D178): every `unsafe` of the sampler.
pub mod sample;

/// The calling thread's return addresses by its frame-pointer chain, the sampler's walk into
/// the caller's slice using allocation-free kernel snapshots.
#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
pub mod backtrace;

/// The Mach thread calls of bstd's sampler (D178).
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
pub mod macos_sample;

/// Thin Apple Silicon `Hypervisor.framework` driver with SPTM-safe `AnonymousPrivateGuestRam`.
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
pub mod hv_macos;

/// Thin Linux ARM64 `/dev/kvm` driver with `AnonymousPrivateGuestRam`.
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub mod hv_linux_kvm;

/// Thin Windows Hypervisor Platform (`WHPX`) normalized driver over `windows::whpx`.
#[cfg(target_os = "windows")]
pub mod hv_windows_whpx;

#[cfg(windows)]
pub mod windows;

/// Fill `into` with cryptographic random bytes from the operating system CSPRNG (`getrandom` on
/// Linux, `getentropy` on macOS, `bcryptprimitives::ProcessPrng` on Windows).
/// Returns [`Errno::NoSys`] on targets without a supported generator.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn fill_os_random(into: &mut [u8]) -> Result<(), Errno> {
    #[cfg(unix)]
    {
        posix::io::fill_os_random(into)
    }
    #[cfg(windows)]
    {
        windows::random(into).map_err(windows::WinError::to_errno)
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = into;
        Err(Errno::NoSys)
    }
}

/// An operation blaze-sys does not have on a target yet: the refusal names both, and nothing
/// stands in for the call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unbuilt {
    /// The operation, as sys.md's table names it.
    pub operation: &'static str,
    /// The target that has no such call yet.
    pub target: &'static str,
}

impl core::fmt::Display for Unbuilt {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let Unbuilt { operation, target } = self;
        write!(
            f,
            "blaze-sys has no `{operation}` on {target} yet: it is specified and not built \
             (docs/plan/design/sys.md), and nothing stands in for it"
        )
    }
}

impl core::error::Error for Unbuilt {}

/// The operations of sys.md's table that a target with no layer yet refuses, each as a
/// function named for it.
#[cfg(target_os = "macos")]
macro_rules! unbuilt {
    ($target:literal: $($operation:ident),* $(,)?) => {
        /// Every operation this target refuses, by name.
        pub const UNBUILT: &[&str] = &[$(stringify!($operation)),*];

        $(
            #[doc = concat!("`", stringify!($operation), "`: specified, not built on ", $target, ".")]
            #[blaze::noalloc]
            #[blaze::nopanic]
            pub const fn $operation() -> $crate::Unbuilt {
                $crate::Unbuilt { operation: stringify!($operation), target: $target }
            }
        )*
    };
}
#[cfg(target_os = "macos")]
pub(crate) use unbuilt;

/// Sets the calling process's OS-visible name so system monitors (macOS Activity Monitor,
/// `top`/`htop`/`ps`, crash reports, and profilers) identify the exact binary version.
///
/// - **macOS:** updates XNU `proc_name` (`pbi_name`, up to 31 bytes) via `setprogname` and the
///   calling thread's name via `pthread_setname_np`. Takes `&'static CStr` because macOS
///   `getprogname` retains the pointer passed to `setprogname`.
/// - **Linux:** calls `prctl(PR_SET_NAME)` (updating `/proc/self/comm`, up to 15 bytes).
/// - **Other targets:** no-op.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn set_process_name(name: &'static core::ffi::CStr) {
    #[cfg(target_os = "macos")]
    {
        macos::set_process_name(name);
    }
    #[cfg(target_os = "linux")]
    {
        // Naming is advisory and the portable API has no error channel.
        // Callers requiring success use linux::prctl directly.
        let _ = linux::retry_intr(|| linux::prctl(linux::Prctl::Name(name)));
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        let _ = name;
    }
}

/// Canonical host-machine identity and process-local host helpers (one home, rule 30).
///
/// Compiler crates read target properties from `Machine` (never host `cfg!`); callers that
/// genuinely inspect or execute on the running host process read from here.
pub mod host {
    /// Host operating system.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum HostOs {
        MacOs,
        Linux,
        Windows,
        Other,
    }

    /// Host CPU architecture.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum HostArch {
        Aarch64,
        X86_64,
        Other,
    }

    /// The operating system of the running host process.
    pub const OS: HostOs = if cfg!(target_os = "macos") {
        HostOs::MacOs
    } else if cfg!(target_os = "linux") {
        HostOs::Linux
    } else if cfg!(target_os = "windows") {
        HostOs::Windows
    } else {
        HostOs::Other
    };

    /// The CPU architecture of the running host process.
    pub const ARCH: HostArch = if cfg!(target_arch = "aarch64") {
        HostArch::Aarch64
    } else if cfg!(target_arch = "x86_64") {
        HostArch::X86_64
    } else {
        HostArch::Other
    };

    /// Canonical target triple of the running host process.
    pub const TRIPLE: &str = match (OS, ARCH) {
        (HostOs::MacOs, HostArch::Aarch64) => "aarch64-apple-darwin",
        (HostOs::Linux, HostArch::Aarch64) => "aarch64-unknown-linux-gnu",
        (HostOs::Linux, HostArch::X86_64) => "x86_64-unknown-linux-gnu",
        (HostOs::Windows, HostArch::X86_64) => "x86_64-pc-windows-msvc",
        (HostOs::Windows, HostArch::Aarch64) => "aarch64-pc-windows-msvc",
        (HostOs::MacOs, HostArch::X86_64)
        | (HostOs::MacOs | HostOs::Linux | HostOs::Windows, HostArch::Other)
        | (HostOs::Other, HostArch::Aarch64 | HostArch::X86_64 | HostArch::Other) => "unknown-unknown-unknown",
    };

    /// Calling thread's OS-assigned identifier on the host.
    #[inline]
    pub fn current_thread_id() -> u64 {
        #[cfg(unix)]
        {
            crate::posix::thread::thread_id()
        }
        #[cfg(windows)]
        {
            u64::from(crate::windows::threading::get_current_thread_id())
        }
        #[cfg(not(any(unix, windows)))]
        {
            0
        }
    }

    /// Optional Apple Silicon ARM64 CPU features probed via macOS `sysctl` (`sme`, `sme2`, `cssc`, `sha3`).
    pub fn macos_arm64_optional_features() -> (bool, bool, bool, bool) {
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        {
            let has = |name: &core::ffi::CStr| {
                matches!(crate::macos::sysctl_u32(name), Ok(Some(v)) if v != 0)
            };
            (
                has(cstr!("hw.optional.arm.FEAT_SME")),
                has(cstr!("hw.optional.arm.FEAT_SME2")),
                has(cstr!("hw.optional.arm.FEAT_CSSC")),
                has(cstr!("hw.optional.arm.FEAT_SHA3")),
            )
        }
        #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
        {
            (false, false, false, false)
        }
    }
}
