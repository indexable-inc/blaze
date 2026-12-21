//! Direct host boundaries. Provider policy runs before any host entropy or clock read.
//! Keep native descriptor and mapping types intact until the std ownership boundary.

#[cfg(unix)]
use blaze_sys::{Errno, Fd};

pub fn fill_bytes(bytes: &mut [u8]) {
    use crate::sys::provider;

    if provider::caps::random_fill(bytes) || provider::fill(bytes) {
        return;
    }
    #[cfg(unix)]
    let result = blaze_sys::fill_os_random(bytes);
    #[cfg(windows)]
    let result = blaze_sys::windows::security::bcrypt_gen_random(bytes);
    if let Err(error) = result {
        panic!("OS randomness failed: {error:?}");
    }
}

/// Immediate termination. Unix exit_group/_exit deliberately skip C atexit handlers.
pub(super) fn exit(code: i32) -> ! {
    #[cfg(unix)]
    blaze_sys::posix::signal::exit_now(code);
    #[cfg(windows)]
    blaze_sys::windows::exit(code.cast_unsigned());
}

#[cfg(target_os = "linux")]
pub(super) fn clock(wall: bool) -> blaze_sys::Timespec {
    use blaze_sys::linux::{ClockId, clock_gettime};
    let id = if wall { ClockId::Realtime } else { ClockId::Monotonic };
    clock_gettime(id).unwrap_or_else(|err| panic!("clock_gettime({id:?}) failed: {err:?}"))
}

#[cfg(target_os = "macos")]
pub(super) fn clock(wall: bool) -> blaze_sys::Timespec {
    use blaze_sys::{Timespec, macos, macos_proc};

    if wall {
        let tv = macos::gettimeofday().unwrap_or_else(|err| panic!("gettimeofday failed: {err:?}"));
        return Timespec { sec: tv.sec, nsec: i64::from(tv.usec) * 1000 };
    }

    let ns = macos_proc::ticks_to_ns(macos::continuous_ticks(), timebase());
    Timespec { sec: (ns / 1_000_000_000).cast_signed(), nsec: (ns % 1_000_000_000).cast_signed() }
}

#[cfg(target_os = "macos")]
fn timebase() -> blaze_sys::macos_proc::MachTimebase {
    use crate::sync::OnceLock;
    use blaze_sys::macos_proc;
    static BASE: OnceLock<macos_proc::MachTimebase> = OnceLock::new();
    *BASE.get_or_init(|| {
        macos_proc::mach_timebase()
            .unwrap_or_else(|err| panic!("mach_timebase_info failed: {err:?}"))
    })
}

#[cfg(target_os = "macos")]
pub(super) fn mach_deadline(remaining: crate::time::Duration) -> u128 {
    let base = timebase();
    // Duration is at most 94 bits in nanoseconds, and the timebase terms are u32.
    let ticks = (remaining.as_nanos() * u128::from(base.denom)).div_ceil(u128::from(base.numer));
    u128::from(blaze_sys::macos_kernel::MachTime::now().0) + ticks
}

#[cfg(windows)]
pub(super) fn counter_frequency() -> u64 {
    static HZ: crate::sync::OnceLock<u64> = crate::sync::OnceLock::new();
    *HZ.get_or_init(|| match blaze_sys::windows::system::query_performance_frequency() {
        Ok(hz) if hz > 0 => hz.cast_unsigned(),
        result => panic!("invalid QueryPerformanceFrequency result: {result:?}"),
    })
}

#[cfg(windows)]
pub(super) fn monotonic_nanos() -> u64 {
    let ticks = blaze_sys::windows::system::query_performance_counter()
        .unwrap_or_else(|err| panic!("QueryPerformanceCounter failed: {err:?}"));
    crate::sys::helpers::mul_div_u64(ticks.cast_unsigned(), 1_000_000_000, counter_frequency())
}

#[cfg(windows)]
pub(super) fn wall_time() -> crate::sys::c::FILETIME {
    let t = blaze_sys::windows::system::system_time_precise();
    crate::sys::c::FILETIME { dwLowDateTime: t.dwLowDateTime, dwHighDateTime: t.dwHighDateTime }
}

#[cfg(unix)]
fn io_error(error: Errno) -> crate::io::Error {
    crate::io::Error::from_raw_os_error(i32::from(error.raw()))
}

#[cfg(target_os = "macos")]
pub(super) fn clone_file(from: i32, to: &crate::ffi::CStr) -> crate::io::Result<()> {
    use blaze_sys::posix::{
        io::CWD,
        proc::{CloneFlags, fclonefile_at},
    };
    fclonefile_at(Fd::new(from), CWD, blaze_sys::Path::new(to), CloneFlags::NONE).map_err(io_error)
}

/// Explicit offsets leave both file positions at zero if the filesystem refuses
/// the first request. Once bytes have been copied, never restart at offset zero.
#[cfg(target_os = "linux")]
pub(super) fn copy_regular(from: i32, to: i32) -> crate::io::Result<Option<u64>> {
    let mut offset = 0;
    loop {
        match blaze_sys::linux::copy_file_range(Fd::new(from), offset, Fd::new(to), offset, 1 << 30)
        {
            Ok(0) => return Ok((offset != 0).then_some(offset)),
            Ok(n) => {
                // The kernel advances a signed loff_t by at most the requested 1 GiB.
                offset += u64::try_from(n).map_err(|_| io_error(Errno::Overflow))?;
            }
            Err(Errno::Intr) => {}
            Err(Errno::NoSys | Errno::XDev | Errno::OpNotSupp | Errno::Inval | Errno::Perm)
                if offset == 0 =>
            {
                return Ok(None);
            }
            Err(error) => return Err(io_error(error)),
        }
    }
}

#[cfg(unix)]
pub(super) mod fd;
#[cfg(unix)]
pub(super) mod fs;
pub(super) mod memory;
#[cfg(unix)]
pub(super) mod process;
#[cfg(windows)]
pub(super) mod win_fs;

#[cfg(windows)]
pub(super) mod process {
    pub(crate) use blaze_sys::windows::system::{GetCurrentDirectoryW, SetCurrentDirectoryW};
    pub(crate) use blaze_sys::windows::threading::{
        get_current_process_id as getpid, sleep, switch_to_thread as yield_now,
    };

    use crate::sys::handle::Handle;

    pub(crate) fn pipe() -> crate::io::Result<(Handle, Handle)> {
        use crate::os::windows::io::FromRawHandle;

        let (read, write) = blaze_sys::windows::io::create_pipe(0)
            .map_err(|e| crate::io::Error::from_raw_os_error(e.0.cast_signed()))?;
        // SAFETY: CreatePipe returned two distinct owned handles. Transfer each exactly once.
        unsafe { Ok((Handle::from_raw_handle(read.raw()), Handle::from_raw_handle(write.raw()))) }
    }
}

#[cfg(target_os = "macos")]
pub(super) mod darwin_frontier;

pub(super) use blaze_sys::OsKernelCaps;
static KERNEL_CAPS: crate::sync::OnceLock<OsKernelCaps> = crate::sync::OnceLock::new();

/// Published before main. No file or volume capabilities are inferred from this snapshot.
pub(super) fn kernel_caps() -> &'static OsKernelCaps {
    KERNEL_CAPS.get_or_init(OsKernelCaps::probe)
}

extern "C" fn probe_kernel_at_startup() {
    let _ = kernel_caps();
}

// SAFETY: each platform's initializer section holds a process-lifetime C function
// pointer. The probe uses only kernel calls and resident system libraries.
#[used]
#[cfg_attr(target_os = "linux", unsafe(link_section = ".init_array"))]
#[cfg_attr(target_os = "macos", unsafe(link_section = "__DATA,__mod_init_func"))]
#[cfg_attr(windows, unsafe(link_section = ".CRT$XCU"))]
static PROBE_KERNEL: extern "C" fn() = probe_kernel_at_startup;

#[cfg(target_os = "linux")]
pub(super) mod linux {
    #[allow(unused_imports)]
    pub(in crate::sys) use blaze_sys::linux::{
        CloneArgs, CloneFlags, CloneOrCopy, OpenFlags, OpenHow, Resolve, clone3_process,
        ficlone_or_copy, frontier, futex_waitv, openat2, pidfd_open, slot::Watched,
    };
}
