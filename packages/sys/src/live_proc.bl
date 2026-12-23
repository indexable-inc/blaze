//! Cross-platform, `#![no_std]`, zero-allocation OS process liveness, start-time identity,
//! host memory, and load-average helpers for `blaze top` (Rule 87).
//!
//! - **macOS:** delegates to existing [`crate::macos_proc`] and [`crate::posix`] wrappers
//!   (`kill_pid`, `proc_bsd_info`, `vm_mem_info`, `getloadavg`, `clock_gettime`, `localtime`),
//!   adding zero new `libSystem` imports (Rule 30).
//! - **Linux (`aarch64`, `x86_64`):** raw `kill(pid, 0)`, `/proc/<pid>/stat`, `/proc/meminfo`,
//!   and `sysinfo` via existing `crate::linux` syscalls (zero libc).
//! - **Other targets:** honest typed refusals / `false` / `None`.

use crate::Errno;
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
use crate::proc_telemetry::read_proc_file;
use crate::proc_telemetry::{parse_digits, parse_leading_u64, stat_fields, ticks_to_ns};

/// Host memory and swap snapshot in bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HostMemTelemetry {
    pub total_bytes: u64,
    pub used_bytes: u64,
    pub available_bytes: u64,
    pub swap_used_bytes: u64,
    pub swap_total_bytes: u64,
}

impl HostMemTelemetry {
    /// Zeroed memory sample.
    pub const ZERO: Self = Self {
        total_bytes: 0,
        used_bytes: 0,
        available_bytes: 0,
        swap_used_bytes: 0,
        swap_total_bytes: 0,
    };

    /// Used memory percentage (`0..=100`, integer rounded).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn used_pct(self) -> u8 {
        crate::proc_telemetry::percent(crate::u128_from_u64(self.used_bytes), crate::u128_from_u64(self.total_bytes))
    }
}

/// Returns `(pid, ppid)` for the calling process (`(0, 0)` on unsupported targets).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn current_pid_ppid() -> (u32, u32) {
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    {
        let pid = u32::try_from(crate::posix::thread::getpid()).unwrap_or(0);
        #[cfg(target_os = "linux")]
        let parent = crate::posix::thread::getppid();
        #[cfg(target_os = "macos")]
        let parent = crate::macos::cold::getppid();
        (pid, u32::try_from(parent).unwrap_or(0))
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        (0, 0)
    }
}

/// Returns `true` if `pid` currently refers to a live OS process (`kill(pid, 0)` returns `Ok(())`
/// or `Err(Errno::Perm)`). Always returns `false` for `pid == 0` or `pid > i32::MAX`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn process_is_alive(pid: u32) -> bool {
    let Ok(raw_pid) = i32::try_from(pid) else {
        return false;
    };
    if raw_pid <= 0 {
        return false;
    }
    #[cfg(target_os = "macos")]
    {
        matches!(crate::macos_proc::kill_pid(raw_pid, 0), Ok(()) | Err(Errno::Perm))
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        matches!(crate::linux::kill(raw_pid, 0), Ok(()) | Err(Errno::Perm))
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = raw_pid;
        false
    }
}

/// Returns the OS-reported start timestamp for `pid` in nanoseconds (Unix epoch ns on macOS via
/// `pbi_start_tvsec`/`pbi_start_tvusec`; monotonic boot-relative ns on Linux via `/proc/<pid>/stat`
/// field 22 `starttime`). Used as a stable PID-reuse guard inside live slots.
/// Returns `None` for invalid PIDs and unavailable start times, including when the
/// process has exited or its metadata is hidden from this user.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn process_start_time_ns(pid: u32) -> Option<u64> {
    let raw_pid = i32::try_from(pid).ok()?;
    if raw_pid <= 0 {
        return None;
    }
    #[cfg(target_os = "macos")]
    {
        let bsd = crate::macos_proc::proc_bsd_info(raw_pid).ok()?;
        let sec_ns = bsd.start_time_secs.saturating_mul(1_000_000_000);
        let usec_ns = bsd.start_time_usecs.saturating_mul(1_000);
        Some(sec_ns.saturating_add(usec_ns))
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        const PROC_BUF: usize = 4096;
        const LINUX_CLK_TCK: u64 = 100;
        let mut path_buf = [0u8; 40];
        let mut data_buf = [0u8; PROC_BUF];
        let stat_path = crate::proc_telemetry::format_proc_path(pid, b"stat", &mut path_buf).ok()?;
        let len = read_proc_file(stat_path, &mut data_buf, 8).ok()?;
        parse_linux_proc_pid_start_ns(data_buf.get(..len)?, LINUX_CLK_TCK)
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = raw_pid;
        None
    }
}

/// Returns `true` if `pid` is alive AND (when `expected_start_time_ns != 0` and the OS reports a
/// start time for `pid`) its start time matches `expected_start_time_ns`.
///
/// Prevents PID-reuse false positives when reaping stale `<pid>.slot` files.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn process_identity_matches(pid: u32, expected_start_time_ns: u64) -> bool {
    if !process_is_alive(pid) {
        return false;
    }
    if expected_start_time_ns == 0 {
        return true;
    }
    match process_start_time_ns(pid) {
        Some(actual) => actual == expected_start_time_ns,
        // Cross-UID permission may hide start time while `kill(pid, 0)` proved liveness.
        None => true,
    }
}

/// Samples host RAM and swap usage without heap allocation.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sample_host_mem() -> Result<HostMemTelemetry, Errno> {
    #[cfg(target_os = "macos")]
    {
        let vm = crate::macos_proc::vm_mem_info()?;
        let used_bytes = vm
            .app_bytes
            .saturating_add(vm.wired_bytes)
            .saturating_add(vm.compressed_bytes)
            .min(vm.total_bytes);
        let available_bytes = vm.total_bytes.saturating_sub(used_bytes);
        Ok(HostMemTelemetry {
            total_bytes: vm.total_bytes,
            used_bytes,
            available_bytes,
            swap_used_bytes: vm.swap_used_bytes,
            swap_total_bytes: vm.swap_total_bytes,
        })
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        const MEMINFO_BUF: usize = 8192;
        let mut buf = [0u8; MEMINFO_BUF];
        let path = crate::Path::new(const { crate::cstr_from_nul(b"/proc/meminfo\0") });
        let len = read_proc_file(path, &mut buf, 8)?;
        Ok(parse_linux_proc_meminfo(buf.get(..len).ok_or(Errno::Overflow)?))
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        Err(Errno::NoSys)
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
#[blaze::noalloc]
#[blaze::nopanic]
fn load_x100(value: f64) -> u32 {
    if !value.is_finite() || value <= 0.0 {
        return 0;
    }
    let rounded = value * 100.0 + 0.5;
    if rounded < 1.0 {
        return 0;
    }
    // Binary64 represents every u32 exactly, including this saturation threshold.
    const U32_MAX_F64: f64 = 4_294_967_295.0;
    if rounded >= U32_MAX_F64 {
        return u32::MAX;
    }
    // A positive normal binary64 in [1, 2^32) has exponent 0..=31.
    // Restore the implicit leading one and discard the fractional bits.
    const LEADING_ONE: u64 = 1 << 52;
    const FRACTION_MASK: u64 = LEADING_ONE - 1;
    let bits = rounded.to_bits();
    let significand = LEADING_ONE | (bits & FRACTION_MASK);
    let [shift, ..] = (1023_u64 + 52).wrapping_sub(bits >> 52).to_le_bytes();
    let [a, b, c, d, ..] = significand.wrapping_shr(u32::from(shift)).to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

/// Samples 1-, 5-, and 15-minute host load averages scaled by 100 (e.g. `142` = `1.42`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sample_load_avg_x100() -> Option<[u32; 3]> {
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    {
        let [a, b, c] = crate::posix::proc::load_average()?;
        Some([load_x100(a), load_x100(b), load_x100(c)])
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        None
    }
}

/// Returns current wall-clock Unix time in milliseconds (`0` if unavailable).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn wall_clock_ms() -> u64 {
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    {
        match crate::posix::io::clock_gettime(crate::posix::io::ClockId::Realtime) {
            Ok(ts) => {
                let (Ok(sec), Ok(nsec)) = (u64::try_from(ts.sec), u64::try_from(ts.nsec)) else {
                    return 0;
                };
                sec.saturating_mul(1_000).saturating_add(nsec / 1_000_000)
            }
            Err(_) => 0,
        }
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        0
    }
}

/// Returns local wall-clock `(hour, minute, second)` for display in `blaze top`'s header.
///
/// Uses `localtime_r` on macOS and UTC modular arithmetic on Linux (since `blaze-sys` avoids libc
/// on Linux).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn display_clock_hms(wall_ms: u64) -> (u8, u8, u8) {
    let secs = wall_ms / 1_000;
    #[cfg(target_os = "macos")]
    if let Ok(epoch_secs) = i64::try_from(secs) {
        if let Ok(tm) = crate::posix::io::localtime(epoch_secs) {
            let bounded = |value: i32, limit: u8| u8::try_from(value.min(i32::from(limit))).unwrap_or(0);
            return (bounded(tm.hour, 23), bounded(tm.min, 59), bounded(tm.sec, 59));
        }
    }
    let h = u8::try_from((secs / 3_600) % 24).unwrap_or(0);
    let m = u8::try_from((secs / 60) % 60).unwrap_or(0);
    let s = u8::try_from(secs % 60).unwrap_or(0);
    (h, m, s)
}

/// Parses Linux `/proc/<pid>/stat` field 22 (`starttime`, 0-based field 19 after the last `')'`)
/// into nanoseconds since boot. Pure `#![no_std]` parser compiled and tested on all targets.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_linux_proc_pid_start_ns(data: &[u8], clk_tck: u64) -> Option<u64> {
    if clk_tck == 0 {
        return None;
    }
    ticks_to_ns(parse_digits(stat_fields(data).nth(19)?)?, clk_tck)
}

/// Parses Linux `/proc/meminfo` bytes into [`HostMemTelemetry`]. Pure `#![no_std]` parser
/// compiled and tested on all targets.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_linux_proc_meminfo(data: &[u8]) -> HostMemTelemetry {
    let mut total_kb = 0u64;
    let mut avail_kb = 0u64;
    let mut has_avail = false;
    let mut free_kb = 0u64;
    let mut swap_total_kb = 0u64;
    let mut swap_free_kb = 0u64;

    // Match the first colon on each line. parse_leading_u64 stops at a newline.
    let mut line = data;
    let mut bytes = data;
    while let [byte, rest @ ..] = bytes {
        bytes = rest;
        if *byte == b'\n' {
            line = rest;
            continue;
        }
        if *byte != b':' || line.is_empty() {
            continue;
        }
        let len = line.len().saturating_sub(rest.len()).saturating_sub(1);
        let key = line.get(..len).unwrap_or(&[]);
        line = &[];
        if key == b"MemTotal" {
            total_kb = parse_leading_u64(rest);
        } else if key == b"MemAvailable" {
            avail_kb = parse_leading_u64(rest);
            has_avail = true;
        } else if key == b"MemFree" {
            free_kb = parse_leading_u64(rest);
        } else if key == b"SwapTotal" {
            swap_total_kb = parse_leading_u64(rest);
        } else if key == b"SwapFree" {
            swap_free_kb = parse_leading_u64(rest);
        }
    }

    let eff_avail_kb = if has_avail { avail_kb } else { free_kb };
    let used_kb = total_kb.saturating_sub(eff_avail_kb);
    let swap_used_kb = swap_total_kb.saturating_sub(swap_free_kb);
    HostMemTelemetry {
        total_bytes: total_kb.saturating_mul(1024),
        used_bytes: used_kb.saturating_mul(1024),
        available_bytes: eff_avail_kb.saturating_mul(1024),
        swap_used_bytes: swap_used_kb.saturating_mul(1024),
        swap_total_bytes: swap_total_kb.saturating_mul(1024),
    }
}

#[cfg(test)]
mod tests {
    use super::{HostMemTelemetry, parse_linux_proc_meminfo, parse_linux_proc_pid_start_ns};
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    use super::{
        current_pid_ppid, display_clock_hms, load_x100, process_identity_matches, process_is_alive,
        process_start_time_ns, sample_host_mem, sample_load_avg_x100, wall_clock_ms,
    };

    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    #[test]
    fn load_rounds_and_saturates() {
        assert_eq!(load_x100(-1.0), 0);
        assert_eq!(load_x100(f64::NAN), 0);
        assert_eq!(load_x100(f64::INFINITY), 0);
        assert_eq!(load_x100(0.004), 0);
        assert_eq!(load_x100(0.005), 1);
        assert_eq!(load_x100(1.125), 113);
        assert_eq!(load_x100(42_949_672.94), u32::MAX - 1);
        assert_eq!(load_x100(42_949_672.95), u32::MAX);
        assert_eq!(load_x100(f64::MAX), u32::MAX);
    }

    #[test]
    fn host_mem_used_pct_rounds_cleanly_and_handles_zero() {
        assert_eq!(HostMemTelemetry::ZERO.used_pct(), 0);
        let half = HostMemTelemetry {
            total_bytes: 32 * 1024 * 1024 * 1024,
            used_bytes: 16 * 1024 * 1024 * 1024,
            available_bytes: 16 * 1024 * 1024 * 1024,
            swap_used_bytes: 0,
            swap_total_bytes: 0,
        };
        assert_eq!(half.used_pct(), 50);
    }

    #[test]
    fn linux_parsers_decode_starttime_and_meminfo() {
        // Field 22 (0-based index 19 after ')') is `98765` ticks at 100 Hz -> 987.65 s = 987_650_000_000 ns.
        let stat = b"4219 (blaze (worker)) S 1 4219 4219 0 -1 4194304 10 0 0 0 250 50 0 0 20 0 14 0 98765 0 0";
        assert_eq!(parse_linux_proc_pid_start_ns(stat, 100), Some(987_650_000_000));
        assert_eq!(parse_linux_proc_pid_start_ns(stat, 0), None);
        assert_eq!(parse_linux_proc_pid_start_ns(b"no parens", 100), None);

        let meminfo = b"MemTotal:       32768000 kB\nMemFree:         2000000 kB\nMemAvailable:   12288000 kB\nSwapTotal:       4194304 kB\nSwapFree:        3145728 kB\n";
        let mem = parse_linux_proc_meminfo(meminfo);
        assert_eq!(mem.total_bytes, 32_768_000 * 1024);
        assert_eq!(mem.available_bytes, 12_288_000 * 1024);
        assert_eq!(mem.used_bytes, (32_768_000 - 12_288_000) * 1024);
        assert_eq!(mem.swap_total_bytes, 4_194_304 * 1024);
        assert_eq!(mem.swap_used_bytes, (4_194_304 - 3_145_728) * 1024);

        let short = parse_linux_proc_meminfo(
            b"\nMemTotal:\t9\xff\nMemAvailable\nMemAvailableExtra: 7\nx:MemAvailable: 6\n\
              \xffMemAvailable: 1\n MemAvailable: 3\nMemFree: 2",
        );
        assert_eq!(short.available_bytes, 2 * 1024);
        assert_eq!(short.used_bytes, 7 * 1024);
        assert_eq!(parse_linux_proc_meminfo(b"\n\n"), HostMemTelemetry::ZERO);
        let empty = parse_linux_proc_meminfo(b"MemFree: 4\nMemAvailable: 8\nMemAvailable:\t\n9");
        assert_eq!(empty.available_bytes, 0, "an empty value wins without reading the next line");
    }

    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    #[test]
    fn live_proc_helpers_verify_self_liveness_identity_mem_and_load() {
        let (pid, ppid) = current_pid_ppid();
        assert_eq!(pid, std::process::id());
        assert!(ppid > 0);
        assert!(!process_is_alive(0));
        assert!(!process_is_alive(u32::MAX));
        assert!(process_is_alive(pid));

        let start_ns = crate::test_support::some(process_start_time_ns(pid));
        assert!(start_ns > 0);
        assert!(process_identity_matches(pid, start_ns));
        assert!(process_identity_matches(pid, 0));
        assert!(!process_identity_matches(pid, start_ns ^ 1));

        let mem = crate::test_support::ok(sample_host_mem());
        assert!(mem.total_bytes >= 512 * 1024 * 1024);
        assert!(mem.used_bytes > 0 && mem.used_bytes <= mem.total_bytes);

        let load = crate::test_support::some(sample_load_avg_x100());
        assert!(load[0] < 1_000_000);

        let ms = wall_clock_ms();
        assert!(ms > 1_577_836_800_000);
        let (h, m, s) = display_clock_hms(ms);
        assert!(h < 24 && m < 60 && s < 60);
    }
}
