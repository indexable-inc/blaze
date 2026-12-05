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
use crate::linux::{CWD, OpenFlags, openat, read};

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
        if self.total_bytes == 0 {
            return 0;
        }
        let num = (self.used_bytes as u128)
            .saturating_mul(100)
            .saturating_add((self.total_bytes as u128) >> 1);
        let pct = match num.checked_div(self.total_bytes as u128) {
            Some(v) => v,
            None => 0,
        };
        if pct > 100 { 100 } else { pct as u8 }
    }
}

/// Returns `(pid, ppid)` for the calling process (`(0, 0)` on unsupported targets).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn current_pid_ppid() -> (u32, u32) {
    #[cfg(unix)]
    {
        let pid = u32::try_from(crate::posix::thread::getpid()).unwrap_or(0);
        let ppid = u32::try_from(crate::posix::thread::getppid()).unwrap_or(0);
        (pid, ppid)
    }
    #[cfg(not(unix))]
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
        let len = read_proc_small(stat_path, &mut data_buf).ok()?;
        parse_linux_proc_pid_start_ns(data_buf.get(..len).unwrap_or(&[]), LINUX_CLK_TCK)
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
        let len = read_proc_small(crate::Path::new(c"/proc/meminfo"), &mut buf)?;
        Ok(parse_linux_proc_meminfo(buf.get(..len).unwrap_or(&[])))
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        Err(Errno::NoSys)
    }
}

/// Samples 1-, 5-, and 15-minute host load averages scaled by 100 (e.g. `142` = `1.42`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sample_load_avg_x100() -> Option<[u32; 3]> {
    #[cfg(unix)]
    {
        let [a, b, c] = crate::posix::proc::load_average()?;
        let scale = |v: f64| -> u32 {
            if !v.is_finite() || v <= 0.0 {
                return 0;
            }
            let scaled = v * 100.0 + 0.5;
            if scaled >= (u32::MAX as f64) {
                u32::MAX
            } else {
                scaled as u32
            }
        };
        Some([scale(a), scale(b), scale(c)])
    }
    #[cfg(not(unix))]
    {
        None
    }
}

/// Returns current wall-clock Unix time in milliseconds (`0` if unavailable).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn wall_clock_ms() -> u64 {
    #[cfg(unix)]
    {
        match crate::posix::io::clock_gettime(crate::posix::io::ClockId::Realtime) {
            Ok(ts) if ts.sec >= 0 && ts.nsec >= 0 => {
                (ts.sec as u64)
                    .saturating_mul(1_000)
                    .saturating_add((ts.nsec as u64) / 1_000_000)
            }
            _ => 0,
        }
    }
    #[cfg(not(unix))]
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
    #[cfg(target_os = "macos")]
    {
        let epoch_secs = (wall_ms / 1_000) as i64;
        if let Ok(tm) = crate::posix::io::localtime(epoch_secs) {
            let h = if tm.hour <= 0 { 0 } else if tm.hour >= 23 { 23 } else { tm.hour as u8 };
            let m = if tm.min <= 0 { 0 } else if tm.min >= 59 { 59 } else { tm.min as u8 };
            let s = if tm.sec <= 0 { 0 } else if tm.sec >= 59 { 59 } else { tm.sec as u8 };
            return (h, m, s);
        }
    }
    let secs_u64 = wall_ms / 1_000;
    let day_secs = match secs_u64.checked_rem(86_400) {
        Some(v) => v as u32,
        None => 0,
    };
    let h = (day_secs / 3_600) as u8;
    let m = ((day_secs % 3_600) / 60) as u8;
    let s = (day_secs % 60) as u8;
    (h, m, s)
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
#[blaze::noalloc]
#[blaze::nopanic]
fn read_proc_small(path: crate::Path<'_>, buf: &mut [u8]) -> Result<usize, Errno> {
    const MAX_READS: usize = 8;
    let fd = openat(CWD, path, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)?;
    let mut len = 0usize;
    let mut reads = 0usize;
    while len < buf.len() && reads < MAX_READS {
        let Some(tail) = buf.get_mut(len..) else {
            break;
        };
        match read(fd.fd(), tail) {
            Ok(0) => break,
            Ok(n) => len = len.saturating_add(n).min(buf.len()),
            Err(Errno::Intr) => {}
            Err(err) => return Err(err),
        }
        reads = reads.wrapping_add(1);
    }
    Ok(len)
}

/// Parses Linux `/proc/<pid>/stat` field 22 (`starttime`, 0-based field 19 after the last `')'`)
/// into nanoseconds since boot. Pure `#![no_std]` parser compiled and tested on all targets.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_linux_proc_pid_start_ns(data: &[u8], clk_tck: u64) -> Option<u64> {
    if clk_tck == 0 {
        return None;
    }
    let mut rparen = None;
    let mut idx = 0usize;
    while let Some(&b) = data.get(idx) {
        if b == b')' {
            rparen = Some(idx);
        }
        idx = idx.wrapping_add(1);
    }
    let mut cursor = rparen?.saturating_add(1);
    let mut field = 0usize;
    let mut target_tok: Option<&[u8]> = None;

    while field <= 19 {
        while let Some(&b) = data.get(cursor) {
            if b == b' ' || b == b'\t' {
                cursor = cursor.wrapping_add(1);
            } else {
                break;
            }
        }
        let start = cursor;
        while let Some(&b) = data.get(cursor) {
            if b != b' ' && b != b'\t' && b != b'\n' && b != b'\r' {
                cursor = cursor.wrapping_add(1);
            } else {
                break;
            }
        }
        if cursor == start {
            break;
        }
        if field == 19 {
            target_tok = data.get(start..cursor);
        }
        field = field.wrapping_add(1);
    }

    let ticks = parse_u64_digits(target_tok?)?;
    let ns = (ticks as u128).saturating_mul(1_000_000_000).checked_div(clk_tck as u128)?;
    Some(if ns > u64::MAX as u128 { u64::MAX } else { ns as u64 })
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

    let mut pos = 0usize;
    let len = data.len();
    while pos < len {
        let start = pos;
        while let Some(&b) = data.get(pos) {
            if b == b'\n' {
                break;
            }
            pos = pos.wrapping_add(1);
        }
        let line = data.get(start..pos).unwrap_or(&[]);
        if pos < len {
            pos = pos.wrapping_add(1);
        }

        if let Some(rest) = strip_prefix_bytes(line, b"MemTotal:") {
            total_kb = parse_leading_u64_bytes(rest);
        } else if let Some(rest) = strip_prefix_bytes(line, b"MemAvailable:") {
            avail_kb = parse_leading_u64_bytes(rest);
            has_avail = true;
        } else if let Some(rest) = strip_prefix_bytes(line, b"MemFree:") {
            free_kb = parse_leading_u64_bytes(rest);
        } else if let Some(rest) = strip_prefix_bytes(line, b"SwapTotal:") {
            swap_total_kb = parse_leading_u64_bytes(rest);
        } else if let Some(rest) = strip_prefix_bytes(line, b"SwapFree:") {
            swap_free_kb = parse_leading_u64_bytes(rest);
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

#[blaze::noalloc]
#[blaze::nopanic]
fn strip_prefix_bytes<'a>(line: &'a [u8], prefix: &[u8]) -> Option<&'a [u8]> {
    if line.len() < prefix.len() {
        return None;
    }
    let mut i = 0usize;
    while i < prefix.len() {
        if line.get(i) != prefix.get(i) {
            return None;
        }
        i = i.wrapping_add(1);
    }
    line.get(prefix.len()..)
}

#[blaze::noalloc]
#[blaze::nopanic]
fn parse_leading_u64_bytes(bytes: &[u8]) -> u64 {
    let mut i = 0usize;
    while let Some(&b) = bytes.get(i) {
        if b == b' ' || b == b'\t' {
            i = i.wrapping_add(1);
        } else {
            break;
        }
    }
    parse_u64_digits(bytes.get(i..).unwrap_or(&[])).unwrap_or(0)
}

#[blaze::noalloc]
#[blaze::nopanic]
fn parse_u64_digits(bytes: &[u8]) -> Option<u64> {
    let mut val = 0u64;
    let mut any = false;
    let mut i = 0usize;
    while let Some(&b) = bytes.get(i) {
        if b.is_ascii_digit() {
            val = val.saturating_mul(10).saturating_add(u64::from(b.wrapping_sub(b'0')));
            any = true;
            i = i.wrapping_add(1);
        } else {
            break;
        }
    }
    if any { Some(val) } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;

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
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[test]
    fn live_proc_helpers_verify_self_liveness_identity_mem_and_load() {
        let (pid, ppid) = current_pid_ppid();
        assert_eq!(pid, std::process::id());
        assert!(ppid > 0);
        assert!(!process_is_alive(0));
        assert!(!process_is_alive(u32::MAX));
        assert!(process_is_alive(pid));

        let start_ns = process_start_time_ns(pid).expect("self start_time_ns");
        assert!(start_ns > 0);
        assert!(process_identity_matches(pid, start_ns));
        assert!(process_identity_matches(pid, 0));
        assert!(!process_identity_matches(pid, start_ns ^ 1));

        let mem = sample_host_mem().expect("sample_host_mem");
        assert!(mem.total_bytes >= 512 * 1024 * 1024);
        assert!(mem.used_bytes > 0 && mem.used_bytes <= mem.total_bytes);

        let load = sample_load_avg_x100().expect("sample_load_avg_x100");
        assert!(load[0] < 1_000_000);

        let ms = wall_clock_ms();
        assert!(ms > 1_577_836_800_000);
        let (h, m, s) = display_clock_hms(ms);
        assert!(h < 24 && m < 60 && s < 60);
    }
}
