//! Cross-platform, `#![no_std]`, zero-allocation per-process execution telemetry (Rule 87).
//!
//! Captures point-in-time cumulative CPU time, physical memory footprint (Rule 50), disk I/O
//! read/write bytes, and live thread count for a single process ID — with zero allocations,
//! zero subprocesses, and zero panics (`#[blaze::noalloc]`, `#[blaze::nopanic]`):
//!
//! - **macOS:** delegates to existing [`crate::macos_proc`] wrappers (`proc_rusage_v4`,
//!   `proc_task_info`, `mach_timebase`), adding zero new `libSystem` imports (Rule 30).
//! - **Linux (`aarch64`, `x86_64`):** reads `/proc/<pid>/stat`, `/proc/<pid>/status`, and
//!   `/proc/<pid>/io` via raw `openat`/`read` syscalls into bounded stack buffers.
//! - **Other targets:** returns [`Errno::NoSys`].

use crate::Errno;
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
use crate::linux::{CWD, OpenFlags, openat, read};

/// Point-in-time cumulative execution telemetry for a single process.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ProcTelemetry {
    /// Cumulative CPU time (user + system) across all threads of the process, in nanoseconds.
    pub cpu_time_ns: u64,
    /// Physical memory footprint in bytes (Rule 50: `ri_phys_footprint` on macOS,
    /// `RssAnon + VmSwap` or `VmRSS` on Linux).
    pub phys_footprint_bytes: u64,
    /// Resident set size (RSS) in bytes (`pti_resident_size` on macOS, `VmRSS` on Linux).
    pub rss_bytes: u64,
    /// Cumulative disk bytes read by the process.
    pub disk_read_bytes: u64,
    /// Cumulative disk bytes written by the process.
    pub disk_write_bytes: u64,
    /// Live thread count of the process.
    pub threads: u32,
}

impl ProcTelemetry {
    /// Zeroed sample.
    pub const ZERO: Self = Self {
        cpu_time_ns: 0,
        phys_footprint_bytes: 0,
        rss_bytes: 0,
        disk_read_bytes: 0,
        disk_write_bytes: 0,
        threads: 0,
    };
}

/// Instantaneous process CPU% and disk I/O throughput rates computed from two consecutive
/// [`ProcTelemetry`] snapshots separated by `elapsed_ms` milliseconds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ProcRates {
    /// Aggregate process CPU% across cores (e.g. `100` = 1 full core, `920` = 9.2 cores).
    pub proc_cpu_pct: u16,
    /// Disk read throughput in bytes/second.
    pub io_read_bps: u64,
    /// Disk write throughput in bytes/second.
    pub io_write_bps: u64,
}

/// Computes rounded aggregate CPU% and disk read/write bytes/second between `prev` and `curr`
/// over `elapsed_ms` milliseconds.
///
/// Returns zero rates when `elapsed_ms == 0`. Uses `u128` intermediates and `checked_div` so
/// neither overflow nor div-by-zero panic paths exist under `#[blaze::nopanic]`.
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn compute_proc_rates(prev: ProcTelemetry, curr: ProcTelemetry, elapsed_ms: u64) -> ProcRates {
    if elapsed_ms == 0 {
        return ProcRates { proc_cpu_pct: 0, io_read_bps: 0, io_write_bps: 0 };
    }
    let dt_ms = elapsed_ms as u128;
    let dt_ns = dt_ms.saturating_mul(1_000_000);

    let d_cpu_ns = curr.cpu_time_ns.saturating_sub(prev.cpu_time_ns) as u128;
    let cpu_num = d_cpu_ns.saturating_mul(100).saturating_add(dt_ns >> 1);
    let cpu_raw = match cpu_num.checked_div(dt_ns) {
        Some(v) => v,
        None => 0,
    };
    let proc_cpu_pct = if cpu_raw > u16::MAX as u128 { u16::MAX } else { cpu_raw as u16 };

    let d_read = curr.disk_read_bytes.saturating_sub(prev.disk_read_bytes) as u128;
    let read_num = d_read.saturating_mul(1_000).saturating_add(dt_ms >> 1);
    let read_raw = match read_num.checked_div(dt_ms) {
        Some(v) => v,
        None => 0,
    };
    let io_read_bps = if read_raw > u64::MAX as u128 { u64::MAX } else { read_raw as u64 };

    let d_write = curr.disk_write_bytes.saturating_sub(prev.disk_write_bytes) as u128;
    let write_num = d_write.saturating_mul(1_000).saturating_add(dt_ms >> 1);
    let write_raw = match write_num.checked_div(dt_ms) {
        Some(v) => v,
        None => 0,
    };
    let io_write_bps = if write_raw > u64::MAX as u128 { u64::MAX } else { write_raw as u64 };

    ProcRates { proc_cpu_pct, io_read_bps, io_write_bps }
}

/// Computes rounded aggregate process CPU utilization in tenths of a percent (`1425` = `142.5%`)
/// between `prev` and `curr` over `elapsed_ms` milliseconds.
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn compute_proc_cpu_x10(prev: ProcTelemetry, curr: ProcTelemetry, elapsed_ms: u64) -> u32 {
    if elapsed_ms == 0 {
        return 0;
    }
    let dt_ns = (elapsed_ms as u128).saturating_mul(1_000_000);
    let d_cpu_ns = curr.cpu_time_ns.saturating_sub(prev.cpu_time_ns) as u128;
    let num = d_cpu_ns.saturating_mul(1_000).saturating_add(dt_ns >> 1);
    let raw = match num.checked_div(dt_ns) {
        Some(v) => v,
        None => 0,
    };
    if raw > u32::MAX as u128 { u32::MAX } else { raw as u32 }
}

/// Samples point-in-time cumulative CPU, physical footprint, disk I/O, and thread count for `pid`.
///
/// Refuses `pid <= 0` with [`Errno::Inval`]. Zero-alloc and panic-free.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sample_proc_telemetry(pid: i32) -> Result<ProcTelemetry, Errno> {
    if pid <= 0 {
        return Err(Errno::Inval);
    }

    #[cfg(target_os = "macos")]
    {
        let ru = crate::macos_proc::proc_rusage_v4(pid)?;
        let tb = crate::macos_proc::mach_timebase()?;
        let task = crate::macos_proc::proc_task_info(pid)?;
        let total_ticks = ru.user_time.saturating_add(ru.system_time);
        let cpu_time_ns = crate::macos_proc::ticks_to_ns(total_ticks, tb);
        Ok(ProcTelemetry {
            cpu_time_ns,
            phys_footprint_bytes: ru.phys_footprint,
            rss_bytes: task.resident_size,
            disk_read_bytes: ru.disk_read_bytes,
            disk_write_bytes: ru.disk_write_bytes,
            threads: task.threads,
        })
    }

    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        const PROC_BUF: usize = 4096;
        // Linux USER_HZ is 100 ticks/sec across arm64 and x86_64.
        const LINUX_CLK_TCK: u64 = 100;

        let mut path_buf = [0u8; 40];
        let mut data_buf = [0u8; PROC_BUF];

        let stat_path = format_proc_path(pid as u32, b"stat", &mut path_buf)?;
        let stat_len = read_proc_file(stat_path, &mut data_buf)?;
        let (cpu_time_ns, stat_threads) =
            parse_linux_proc_pid_stat(data_buf.get(..stat_len).unwrap_or(&[]), LINUX_CLK_TCK);

        let status_path = format_proc_path(pid as u32, b"status", &mut path_buf)?;
        let status_len = read_proc_file(status_path, &mut data_buf)?;
        let (phys_footprint_bytes, rss_bytes, status_threads) =
            parse_linux_proc_pid_status_with_rss(data_buf.get(..status_len).unwrap_or(&[]));

        let io_path = format_proc_path(pid as u32, b"io", &mut path_buf)?;
        let io_len = read_proc_file(io_path, &mut data_buf)?;
        let (disk_read_bytes, disk_write_bytes) =
            parse_linux_proc_pid_io(data_buf.get(..io_len).unwrap_or(&[]));

        let threads = if status_threads > 0 { status_threads } else { stat_threads };
        Ok(ProcTelemetry {
            cpu_time_ns,
            phys_footprint_bytes,
            rss_bytes,
            disk_read_bytes,
            disk_write_bytes,
            threads,
        })
    }

    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = pid;
        Err(Errno::NoSys)
    }
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
#[blaze::noalloc]
#[blaze::nopanic]
fn read_proc_file(path: crate::Path<'_>, buf: &mut [u8]) -> Result<usize, Errno> {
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

/// Formats `/proc/<pid>/<leaf>\0` into `buf` without heap allocation or panics.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn format_proc_path<'a>(pid: u32, leaf: &[u8], buf: &'a mut [u8]) -> Result<crate::Path<'a>, Errno> {
    const PREFIX: &[u8] = b"/proc/";
    let mut digits = [0u8; 10];
    let mut dlen = 0usize;
    let mut rem = pid;
    loop {
        let d = (rem % 10) as u8;
        if let Some(slot) = digits.get_mut(dlen) {
            *slot = b'0'.wrapping_add(d);
            dlen = dlen.wrapping_add(1);
        }
        rem /= 10;
        if rem == 0 {
            break;
        }
    }

    let total = PREFIX
        .len()
        .saturating_add(dlen)
        .saturating_add(1)
        .saturating_add(leaf.len())
        .saturating_add(1);
    if total > buf.len() {
        return Err(Errno::NameTooLong);
    }

    let mut pos = 0usize;
    let mut i = 0usize;
    while let (Some(&b), Some(dst)) = (PREFIX.get(i), buf.get_mut(pos)) {
        *dst = b;
        pos = pos.wrapping_add(1);
        i = i.wrapping_add(1);
    }
    let mut j = dlen;
    while j > 0 {
        j = j.wrapping_sub(1);
        if let (Some(&b), Some(dst)) = (digits.get(j), buf.get_mut(pos)) {
            *dst = b;
            pos = pos.wrapping_add(1);
        }
    }
    if let Some(dst) = buf.get_mut(pos) {
        *dst = b'/';
        pos = pos.wrapping_add(1);
    }
    let mut k = 0usize;
    while let (Some(&b), Some(dst)) = (leaf.get(k), buf.get_mut(pos)) {
        if b == 0 {
            return Err(Errno::Inval);
        }
        *dst = b;
        pos = pos.wrapping_add(1);
        k = k.wrapping_add(1);
    }
    if let Some(dst) = buf.get_mut(pos) {
        *dst = 0;
        pos = pos.wrapping_add(1);
    }
    let Some(slice) = buf.get(..pos) else {
        return Err(Errno::NameTooLong);
    };
    crate::Path::from_bytes_with_nul(slice).ok_or(Errno::Inval)
}

/// Parses Linux `/proc/<pid>/stat` bytes into `(cpu_time_ns, num_threads)`.
///
/// Pure `#![no_std]` parser compiled on all targets so every host tests the Linux parser.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_linux_proc_pid_stat(data: &[u8], clk_tck: u64) -> (u64, u32) {
    // Field 2 `(comm)` can contain spaces and parentheses; locate the LAST `')'`.
    let mut rparen = None;
    let mut idx = 0usize;
    while let Some(&b) = data.get(idx) {
        if b == b')' {
            rparen = Some(idx);
        }
        idx = idx.wrapping_add(1);
    }
    let Some(after_comm) = rparen.map(|p| p.saturating_add(1)) else {
        return (0, 0);
    };

    // Fields after `')'`:
    //   0: state, 1..10: ppid..cmajflt, 11: utime, 12: stime, 13..16: cutime..nice, 17: num_threads
    let mut cursor = after_comm;
    let mut field = 0usize;
    let mut utime = 0u64;
    let mut stime = 0u64;
    let mut threads = 0u32;

    while field <= 17 {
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
        let tok = data.get(start..cursor).unwrap_or(&[]);
        if field == 11 {
            utime = parse_u64_ascii(tok);
        } else if field == 12 {
            stime = parse_u64_ascii(tok);
        } else if field == 17 {
            let n = parse_u64_ascii(tok);
            threads = if n > u32::MAX as u64 { u32::MAX } else { n as u32 };
        }
        field = field.wrapping_add(1);
    }

    let ticks = utime.saturating_add(stime);
    let cpu_time_ns = if clk_tck == 0 {
        0
    } else {
        let num = (ticks as u128).saturating_mul(1_000_000_000);
        let ns = match num.checked_div(clk_tck as u128) {
            Some(v) => v,
            None => 0,
        };
        if ns > u64::MAX as u128 { u64::MAX } else { ns as u64 }
    };
    (cpu_time_ns, threads)
}

/// Parses Linux `/proc/<pid>/status` bytes into `(phys_footprint_bytes, threads)`.
///
/// Uses `RssAnon + VmSwap` (Rule 50 physical footprint equivalent on Linux) when `RssAnon` is
/// reported, otherwise falls back to `VmRSS`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_linux_proc_pid_status(data: &[u8]) -> (u64, u32) {
    let (fp, _rss, threads) = parse_linux_proc_pid_status_with_rss(data);
    (fp, threads)
}

/// Parses Linux `/proc/<pid>/status` bytes into `(phys_footprint_bytes, rss_bytes, threads)`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_linux_proc_pid_status_with_rss(data: &[u8]) -> (u64, u64, u32) {
    let mut rss_anon_kb = 0u64;
    let mut has_rss_anon = false;
    let mut vm_swap_kb = 0u64;
    let mut vm_rss_kb = 0u64;
    let mut threads = 0u32;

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

        if let Some(rest) = strip_prefix_bytes(line, b"RssAnon:") {
            rss_anon_kb = parse_leading_u64(rest);
            has_rss_anon = true;
        } else if let Some(rest) = strip_prefix_bytes(line, b"VmSwap:") {
            vm_swap_kb = parse_leading_u64(rest);
        } else if let Some(rest) = strip_prefix_bytes(line, b"VmRSS:") {
            vm_rss_kb = parse_leading_u64(rest);
        } else if let Some(rest) = strip_prefix_bytes(line, b"Threads:") {
            let n = parse_leading_u64(rest);
            threads = if n > u32::MAX as u64 { u32::MAX } else { n as u32 };
        }
    }

    let kb = if has_rss_anon { rss_anon_kb.saturating_add(vm_swap_kb) } else { vm_rss_kb };
    (kb.saturating_mul(1024), vm_rss_kb.saturating_mul(1024), threads)
}

/// Parses Linux `/proc/<pid>/io` bytes into `(read_bytes, write_bytes)`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_linux_proc_pid_io(data: &[u8]) -> (u64, u64) {
    let mut read_bytes = 0u64;
    let mut write_bytes = 0u64;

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

        if let Some(rest) = strip_prefix_bytes(line, b"read_bytes:") {
            read_bytes = parse_leading_u64(rest);
        } else if let Some(rest) = strip_prefix_bytes(line, b"write_bytes:") {
            write_bytes = parse_leading_u64(rest);
        }
    }

    (read_bytes, write_bytes)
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
fn parse_leading_u64(bytes: &[u8]) -> u64 {
    let mut i = 0usize;
    while let Some(&b) = bytes.get(i) {
        if b == b' ' || b == b'\t' {
            i = i.wrapping_add(1);
        } else {
            break;
        }
    }
    parse_u64_ascii(bytes.get(i..).unwrap_or(&[]))
}

#[blaze::noalloc]
#[blaze::nopanic]
fn parse_u64_ascii(bytes: &[u8]) -> u64 {
    let mut val = 0u64;
    let mut i = 0usize;
    while let Some(&b) = bytes.get(i) {
        if b.is_ascii_digit() {
            val = val.saturating_mul(10).saturating_add(u64::from(b.wrapping_sub(b'0')));
            i = i.wrapping_add(1);
        } else {
            break;
        }
    }
    val
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compute_proc_rates_calculates_cpu_pct_and_io_bps() {
        let a = ProcTelemetry {
            cpu_time_ns: 1_000_000_000,
            phys_footprint_bytes: 64 * 1024 * 1024,
            rss_bytes: 80 * 1024 * 1024,
            disk_read_bytes: 10_000_000,
            disk_write_bytes: 5_000_000,
            threads: 8,
        };
        // Zero elapsed -> zero rates, never panics.
        assert_eq!(compute_proc_rates(a, a, 0), ProcRates::default());
        assert_eq!(compute_proc_cpu_x10(a, a, 0), 0);

        // Over 100 ms: +920 ms CPU time (9.2 cores -> 920%), +47.9 MB read (479 MB/s), +2 MB write (20 MB/s).
        let b = ProcTelemetry {
            cpu_time_ns: 1_920_000_000,
            phys_footprint_bytes: 68 * 1024 * 1024,
            rss_bytes: 84 * 1024 * 1024,
            disk_read_bytes: 57_900_000,
            disk_write_bytes: 7_000_000,
            threads: 14,
        };
        let rates = compute_proc_rates(a, b, 100);
        assert_eq!(rates.proc_cpu_pct, 920);
        assert_eq!(compute_proc_cpu_x10(a, b, 100), 9200);
        assert_eq!(rates.io_read_bps, 479_000_000);
        assert_eq!(rates.io_write_bps, 20_000_000);

        // Decreasing counters saturate cleanly at 0.
        let rev = compute_proc_rates(b, a, 100);
        assert_eq!(rev, ProcRates::default());
    }

    #[test]
    fn linux_proc_parsers_decode_stat_status_io_and_paths() {
        let mut path_buf = [0u8; 40];
        let p = format_proc_path(4219, b"status", &mut path_buf).expect("path fits");
        assert_eq!(p.bytes(), b"/proc/4219/status");
        let mut tiny = [0u8; 8];
        assert_eq!(format_proc_path(4219, b"status", &mut tiny).err(), Some(Errno::NameTooLong));

        // Comm with spaces and nested parens must still align utime/stime/num_threads cleanly.
        let stat = b"4219 (my (app) worker) R 1 4219 4219 0 -1 4194304 100 0 0 0 250 50 0 0 20 0 14 0 12345 0 0";
        let (cpu_ns, threads) = parse_linux_proc_pid_stat(stat, 100);
        assert_eq!(cpu_ns, 3_000_000_000); // (250 + 50) / 100 = 3.0s
        assert_eq!(threads, 14);

        let status = b"Name:\tworker\nThreads:\t14\nVmRSS:\t80000 kB\nRssAnon:\t65536 kB\nVmSwap:\t4096 kB\n";
        let (fp, rss, st_threads) = parse_linux_proc_pid_status_with_rss(status);
        assert_eq!(fp, (65536 + 4096) * 1024);
        assert_eq!(rss, 80000 * 1024);
        assert_eq!(st_threads, 14);
        assert_eq!(parse_linux_proc_pid_status(status), (fp, st_threads));

        let io = b"rchar: 999999\nwchar: 111111\nread_bytes: 479000000\nwrite_bytes: 12000000\n";
        assert_eq!(parse_linux_proc_pid_io(io), (479_000_000, 12_000_000));
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[test]
    fn sample_proc_telemetry_reads_self_and_guards_invalid_pid() {
        assert_eq!(sample_proc_telemetry(0), Err(Errno::Inval));
        assert_eq!(sample_proc_telemetry(-1), Err(Errno::Inval));

        let self_pid = std::process::id() as i32;
        let sample = sample_proc_telemetry(self_pid).expect("sample self telemetry");
        assert!(sample.phys_footprint_bytes > 0, "expected nonzero footprint: {sample:?}");
        assert!(sample.threads >= 1, "expected at least 1 thread: {sample:?}");
    }
}
