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

// Round to nearest, ties up. All callers use at most 66 bits of counters and
// a scale <= 1000. Only the quotient may exceed a destination counter.
#[blaze::noalloc]
#[blaze::nopanic]
const fn rate(delta: u128, scale: u128, period: u128) -> u64 {
    let numerator = delta.saturating_mul(scale).saturating_add(period >> 1);
    match numerator.checked_div(period) {
        None => 0,
        Some(value) if value > crate::u128_from_u64(u64::MAX) => u64::MAX,
        Some(value) => {
            let [a, b, c, d, e, f, g, h, ..] = value.to_le_bytes();
            u64::from_le_bytes([a, b, c, d, e, f, g, h])
        }
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) const fn percent(used: u128, total: u128) -> u8 {
    let pct = rate(used, 100, total);
    let [low, ..] = pct.to_le_bytes();
    if pct > 100 { 100 } else { low }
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
    let dt_ms = crate::u128_from_u64(elapsed_ms);
    let dt_ns = dt_ms.saturating_mul(1_000_000);
    let d_cpu_ns = crate::u128_from_u64(curr.cpu_time_ns.saturating_sub(prev.cpu_time_ns));
    let d_read = crate::u128_from_u64(curr.disk_read_bytes.saturating_sub(prev.disk_read_bytes));
    let d_write = crate::u128_from_u64(curr.disk_write_bytes.saturating_sub(prev.disk_write_bytes));
    let cpu = rate(d_cpu_ns, 100, dt_ns);
    let [a, b, ..] = cpu.to_le_bytes();
    ProcRates {
        proc_cpu_pct: if cpu > 0xffff { u16::MAX } else { u16::from_le_bytes([a, b]) },
        io_read_bps: rate(d_read, 1_000, dt_ms),
        io_write_bps: rate(d_write, 1_000, dt_ms),
    }
}

/// Computes rounded aggregate process CPU utilization in tenths of a percent (`1425` = `142.5%`)
/// between `prev` and `curr` over `elapsed_ms` milliseconds.
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn compute_proc_cpu_x10(prev: ProcTelemetry, curr: ProcTelemetry, elapsed_ms: u64) -> u32 {
    if elapsed_ms == 0 {
        return 0;
    }
    let dt_ns = crate::u128_from_u64(elapsed_ms).saturating_mul(1_000_000);
    let d_cpu_ns = crate::u128_from_u64(curr.cpu_time_ns.saturating_sub(prev.cpu_time_ns));
    let cpu = rate(d_cpu_ns, 1_000, dt_ns);
    let [a, b, c, d, ..] = cpu.to_le_bytes();
    if cpu > crate::u32_to_u64(u32::MAX) { u32::MAX } else { u32::from_le_bytes([a, b, c, d]) }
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

        let pid = u32::from_ne_bytes(pid.to_ne_bytes());
        let mut path_buf = [0u8; 40];
        let mut data_buf = [0u8; PROC_BUF];

        let stat_path = format_proc_path(pid, b"stat", &mut path_buf)?;
        let stat_len = read_proc_file(stat_path, &mut data_buf, 8)?;
        let (cpu_time_ns, stat_threads) =
            parse_linux_proc_pid_stat(data_buf.get(..stat_len).unwrap_or(&[]), LINUX_CLK_TCK);

        let status_path = format_proc_path(pid, b"status", &mut path_buf)?;
        let status_len = read_proc_file(status_path, &mut data_buf, 8)?;
        let (phys_footprint_bytes, rss_bytes, status_threads) =
            parse_linux_proc_pid_status_with_rss(data_buf.get(..status_len).unwrap_or(&[]));

        let io_path = format_proc_path(pid, b"io", &mut path_buf)?;
        let io_len = read_proc_file(io_path, &mut data_buf, 8)?;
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
pub(crate) fn read_proc_file(
    path: crate::Path<'_>,
    buf: &mut [u8],
    max_reads: usize,
) -> Result<usize, Errno> {
    let fd = openat(CWD, path, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)?;
    let mut len = 0usize;
    let mut reads = 0usize;
    while len < buf.len() && reads < max_reads {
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
        let [d, ..] = (rem % 10).to_le_bytes();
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
    // Zero-based fields after comm: 11 utime, 12 stime, 17 num_threads.
    let mut fields = stat_fields(data);
    let utime = fields.nth(11).and_then(parse_digits).unwrap_or(0);
    let stime = fields.next().and_then(parse_digits).unwrap_or(0);
    let threads = fields.nth(4).and_then(parse_digits).unwrap_or(0);
    let cpu_time_ns = ticks_to_ns(utime.saturating_add(stime), clk_tck).unwrap_or(0);
    (cpu_time_ns, u32::try_from(threads).unwrap_or(u32::MAX))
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

    let mut lines = data;
    while let Some((key, rest)) = next_proc_value(&mut lines) {
        if key == b"RssAnon" {
            rss_anon_kb = parse_leading_u64(rest);
            has_rss_anon = true;
        } else if key == b"VmSwap" {
            vm_swap_kb = parse_leading_u64(rest);
        } else if key == b"VmRSS" {
            vm_rss_kb = parse_leading_u64(rest);
        } else if key == b"Threads" {
            let n = parse_leading_u64(rest);
            threads = u32::try_from(n).unwrap_or(u32::MAX);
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

    let mut lines = data;
    while let Some((key, rest)) = next_proc_value(&mut lines) {
        if key == b"read_bytes" {
            read_bytes = parse_leading_u64(rest);
        } else if key == b"write_bytes" {
            write_bytes = parse_leading_u64(rest);
        }
    }

    (read_bytes, write_bytes)
}

// Keep the bounds proof local. core's strip_prefix calls the panicking split_at
// after a separate length check, which the effect checker cannot carry into it.
#[blaze::noalloc]
#[blaze::nopanic]
fn next_proc_value<'a>(data: &mut &'a [u8]) -> Option<(&'a [u8], &'a [u8])> {
    while !data.is_empty() {
        let mut line = take_until(data, b'\n', b'\n');
        let len = line.len();
        let key = take_until(&mut line, b':', b':');
        if key.len() < len {
            return Some((key, line));
        }
    }
    None
}

/// Consume through the first delimiter, or consume the entire remaining slice.
#[blaze::noalloc]
#[blaze::nopanic]
fn take_until<'a>(data: &mut &'a [u8], a: u8, b: u8) -> &'a [u8] {
    let start = *data;
    while let [byte, tail @ ..] = *data {
        *data = tail;
        if *byte == a || *byte == b {
            let head_len = start.len().saturating_sub(tail.len()).saturating_sub(1);
            return start.get(..head_len).unwrap_or(&[]);
        }
    }
    start
}

// Field 2 (comm) may contain spaces and parentheses. Keep nonnumeric fields
// in the iterator so state and signed fields still count toward each index.
// Effect AIR keeps impl Trait opaque. Expose the concrete iterator within
// this crate so nopanic callers resolve both next and the nth override.
#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) fn stat_fields(data: &[u8]) -> StatFields<'_> {
    let mut head = data;
    while let [prefix @ .., last] = head {
        if *last == b')' {
            let mut tail = data.get(head.len()..).unwrap_or(&[]);
            return StatFields(take_until(&mut tail, b'\n', b'\r'));
        }
        head = prefix;
    }
    StatFields(&[])
}

pub(crate) struct StatFields<'a>(&'a [u8]);

impl<'a> Iterator for StatFields<'a> {
    type Item = &'a [u8];

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn next(&mut self) -> Option<Self::Item> {
        self.0 = trim_spaces(self.0);
        if self.0.is_empty() {
            return None;
        }
        Some(take_until(&mut self.0, b' ', b'\t'))
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn nth(&mut self, mut n: usize) -> Option<Self::Item> {
        while n != 0 {
            self.next()?;
            n = n.wrapping_sub(1);
        }
        self.next()
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) fn ticks_to_ns(ticks: u64, clk_tck: u64) -> Option<u64> {
    let ns = u128::from(ticks).saturating_mul(1_000_000_000).checked_div(u128::from(clk_tck))?;
    Some(u64::try_from(ns).unwrap_or(u64::MAX))
}

#[blaze::noalloc]
#[blaze::nopanic]
fn trim_spaces(mut bytes: &[u8]) -> &[u8] {
    while let [byte, tail @ ..] = bytes {
        if *byte != b' ' && *byte != b'\t' {
            break;
        }
        bytes = tail;
    }
    bytes
}

#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) fn parse_leading_u64(bytes: &[u8]) -> u64 {
    parse_digits(trim_spaces(bytes)).unwrap_or(0)
}

#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) fn parse_digits(bytes: &[u8]) -> Option<u64> {
    let mut value = 0u64;
    for &b in bytes {
        if !b.is_ascii_digit() {
            break;
        }
        value = value.saturating_mul(10).saturating_add(u64::from(b.wrapping_sub(b'0')));
    }
    bytes.first()?.is_ascii_digit().then_some(value)
}

#[cfg(test)]
mod tests {
    use super::{
        Errno, ProcRates, ProcTelemetry, compute_proc_cpu_x10, compute_proc_rates, format_proc_path,
        parse_linux_proc_pid_io, parse_linux_proc_pid_stat, parse_linux_proc_pid_status,
        parse_linux_proc_pid_status_with_rss,
    };
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    use super::sample_proc_telemetry;
    use crate::test_support::ok;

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
    fn proc_fields_stop_at_line_end_and_skip_malformed_keys() {
        let stat = b"1 (a)b) \tS 1 2 3 4 -1 6 7 8 9 10  250\t50\r\n0 0 0 0 99";
        assert_eq!(parse_linux_proc_pid_stat(stat, 100), (3_000_000_000, 0));
        assert_eq!(parse_linux_proc_pid_stat(stat, 0), (0, 0));
        assert_eq!(parse_linux_proc_pid_stat(b"missing comm", 100), (0, 0));
        let status = b"VmRSS:\t2 kB\nVmRSS\nThreads: 4294967296";
        assert_eq!(parse_linux_proc_pid_status_with_rss(status), (2048, 2048, u32::MAX));
        let io = b"\nread_bytes: 7\nread_bytes\nread_bytes_extra: 8\nwrite_bytes:\t9";
        assert_eq!(parse_linux_proc_pid_io(io), (7, 9));
    }

    #[test]
    fn linux_proc_parsers_decode_stat_status_io_and_paths() {
        let mut path_buf = [0u8; 40];
        let p = ok(format_proc_path(4219, b"status", &mut path_buf));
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

        let self_pid = ok(i32::try_from(std::process::id()));
        let sample = ok(sample_proc_telemetry(self_pid));
        assert!(sample.phys_footprint_bytes > 0, "expected nonzero footprint: {sample:?}");
        assert!(sample.threads >= 1, "expected at least 1 thread: {sample:?}");
    }
}
