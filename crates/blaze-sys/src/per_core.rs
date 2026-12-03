//! Cross-platform, `#![no_std]`, zero-allocation per-core CPU tick sampling (Rule 87).
//!
//! - **macOS:** delegates to [`crate::macos_proc::cpu_core_ticks`]
//!   (`host_processor_info(PROCESSOR_CPU_LOAD_INFO)`), reusing the existing Mach FFI without
//!   adding any new `libSystem` imports (Rule 30).
//! - **Linux (`aarch64`, `x86_64`):** reads `/proc/stat` directly via raw `openat`/`read`
//!   syscalls (`crate::linux::fs`, zero libc, zero allocations) into a bounded stack buffer and
//!   parses `cpu<N>` tick counters with [`parse_linux_proc_stat`].
//! - **Other targets:** returns [`Errno::NoSys`].

use crate::Errno;
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
use crate::linux::{CWD, OpenFlags, openat, read};

/// Maximum logical CPU cores sampled in one call (Rule 18 bound; covers 128-core servers).
pub const MAX_CORES: usize = 128;

/// Cumulative scheduler tick counters for one logical CPU core.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CoreTicks {
    pub user: u64,
    pub system: u64,
    pub idle: u64,
    pub nice: u64,
}

impl CoreTicks {
    /// Zeroed tick sample.
    pub const ZERO: Self = Self { user: 0, system: 0, idle: 0, nice: 0 };

    /// Cumulative non-idle (busy) ticks (`user + system + nice`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn busy_ticks(self) -> u64 {
        self.user.saturating_add(self.system).saturating_add(self.nice)
    }

    /// Cumulative total ticks (`busy + idle`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn total_ticks(self) -> u64 {
        self.busy_ticks().saturating_add(self.idle)
    }

    /// Computes rounded CPU utilization in `0..=100` percent between `prev` and `curr`.
    ///
    /// Returns `0` when no total ticks elapsed (or if counters did not advance).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn utilization_pct(prev: Self, curr: Self) -> u8 {
        let d_user = curr.user.saturating_sub(prev.user);
        let d_sys = curr.system.saturating_sub(prev.system);
        let d_nice = curr.nice.saturating_sub(prev.nice);
        let d_idle = curr.idle.saturating_sub(prev.idle);
        let busy = d_user.saturating_add(d_sys).saturating_add(d_nice);
        let total = busy.saturating_add(d_idle);
        if total == 0 {
            return 0;
        }
        // Use u128 intermediate and `checked_div` so neither overflow nor div-by-zero panic paths
        // exist under `#[blaze::nopanic]`.
        let num = (busy as u128).saturating_mul(100).saturating_add((total as u128) >> 1);
        let pct = match num.checked_div(total as u128) {
            Some(v) => v,
            None => 0,
        };
        if pct > 100 { 100 } else { pct as u8 }
    }
}

/// Computes per-core utilization percentages (`0..=100`) from consecutive [`CoreTicks`] samples
/// into `out_pct`, returning the number of cores written.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn compute_per_core_pct(prev: &[CoreTicks], curr: &[CoreTicks], out_pct: &mut [u8]) -> usize {
    let count = prev.len().min(curr.len()).min(out_pct.len());
    let mut i = 0usize;
    while i < count {
        if let (Some(&p), Some(&c), Some(dst)) = (prev.get(i), curr.get(i), out_pct.get_mut(i)) {
            *dst = CoreTicks::utilization_pct(p, c);
        }
        i = i.wrapping_add(1);
    }
    count
}

/// Samples current cumulative per-core CPU ticks into `out`, returning the number of cores
/// written (`<= out.len().min(MAX_CORES)`).
///
/// Zero-alloc and panic-free (`#[blaze::noalloc]`, `#[blaze::nopanic]`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sample_per_core_ticks(out: &mut [CoreTicks]) -> Result<usize, Errno> {
    #[cfg(target_os = "macos")]
    {
        let mut raw = [crate::macos_proc::CpuCoreTicks::default(); MAX_CORES];
        let total = crate::macos_proc::cpu_core_ticks(&mut raw)?;
        let count = total.min(out.len()).min(MAX_CORES);
        let mut i = 0usize;
        while i < count {
            if let (Some(&src), Some(dst)) = (raw.get(i), out.get_mut(i)) {
                *dst = CoreTicks {
                    user: u64::from(src.user),
                    system: u64::from(src.system),
                    idle: u64::from(src.idle),
                    nice: u64::from(src.nice),
                };
            }
            i = i.wrapping_add(1);
        }
        Ok(count)
    }

    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        const STAT_BUF: usize = 32_768;
        const MAX_READS: usize = 16;

        let fd = openat(CWD, crate::Path::new(c"/proc/stat"), OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)?;
        let mut buf = [0u8; STAT_BUF];
        let mut len = 0usize;
        let mut reads = 0usize;
        while len < STAT_BUF && reads < MAX_READS {
            let Some(tail) = buf.get_mut(len..) else {
                break;
            };
            match read(fd.fd(), tail) {
                Ok(0) => break,
                Ok(n) => len = len.saturating_add(n).min(STAT_BUF),
                Err(Errno::Intr) => {}
                Err(err) => return Err(err),
            }
            reads = reads.wrapping_add(1);
        }
        let slice = buf.get(..len).unwrap_or(&[]);
        Ok(parse_linux_proc_stat(slice, out))
    }

    #[cfg(target_os = "windows")]
    {
        if out.is_empty() {
            return Ok(0);
        }
        let sys = crate::windows::threading::get_system_times().map_err(|err| err.to_errno())?;
        if let Some(dst) = out.first_mut() {
            *dst = crate::win_pure::windows_times_to_core_ticks(
                sys.idle_100ns,
                sys.kernel_100ns,
                sys.user_100ns,
            );
            return Ok(1);
        }
        Ok(0)
    }

    #[cfg(not(any(
        target_os = "macos",
        target_os = "windows",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = out;
        Err(Errno::NoSys)
    }
}

/// Samples the current process's cumulative `(kernel_100ns, user_100ns)` CPU times on Windows
/// via `GetProcessTimes(GetCurrentProcess())`.
#[cfg(target_os = "windows")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sample_windows_process_times() -> Result<(u64, u64), Errno> {
    let me = crate::windows::threading::get_current_process();
    let times = crate::windows::threading::get_process_times(me).map_err(|err| err.to_errno())?;
    Ok((times.kernel_100ns, times.user_100ns))
}

/// Parses Linux `/proc/stat` bytes into per-core [`CoreTicks`], skipping the aggregate `cpu `
/// line and filling up to `out.len().min(MAX_CORES)` sequential `cpu<N>` rows.
///
/// Pure `#![no_std]` parser compiled on all targets so every host tests the Linux parser.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_linux_proc_stat(data: &[u8], out: &mut [CoreTicks]) -> usize {
    let cap = out.len().min(MAX_CORES);
    if cap == 0 {
        return 0;
    }
    let mut written = 0usize;
    let mut pos = 0usize;
    let len = data.len();

    while pos < len && written < cap {
        // Find end of current line.
        let line_start = pos;
        while let Some(&b) = data.get(pos) {
            if b == b'\n' {
                break;
            }
            pos = pos.wrapping_add(1);
        }
        let line_end = pos;
        if pos < len {
            pos = pos.wrapping_add(1);
        }

        let Some(line) = data.get(line_start..line_end) else {
            continue;
        };
        // Match `cpu<digit>...` (skipping aggregate `cpu  ...` and non-cpu rows).
        let (Some(&b'c'), Some(&b'p'), Some(&b'u'), Some(&d)) =
            (line.first(), line.get(1), line.get(2), line.get(3))
        else {
            continue;
        };
        if !d.is_ascii_digit() {
            continue;
        }

        // Skip CPU index digits to the first whitespace separator.
        let mut cursor = 3usize;
        while let Some(&b) = line.get(cursor) {
            if b.is_ascii_digit() {
                cursor = cursor.wrapping_add(1);
            } else {
                break;
            }
        }

        // Parse up to 8 columns: user, nice, system, idle, iowait, irq, softirq, steal.
        let mut fields = [0u64; 8];
        let mut field_count = 0usize;
        while field_count < 8 {
            while let Some(&b) = line.get(cursor) {
                if b == b' ' || b == b'\t' {
                    cursor = cursor.wrapping_add(1);
                } else {
                    break;
                }
            }
            let start = cursor;
            let mut val = 0u64;
            while let Some(&b) = line.get(cursor) {
                if b.is_ascii_digit() {
                    val = val.saturating_mul(10).saturating_add(u64::from(b.wrapping_sub(b'0')));
                    cursor = cursor.wrapping_add(1);
                } else {
                    break;
                }
            }
            if cursor == start {
                break;
            }
            if let Some(slot) = fields.get_mut(field_count) {
                *slot = val;
            }
            field_count = field_count.wrapping_add(1);
        }

        if field_count < 4 {
            continue;
        }
        let [user, nice, sys, idle, iowait, irq, softirq, steal] = fields;
        if let Some(dst) = out.get_mut(written) {
            *dst = CoreTicks {
                user,
                nice,
                system: sys.saturating_add(irq).saturating_add(softirq).saturating_add(steal),
                idle: idle.saturating_add(iowait),
            };
            written = written.wrapping_add(1);
        }
    }

    written
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utilization_pct_handles_idle_half_full_and_edge_cases() {
        let a = CoreTicks { user: 100, system: 50, idle: 850, nice: 0 };
        // Identical sample -> 0%.
        assert_eq!(CoreTicks::utilization_pct(a, a), 0);

        // +50 user, +0 sys, +50 idle -> 50%.
        let b = CoreTicks { user: 150, system: 50, idle: 900, nice: 0 };
        assert_eq!(CoreTicks::utilization_pct(a, b), 50);

        // 100% busy (+80 user, +20 sys, +0 idle).
        let c = CoreTicks { user: 180, system: 70, idle: 850, nice: 0 };
        assert_eq!(CoreTicks::utilization_pct(a, c), 100);

        // 0% busy (+0 user, +0 sys, +100 idle).
        let d = CoreTicks { user: 100, system: 50, idle: 950, nice: 0 };
        assert_eq!(CoreTicks::utilization_pct(a, d), 0);

        // Counter drop / reset never panics or wraps.
        assert_eq!(CoreTicks::utilization_pct(c, CoreTicks::ZERO), 0);

        // Huge u64 deltas never overflow.
        let huge_prev = CoreTicks::ZERO;
        let huge_curr = CoreTicks { user: u64::MAX / 4, system: u64::MAX / 4, idle: u64::MAX / 2, nice: 0 };
        assert_eq!(CoreTicks::utilization_pct(huge_prev, huge_curr), 50);
    }

    #[test]
    fn parse_linux_proc_stat_parses_cores_skips_aggregate_and_bounds() {
        let sample = b"cpu  1000 20 300 5000 100 10 5 0 0 0\n\
cpu0 100 5 50 800 10 2 3 1 0 0\n\
cpu1 200 10 100 600 20 0 0 0 0 0\n\
cpu2 50 0 25 925\n\
intr 12345 0 0\n\
ctxt 99999\n";
        let mut cores = [CoreTicks::ZERO; 8];
        let count = parse_linux_proc_stat(sample, &mut cores);
        assert_eq!(count, 3);
        assert_eq!(cores[0], CoreTicks { user: 100, nice: 5, system: 56, idle: 810 });
        assert_eq!(cores[1], CoreTicks { user: 200, nice: 10, system: 100, idle: 620 });
        assert_eq!(cores[2], CoreTicks { user: 50, nice: 0, system: 25, idle: 925 });

        // Truncated output slice caps cleanly.
        let mut tiny = [CoreTicks::ZERO; 2];
        assert_eq!(parse_linux_proc_stat(sample, &mut tiny), 2);
        assert_eq!(tiny[1], cores[1]);
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[test]
    fn sample_per_core_ticks_reads_live_cores_and_valid_deltas() {
        let mut first = [CoreTicks::ZERO; MAX_CORES];
        let n1 = sample_per_core_ticks(&mut first).expect("first per-core tick sample");
        assert!(n1 > 0, "expected at least 1 logical CPU core");
        assert!(n1 <= MAX_CORES);
        assert!(
            first[..n1].iter().any(|c| c.total_ticks() > 0),
            "expected nonzero cumulative ticks across live cores"
        );

        // Brief real work so at least one core advances scheduler ticks cleanly.
        let mut acc = 0u64;
        for i in 0..200_000u64 {
            acc = acc.wrapping_add(i.wrapping_mul(31));
        }
        core::hint::black_box(acc);
        std::thread::sleep(core::time::Duration::from_millis(25));

        let mut second = [CoreTicks::ZERO; MAX_CORES];
        let n2 = sample_per_core_ticks(&mut second).expect("second per-core tick sample");
        assert_eq!(n2, n1);

        let mut pcts = [0u8; MAX_CORES];
        let got = compute_per_core_pct(&first[..n1], &second[..n2], &mut pcts);
        assert_eq!(got, n1);
        for &p in &pcts[..got] {
            assert!(p <= 100, "utilization percent out of 0..=100 range: {p}");
        }
    }
}
