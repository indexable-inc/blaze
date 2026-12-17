//! Progress decisions are independent of the clock, process table and filesystem.
//! Only the runner below owns a live child and its process group.

use std::{
    collections::BTreeMap,
    ffi::OsString,
    fs::{File, OpenOptions},
    io::{ErrorKind, Read as _, Seek as _, SeekFrom},
    os::unix::{
        fs::{MetadataExt as _, OpenOptionsExt as _},
        process::CommandExt as _,
    },
    path::Path,
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};

use blaze_paths::checkout::{PROFILE, START};
use blaze_script::child::Measured;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct ProgressSample {
    pub(crate) now_ms: u64,
    pub(crate) cpu_ms_by_pid: BTreeMap<u32, u64>,
    pub(crate) cpu_tenths: u64,
    pub(crate) log_out_len: u64,
    pub(crate) log_err_len: u64,
    pub(crate) profile_len: u64,
    pub(crate) profile_mtime_ns: Option<i128>,
    pub(crate) start_len: u64,
    pub(crate) start_mtime_ns: Option<i128>,
    pub(crate) active_phase: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum WatchdogAction {
    Continue,
    KillStall { stall_ms: u64, last_phase: String },
    KillCeiling { wall_ms: u64, last_phase: String },
}

pub(crate) struct StallWatchdog {
    stall_threshold_ms: u64,
    hard_ceiling_ms: u64,
    stalled_since_ms: Option<u64>,
    last: ProgressSample,
}

impl StallWatchdog {
    pub(crate) fn new(stall_threshold_ms: u64, hard_ceiling_ms: u64) -> Self {
        Self {
            stall_threshold_ms,
            hard_ceiling_ms,
            stalled_since_ms: None,
            last: ProgressSample::default(),
        }
    }

    /// Times are relative to spawn. A single idle observation starts the clock,
    /// but cannot by itself prove a stall.
    #[must_use]
    pub(crate) fn sample(&mut self, next: ProgressSample) -> WatchdogAction {
        // Compare individual counters so a departing worker cannot hide another's progress.
        let progressing = next.cpu_ms_by_pid != self.last.cpu_ms_by_pid
            || next.cpu_tenths > 0
            || next.log_out_len != self.last.log_out_len
            || next.log_err_len != self.last.log_err_len
            || next.profile_len != self.last.profile_len
            || next.profile_mtime_ns != self.last.profile_mtime_ns
            || next.start_len != self.last.start_len
            || next.start_mtime_ns != self.last.start_mtime_ns
            || next.active_phase != self.last.active_phase;
        self.last = next;
        let wall_ms = self.last.now_ms;
        if progressing {
            self.stalled_since_ms = None;
        } else {
            let stall_ms = wall_ms.saturating_sub(*self.stalled_since_ms.get_or_insert(wall_ms));
            if stall_ms >= self.stall_threshold_ms {
                return WatchdogAction::KillStall { stall_ms, last_phase: self.last_phase() };
            }
        }
        self.ceiling(wall_ms)
    }

    fn last_phase(&self) -> String {
        self.last.active_phase.as_deref().unwrap_or("unknown").to_owned()
    }

    fn ceiling(&self, wall_ms: u64) -> WatchdogAction {
        if wall_ms >= self.hard_ceiling_ms {
            WatchdogAction::KillCeiling { wall_ms, last_phase: self.last_phase() }
        } else {
            WatchdogAction::Continue
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum WatchedEnded {
    Exited(Measured),
    Stalled { stall_ms: u64, wall_ms: u64, rss_bytes: u64, last_phase: String },
    CeilingTimedOut { wall_ms: u64, rss_bytes: u64, last_phase: String },
}

fn unsigned(text: &str) -> Option<u64> {
    if text.is_empty() {
        return None;
    }
    text.bytes().try_fold(0_u64, |number, byte| {
        let digit = byte.checked_sub(b'0').filter(|&digit| digit < 10)?;
        number.checked_mul(10)?.checked_add(u64::from(digit))
    })
}

/// Parse a nonnegative decimal at fixed precision, truncating extra digits.
/// Reject invalid suffixes and overflow rather than mistaking them for idle CPU.
fn decimal(text: &str, precision: usize) -> Option<u64> {
    let (whole, fraction) = match text.split_once('.') {
        Some((_, "")) => return None,
        Some(pair) => pair,
        None => (text, ""),
    };
    if !fraction.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mut n = unsigned(whole)?;
    for digit in fraction.bytes().chain(std::iter::repeat(b'0')).take(precision) {
        n = n.checked_mul(10)?.checked_add(u64::from(digit.checked_sub(b'0')?))?;
    }
    Some(n)
}

/// BSD ps includes hundredths of a second. Linux may prefix an elapsed day count.
pub(crate) fn parse_ps_time_ms(text: &str) -> Option<u64> {
    let text = text.trim();
    let (days, clock) = match text.split_once('-') {
        Some((prefix, clock)) => (unsigned(prefix)?, clock),
        None => (0, text),
    };
    let mut fields = clock.rsplit(':');
    let seconds_ms = decimal(fields.next()?, 3)?;
    let minutes = unsigned(fields.next()?)?;
    let hours = match fields.next() {
        Some(hour) if minutes < 60 => unsigned(hour)?,
        Some(_) => return None,
        None if text.contains('-') => return None,
        None => 0,
    };
    if fields.next().is_some() || seconds_ms >= 60_000 || (text.contains('-') && hours >= 24) {
        return None;
    }
    days.checked_mul(24)?
        .checked_add(hours)?
        .checked_mul(60)?
        .checked_add(minutes)?
        .checked_mul(60_000)?
        .checked_add(seconds_ms)
}

/// Resident KiB, cumulative CPU milliseconds per PID and CPU percent in tenths.
/// Missing or malformed samples cannot establish that the compiler is idle.
pub(crate) fn parse_ps(text: &str, pgid: u32) -> Option<(u64, BTreeMap<u32, u64>, u64)> {
    let mut cpu_ms_by_pid = BTreeMap::new();
    let mut rss_kb = 0_u64;
    let mut cpu_tenths = 0_u64;
    for line in text.lines().filter(|line| !line.trim().is_empty()) {
        let mut fields = line.split_whitespace();
        if unsigned(fields.next()?)? == u64::from(pgid) {
            let Ok(pid) = u32::try_from(unsigned(fields.next()?)?) else {
                return None;
            };
            rss_kb = rss_kb.checked_add(unsigned(fields.next()?)?)?;
            let cpu_ms = parse_ps_time_ms(fields.next()?)?;
            if pid == 0 || cpu_ms_by_pid.insert(pid, cpu_ms).is_some() {
                return None;
            }
            cpu_tenths = cpu_tenths.checked_add(decimal(fields.next()?, 1)?)?;
            if fields.next().is_some() {
                return None;
            }
        }
    }
    (!cpu_ms_by_pid.is_empty()).then_some((rss_kb, cpu_ms_by_pid, cpu_tenths))
}

#[cfg(any(target_os = "linux", test))]
fn parse_proc_stat_ms(stat: &str, pgid: u32) -> Option<u64> {
    // comm (field 2) can itself contain spaces and closing parentheses.
    let (_, tail) = stat.rsplit_once(')')?;
    let mut fields = tail.split_whitespace();
    if unsigned(fields.nth(2)?)? != u64::from(pgid) {
        return None;
    }
    // Fields 14 and 15 are utime and stime in USER_HZ (100 on supported Linux hosts).
    let user = unsigned(fields.nth(8)?)?;
    let system = unsigned(fields.next()?)?;
    user.checked_add(system)?.checked_mul(10)
}

fn process_sample(pgid: u32) -> Result<(u64, BTreeMap<u32, u64>, u64), String> {
    let output = Command::new("/bin/ps")
        .env("LC_ALL", "C")
        .args(["-A", "-o", "pgid=,pid=,rss=,time=,pcpu="])
        .output()
        .map_err(|e| format!("sampling process group {pgid}: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "ps for process group {pgid} exited with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr),
        ));
    }
    let text = String::from_utf8_lossy(&output.stdout);
    let sample = parse_ps(&text, pgid)
        .ok_or_else(|| format!("missing or invalid ps sample for group {pgid}"))?;
    #[cfg(target_os = "linux")]
    {
        // Linux ps reports lifetime-average pcpu, which can outlive all activity.
        // Even without procfs, only changes in cumulative time or membership show CPU progress.
        let mut counters = BTreeMap::new();
        for &pid in sample.1.keys() {
            let path = format!("/proc/{pid}/stat");
            let bytes = match std::fs::read(&path) {
                Ok(bytes) => bytes,
                Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::PermissionDenied) => {
                    return Ok((sample.0, sample.1, 0));
                }
                Err(e) => return Err(format!("reading {path}: {e}")),
            };
            let ms = parse_proc_stat_ms(&String::from_utf8_lossy(&bytes), pgid)
                .ok_or_else(|| format!("invalid {path} for group {pgid}"))?;
            counters.insert(pid, ms);
        }
        Ok((sample.0, counters, 0))
    }
    #[cfg(not(target_os = "linux"))]
    Ok(sample)
}

fn exit_code(status: std::process::ExitStatus) -> i32 {
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return -signal;
    }
    status.code().unwrap_or(-1)
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct FileRevision {
    len: u64,
    mtime_ns: Option<i128>,
}

/// Inspect only the tail of changed files. A profile can be atomically
/// replaced or absent while the compiler is publishing it.
fn observe_file(path: &Path, previous: &mut FileRevision) -> std::io::Result<Option<String>> {
    let meta = std::fs::symlink_metadata(path)?;
    if !meta.is_file() {
        return Err(std::io::Error::other("expected a regular file"));
    }
    let revision = FileRevision {
        len: meta.len(),
        mtime_ns: Some(i128::from(meta.mtime()) * 1_000_000_000 + i128::from(meta.mtime_nsec())),
    };
    if *previous == revision {
        return Ok(None);
    }
    const TAIL: u64 = 8192;
    let mut file = File::open(path)?;
    file.seek(SeekFrom::Start(meta.len().saturating_sub(TAIL)))?;
    let mut bytes = Vec::new();
    file.take(TAIL).read_to_end(&mut bytes)?;
    *previous = revision;
    let text = String::from_utf8_lossy(&bytes);
    for line in text.lines().rev() {
        let line = line.trim();
        for tag in ["active_phase=", "phase=", "phase: "] {
            if let Some((_, after)) = line.split_once(tag)
                && let Some(name) = after.split_whitespace().next()
            {
                return Ok(Some(super::truncate_chars(name, 96)));
            }
        }
    }
    Ok(super::ledger::parse_profile_metrics(&text).slowest_phase)
}

/// Always signal the group before reaping its leader. Once reaped, that
/// numeric PID could identify an unrelated process.
fn kill_and_wait(child: &mut Child) -> Result<(), String> {
    let pid = child.id();
    let group = Command::new("/bin/kill").args(["-KILL", "--"]).arg(format!("-{pid}")).output();
    if let Err(e) = child.kill()
        && !matches!(e.kind(), ErrorKind::InvalidInput | ErrorKind::NotFound)
        && e.raw_os_error() != Some(3)
    {
        return Err(format!("killing pid {pid}: {e}"));
    }
    child.wait().map_err(|e| format!("reaping pid {pid}: {e}"))?;
    let result = group.map_err(|e| format!("killing group {pid}: {e}"))?;
    if !result.status.success() {
        return Err(format!("killing group {pid}: {}", String::from_utf8_lossy(&result.stderr)));
    }
    Ok(())
}

fn monitor(
    child: &mut Child,
    started: Instant,
    cwd: &Path,
    log: &Path,
    initial_phase: Option<String>,
    mut watchdog: StallWatchdog,
) -> Result<WatchedEnded, String> {
    let pid = child.id();
    let mut peak = 0_u64;
    let mut files =
        [cwd.join(START), cwd.join(PROFILE), log.with_extension("out"), log.with_extension("err")]
            .map(|path| (path, FileRevision::default()));
    let mut phase = initial_phase;
    let mut next_sample = Duration::ZERO;
    let mut pending: Result<WatchdogAction, String> = Ok(WatchdogAction::Continue);
    let mut monitoring_error = None;
    loop {
        // Recheck before acting on a sample, including a failed ps invocation.
        // The child may have exited while ps was running.
        match child.try_wait() {
            Ok(Some(status)) => {
                if let Some(cause) = monitoring_error {
                    return Err(cause);
                }
                return Ok(WatchedEnded::Exited(Measured {
                    wall_ns: u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX),
                    rss_bytes: peak,
                    cpu_ns: watchdog.last.cpu_ms_by_pid.values().copied()
                        .fold(0_u64, u64::saturating_add).saturating_mul(1_000_000),
                    status: exit_code(status),
                }));
            }
            Ok(None) => {}
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            // ECHILD means the PID is no longer ours to signal.
            Err(e) if e.raw_os_error() == Some(10) => {
                return Err(format!("waiting for {pid}: {e}"));
            }
            Err(e) => {
                return Err(match kill_and_wait(child) {
                    Ok(()) => format!("waiting for {pid}: {e}"),
                    Err(cleanup) => format!("waiting for {pid}: {e}; {cleanup}"),
                });
            }
        }
        let action = pending.unwrap_or_else(|cause| {
            // A failed observation breaks the chain of idle evidence.
            // Only the ceiling still applies until sampling recovers.
            if monitoring_error.is_none() {
                super::write_stderr(&format!("corpus: watchdog pid {pid}: {cause}\n"));
                monitoring_error = Some(cause);
            }
            watchdog.stalled_since_ms = None;
            watchdog.ceiling(u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX))
        });
        match action {
            WatchdogAction::Continue => {}
            WatchdogAction::KillStall { stall_ms, last_phase } => {
                kill_and_wait(child)?;
                return Ok(WatchedEnded::Stalled {
                    stall_ms,
                    wall_ms: watchdog.last.now_ms,
                    rss_bytes: peak,
                    last_phase,
                });
            }
            WatchdogAction::KillCeiling { wall_ms, last_phase } => {
                kill_and_wait(child)?;
                return monitoring_error.map_or(
                    Ok(WatchedEnded::CeilingTimedOut { wall_ms, rss_bytes: peak, last_phase }),
                    Err,
                );
            }
        }
        let remaining = next_sample.saturating_sub(started.elapsed());
        if !remaining.is_zero() {
            pending = Ok(WatchdogAction::Continue);
            std::thread::sleep(remaining.min(Duration::from_millis(5)));
            continue;
        }
        next_sample = started.elapsed().saturating_add(Duration::from_millis(250));
        pending = process_sample(pid).and_then(|(rss_kb, cpu_ms_by_pid, cpu_tenths)| {
            peak = peak.max(rss_kb.saturating_mul(1024));
            for (path, revision) in &mut files {
                match observe_file(path, revision) {
                    Ok(Some(name)) => phase = Some(name),
                    Ok(None) => {}
                    Err(e) if e.kind() == ErrorKind::NotFound => {
                        *revision = FileRevision::default()
                    }
                    Err(e) => return Err(format!("reading progress from {}: {e}", path.display())),
                }
            }
            let [(_, start), (_, profile), (_, stdout), (_, stderr)] = &files;
            monitoring_error = None;
            Ok(watchdog.sample(ProgressSample {
                now_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
                cpu_ms_by_pid,
                cpu_tenths,
                log_out_len: stdout.len,
                log_err_len: stderr.len,
                profile_len: profile.len,
                profile_mtime_ns: profile.mtime_ns,
                start_len: start.len,
                start_mtime_ns: start.mtime_ns,
                active_phase: phase.clone(),
            }))
        });
    }
}

pub(crate) fn run_crate_watched(
    argv: &[String],
    cwd: &Path,
    env: &[(&str, OsString)],
    log: &Path,
    timeout_ms: u64,
    stall_secs: u64,
) -> (Result<WatchedEnded, String>, String) {
    let Some((program, args)) = argv.split_first() else {
        return (Err("missing corpus command".to_owned()), String::new());
    };
    if log.file_name().is_none() {
        return (Err(format!("invalid log stem {}", log.display())), String::new());
    }
    let private_log = |ext: &str| {
        let path = log.with_extension(ext);
        match std::fs::remove_file(&path) {
            Ok(()) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => return Err(format!("replacing {}: {e}", path.display())),
        }
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)
            .map_err(|e| format!("creating {}: {e}", path.display()))
    };
    let stdout = match private_log("out") {
        Ok(file) => file,
        Err(e) => return (Err(e), String::new()),
    };
    let stderr = match private_log("err") {
        Ok(file) => file,
        Err(e) => {
            super::cleanup_log_file(&log.with_extension("out"));
            return (Err(e), String::new());
        }
    };
    let mut command = Command::new(program);
    command
        .args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env.iter().cloned())
        .stdin(Stdio::null())
        .stdout(stdout)
        .stderr(stderr)
        .process_group(0);
    let started = Instant::now();
    let result = match command.spawn() {
        Ok(mut child) => monitor(
            &mut child,
            started,
            cwd,
            log,
            args.first().cloned(),
            StallWatchdog::new(
                stall_secs.saturating_mul(1000),
                timeout_ms.saturating_mul(3).max(180_000),
            ),
        ),
        Err(e) => Err(format!("starting {program} in {}: {e}", cwd.display())),
    };
    super::collect_diagnostics(result, log)
}

#[cfg(test)]
#[test]
fn group_sample_rejects_absent_or_incomplete_telemetry() {
    assert_eq!(parse_ps("2 2 12 00:04 1.0", 1), None);
    assert_eq!(parse_ps("1 1 24 00:05 0.0\n1 2 11 ? 0.0", 1), None);
    assert_eq!(parse_ps("1 1 24 00:05 ?", 1), None);
    assert_eq!(parse_ps("1 1 18446744073709551615 00:00 0.0\n1 2 1 00:00 0.0", 1), None);
    assert_eq!(parse_ps("1 1 24 00:05 0.0\n1 1 24 00:05 0.0", 1), None);
}

#[cfg(test)]
#[test]
fn subsecond_group_counters() {
    assert_eq!(parse_ps_time_ms("01:02.03"), Some(62_030));
    assert_eq!(parse_ps_time_ms("00:00.01"), Some(10));
    assert_eq!(parse_ps_time_ms("00:00.0x"), None);
    let stat = "12 (a ) worker) R 1 12 6 7 8 9 10 11 12 13 4 2 16 17";
    assert_eq!(parse_proc_stat_ms(stat, 12), Some(60));
    assert_eq!(parse_proc_stat_ms(stat, 1), None);
    assert_eq!(parse_proc_stat_ms("12 (a) R 1 12 6 7 8 9 10 11 12 13 4", 12), None);
}

#[cfg(test)]
#[test]
fn fallback_cpu_activity_prevents_false_stalls() {
    let mut watch = StallWatchdog::new(2_000, 20_000);
    for now_ms in [0, 250, 2_250, 4_250] {
        let sample = ProgressSample { now_ms, cpu_tenths: 250, ..ProgressSample::default() };
        assert_eq!(watch.sample(sample), WatchdogAction::Continue);
    }
}

#[cfg(test)]
#[cfg(unix)]
#[test]
fn preserves_signal_and_normal_exit_codes() {
    use std::os::unix::process::ExitStatusExt as _;
    use std::process::ExitStatus;
    assert_eq!(exit_code(ExitStatus::from_raw(9)), -9);
    assert_eq!(exit_code(ExitStatus::from_raw(11 | 128)), -11);
    assert_eq!(exit_code(ExitStatus::from_raw(3 << 8)), 3);
}

#[cfg(test)]
#[test]
fn quiet_cpu_ticks_and_process_turnover_restart_idle_evidence() {
    let mut watch = StallWatchdog::new(2_000, 20_000);
    let mut observe = |now_ms, cputime_ms, members: &[u32]| {
        watch.sample(ProgressSample {
            now_ms,
            cpu_ms_by_pid: members.iter().map(|&pid| (pid, cputime_ms)).collect(),
            ..ProgressSample::default()
        })
    };
    let samples: &[(u64, u64, &[u32])] = &[
        (0, 0, &[1]),
        (250, 0, &[1]),
        (1_250, 0, &[1]),
        (1_500, 10, &[1]),
        (1_750, 10, &[1]),
        (3_750, 10, &[1, 2]),
        (4_000, 10, &[1, 2]),
        (6_000, 0, &[1]),
        (6_250, 0, &[1]),
        (8_249, 0, &[1]),
    ];
    for &(now_ms, cpu, members) in samples {
        assert_eq!(observe(now_ms, cpu, members), WatchdogAction::Continue);
    }
    assert_eq!(
        observe(8_250, 0, &[1]),
        WatchdogAction::KillStall { stall_ms: 2_000, last_phase: "unknown".to_owned() }
    );
}

#[cfg(test)]
#[test]
fn each_revision_resets_the_idle_clock_even_if_total_size_does_not_grow() {
    let mut watch = StallWatchdog::new(2_000, 30_000);
    let mut sample = ProgressSample {
        log_out_len: 20,
        log_err_len: 10,
        profile_len: 100,
        profile_mtime_ns: Some(12),
        start_mtime_ns: Some(11),
        active_phase: Some("check".to_owned()),
        ..ProgressSample::default()
    };
    assert_eq!(watch.sample(sample.clone()), WatchdogAction::Continue);
    let mut observe_change = |sample: &mut ProgressSample, change: fn(&mut ProgressSample)| {
        sample.now_ms += 1;
        assert_eq!(watch.sample(sample.clone()), WatchdogAction::Continue);
        sample.now_ms += 2_000;
        change(sample);
        assert_eq!(watch.sample(sample.clone()), WatchdogAction::Continue);
    };
    observe_change(&mut sample, |s| s.log_out_len = 5);
    observe_change(&mut sample, |s| s.log_err_len = 1);
    observe_change(&mut sample, |s| {
        s.log_out_len = 0;
        s.log_err_len = 6;
    });
    observe_change(&mut sample, |s| s.profile_len = 7);
    observe_change(&mut sample, |s| s.profile_mtime_ns = Some(13));
    observe_change(&mut sample, |s| s.start_mtime_ns = Some(14));
    observe_change(&mut sample, |s| s.active_phase = Some("build".to_owned()));
    observe_change(&mut sample, |s| {
        s.cpu_ms_by_pid.insert(1, 20);
    });
    sample.now_ms += 1;
    assert_eq!(watch.sample(sample.clone()), WatchdogAction::Continue);
    sample.now_ms += 2_000;
    assert_eq!(
        watch.sample(sample),
        WatchdogAction::KillStall { stall_ms: 2_000, last_phase: "build".to_owned() }
    );
}
