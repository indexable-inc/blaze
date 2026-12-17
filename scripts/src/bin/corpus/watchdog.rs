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
    pub(crate) log_out_mtime_ns: Option<i128>,
    pub(crate) log_err_len: u64,
    pub(crate) log_err_mtime_ns: Option<i128>,
    pub(crate) profile_len: u64,
    pub(crate) profile_mtime_ns: Option<i128>,
    pub(crate) start_len: u64,
    pub(crate) start_mtime_ns: Option<i128>,
    pub(crate) active_phase: Option<String>,
    pub(crate) monitoring_error: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum WatchdogAction {
    Continue,
    KillStall { stall_ms: u64, last_phase: String },
    MonitoringFailed { cause: String, confirmed_stall_ms: Option<u64> },
}

pub(crate) struct StallWatchdog {
    stall_threshold_ms: u64,
    stalled_since_ms: Option<u64>,
    unavailable_since_ms: Option<u64>,
    last: ProgressSample,
}

impl StallWatchdog {
    pub(crate) fn new(stall_threshold_ms: u64) -> Self {
        Self {
            stall_threshold_ms,
            stalled_since_ms: None,
            unavailable_since_ms: None,
            last: ProgressSample::default(),
        }
    }

    /// Times are relative to spawn. A single idle observation starts the clock,
    /// but cannot by itself prove a stall.
    #[must_use]
    pub(crate) fn sample(&mut self, mut next: ProgressSample) -> WatchdogAction {
        // Retain the last counters for exit accounting, but a blind interval
        // cannot contribute to the duration of a confirmed stall.
        let observed_cpu = !next.cpu_ms_by_pid.is_empty();
        if !observed_cpu {
            self.stalled_since_ms = None;
            next.cpu_ms_by_pid.clone_from(&self.last.cpu_ms_by_pid);
        }
        // Compare individual counters so a departing worker cannot hide another's progress.
        let progressing = next.cpu_ms_by_pid != self.last.cpu_ms_by_pid
            || next.cpu_tenths > 0
            || next.log_out_len != self.last.log_out_len
            || next.log_out_mtime_ns != self.last.log_out_mtime_ns
            || next.log_err_len != self.last.log_err_len
            || next.log_err_mtime_ns != self.last.log_err_mtime_ns
            || next.profile_len != self.last.profile_len
            || next.profile_mtime_ns != self.last.profile_mtime_ns
            || next.start_len != self.last.start_len
            || next.start_mtime_ns != self.last.start_mtime_ns
            || next.active_phase != self.last.active_phase;
        let error = next.monitoring_error.take();
        self.last = next;
        let wall_ms = self.last.now_ms;
        // A blind interval starts its own clock, never inheriting time from a
        // preceding idle sample. Any activity or recovered counters end it.
        if observed_cpu || progressing {
            self.unavailable_since_ms = None;
        } else if let Some(since) = self.unavailable_since_ms {
            let quiet_ms = wall_ms.saturating_sub(since);
            if quiet_ms >= self.stall_threshold_ms {
                // Keep the diagnostic stable so the runner logs it once per outage.
                return WatchdogAction::MonitoringFailed {
                    cause: format!(
                        "CPU unavailable and no file progress for at least {} ms, continuing supervision: {}",
                        self.stall_threshold_ms,
                        error.as_deref().unwrap_or("missing group CPU counters"),
                    ),
                    confirmed_stall_ms: None,
                };
            }
        } else {
            self.unavailable_since_ms = Some(wall_ms);
        }
        let confirmed_stall_ms = if progressing {
            self.stalled_since_ms = None;
            None
        } else if observed_cpu {
            let stall_ms = wall_ms.saturating_sub(*self.stalled_since_ms.get_or_insert(wall_ms));
            (stall_ms >= self.stall_threshold_ms).then_some(stall_ms)
        } else {
            None
        };
        if let Some(cause) = error {
            return WatchdogAction::MonitoringFailed { cause, confirmed_stall_ms };
        }
        if let Some(stall_ms) = confirmed_stall_ms {
            return WatchdogAction::KillStall { stall_ms, last_phase: self.last_phase() };
        }
        WatchdogAction::Continue
    }

    fn last_phase(&self) -> String {
        self.last.active_phase.as_deref().unwrap_or("unknown").to_owned()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum WatchedEnded {
    Exited(Measured),
    Stalled { stall_ms: u64, wall_ms: u64, rss_bytes: u64, last_phase: String },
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
fn parse_proc_stat(stat: &str) -> Option<(u64, u64, bool)> {
    // comm (field 2) can itself contain spaces and closing parentheses.
    let (_, tail) = stat.rsplit_once(')')?;
    let mut fields = tail.split_whitespace();
    let live = fields.next()? != "Z";
    let pgid = unsigned(fields.nth(1)?)?;
    // Fields 14 and 15 are utime and stime in USER_HZ (100 on supported Linux hosts).
    let user = unsigned(fields.nth(8)?)?;
    let system = unsigned(fields.next()?)?;
    Some((pgid, user.checked_add(system)?.checked_mul(10)?, live))
}

fn process_table(pgid: u32, columns: &str) -> Result<String, String> {
    let output = Command::new("/bin/ps")
        .env("LC_ALL", "C")
        .args(["-A", "-o", columns])
        .output()
        .map_err(|e| format!("sampling process group {pgid}: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "ps for process group {pgid} exited with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr),
        ));
    }
    String::from_utf8(output.stdout).map_err(|e| format!("invalid ps output for group {pgid}: {e}"))
}

fn process_sample(pgid: u32) -> Result<(u64, BTreeMap<u32, u64>, u64), String> {
    let text = process_table(pgid, "pgid=,pid=,rss=,time=,pcpu=")?;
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
            let (_, ms, _) = parse_proc_stat(&String::from_utf8_lossy(&bytes))
                .filter(|&(group, _, _)| group == u64::from(pgid))
                .ok_or_else(|| format!("invalid {path} for group {pgid}"))?;
            counters.insert(pid, ms);
        }
        Ok((sample.0, counters, 0))
    }
    #[cfg(not(target_os = "linux"))]
    Ok(sample)
}

// Sample the entire group independently of ps. A quiet leader may be waiting
// for a busy worker, so a leader-only observation cannot establish idleness.
#[cfg(target_os = "linux")]
fn proc_group(pgid: u32) -> Result<(BTreeMap<u32, u64>, bool), String> {
    let mut counters = BTreeMap::new();
    let mut any_live = false;
    for entry in std::fs::read_dir("/proc").map_err(|e| format!("opening /proc: {e}"))? {
        let entry = entry.map_err(|e| format!("listing /proc: {e}"))?;
        let Ok(pid) = entry.file_name().to_string_lossy().parse::<u32>() else {
            continue;
        };
        let bytes = match std::fs::read(entry.path().join("stat")) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == ErrorKind::NotFound => continue, // process exited
            Err(e) => return Err(format!("reading /proc/{pid}/stat: {e}")),
        };
        let (group, ms, live) = parse_proc_stat(&String::from_utf8_lossy(&bytes))
            .ok_or_else(|| format!("invalid /proc/{pid}/stat"))?;
        if group == u64::from(pgid) {
            counters.insert(pid, ms);
            any_live |= live;
        }
    }
    if !counters.contains_key(&pgid) {
        return Err(format!("missing /proc group leader {pgid}"));
    }
    Ok((counters, any_live))
}

#[cfg(target_os = "linux")]
fn independent_cpu(pgid: u32) -> Result<BTreeMap<u32, u64>, String> {
    proc_group(pgid).map(|(counters, _)| counters)
}

#[cfg(not(target_os = "linux"))]
fn independent_cpu(pgid: u32) -> Result<BTreeMap<u32, u64>, String> {
    let output = Command::new("/usr/bin/top")
        .env("LC_ALL", "C")
        .args(["-l", "1", "-F", "-R", "-stats", "pgrp,pid,time"])
        .output()
        .map_err(|e| format!("sampling group {pgid} with top: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "top exited with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    parse_top(&String::from_utf8_lossy(&output.stdout), pgid)
        .ok_or_else(|| format!("missing or invalid top sample for group {pgid}"))
}

#[cfg(any(not(target_os = "linux"), test))]
fn parse_top(text: &str, pgid: u32) -> Option<BTreeMap<u32, u64>> {
    let mut lines = text.lines();
    lines.find(|line| line.split_whitespace().eq(["PGRP", "PID", "TIME"]))?;
    let mut counters = BTreeMap::new();
    for line in lines.filter(|line| !line.trim().is_empty()) {
        let mut fields = line.split_whitespace();
        if unsigned(fields.next()?)? == u64::from(pgid) {
            let Ok(pid) = u32::try_from(unsigned(fields.next()?)?) else {
                return None;
            };
            let ms = parse_ps_time_ms(fields.next()?)?;
            if pid == 0 || fields.next().is_some() || counters.insert(pid, ms).is_some() {
                return None;
            }
        }
    }
    counters.contains_key(&pgid).then_some(counters)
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
    let meta = match std::fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(e) if e.kind() == ErrorKind::NotFound => {
            *previous = FileRevision::default();
            return Ok(None);
        }
        Err(e) => return Err(e),
    };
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
    // A failed tail read must not hide a successful metadata observation.
    *previous = revision;
    const TAIL: u64 = 8192;
    let mut file = File::open(path)?;
    file.seek(SeekFrom::Start(meta.len().saturating_sub(TAIL)))?;
    let mut bytes = Vec::new();
    file.take(TAIL).read_to_end(&mut bytes)?;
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

enum GroupSignal {
    Gone,
    Signaled,
}

/// Keep the leader unreaped across retries. Killing just the leader would
/// abandon its workers and allow reuse of the numeric group ID after wait.
fn signal_group(child: &Child) -> Result<GroupSignal, String> {
    let pid = child.id();
    let result = Command::new("/bin/kill")
        .env("LC_ALL", "C")
        .args(["-KILL", "--"])
        .arg(format!("-{pid}"))
        .output()
        .map_err(|e| format!("killing group {pid}: {e}"))?;
    if result.status.success() {
        return Ok(GroupSignal::Signaled);
    }
    // ESRCH proves absence independently of ps, even on a retry.
    let diagnostic = String::from_utf8_lossy(&result.stderr);
    if diagnostic.trim_end().ends_with("No such process") {
        return Ok(GroupSignal::Gone);
    }
    Err(format!("killing group {pid}: {diagnostic}"))
}

/// The unreaped leader may itself be a zombie. Reject incomplete tables.
fn group_stopped(text: &str, pgid: u32) -> Option<bool> {
    let mut observed = false;
    for line in text.lines().filter(|line| !line.trim().is_empty()) {
        let mut fields = line.split_whitespace();
        let group = unsigned(fields.next()?)?;
        let state = fields.next()?;
        if fields.next().is_some() {
            return None;
        }
        if group == u64::from(pgid) && !state.starts_with('Z') {
            return Some(false);
        }
        observed = true;
    }
    observed.then_some(true)
}

/// Once a signal is attempted it may already have reached part of the
/// group. Keep ownership here, outside progress sampling and exit polling.
fn terminate_stalled_group(child: &Child) {
    let pid = child.id();
    let retry = Duration::from_millis(100);
    let mut last_signal_error = None;
    let mut last_table_error = None;
    loop {
        match signal_group(child) {
            Ok(GroupSignal::Gone) => return,
            Ok(GroupSignal::Signaled) => {}
            Err(cause) => {
                if last_signal_error.as_ref() != Some(&cause) {
                    super::write_stderr(&format!("corpus: {cause}, checking group\n"));
                    last_signal_error = Some(cause);
                }
            }
        }
        let stopped = process_table(pid, "pgid=,stat=").and_then(|text| {
            group_stopped(&text, pid).ok_or_else(|| format!("invalid ps table for group {pid}"))
        });
        // Linux kill can succeed for a group containing only zombies.
        #[cfg(target_os = "linux")]
        let stopped = stopped.or_else(|cause| {
            proc_group(pid).map(|(_, live)| !live).map_err(|e| format!("{cause}; {e}"))
        });
        match stopped {
            Ok(true) => return,
            Ok(false) => {}
            Err(cause) => {
                if last_table_error.as_ref() != Some(&cause) {
                    super::write_stderr(&format!("corpus: {cause}, retrying group kill\n"));
                    last_table_error = Some(cause);
                }
            }
        }
        std::thread::sleep(retry);
    }
}

fn lost_ownership(error: &std::io::Error) -> bool {
    // Darwin and Linux use the same errno for a child reaped elsewhere.
    const ECHILD: i32 = 10;
    error.raw_os_error() == Some(ECHILD)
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
    let mut pending: Option<ProgressSample> = None;
    let mut termination = None;
    let mut wait_error = None;
    let mut monitoring_error = None;
    let poll = Duration::from_millis(5);
    loop {
        // Poll after sampling to catch a natural exit before acting on a stall.
        match child.try_wait() {
            Ok(Some(status)) => {
                // The leader may have exited naturally while signaling its group.
                if let Some(outcome) = termination
                    && exit_code(status) == -9
                {
                    return Ok(outcome);
                }
                let last_cpu_ms = watchdog
                    .last
                    .cpu_ms_by_pid
                    .values()
                    .copied()
                    .fold(0_u64, u64::saturating_add);
                let pending_cpu_ms = match pending {
                    Some(sample) => sample
                        .cpu_ms_by_pid
                        .values()
                        .copied()
                        .fold(0_u64, u64::saturating_add),
                    None => 0,
                };
                return Ok(WatchedEnded::Exited(Measured {
                    wall_ns: u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX),
                    rss_bytes: peak,
                    cpu_ns: last_cpu_ms.max(pending_cpu_ms).saturating_mul(1_000_000),
                    status: exit_code(status),
                }));
            }
            Ok(None) => wait_error = None,
            Err(e) if lost_ownership(&e) => return Err(format!("lost child {pid}: {e}")),
            Err(e) if e.kind() == ErrorKind::Interrupted => {}
            Err(e) => {
                if wait_error.is_none() {
                    super::write_stderr(&format!("corpus: waiting for {pid}: {e}, retrying\n"));
                }
                wait_error = Some(format!("waiting for {pid}: {e}"));
            }
        }
        // Successful signals still leave a reap obligation.
        if termination.is_some() {
            std::thread::sleep(poll);
            continue;
        }
        if let Some(sample) = pending.take() {
            let (stall, diagnostic) = match watchdog.sample(sample) {
                WatchdogAction::Continue => (None, None),
                WatchdogAction::MonitoringFailed { cause, confirmed_stall_ms } => {
                    (confirmed_stall_ms.map(|ms| (ms, watchdog.last_phase())), Some(cause))
                }
                WatchdogAction::KillStall { stall_ms, last_phase } => {
                    (Some((stall_ms, last_phase)), None)
                }
            };
            if let Some(cause) = &diagnostic
                && diagnostic != monitoring_error
            {
                super::write_stderr(&format!("corpus: watchdog pid {pid}: {cause}\n"));
            }
            monitoring_error = diagnostic;
            if let Some((stall_ms, last_phase)) = stall {
                terminate_stalled_group(child);
                termination = Some(WatchedEnded::Stalled {
                    stall_ms,
                    wall_ms: watchdog.last.now_ms,
                    rss_bytes: peak,
                    last_phase,
                });
                continue;
            }
        }
        let remaining = next_sample.saturating_sub(started.elapsed());
        if !remaining.is_zero() {
            std::thread::sleep(remaining.min(poll));
            continue;
        }
        next_sample = started.elapsed().saturating_add(Duration::from_millis(250));
        let mut errors = Vec::new();
        if let Some(cause) = &wait_error {
            errors.push(cause.clone());
        }
        let (cpu_ms_by_pid, cpu_tenths) = match process_sample(pid) {
            Ok((rss_kb, counters, cpu)) => {
                peak = peak.max(rss_kb.saturating_mul(1024));
                (counters, cpu)
            }
            Err(cause) => {
                errors.push(cause);
                // A missing group often means normal exit. Poll again before
                // paying for another process table walk on repeated failure.
                let mut counters = BTreeMap::new();
                if monitoring_error.is_some() {
                    match independent_cpu(pid) {
                        Ok(sample) => counters = sample,
                        Err(e) => errors.push(e),
                    }
                }
                (counters, 0)
            }
        };
        for (path, revision) in &mut files {
            match observe_file(path, revision) {
                Ok(Some(name)) => phase = Some(name),
                Ok(None) => {}
                Err(e) => errors.push(format!("reading progress from {}: {e}", path.display())),
            }
        }
        let [(_, start), (_, profile), (_, stdout), (_, stderr)] = &files;
        pending = Some(ProgressSample {
            now_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
            cpu_ms_by_pid,
            cpu_tenths,
            log_out_len: stdout.len,
            log_out_mtime_ns: stdout.mtime_ns,
            log_err_len: stderr.len,
            log_err_mtime_ns: stderr.mtime_ns,
            profile_len: profile.len,
            profile_mtime_ns: profile.mtime_ns,
            start_len: start.len,
            start_mtime_ns: start.mtime_ns,
            active_phase: phase.clone(),
            monitoring_error: (!errors.is_empty()).then(|| errors.join("; ")),
        });
    }
}

pub(crate) fn run_crate_watched(
    argv: &[String],
    cwd: &Path,
    env: &[(&str, OsString)],
    log: &Path,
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
            StallWatchdog::new(stall_secs.saturating_mul(1000)),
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
    assert_eq!(parse_proc_stat(stat), Some((12, 60, true)));
    assert_eq!(parse_proc_stat(&stat.replace(" R ", " Z ")), Some((12, 60, false)));
    assert_eq!(parse_proc_stat("12 (a) R 1 12 6 7 8 9 10 11 12 13 4"), None);
    assert_eq!(
        parse_top("Processes: 3\nPGRP PID TIME\n12 12 00:01.44\n12 14 00:00.03\n9 9 00:00.00", 12),
        Some(BTreeMap::from([(12, 1440), (14, 30)]))
    );
    assert_eq!(parse_top("PGRP PID TIME\n12 12 00:01.44\n12 14 ?", 12), None);
}

#[cfg(test)]
#[test]
fn fallback_cpu_activity_prevents_false_stalls() {
    let mut watch = StallWatchdog::new(2_000);
    for now_ms in [0, 250, 2_250, 4_250, 180_001] {
        let sample = ProgressSample { now_ms, cpu_tenths: 250, ..ProgressSample::default() };
        assert_eq!(watch.sample(sample), WatchdogAction::Continue);
    }
}

#[cfg(test)]
#[test]
fn only_a_continuous_quiet_outage_escalates_without_confirming_a_stall() {
    let mut watch = StallWatchdog::new(2_000);
    let mut sample = ProgressSample {
        monitoring_error: Some("ps and fallback failed".to_owned()),
        ..ProgressSample::default()
    };
    let waiting = WatchdogAction::MonitoringFailed {
        cause: "ps and fallback failed".to_owned(),
        confirmed_stall_ms: None,
    };
    assert_eq!(watch.sample(sample.clone()), waiting);
    let changes: [fn(&mut ProgressSample); 4] = [
        |s| s.log_out_len += 1,
        |s| s.profile_mtime_ns = Some(42),
        |s| s.cpu_tenths = 1,
        |s| {
            s.cpu_ms_by_pid.insert(12, 1);
        },
    ];
    for change in changes {
        sample.now_ms += 2_000;
        change(&mut sample);
        assert_eq!(watch.sample(sample.clone()), waiting);
        sample.cpu_tenths = 0;
        sample.cpu_ms_by_pid.clear();
        sample.now_ms += 250;
        assert_eq!(watch.sample(sample.clone()), waiting);
    }
    sample.now_ms += 1_999;
    assert_eq!(watch.sample(sample.clone()), waiting);
    sample.now_ms += 1;
    let outage = watch.sample(sample.clone());
    assert!(matches!(
        &outage,
        WatchdogAction::MonitoringFailed { cause, confirmed_stall_ms: None }
            if cause.contains("continuing supervision") && cause.contains("ps and fallback failed")
    ));
    sample.now_ms += 180_000;
    assert_eq!(watch.sample(sample), outage);
}

#[cfg(test)]
#[test]
fn observation_errors_do_not_release_the_child_or_prove_a_stall() {
    assert!(lost_ownership(&std::io::Error::from_raw_os_error(10)));
    assert!(!lost_ownership(&std::io::Error::from(ErrorKind::Interrupted)));
    assert!(!lost_ownership(&std::io::Error::other("temporary failure")));
    let mut watch = StallWatchdog::new(2_000);
    let mut sample =
        ProgressSample { cpu_ms_by_pid: BTreeMap::from([(12, 100)]), ..ProgressSample::default() };
    assert_eq!(watch.sample(sample.clone()), WatchdogAction::Continue);
    sample.now_ms = 250;
    assert_eq!(watch.sample(sample.clone()), WatchdogAction::Continue);
    sample.now_ms = 180_000;
    sample.monitoring_error = Some("ps".to_owned());
    sample.cpu_ms_by_pid.clear();
    let failed = |confirmed_stall_ms| WatchdogAction::MonitoringFailed {
        cause: "ps".to_owned(),
        confirmed_stall_ms,
    };
    assert_eq!(watch.sample(sample.clone()), failed(None));
    sample.now_ms += 250;
    sample.cpu_ms_by_pid.insert(12, 100);
    assert_eq!(watch.sample(sample.clone()), failed(None));
    sample.now_ms += 2_000;
    assert_eq!(watch.sample(sample), failed(Some(2_000)));
}

#[cfg(test)]
#[test]
fn exited_leader_does_not_release_a_live_worker() {
    assert_eq!(group_stopped("12 Z\n12 R+\n99 S", 12), Some(false));
    assert_eq!(group_stopped("12 Z\n12 ZN\n99 S", 12), Some(true));
    assert_eq!(group_stopped("99 R", 12), Some(true));
    assert_eq!(group_stopped("12 Z\n12", 12), None);
    assert_eq!(group_stopped("", 12), None);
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
    let mut watch = StallWatchdog::new(2_000);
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
    let mut watch = StallWatchdog::new(2_000);
    let mut sample = ProgressSample {
        log_out_len: 20,
        cpu_ms_by_pid: BTreeMap::from([(1, 10)]),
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
    observe_change(&mut sample, |s| s.log_out_mtime_ns = Some(81));
    observe_change(&mut sample, |s| s.log_err_mtime_ns = Some(82));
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
