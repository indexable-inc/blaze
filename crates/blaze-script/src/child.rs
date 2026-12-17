//! A program run with its whole environment given, its outputs to files, under a deadline that
//! kills its whole process group: how a script that times a program (`in_process`) or checks
//! that it works (`smoke`) runs it. Unix uses `wait4`, Windows a Job Object and the process handle.
//! In both cases the kernel's peak resident memory
//! and CPU time of the child come back with its exit status.
//!
//! On Unix the child leads a process group of its own, so the kill at the deadline takes what it
//! started too (a build's helpers, a program `blaze run` runs); a daemon, which starts in a
//! group of its own, outlives it, and the caller stops it (`blaze stop`).

use std::{
    ffi::OsStr,
    fs::OpenOptions,
    io::ErrorKind,
    path::Path,
    process::{Command, Stdio},
    time::Duration,
};

#[cfg(unix)]
use std::{ffi::c_long, io::Error, os::unix::{fs::OpenOptionsExt as _, process::CommandExt as _}, process::Child, time::Instant};
#[cfg(windows)]
mod windows;
#[cfg(windows)]
pub use windows::alive;
#[cfg(windows)]
pub(crate) use windows::{kill_and_reap, spawn_in_job, wait_error};

/// How often a running child is asked whether it ended: the wall time's resolution.
pub const POLL: Duration = Duration::from_millis(1);

/// Darwin's `suseconds_t` is only 32 bits. Leave the tail padding to the C ABI.
#[cfg(unix)]
#[repr(C)]
#[derive(Default)]
struct Timeval {
    seconds: c_long,
    #[cfg(target_os = "macos")]
    micros: i32,
    #[cfg(not(target_os = "macos"))]
    micros: c_long,
}

#[cfg(unix)]
impl Timeval {
    fn nanos(&self) -> u64 {
        let seconds = u64::try_from(self.seconds).unwrap_or(0);
        let micros = u64::try_from(self.micros).unwrap_or(0);
        seconds.saturating_mul(1_000_000_000).saturating_add(micros.saturating_mul(1_000))
    }
}

/// The kernel's account of a reaped child: two `timeval`s and 14 `long`s.
#[cfg(unix)]
#[repr(C)]
#[derive(Default)]
struct Rusage {
    utime: Timeval,
    stime: Timeval,
    maxrss: c_long,
    rest: [c_long; 13],
}

/// `struct rusage`'s size on 64-bit macOS and Linux, which [`Rusage`] must have.
#[cfg(unix)]
const RUSAGE_BYTES: usize = 144;
#[cfg(unix)]
const _: [(); RUSAGE_BYTES] = [(); std::mem::size_of::<Rusage>()];

#[cfg(unix)]
const WNOHANG: i32 = 1;
#[cfg(unix)]
const SIGKILL: i32 = 9;
#[cfg(unix)]
const ESRCH: i32 = 3;
#[cfg(unix)]
const ECHILD: i32 = 10;

// SAFETY: macOS and Linux use 32-bit pid_t and int. Rusage mirrors the C layout above.
#[cfg(unix)]
unsafe extern "C" {
    fn wait4(pid: i32, status: *mut i32, options: i32, rusage: *mut Rusage) -> i32;
    fn kill(pid: i32, signal: i32) -> i32;
}

/// `ru_maxrss` in bytes: macOS counts bytes, Linux kibibytes.
#[cfg(unix)]
fn rss_bytes(maxrss: c_long) -> u64 {
    let it = u64::try_from(maxrss).unwrap_or(0);
    if cfg!(target_os = "macos") { it } else { it.saturating_mul(1024) }
}

/// The caller owns the unreaped leader. Never signal after waiting for it:
/// once reaped, its numeric group ID can be reused by an unrelated process.
#[cfg(unix)]
fn kill_group(pid: u32) -> Result<(), String> {
    let leader = i32::try_from(pid).map_err(|e| format!("invalid group leader {pid}: {e}"))?;
    if leader <= 1 {
        return Err(format!("invalid group leader {leader}"));
    }
    // SAFETY: the negative argument names only this child's group.
    if unsafe { kill(-leader, SIGKILL) } == 0 {
        return Ok(());
    }
    let error = Error::last_os_error();
    // The whole group may have exited since the last poll.
    if error.raw_os_error() == Some(ESRCH) {
        return Ok(());
    }
    Err(format!("killing process group {leader}: {error}"))
}

/// Only an isolated run owns a group that cleanup can signal.
#[derive(Clone, Copy)]
pub(crate) enum GroupMode {
    Inherited,
    Isolated,
}

/// Signal before reaping, even if the leader exited while a descendant held a pipe.
/// The leader may have left its group, so even a successful group kill is insufficient.
#[cfg(unix)]
pub(crate) fn kill_and_reap(child: &mut Child, mode: GroupMode) -> Result<(), String> {
    let pid = child.id();
    let group = match mode {
        GroupMode::Inherited => Ok(()),
        GroupMode::Isolated => kill_group(pid),
    };
    if let Err(e) = child.kill() {
        if e.raw_os_error() != Some(ESRCH) && !matches!(e.kind(), ErrorKind::NotFound | ErrorKind::InvalidInput) {
            // A live leader could block wait indefinitely after a failed signal.
            return Err(match group {
                Ok(()) => format!("killing leader {pid}: {e}"),
                Err(cause) => format!("{cause}; killing leader {pid}: {e}"),
            });
        }
    }
    match (group, child.wait()) {
        (result, Ok(_)) => result,
        (Ok(()), Err(e)) => Err(format!("reaping {pid}: {e}")),
        (Err(group_error), Err(e)) => Err(format!("{group_error}; reaping {pid}: {e}")),
    }
}

/// ECHILD means we no longer own this PID. On other wait failures the
/// unreaped child still pins the group ID, so we can safely stop the run.
#[cfg(unix)]
pub(crate) fn wait_error(child: &mut Child, error: Error, mode: GroupMode) -> Error {
    if error.raw_os_error() == Some(ECHILD) {
        return error;
    }
    match kill_and_reap(child, mode) {
        Ok(()) => error,
        Err(cleanup) => Error::other(format!("{error}; {cleanup}")),
    }
}

/// One run that ended by itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Measured {
    pub wall_ns: u64,
    /// The child's peak resident memory, the kernel's count, in bytes.
    pub rss_bytes: u64,
    /// User and system CPU time of the child.
    pub cpu_ns: u64,
    /// The exit status; -1 when a signal ended it.
    pub status: i32,
}

/// How a bounded run ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ended {
    /// It exited (or a signal ended it) before the deadline.
    Exited(Measured),
    /// It was still running at the deadline, `after` from its start; its process group was
    /// killed and the child reaped.
    TimedOut { after: Duration },
}

/// Runs `argv` in `cwd` with exactly `env` (nothing of this process's environment), no
/// standard input, its outputs to `<log>.out` and `<log>.err`, as the leader of a process group
/// of its own. Give each concurrent run its own log stem in a trusted directory.
/// At `limit` the whole group receives SIGKILL before its leader is reaped and the outcome
/// is [`Ended::TimedOut`]. Start, signal and wait failures return `Err` with their cause.
pub fn run_logged<E: AsRef<OsStr>>(argv: &[String], cwd: &Path, env: &[(&str, E)], log: &Path, limit: Duration) -> Result<Ended, String> {
    let (program, args) = argv.split_first().ok_or("no program to run")?;
    if log.file_name().is_none() {
        return Err(format!("expected a log file name in {}", log.display()));
    }
    let file = |ext: &str| {
        let path = log.with_extension(ext);
        // A new private inode on each run. Replacing a name never truncates a
        // linked file, and create_new refuses any replacement racing this open.
        match std::fs::remove_file(&path) {
            Ok(()) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => return Err(format!("replacing log {}: {e}", path.display())),
        }
        let mut options = OpenOptions::new();
        #[cfg(unix)]
        options.mode(0o600);
        options.write(true).create_new(true).open(&path)
            .map_err(|e| format!("{} could not be made: {e}", path.display()))
    };
    let mut command = Command::new(program);
    command.env_clear().args(args).current_dir(cwd).stdin(Stdio::null());
    for (name, value) in env {
        let value: &OsStr = value.as_ref();
        if name.is_empty() || name.contains('=') || name.contains('\0') || value.as_encoded_bytes().contains(&0) {
            return Err("invalid environment name or value for logged child".to_owned());
        }
        command.env(name, value);
    }
    command.stdout(file("out")?).stderr(file("err")?);
    #[cfg(windows)]
    return windows::run(command, program, cwd, limit);
    #[cfg(unix)]
    run_unix(command, program, cwd, limit)
}

#[cfg(unix)]
fn run_unix(mut command: Command, program: &str, cwd: &Path, limit: Duration) -> Result<Ended, String> {
    command.process_group(0);
    let began = Instant::now();
    let mut child = command.spawn().map_err(|e| format!("{program} did not start in {}: {e}", cwd.display()))?;
    let pid = i32::try_from(child.id()).map_err(|err| format!("pid {} is not a pid_t: {err}", child.id()))?;
    let mut status = 0i32;
    let mut usage = Rusage::default();
    loop {
        // SAFETY: `pid` is this process's unreaped child. Both pointers are to
        // writable locals in the platform's C layout and live across the call.
        let got = unsafe { wait4(pid, &mut status, WNOHANG, &mut usage) };
        if got == pid {
            // A traced child can report a stop even without WUNTRACED.
            if status & 0x7f != 0x7f {
                break;
            }
        } else if got < 0 {
            let error = Error::last_os_error();
            if error.kind() != ErrorKind::Interrupted {
                return Err(format!("wait4({pid}): {}", wait_error(&mut child, error, GroupMode::Isolated)));
            }
        }
        let remaining = limit.saturating_sub(began.elapsed());
        if remaining.is_zero() {
            kill_and_reap(&mut child, GroupMode::Isolated).map_err(|e| format!("after timeout: {e}"))?;
            return Ok(Ended::TimedOut { after: limit });
        }
        std::thread::sleep(POLL.min(remaining));
    }
    let wall_ns = u64::try_from(began.elapsed().as_nanos()).unwrap_or(u64::MAX);
    let cpu_ns = usage.utime.nanos().saturating_add(usage.stime.nanos());
    // `WIFEXITED`/`WEXITSTATUS`, the same on both: a signal's end is -1.
    let status = if status & 0x7f == 0 { (status >> 8) & 0xff } else { -1 };
    Ok(Ended::Exited(Measured { wall_ns, rss_bytes: rss_bytes(usage.maxrss), cpu_ns, status }))
}

/// Whether the process `pid` exists, including one we lack permission to signal.
#[cfg(unix)]
pub fn alive(pid: i32) -> bool {
    if pid <= 0 {
        return false;
    }
    // SAFETY: signal 0 delivers nothing; positive pid selects one process.
    unsafe { kill(pid, 0) == 0 || Error::last_os_error().kind() == ErrorKind::PermissionDenied }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn rusage_has_the_kernels_layout() {
        assert_eq!(std::mem::size_of::<Rusage>(), RUSAGE_BYTES);
    }

    #[test]
    fn a_status_and_a_peak_come_back() {
        let dir = crate::TempDir::new("blaze-script-child-").unwrap();
        let log = dir.path().join("exit");
        let argv = ["/bin/sh".to_owned(), "-c".to_owned(), "echo said; exit 3".to_owned()];
        let ran = run_logged(&argv, dir.path(), &[] as &[(&str, &Path)], &log, Duration::from_secs(10)).unwrap();
        let Ended::Exited(it) = ran else { panic!("a run of `exit 3` timed out: {ran:?}") };
        assert_eq!(it.status, 3);
        assert!(it.rss_bytes > 0);
        assert_eq!(std::fs::read_to_string(log.with_extension("out")).unwrap(), "said\n");
    }

    #[test]
    fn wait_failure_only_stops_an_owned_group() {
        let mut child = Command::new("/bin/sh").args(["-c", "exit 3"]).process_group(0).spawn().unwrap();
        let lost = wait_error(&mut child, Error::from_raw_os_error(ECHILD), GroupMode::Isolated);
        assert_eq!(child.wait().unwrap().code(), Some(3));
        assert_eq!(lost.raw_os_error(), Some(ECHILD));

        let mut child = Command::new("/bin/sleep").arg("30").process_group(0).spawn().unwrap();
        let failed = wait_error(&mut child, Error::new(ErrorKind::InvalidInput, "wait failed"), GroupMode::Isolated);
        assert_eq!(failed.kind(), ErrorKind::InvalidInput);
        assert!(!child.try_wait().unwrap().unwrap().success());
    }

    #[test]
    fn cleanup_kills_the_leader_even_when_its_group_is_gone() {
        use std::os::unix::process::ExitStatusExt;

        // Inheriting our group gives the same state as leaving an empty group:
        // -pid names no group, but the child itself is still running.
        for mode in [GroupMode::Isolated, GroupMode::Inherited] {
            let mut child = Command::new("/bin/sleep").arg("2").spawn().unwrap();
            kill_and_reap(&mut child, mode).unwrap();
            assert_eq!(child.try_wait().unwrap().unwrap().signal(), Some(SIGKILL));
        }
    }

    #[test]
    fn the_deadline_kills_the_whole_group() {
        for (name, script) in [
            ("slow", "sleep 30 & echo $! > pid; wait"),
            ("ignore-term", "trap '' TERM; sleep 30 & echo $! > pid; wait"),
        ] {
            let dir = crate::TempDir::new("blaze-script-child-").unwrap();
            let log = dir.path().join(name);
            // The grandchild holds the group; killing only the child or only sending SIGTERM would leave it.
            let argv = ["/bin/sh".to_owned(), "-c".to_owned(), script.to_owned()];
            let started = Instant::now();
            let ran = run_logged(&argv, dir.path(), &[] as &[(&str, &Path)], &log, Duration::from_millis(300)).unwrap();
            assert_eq!(ran, Ended::TimedOut { after: Duration::from_millis(300) }, "{name}");
            assert!(started.elapsed() < Duration::from_secs(10), "{name}");
            let grandchild: i32 = std::fs::read_to_string(dir.path().join("pid")).unwrap().trim().parse().unwrap();
            let signaled = Instant::now();
            // Bounded: five seconds for the kernel to deliver the kill.
            while alive(grandchild) && signaled.elapsed() < Duration::from_secs(5) {
                std::thread::sleep(Duration::from_millis(10));
            }
            assert!(!alive(grandchild), "{name}: the grandchild {grandchild} outlived the kill of its group");
        }
    }
}
