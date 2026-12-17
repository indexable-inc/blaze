//! Shared repository script support (docs/plan/design/scripts.md, "Tier 0").
//! The pinned release builds this crate, its dependencies and the scripts in `scripts/`.
//!
//! - [`input`]: a script's one typed input (AGENTS.md rule scripts-take-typed-input), with the
//!   refusals `tools/typed-input` gave, word for word.
//! - [`json`]: JSON read and written by blaze-json over blaze-data's value, and the [`json!`]
//!   macro.
//! - [`pyjson`]: JSON written as Python's `json.dumps` writes it, so a generated file comes out
//!   byte for byte as the Python script wrote it.
//! - [`run`], [`git`], [`run_shown`], [`run_within`]: a program run, its output captured or
//!   shown, or captured with a deadline.
//! - [`child`]: a program run with its whole environment given and its outputs to files, under
//!   a deadline that kills its process group, the kernel's peak memory and CPU time with its
//!   status (`in_process` times with it, `smoke` checks with it).
//! - [`pyfmt`]: `{x:g}`, `{x!r}` and `{x}` of a value, as an f-string writes them.
//! - [`pystr`]: Python's `splitlines` and whitespace, where Rust's `lines` and `trim` differ.
//! - [`regex`]: patterns, a Pike VM linear in the text, with the `regex` crate's interface.
//! - [`pypath`]: `os.path`'s `normpath`, `relpath` and the rest, `glob.glob` and `fnmatch`.
//! - [`TempDir`]: `tempfile.TemporaryDirectory`, for a `selftest` that writes files.
//! - [`fail`], [`expect`], [`exit`]: how a script ends, in an error or with a status, and how
//!   its `selftest` checks.
//! - [`fan_out`]: N at once with the results in the input's order, for `ThreadPoolExecutor` and
//!   asyncio's tasks under a semaphore.
//! - [`engine`], [`report`]: harness/v2's `engine.py` and `report.py`, the blaze under test and
//!   a run's result.
//! - [`toml`]: TOML read by blaze-toml and lowered to blaze-data's `Value`.
//! - [`ratchet`]: what a per-crate ratchet of scripts/ shares: Rust read as text, test code,
//!   the walk of crates/, the list and the base.
//! - [`finding`]: the record a ratchet's `findings` command prints.
//!
//! When a release carries bstd and reflection, a script's `Input::parse` is derived
//! (`bstd::data`) and these become bstd's (`blaze::std_use` moves the callers).

// `#[expect(blaze::..)]` names a blaze lint; inert under rustc.
#![feature(allocator_api, register_tool)]
#![cfg_attr(windows, feature(windows_process_extensions_raw_attribute))]
#![register_tool(blaze)]

pub mod child;
pub mod engine;
pub mod finding;
pub mod input;
pub mod json;
pub mod pyfmt;
pub mod pyjson;
pub mod pypath;
pub mod pystr;
pub mod ratchet;
pub mod regex;
pub mod report;
pub mod toml;

use std::{
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
    time::Duration,
};

pub use json::{Map, Put, Value};

/// Ends the script as Python's `sys.exit(f"{script}: {message}")` does: the line on standard
/// error, exit status 1.
pub fn fail(script: &str, message: &str) -> ! {
    eprintln!("{script}: {message}");
    exit(1)
}

/// Directories to remove at exit when they are empty (`atexit.register(os.rmdir...)`).
#[expect(
    blaze::process_static,
    reason = "a script process's directories to remove at exit: a handful per run, and the process is one script's run"
)]
static AT_EXIT: std::sync::Mutex<Vec<PathBuf>> = std::sync::Mutex::new(Vec::new());

/// `path` removed by [`exit`] if it is empty then, as storelib's `work_dir` registers it.
pub fn remove_at_exit_if_empty(path: &Path) {
    AT_EXIT.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push(path.to_owned());
}

/// Ends the script with `status`, after what `atexit` would run: each directory
/// [`remove_at_exit_if_empty`] named is removed if it is empty.
pub fn exit(status: i32) -> ! {
    let held = std::mem::take(&mut *AT_EXIT.lock().unwrap_or_else(std::sync::PoisonError::into_inner));
    for path in held.iter().rev() {
        let _ = std::fs::remove_dir(path);
    }
    std::process::exit(status)
}

/// `f` of each item, `jobs` at a time on named threads, each taking the next item; `emit` gets
/// the results in the items' order, each as soon as it and all before it are done (as a loop over
/// `ThreadPoolExecutor` futures in submission order).
pub fn fan_out<T: Sync, R: Send>(jobs: usize, items: &[T], f: impl Fn(&T) -> R + Sync, mut emit: impl FnMut(R)) {
    let next = AtomicUsize::new(0);
    let f = &f;
    let next = &next;
    std::thread::scope(|scope| {
        let (tx, rx) = std::sync::mpsc::channel::<(usize, R)>();
        for n in 0..jobs.clamp(1, items.len().max(1)) {
            let tx = tx.clone();
            let worker = move || {
                // Only index ownership is shared here. The channel publishes each result.
                while let Ok(i) = next.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |i| {
                    (i < items.len()).then(|| i + 1)
                }) {
                    if tx.send((i, f(&items[i]))).is_err() {
                        break;
                    }
                }
            };
            std::thread::Builder::new()
                .name(format!("fan-out-{n}"))
                .spawn_scoped(scope, worker)
                .unwrap_or_else(|e| fail("fan_out", &format!("a thread could not start: {e}")));
        }
        drop(tx);
        let mut held: Vec<Option<R>> = (0..items.len()).map(|_| None).collect();
        let mut at = 0;
        // Ends when every worker has ended and dropped its sender.
        for (i, result) in rx {
            held[i] = Some(result);
            while held.get(at).is_some_and(Option::is_some) {
                if let Some(result) = held[at].take() {
                    emit(result);
                }
                at += 1;
            }
        }
    });
}

/// `round(x, digits)` of a float, as Python rounds: to the nearest of the decimal places, the
/// exact binary value deciding.
pub fn py_round(x: f64, digits: usize) -> f64 {
    // Every finite binary64 is an integer multiple of 2^-1074.
    if digits >= 1074 || !x.is_finite() {
        return x;
    }
    format!("{x:.digits$}").parse().expect("a formatted finite decimal parses as f64")
}

/// `time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())`: now, in UTC, to the second.
pub fn utc_now() -> String {
    let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |it| it.as_secs());
    utc_of(secs)
}

/// The UTC time `secs` after the epoch as `%Y-%m-%dT%H:%M:%SZ`.
pub fn utc_of(secs: u64) -> String {
    let days = i64::try_from(secs / 86_400).unwrap_or(0);
    let rest = secs % 86_400;
    // Howard Hinnant's civil_from_days.
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z", rest / 3600, rest % 3600 / 60, rest % 60)
}

/// A `selftest`'s one check: when `holds` is false the script ends with
/// `<script> selftest: <what>`, exit status 1.
pub fn expect(script: &str, holds: bool, what: &str) {
    if !holds {
        fail(&format!("{script} selftest"), what);
    }
}

/// What a program that ran left.
#[derive(Debug, Clone)]
pub struct Ran {
    /// The exit status; `-N` when signal N ended it ([`exit_code`]).
    pub status: i32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

impl Ran {
    /// Standard output as text, bytes that are not UTF-8 replaced.
    pub fn out(&self) -> String {
        String::from_utf8_lossy(&self.stdout).into_owned()
    }

    /// Standard error as text, bytes that are not UTF-8 replaced.
    pub fn err(&self) -> String {
        String::from_utf8_lossy(&self.stderr).into_owned()
    }
}

/// Capture both pipes without a deadline, sharing the caller's foreground signals.
/// Report start, read and wait errors separately.
pub fn run(argv: &[&str], cwd: &Path) -> Result<Ran, String> {
    run_captured(argv, cwd, Duration::MAX, child::GroupMode::Inherited)?.ok_or_else(|| "capture exceeded Duration::MAX".to_owned())
}

/// Runs `argv` in `cwd` with this process's standard input, output and error, as Python's
/// `subprocess.run(argv, cwd=cwd)`: its exit status, `-N` when signal N ended it.
pub fn run_shown(argv: &[&str], cwd: &Path) -> Result<i32, String> {
    let (program, args) = argv.split_first().ok_or_else(|| "no program to run".to_owned())?;
    let mut command = Command::new(program);
    let status = command
        .args(args)
        .current_dir(cwd)
        .status()
        .map_err(|e| format!("{program} did not start in {}: {e}", cwd.display()))?;
    Ok(exit_code(status))
}

/// Runs `argv` as [`run`] does. The deadline covers the child and both output pipes,
/// including pipes inherited by descendants. On timeout kill the group and return `Ok(None)`.
pub fn run_within(argv: &[&str], cwd: &Path, limit: Duration) -> Result<Option<Ran>, String> {
    run_captured(argv, cwd, limit, child::GroupMode::Isolated)
}

fn run_captured(argv: &[&str], cwd: &Path, limit: Duration, mode: child::GroupMode) -> Result<Option<Ran>, String> {
    let (program, args) = argv.split_first().ok_or_else(|| "no program to run".to_owned())?;
    let mut command = Command::new(program);
    command.args(args).current_dir(cwd);
    match engine::capture(command, limit, mode) {
        Ok(engine::Ended::Exited { status, stdout, stderr, .. }) => Ok(Some(Ran { status, stdout, stderr })),
        Ok(engine::Ended::TimedOut { .. }) => Ok(None),
        Err(engine::Unran::Start(error)) => Err(format!("{program} did not start in {}: {error}", cwd.display())),
        Err(engine::Unran::After { what, error }) => Err(format!("{program}: {what}: {error}")),
    }
}

/// A program's exit status as Python's `returncode` gives it: its code, or `-N` when signal N
/// ended it (a code is never negative on Unix, so the two do not meet).
#[cfg(unix)]
pub fn exit_code(status: std::process::ExitStatus) -> i32 {
    use std::os::unix::process::ExitStatusExt;
    match (status.code(), status.signal()) {
        (Some(code), _) => code,
        (None, Some(signal)) => -signal,
        // Unix: a status that ended is a code or a signal (`ExitStatus::code`'s doc).
        (None, None) => unreachable!("an exit status with neither a code nor a signal: {status:?}"),
    }
}

/// [`exit_code`] where an exit status is always a code.
#[cfg(not(unix))]
pub fn exit_code(status: std::process::ExitStatus) -> i32 {
    status.code().expect("an exit status off Unix is a code")
}

/// `git <args>` in `root`: its UTF-8 standard output, or `Err` on failure or invalid text.
/// Callers use NUL-separated names as paths. Lossy decoding can identify a different file.
pub fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let mut argv = vec!["git"];
    argv.extend_from_slice(args);
    let ran = run(&argv, root)?;
    match ran.status {
        0 => String::from_utf8(ran.stdout).map_err(|e| format!("git output in {}: {}", root.display(), e.utf8_error())),
        status => Err(format!("git {} exited {status}: {}", args.join(" "), ran.err().trim())),
    }
}

/// An error opening `path` as Python's `OSError` prints: `[Errno 2] No such file or directory: 'x'`.
pub fn os_error(e: &std::io::Error, path: &str) -> String {
    let said = e.to_string();
    let said = said.split(" (os error").next().unwrap_or(&said);
    match e.raw_os_error() {
        Some(code) => format!("[Errno {code}] {said}: '{path}'"),
        None => format!("{said}: '{path}'"),
    }
}

/// A file's text as Python's `open(path, encoding="utf-8").read()` gives it (`\r\n` and `\r`
/// become `\n`), or `None` when there is no such file, it is a directory or it is not UTF-8.
pub fn read_text(path: &Path) -> Option<String> {
    let bytes = std::fs::read(path).ok()?;
    Some(universal_newlines(String::from_utf8(bytes).ok()?))
}

/// A file's text as Python's `Path.read_text(errors="replace")` gives it: bytes that are not
/// UTF-8 each read as U+FFFD, and `\r\n` and `\r` made `\n`; the error is the open's or the read's.
pub fn read_text_lossy(path: &Path) -> std::io::Result<String> {
    let bytes = std::fs::read(path)?;
    Ok(universal_newlines(String::from_utf8_lossy(&bytes).into_owned()))
}

/// Text with `\r\n` and `\r` made `\n`, as Python's text mode reads a file or a program's
/// output (`open(...)`, `subprocess.run(..., text=True)`).
pub fn universal_newlines(text: String) -> String {
    if text.contains('\r') { text.replace("\r\n", "\n").replace('\r', "\n") } else { text }
}

/// Where `shutil.which(name)` finds the program `name`: `name` itself when it has a `/`, else
/// the first `<dir>/<name>` along `PATH` (the default path when it is unset) that is a file
/// this process may execute.
#[cfg(unix)]
pub fn which(name: &str) -> Option<PathBuf> {
    let runnable = |at: &Path| {
        use std::os::unix::ffi::OsStrExt;
        let Ok(c) = std::ffi::CString::new(at.as_os_str().as_bytes()) else { return false };
        // SAFETY: `c` is a NUL-terminated path that lives across the call.
        at.is_file() && unsafe { access(c.as_ptr(), X_OK) } == 0
    };
    if name.contains('/') {
        return runnable(Path::new(name)).then(|| PathBuf::from(name));
    }
    let dirs = std::env::var_os("PATH").unwrap_or_else(|| "/bin:/usr/bin".into());
    // An explicitly empty PATH disables lookup. Splitting it would search the cwd.
    if dirs.is_empty() {
        return None;
    }
    std::env::split_paths(&dirs).map(|dir| dir.join(name)).find(|at| runnable(at))
}

/// Find a native executable, including a bare name such as `git` on PATH.
/// Do not search the working directory implicitly or invoke command scripts.
#[cfg(windows)]
pub fn which(name: &str) -> Option<PathBuf> {
    let candidate = |mut path: PathBuf| {
        if path.extension().is_none() {
            path.set_extension("exe");
        }
        (path.extension()?.eq_ignore_ascii_case("exe") && path.is_file()).then_some(path)
    };
    if Path::new(name).components().count() > 1 {
        return candidate(name.into());
    }
    #[allow(clippy::disallowed_methods, reason = "which reads the harness's PATH")]
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path).filter(|dir| !dir.as_os_str().is_empty())
        .find_map(|dir| candidate(dir.join(name)))
}

#[cfg(unix)]
const X_OK: i32 = 1;

// SAFETY: POSIX declares access as int access(const char *, int), with 32-bit int here.
#[cfg(unix)]
unsafe extern "C" {
    fn access(path: *const std::ffi::c_char, mode: i32) -> i32;
}

/// Finds the repository root by walking upward from `start` until a directory containing both
/// a root `Cargo.toml` and `crates/` is found. Works regardless of how deeply a crate is nested
/// under `crates/` (`crates/<name>`, `crates/<cat>/<name>`, `crates/<cat>/<group>/<name>`).
pub fn repo_root_from(start: &Path) -> Option<PathBuf> {
    for dir in start.ancestors() {
        if dir.join("Cargo.toml").is_file() && dir.join("crates").is_dir() {
            return Some(dir.to_path_buf());
        }
    }
    None
}

/// The checkout root from this crate's `CARGO_MANIFEST_DIR`, walking upward to the workspace
/// root marker (`Cargo.toml` + `crates/`) so crate nesting depth is never hardcoded.
pub fn repo_root() -> PathBuf {
    let start = Path::new(env!("CARGO_MANIFEST_DIR"));
    let found = repo_root_from(start).unwrap_or_else(|| start.join("../.."));
    std::fs::canonicalize(&found).unwrap_or(found)
}

/// A new empty directory under the system's temporary directory, removed with all it holds
/// when this is dropped: Python's `tempfile.TemporaryDirectory(prefix=...)`. blaze's one
/// (`blaze_core::temp`, rule `blaze::tmp_path`); `new`'s `Err` names the directory.
pub use blaze_core::temp::TempDir;

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn untimed_capture_keeps_both_pipes_on_nonzero_exit() {
        let ran = run(&["sh", "-c", "printf out; printf err >&2; exit 7"], Path::new(".")).unwrap();
        assert_eq!(ran.status, 7);
        assert_eq!(ran.stdout, b"out");
        assert_eq!(ran.stderr, b"err");
    }

    #[test]
    fn only_a_timed_child_leads_its_own_group() {
        let here = Path::new(".");
        let argv = ["sh", "-c", "echo $$; ps -o pgid= -p $$ && ps -o pgid= -p $PPID"];
        let untimed = run(&argv, here).unwrap();
        let timed = run_within(&argv, here, Duration::from_secs(10)).unwrap().unwrap();
        for (ran, isolated) in [(untimed, false), (timed, true)] {
            assert_eq!(ran.status, 0, "{}", ran.err());
            let out = ran.out();
            let fields: Vec<_> = out.split_whitespace().collect();
            let [pid, group, parent_group] = fields.as_slice() else { panic!("unexpected process groups: {out}") };
            assert_eq!(group == pid, isolated);
            assert_eq!(group != parent_group, isolated);
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_run_past_its_deadline_is_killed() {
        let here = Path::new(".");
        let done = run_within(&["sh", "-c", "echo out; echo err >&2; exit 3"], here, Duration::from_secs(10)).unwrap();
        let done = done.unwrap();
        assert_eq!((done.status, done.out(), done.err()), (3, "out\n".to_owned(), "err\n".to_owned()));
        let started = Instant::now();
        assert!(run_within(&["sleep", "5"], here, Duration::from_millis(200)).unwrap().is_none());
        assert!(started.elapsed() < Duration::from_secs(4));
        // A shell that exits immediately leaves both pipes open in its background job.
        assert!(run_within(&["sh", "-c", "sleep 5 & exit 0"], here, Duration::from_millis(200)).unwrap().is_none());
        // A signal is named by its number, as Python's `returncode` (it was -1 for any).
        let killed = run_within(&["sh", "-c", "kill -9 $$"], here, Duration::from_secs(10)).unwrap().unwrap();
        assert_eq!(killed.status, -9);
        assert_eq!(run(&["sh", "-c", "kill -15 $$"], here).unwrap().status, -15);
    }

    #[test]
    fn a_lossy_read_is_pythons_errors_replace() {
        let dir = TempDir::new("blaze-script-lossy-").unwrap();
        let path = dir.path().join("t");
        std::fs::write(&path, b"a\xffb\r\nc\rd").unwrap();
        assert_eq!(read_text_lossy(&path).unwrap(), "a\u{FFFD}b\nc\nd");
        assert!(read_text_lossy(&dir.path().join("none")).is_err());
    }

    #[cfg(windows)]
    #[test]
    fn which_finds_windows_executables() {
        let cmd = which("cmd").expect("cmd.exe on PATH");
        assert!(cmd.ends_with("cmd.exe"));
        assert_eq!(which(cmd.to_str().unwrap()), Some(cmd));
        assert_eq!(which("no-such-program-blaze-script"), None);
    }

    #[cfg(unix)]
    #[test]
    fn which_finds_a_program_on_path() {
        let sh = which("sh").expect("sh is on PATH");
        assert!(sh.is_absolute() && sh.ends_with("sh"), "{}", sh.display());
        assert_eq!(which("/bin/sh"), Some(PathBuf::from("/bin/sh")));
        assert_eq!(which("no-such-program-blaze-script"), None);
        assert_eq!(which("/no/such/program"), None);
    }

    #[test]
    fn fanned_out_results_come_in_order() {
        let items: Vec<u64> = (0..20).collect();
        let mut got = Vec::new();
        fan_out(
            4,
            &items,
            |&n| {
                std::thread::sleep(Duration::from_millis((20 - n) % 7));
                n * 2
            },
            |r| got.push(r),
        );
        assert_eq!(got, items.iter().map(|n| n * 2).collect::<Vec<_>>());
        let mut none = Vec::new();
        fan_out(3, &[] as &[u64], |&n| n, |r| none.push(r));
        assert!(none.is_empty());
    }

    #[test]
    fn rounding_and_time_are_pythons() {
        assert_eq!(py_round(1.23456, 2), 1.23);
        assert_eq!(py_round(2.675, 2), 2.67);
        assert_eq!(py_round(0.5, 0), 0.0);
        assert_eq!(py_round(0.5, usize::MAX), 0.5);
        assert_eq!(utc_of(0), "1970-01-01T00:00:00Z");
        assert_eq!(utc_of(1_762_819_200 + 3_661), "2025-11-11T01:01:01Z");
        assert_eq!(utc_of(951_782_400), "2000-02-29T00:00:00Z");
    }

    #[test]
    fn repo_root_walks_up_from_any_nesting_depth() {
        let tmp = TempDir::new("blaze-script-root-").unwrap();
        let root = tmp.path();
        std::fs::write(root.join("Cargo.toml"), "[workspace]\n").unwrap();
        for nested in [
            "crates/flat-crate",
            "crates/std/blaze-std",
            "crates/blaze/front/blaze-scope",
            "crates/apps/harness/harness",
        ] {
            let dir = root.join(nested);
            std::fs::create_dir_all(&dir).unwrap();
            assert_eq!(repo_root_from(&dir).as_deref(), Some(root));
        }
        let live = repo_root();
        assert!(live.join("Cargo.toml").is_file() && live.join("crates").is_dir());
    }
}
