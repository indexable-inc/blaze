//! Command environments, deadline-bound output capture and diagnostics.

use std::{
    io::Read,
    path::Path,
    process::{Command, Stdio},
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};

use super::{Env, Fault, SCRUBBED, failed, toolchain};
use crate::{
    child::{GroupMode, kill_and_reap, wait_error},
    json::Value,
    pyfmt::repr,
};

/// A command that ran to its end.
#[derive(Debug, Clone, PartialEq)]
pub struct Ran {
    pub argv: Vec<String>,
    pub seconds: f64,
    /// The exit status; `-N` when signal N ended it, as Python's `returncode`.
    pub returncode: i32,
    pub stdout: String,
    pub stderr: String,
}

impl Ran {
    /// The last `tail` characters of what it printed, stdout then stderr.
    pub fn said(&self, tail: usize) -> String {
        last_chars(&format!("{}{}", self.stdout, self.stderr), tail).to_owned()
    }

    pub fn checked(self, step: &str) -> Result<Ran, Fault> {
        if self.returncode != 0 {
            return failed(format!(
                "{step}: `{}` exited {}:\n{}",
                self.argv.join(" "),
                self.returncode,
                self.said(3000)
            ));
        }
        Ok(self)
    }
}

/// `text[-n:]` of a Python string: the last `n` characters.
pub fn last_chars(text: &str, n: usize) -> &str {
    let count = text.chars().count();
    if count <= n {
        return text;
    }
    let skip = count - n;
    let at = text.char_indices().nth(skip).map_or(text.len(), |(i, _)| i);
    &text[at..]
}

/// `text[:n]` of a Python string: the first `n` characters.
pub fn first_chars(text: &str, n: usize) -> &str {
    let at = text.char_indices().nth(n).map_or(text.len(), |(i, _)| i);
    &text[..at]
}

/// What a step that printed nothing fit to read says, `{x!r:.n}`: the repr cut to `n` characters.
pub fn repr_cut(value: &Value, n: usize) -> String {
    first_chars(&repr(value), n).to_owned()
}

/// What `subprocess.run(text=True, encoding="utf-8", errors="replace")` makes of a pipe's bytes.
pub fn text(data: &[u8]) -> String {
    crate::universal_newlines(String::from_utf8_lossy(data).into_owned())
}

/// How a command ended: run out, or killed at its deadline with what it had printed so far.
pub(crate) enum Ended {
    Exited { status: i32, stdout: Vec<u8>, stderr: Vec<u8>, seconds: f64 },
    TimedOut { stdout: Vec<u8> },
}

/// The two pipes a command's output is read from, by the index [`run_to_end`] gives them.
const PIPES: [&str; 2] = ["standard output", "standard error"];
const QUEUED_CHUNKS: usize = 8;

/// What a pipe's reader thread hands over.
enum Chunk {
    Bytes(Vec<u8>),
    /// The reader finished. Any failure is already in the side slot.
    End,
}

type PipeFailure = Mutex<Option<(usize, std::io::Error)>>;

fn read_pipe(k: usize, pipe: &mut dyn Read, tx: &std::sync::mpsc::SyncSender<(usize, Chunk)>, failure: &PipeFailure) {
    let mut buffer = vec![0u8; 64 << 10];
    loop {
        let chunk = match pipe.read(&mut buffer) {
            Ok(0) => Chunk::End,
            Ok(n) => Chunk::Bytes(buffer[..n].to_vec()),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => {
                // Publish before notifying. A full queue already wakes the receiver.
                let _ = failure.lock().unwrap().get_or_insert((k, e));
                let _ = tx.try_send((k, Chunk::End));
                return;
            }
        };
        let last = matches!(chunk, Chunk::End);
        if tx.send((k, chunk)).is_err() || last {
            return;
        }
    }
}

/// Why [`run_to_end`] has no ending to give.
#[derive(Debug)]
pub(crate) enum Unran {
    /// The program could not be started.
    Start(std::io::Error),
    /// It started and `what` failed after: its output would be cut short, or it may still run.
    After { what: String, error: std::io::Error },
}

impl Unran {
    /// Keep the original pipe failure even if stopping the command also failed.
    fn pipe_failure(what: String, error: std::io::Error, cleanup: Result<(), String>) -> Self {
        let error = match cleanup {
            Ok(()) => error,
            Err(message) => std::io::Error::other(format!("{error}; {message}")),
        };
        Self::After { what, error }
    }
}

fn finish_timeout(
    mut stdout: Vec<u8>,
    rx: std::sync::mpsc::Receiver<(usize, Chunk)>,
    failure: &PipeFailure,
    cleanup: Result<(), String>,
) -> Result<Ended, Unran> {
    // Preserve queued diagnostics without chasing a detached writer. Stop accepting
    // data before inspecting the failure slot, even if the queue was full throughout.
    for (k, chunk) in rx.try_iter().take(QUEUED_CHUNKS) {
        if let (0, Chunk::Bytes(bytes)) = (k, chunk) {
            stdout.extend_from_slice(&bytes);
        }
    }
    drop(rx);
    if let Some((k, error)) = failure.lock().unwrap().take() {
        return Err(Unran::pipe_failure(format!("reading its {}", PIPES[k]), error, cleanup));
    }
    cleanup.map_err(|message| Unran::After {
        what: "stopping it at its deadline".to_owned(),
        error: std::io::Error::other(message),
    })?;
    Ok(Ended::TimedOut { stdout })
}

/// Runs `argv` in `cwd` under exactly `env`, no standard input, both outputs read to their end
/// (as `communicate` does) within `timeout` seconds of the spawn; past it the program is killed.
/// A pipe that cannot be read, or a reader that stops without reaching its pipe's end, is
/// [`Unran::After`]: never an output quietly cut short.
pub(super) fn run_to_end(argv: &[String], cwd: &Path, env: &Env, timeout: f64) -> Result<Ended, Unran> {
    let Some((program, args)) = argv.split_first() else {
        return Err(Unran::Start(std::io::Error::new(std::io::ErrorKind::InvalidInput, "no program to run")));
    };
    let limit = Duration::try_from_secs_f64(timeout)
        .map_err(|e| Unran::Start(std::io::Error::new(std::io::ErrorKind::InvalidInput, e)))?;
    if env.keys().any(|key| key.is_empty() || key.contains('=')) {
        return Err(Unran::Start(std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid environment name")));
    }
    let mut command = Command::new(program);
    command.args(args).current_dir(cwd).env_clear().envs(env);
    capture(command, limit, GroupMode::Isolated)
}

/// Keep the leader unreaped while a descendant could still be holding a pipe.
pub(crate) fn capture(mut command: Command, limit: Duration, mode: GroupMode) -> Result<Ended, Unran> {
    #[cfg(unix)]
    use std::os::unix::process::CommandExt;
    let began = Instant::now();
    #[cfg(unix)]
    match mode {
        GroupMode::Inherited => {}
        GroupMode::Isolated => {
            command.process_group(0);
        }
    }
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    let mut child = command.spawn().map_err(Unran::Start)?;
    #[cfg(windows)]
    let (mut child, job) = match mode {
        GroupMode::Inherited => (command.spawn().map_err(Unran::Start)?, None),
        GroupMode::Isolated => {
            let (child, job) = crate::child::spawn_in_job(&mut command).map_err(Unran::Start)?;
            (child, Some(job))
        }
    };
    #[cfg(windows)]
    let mode = job.as_ref();
    // Each pipe is read on a thread of its own and handed over in chunks, so the deadline is
    // kept while a program (or a child it left holding the pipe) writes or is silent.
    let failure = Arc::new(PipeFailure::default());
    let (tx, rx) = std::sync::mpsc::sync_channel::<(usize, Chunk)>(QUEUED_CHUNKS);
    let pipes: [Option<Box<dyn Read + Send>>; 2] = [
        child.stdout.take().map(|it| Box::new(it) as Box<dyn Read + Send>),
        child.stderr.take().map(|it| Box::new(it) as Box<dyn Read + Send>),
    ];
    for (k, pipe) in pipes.into_iter().enumerate() {
        let Some(mut pipe) = pipe else {
            let error = std::io::Error::other("spawn did not provide the requested pipe");
            return Err(Unran::pipe_failure(format!("opening its {}", PIPES[k]), error, kill_and_reap(&mut child, mode)));
        };
        let tx = tx.clone();
        let failure = Arc::clone(&failure);
        let started = std::thread::Builder::new().name(format!("engine-pipe-{k}")).spawn(move || read_pipe(k, &mut *pipe, &tx, &failure));
        if let Err(e) = started {
            return Err(Unran::pipe_failure(format!("starting the reader of its {}", PIPES[k]), e, kill_and_reap(&mut child, mode)));
        }
    }
    drop(tx);
    let mut out: [Vec<u8>; 2] = [Vec::new(), Vec::new()];
    let mut open = [true, true];
    loop {
        // Each failed reader publishes before End, so this also guards a successful wait.
        if let Some((k, error)) = failure.lock().unwrap().take() {
            return Err(Unran::pipe_failure(format!("reading its {}", PIPES[k]), error, kill_and_reap(&mut child, mode)));
        }
        if !open[0] && !open[1] {
            let status = child.try_wait().map_err(|error| Unran::After {
                what: "waiting for it".to_owned(),
                error: wait_error(&mut child, error, mode),
            })?;
            if let Some(done) = status {
                let seconds = began.elapsed().as_secs_f64();
                let [stdout, stderr] = out;
                return Ok(Ended::Exited { status: crate::exit_code(done), stdout, stderr, seconds });
            }
        }
        let remaining = limit.saturating_sub(began.elapsed());
        if remaining.is_zero() {
            let cleanup = kill_and_reap(&mut child, mode);
            let [stdout, _] = out;
            return finish_timeout(stdout, rx, &failure, cleanup);
        }
        let wait = remaining.min(Duration::from_millis(5));
        match rx.recv_timeout(wait) {
            Ok((k, Chunk::Bytes(bytes))) => out[k].extend_from_slice(&bytes),
            Ok((k, Chunk::End)) => open[k] = false,
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                // Every reader is gone. One that sent no `End` stopped before its pipe's end
                // (it panicked): what it read is not all the program printed.
                if let Some(k) = (0..2).find(|&k| open[k]) {
                    let error = std::io::Error::other("the pipe's reader thread stopped before the pipe's end (it panicked)");
                    return Err(Unran::pipe_failure(format!("reading its {}", PIPES[k]), error, kill_and_reap(&mut child, mode)));
                }
                std::thread::sleep(wait);
            }
        }
    }
}

/// Runs `argv` to its end. A command that outlives `timeout`, or with `check` exits other than
/// 0, is a `Failed` naming the step. `Ran::seconds` is the spawn to the reaped exit.
pub fn run(step: &str, argv: &[String], cwd: &Path, env: &Env, timeout: f64, check: bool) -> Result<Ran, Fault> {
    let shown = argv.join(" ");
    let ended = match run_to_end(argv, cwd, env, timeout) {
        Ok(it) => it,
        Err(Unran::Start(e)) => {
            let program = argv.first().map_or("", String::as_str);
            return failed(format!("{step}: `{shown}` in {} did not start: {}", cwd.display(), crate::os_error(&e, program)));
        }
        Err(Unran::After { what, error }) => {
            return failed(format!("{step}: `{shown}` in {}: {what} failed: {error}", cwd.display()));
        }
    };
    match ended {
        Ended::TimedOut { stdout } => {
            let out = String::from_utf8_lossy(&stdout).into_owned();
            failed(format!("{step}: `{shown}` in {} took more than {timeout:.0} s:\n{}", cwd.display(), last_chars(&out, 3000)))
        }
        Ended::Exited { status, stdout, stderr, seconds } => {
            let ran = Ran { argv: argv.to_vec(), seconds, returncode: status, stdout: text(&stdout), stderr: text(&stderr) };
            if check && ran.returncode != 0 {
                return failed(format!("{step}: `{shown}` in {} exited {}:\n{}", cwd.display(), ran.returncode, ran.said(3000)));
            }
            Ok(ran)
        }
    }
}

/// `argv` of strings from anything that shows as one.
pub fn argv<S: AsRef<str>>(words: &[S]) -> Vec<String> {
    words.iter().map(|it| it.as_ref().to_owned()).collect()
}

/// This process's environment without [`SCRUBBED`], with the pinned toolchain named and colour,
/// backtraces and cargo's new build-directory layout off.
pub fn scrubbed() -> Env {
    let mut env: Env = std::env::vars_os()
        .filter(|(k, _)| !SCRUBBED.iter().any(|name| k == std::ffi::OsStr::new(name)))
        .map(|(k, v)| {
            let key = k.into_string().unwrap_or_else(|_| crate::fail("engine", "non-UTF-8 environment name"));
            let value = v.into_string().unwrap_or_else(|_| crate::fail("engine", "non-UTF-8 environment value"));
            (key, value)
        })
        .collect();
    env.insert("RUSTUP_TOOLCHAIN".to_owned(), toolchain());
    env.insert("RUST_BACKTRACE".to_owned(), "0".to_owned());
    env.insert("CARGO_TERM_COLOR".to_owned(), "never".to_owned());
    env.insert("CARGO_UNSTABLE_BUILD_DIR_NEW_LAYOUT".to_owned(), "false".to_owned());
    env
}

/// Plain cargo with the pinned nightly into `target`, to fetch and read sources with.
pub fn reference_env(target: &Path, extra: &[(&str, &str)]) -> Env {
    let mut env = scrubbed();
    let target = target.to_str().unwrap_or_else(|| crate::fail("engine", "non-UTF-8 target directory"));
    env.insert("CARGO_TARGET_DIR".to_owned(), target.to_owned());
    env.insert("CARGO_INCREMENTAL".to_owned(), "0".to_owned());
    for (k, v) in extra {
        env.insert((*k).to_owned(), (*v).to_owned());
    }
    env
}

pub fn cargo(step: &str, args: &[String], ws: &Path, env: &Env, timeout: f64) -> Result<Ran, Fault> {
    let mut words = vec!["cargo".to_owned()];
    words.extend_from_slice(args);
    run(step, &words, ws, env, timeout, false)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_full_data_queue_cannot_hide_a_pipe_error_at_timeout() {
        struct Broken;
        impl Read for Broken {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("read failed"))
            }
        }

        let (tx, rx) = std::sync::mpsc::sync_channel(QUEUED_CHUNKS);
        for _ in 0..QUEUED_CHUNKS {
            assert!(tx.try_send((0, Chunk::Bytes(vec![1]))).is_ok());
        }
        let failure = PipeFailure::default();
        read_pipe(1, &mut Broken, &tx, &failure);
        let Err(Unran::After { what, error }) = finish_timeout(Vec::new(), rx, &failure, Ok(())) else {
            panic!("the timeout hid the pipe failure");
        };
        assert_eq!(what, "reading its standard error");
        assert_eq!(error.to_string(), "read failed");
    }

    #[test]
    fn pipe_failure_survives_a_cleanup_error() {
        let failure = Unran::pipe_failure(
            "reading its standard error".to_owned(),
            std::io::Error::other("read failed"),
            Err("group signal failed".to_owned()),
        );
        let Unran::After { what, error } = failure else { panic!("a read error was reported as a startup error") };
        assert_eq!(what, "reading its standard error");
        assert_eq!(error.to_string(), "read failed; group signal failed");
    }

    #[test]
    fn a_run_is_timed_and_its_deadline_kept() {
        let env = scrubbed();
        let here = Path::new(".");
        let done = run("s", &argv(&["sh", "-c", "printf 'a\\r\\nb'; echo e >&2; exit 3"]), here, &env, 10.0, false).unwrap();
        assert_eq!((done.returncode, done.stdout.as_str(), done.stderr.as_str()), (3, "a\nb", "e\n"));
        assert!(run("s", &argv(&["sh", "-c", "exit 3"]), here, &env, 10.0, true).unwrap_err().said().starts_with("s: `sh -c exit 3` in . exited 3:"));
        let started = Instant::now();
        let late = run("s", &argv(&["sh", "-c", "echo early; sleep 5"]), here, &env, 0.3, false).unwrap_err();
        assert_eq!(late.said(), "s: `sh -c echo early; sleep 5` in . took more than 0 s:\nearly\n");
        assert!(started.elapsed() < Duration::from_secs(4));
        let killed = run("s", &argv(&["sh", "-c", "kill -9 $$"]), here, &env, 10.0, false).unwrap();
        assert_eq!(killed.returncode, -9);
        assert!(run("s", &argv(&["/nonexistent/x"]), here, &env, 10.0, false).unwrap_err().said().ends_with("did not start: [Errno 2] No such file or directory: '/nonexistent/x'"));
    }
}
