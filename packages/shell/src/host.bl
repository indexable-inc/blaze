//! Thin host IO driver for `blaze_sh::machine::Machine`: answers every sans-IO [`Request`]
//! (`ReadDir`, `Stat`, `ReadFile`, `WriteFile`, `FsOp`, `ChangeDir`, `Which`, `Now`, `SysInfo`,
//! `ProcessList`, `SpawnExternal`, `EvalRust`, `ForkSession`) with bounded timeouts and zero
//! panics on user input.

use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::net::UnixStream;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use core::sync::atomic::{AtomicU32, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::{Alloc, Rc};
use blaze_sh::machine::Machine;
use blaze_sh::protocol::ExternalOutcome;
use blaze_sh::{
    Answer, Bytes, DateTime, DirEntry, EngineState, ErrorKind, EvalOutcome, ExternalMode,
    ExternalResult, FileKind, FsOp, Nanos, OutputChunk, OutputStream, ProcEntry, Request,
    Scoped, ShellError, Span, Step, StreamChunk, SysSnapshot,
};
use blaze_sys::posix::io::{PollEvents, PollFd, poll, set_nonblocking};
use blaze_sys::posix::signal::{SIGINT, SIGKILL, SIGTERM};

use crate::{ChildScope, PendingChild, rust_cell};

/// Hard read cap per `open` / `ReadFile` call so a giant file cannot exhaust memory (rule 18).
const MAX_READ_BYTES: u64 = 64 << 20;
const MAX_DIR_ENTRIES: usize = 65_536;
const MAX_COPY_DEPTH: usize = 64;
// A pipe can deliver one byte per read. Bound message and timestamp storage too.
const MAX_PIPE_CHUNKS: usize = 65_536;
/// Deadline of a `ps` the shell runs itself (the process table, a stopped child's status): it
/// answers in milliseconds, so five seconds is far past twice that and still ends a hung one.
const PS_TIMEOUT: Duration = Duration::from_secs(5);
/// Grace between the stop signals of a cancelled or deadline-ended run (rule 18): a cancel sends
/// `SIGINT` to the child's process group, then `SIGTERM`, then `SIGKILL`, each when the one
/// before has not ended the run within this grace; a passed deadline starts at `SIGTERM`.
const STOP_GRACE: Duration = Duration::from_secs(2);
/// After `SIGKILL` reached the group, how long the run waits for the child to be reaped before
/// it reports the child unreaped (stuck in the kernel) instead of waiting forever.
const REAP_AFTER_KILL: Duration = Duration::from_secs(5);
/// Most bytes kept of one external run's stdout. A byte beyond this fails capture even
/// when the writer already exited successfully before the pipe closed.
const MAX_STDOUT_BYTES: usize = 16 << 20;
/// Most bytes kept of one external run's stderr (as [`MAX_STDOUT_BYTES`]).
const MAX_STDERR_BYTES: usize = 4 << 20;
/// Most bytes of the line a running block shows (its last line of output).
const LIVE_LINE_MAX_BYTES: usize = 512;
/// Maximum number of `Machine::step` iterations per command line (guard against runaway loops).
const MAX_MACHINE_STEPS: usize = 250_000;
/// Search path shared by `which`, capture, and PTYs when a session has no PATH.
/// An explicitly empty PATH still means the pane's current directory.
pub(crate) const DEFAULT_EXEC_PATH: &str = "/usr/bin:/bin";

/// Pending interactive external process to be attached to a PTY + `blaze-vt` terminal block.
#[derive(Clone, Debug)]
pub struct InteractiveSpawn {
    pub program: String,
    pub args: Vec<String>,
    pub cwd: String,
    pub env: Vec<(String, String)>,
}

/// Metadata captured when a line executed a `rust { ... }` cell.
#[derive(Clone, Debug)]
pub struct RustCellMeta {
    pub code: String,
    pub compile_ms: u64,
    pub run_ms: u64,
    pub stdout: String,
}

/// Complete result of driving `blaze_sh::machine::Machine` for one submitted command line.
pub struct ExecResult {
    pub outcome: EvalOutcome<'static>,
    pub streamed_lines: Vec<String>,
    pub rust_meta: Option<RustCellMeta>,
    pub interactive_spawn: Option<InteractiveSpawn>,
    pub forked_label: Option<String>,
    /// How each external program the line ran captured ended, in the order they ran (a
    /// program handed to a PTY block is not here: that block reports its own exit).
    pub external_ends: Vec<ExternalEnd>,
}

/// How one command line is run: every choice named by the caller (rule 75).
#[derive(Clone, Copy)]
pub struct RunOpts<'w> {
    /// `true` in the GUI app: an external command in the line's foreground position
    /// (`ExternalMode::Interactive`: the last stage of a top-level pipeline whose value nothing
    /// captures) records an [`InteractiveSpawn`] so the caller attaches a PTY + `blaze-vt`
    /// terminal block and the program sees a terminal (progress lines, colour, prompts).
    /// `false` (headless tests, the CLI REPL): every external command runs captured.
    pub allow_interactive_pty: bool,
    /// The block's live view of this line's run: each captured external program's pid, its
    /// output as it arrives, and the cancel that stops it. `None`: nobody watches.
    pub watch: Option<&'w RunWatch>,
    /// The bound of a captured external program nobody is watching: a pipeline or variable
    /// stage, or any external program when `watch` is `None` (the config's
    /// `external_capture_deadline_secs`). A foreground program with a watch has no deadline:
    /// the user watching it bounds it by cancelling (rule 69: a hang is a finding, never an
    /// unexplained kill).
    pub capture_deadline: Duration,
}

impl RunOpts<'_> {
    fn cancelled(&self) -> bool {
        self.watch.is_some_and(|watch| watch.lock().cancel_requested)
    }
}

/// A cancel ends the entire line, even inside a shell `try`. Keep the capture and
/// diagnostic history, but discard all changes and pending effects from replay.
fn cancelled_line(
    mut state: EngineState<'static>,
    mut streamed_lines: Vec<String>,
    current_line: String,
    external_ends: Vec<ExternalEnd>,
    capture: Option<ExternalResult<'static>>,
) -> ExecResult {
    let alloc = Alloc::global();
    let exit_code = ExternalOutcome::Cancelled { signal: SIGINT }.exit_code();
    state.last_exit = exit_code;
    if !current_line.is_empty() {
        streamed_lines.push(current_line);
    }
    let value = match capture {
        Some(output) => output.into_output(alloc),
        None => blaze_sh::Value::error(
            ShellError::new(ErrorKind::User, Span::ZERO, "command cancelled", alloc),
            alloc,
        ),
    };
    ExecResult {
        outcome: EvalOutcome { exit_code, value, state, terminal_passthrough: false },
        streamed_lines,
        rust_meta: None,
        interactive_spawn: None,
        forked_label: None,
        external_ends,
    }
}

/// Drive `blaze_sh::machine::Machine` to completion for `src` starting from `state`.
pub fn run_command_line(src: &str, state: EngineState<'static>, opts: RunOpts<'_>) -> ExecResult {
    if opts.cancelled() {
        return cancelled_line(state, Vec::new(), String::new(), Vec::new(), None);
    }
    let alloc = Alloc::global();
    let mut machine = Machine::new(src, state.fork());
    let mut streamed_lines: Vec<String> = Vec::new();
    let mut current_line = String::new();
    let mut stream_left = MAX_STDOUT_BYTES;
    let mut exhausted = "command exceeded host step budget";
    let mut found = LineFindings::default();

    for _ in 0..MAX_MACHINE_STEPS {
        let step = machine.step();
        if opts.cancelled() {
            return cancelled_line(state, streamed_lines, current_line, found.external_ends, None);
        }
        match step {
            Step::Done(outcome) => {
                if !current_line.is_empty() {
                    streamed_lines.push(current_line);
                }
                // The evaluator rolls back deferred effects when a later stage errors.
                if !outcome.terminal_passthrough {
                    found.interactive_spawn = None;
                }
                return ExecResult {
                    outcome,
                    streamed_lines,
                    rust_meta: found.rust_meta,
                    interactive_spawn: found.interactive_spawn,
                    forked_label: machine.take_forked_label().map(|label| label.as_ref().to_owned()),
                    external_ends: found.external_ends,
                };
            }
            Step::Stream(chunk) => match chunk {
                StreamChunk::Text { text, newline } => {
                    let Some(left) = stream_left.checked_sub(text.as_str().len()) else {
                        exhausted = "command exceeded host stream byte budget";
                        break;
                    };
                    stream_left = left;
                    current_line.push_str(text.as_str());
                    if newline {
                        streamed_lines.push(core::mem::take(&mut current_line));
                    }
                }
                StreamChunk::Value(v) => {
                    let mut s = String::new();
                    let _ = v.format_cell(&mut s);
                    let Some(left) = stream_left.checked_sub(s.len()) else {
                        exhausted = "command exceeded host stream byte budget";
                        break;
                    };
                    stream_left = left;
                    streamed_lines.push(s);
                }
            },
            Step::Need(req) => {
                let answer = with alloc = alloc {
                    handle_request(req, machine.request_state(), opts, &mut found)
                };
                if opts.cancelled() || found.external_ends.last().is_some_and(
                    |end| matches!(end.outcome, ExternalOutcome::Cancelled { .. }),
                ) {
                    let capture = if let Ok(Answer::External(output)) = answer {
                        Some(output)
                    } else {
                        None
                    };
                    return cancelled_line(
                        state,
                        streamed_lines,
                        current_line,
                        found.external_ends,
                        capture,
                    );
                }
                match answer {
                    Ok(ans) => machine.answer(ans),
                    Err((error, code)) => machine.answer_error(error, code),
                }
            }
        }
    }

    let err = ShellError::new(ErrorKind::Budget, Span::ZERO, exhausted, alloc);
    let mut fallback_state = state;
    fallback_state.last_exit = 1;
    ExecResult {
        outcome: EvalOutcome {
            value: blaze_sh::Value::error(err, alloc),
            state: fallback_state,
            exit_code: 1,
            terminal_passthrough: false,
        },
        streamed_lines,
        rust_meta: found.rust_meta,
        interactive_spawn: None,
        forked_label: None,
        external_ends: found.external_ends,
    }
}

/// What answering one line's requests found, beyond the answers: the parts of [`ExecResult`]
/// the host itself supplies.
#[derive(Default)]
struct LineFindings {
    rust_meta: Option<RustCellMeta>,
    interactive_spawn: Option<InteractiveSpawn>,
    external_ends: Vec<ExternalEnd>,
}

fn handle_request(
    req: Request<'static>,
    state: &EngineState<'static>,
    opts: RunOpts<'_>,
    found: &mut LineFindings,
) -> Result<Answer<'static>, (ShellError<'static>, i32)> using alloc: Alloc<'static> {
    let cur_cwd = state.cwd.as_ref();
    let home = state.get_env("HOME").unwrap_or("");
    let path_env = state.get_env("PATH");
    Ok(match req {
        Request::ReadDir { path, show_hidden } => {
            let resolved = resolve_path(path.as_str(), cur_cwd, home);
            match read_dir_entries(&resolved, show_hidden) {
                Ok(entries) => Answer::DirEntries(entries),
                Err(msg) => Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, &msg, alloc)),
            }
        }
        Request::Stat { path } => {
            let resolved = resolve_path(path.as_str(), cur_cwd, home);
            match stat_entry(&resolved) {
                Ok(entry) => Answer::Stat(entry),
                Err(msg) => Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, &msg, alloc)),
            }
        }
        Request::ReadFile { path } => {
            let resolved = resolve_path(path.as_str(), cur_cwd, home);
            match read_file_bounded(&resolved) {
                Ok(bytes) => Answer::FileBytes(bytes),
                Err(msg) => Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, &msg, alloc)),
            }
        }
        Request::WriteFile { path, bytes, append } => {
            let result = mutation_path(path.as_str(), cur_cwd, home)
                .and_then(|resolved| write_file_bytes(&resolved, bytes.as_slice(), append));
            match result {
                Ok(()) => Answer::Ok,
                Err(msg) => Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, &msg, alloc)),
            }
        }
        Request::FsOp(op) => match run_fs_op(&op, cur_cwd, home) {
            Ok(()) => Answer::Ok,
            Err(msg) => Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, &msg, alloc)),
        },
        Request::ChangeDir { path } => {
            // blaze-sh resolves `cd -` and HOME against the current replay state.
            let target = resolve_path(path.as_str(), cur_cwd, home);
            match fs::canonicalize(&target) {
                Ok(canon) if canon.is_dir() => {
                    let s = canon.to_string_lossy().into_owned();
                    Answer::ChangedDir(Scoped::new(CapString::from_str(&s), alloc))
                }
                Ok(canon) => {
                    let msg = format!("cd: `{}` is not a directory", canon.display());
                    Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, &msg, alloc))
                }
                Err(e) => {
                    let msg = format!("cd: `{}`: {e}", target.display());
                    Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, &msg, alloc))
                }
            }
        }
        Request::Which { name } => {
            let path = path_env.unwrap_or(DEFAULT_EXEC_PATH);
            let found = which_lookup_at(name.as_str(), path, Path::new(cur_cwd)).map(|p| {
                Scoped::new(CapString::from_str(&p.to_string_lossy()), alloc)
            });
            Answer::FoundPath(found)
        }
        Request::Now => Answer::Now(now_datetime()),
        Request::Sleep { duration } => {
            let total_ns = u64::try_from(duration.0).unwrap_or(0);
            let max_ns = 3_600_000_000_000u64; // 1hr hard upper bound per sleep call
            let capped = total_ns.min(max_ns);
            let deadline = Instant::now() + Duration::from_nanos(capped);
            while Instant::now() < deadline && !opts.cancelled() {
                let rem = deadline.saturating_duration_since(Instant::now());
                thread::sleep(rem.min(Duration::from_millis(25)));
            }
            Answer::Ok
        }
        Request::SysInfo => Answer::Sys(collect_sys_snapshot()),
        Request::ProcessList => match collect_process_list() {
            Ok(procs) => Answer::Processes(procs),
            Err(error) => {
                let msg = error.to_string();
                Answer::Err(ShellError::new(ErrorKind::Io, Span::ZERO, &msg, alloc))
            }
        },
        Request::SpawnExternal { program, args, cwd, env, stdin, mode, forced_external } => {
            // Fast in-process `libbgit` execution for `bgit` and natively-backed `git` commands
            // (zero fork/exec; bypassed on explicit `^git` / `^bgit` escape or piped stdin).
            if !forced_external && stdin.is_none() {
                if let Some(res) = try_run_in_process_bgit(
                    program.as_str(),
                    args.as_slice(),
                    cwd.as_str(),
                    mode == ExternalMode::Interactive,
                ) {
                    return Ok(Answer::External(res));
                }
            }
            if mode == ExternalMode::Interactive && opts.allow_interactive_pty {
                if let Some(first) = &found.interactive_spawn {
                    // One line, two foreground programs (`a; b`): the first was handed to a PTY
                    // block that starts only after the line ends, so running the second now
                    // would reorder them and dropping either would lose it (rule 3).
                    let error = ExternalError::SecondForegroundCommand {
                        first: first.program.clone(),
                        second: program.as_str().to_owned(),
                    };
                    let msg = error.to_string();
                    return Ok(Answer::Err(ShellError::new(ErrorKind::External, Span::ZERO, &msg, alloc)));
                }
                let spawn = InteractiveSpawn {
                    program: program.as_str().to_owned(),
                    args: args.as_slice().iter().map(|a| a.as_str().to_owned()).collect(),
                    cwd: cwd.as_str().to_owned(),
                    env: env.as_slice()
                        .iter()
                        .map(|(k, v)| (k.as_ref().to_owned(), v.as_ref().to_owned()))
                        .collect(),
                };
                found.interactive_spawn = Some(spawn);
                Answer::External(ExternalResult {
                    exit_code: ExternalOutcome::AttachedToTerminal.exit_code(),
                    duration_ns: 0,
                    stdout: Scoped::new(CapVec::new(), alloc),
                    stderr: Scoped::new(CapVec::new(), alloc),
                    chunks: Scoped::new(CapVec::new(), alloc),
                    interactive: true,
                })
            } else {
                // The bound: a foreground program someone watches ends when it ends or when they
                // cancel it; a captured stage, or anything in a run nobody watches, has the
                // deadline (rule 18).
                let bound = match (mode, opts.watch) {
                    (ExternalMode::Interactive, Some(_)) => RunBound::Watched,
                    (ExternalMode::Interactive, None) | (ExternalMode::Capture, _) => {
                        RunBound::Deadline(opts.capture_deadline)
                    }
                };
                let run = ExternalRun {
                    program: program.as_str(),
                    args: args.as_slice(),
                    cwd: cwd.as_str(),
                    env: env.as_slice(),
                    stdin: stdin.as_ref().map(|b| b.as_slice()),
                    rich_color: mode == ExternalMode::Interactive,
                    bound,
                    watch: opts.watch,
                };
                match run_external_captured(run) {
                    Ok((res, end)) => {
                        found.external_ends.push(end);
                        Answer::External(res)
                    }
                    Err(error) => {
                        let msg = error.to_string();
                        let err = ShellError::new(ErrorKind::External, Span::ZERO, &msg, alloc);
                        if let Some(outcome @ ExternalOutcome::SpawnFailed { .. }) = error.outcome() {
                            return Err((err, outcome.exit_code()));
                        }
                        Answer::Err(err)
                    }
                }
            }
        }
        Request::EvalRust { prior_cells, code, input_json, cwd } => {
            let prior_refs: Vec<&str> = prior_cells.as_slice().iter().map(|c| c.as_ref()).collect();
            let res = rust_cell::eval_rust_cell(
                &prior_refs,
                code.as_str(),
                input_json.as_str(),
                cwd.as_str(),
                path_env,
            );
            found.rust_meta = Some(RustCellMeta {
                code: code.as_str().to_owned(),
                compile_ms: res.compile_ms,
                run_ms: res.run_ms,
                stdout: res.stdout.as_str().to_owned(),
            });
            Answer::Rust(res)
        }
        Request::ForkSession { label } => {
            let name = label
                .as_ref()
                .map(|s| s.as_str().to_owned())
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| "fork".to_owned());
            Answer::Forked(Scoped::new(CapString::from_str(&name), alloc))
        }
    })
}

/// Resolve a potentially `~`-prefixed or relative path against `cwd`.
pub fn resolve_path(raw: &str, cwd: &str, home: &str) -> PathBuf {
    if raw.is_empty() || raw == "." {
        return PathBuf::from(cwd);
    }
    if raw == "~" && !home.is_empty() {
        return PathBuf::from(home);
    }
    if !home.is_empty() {
        if let Some(rest) = raw.strip_prefix("~/") {
            return Path::new(home).join(rest.trim_start_matches('/'));
        }
    }
    let p = Path::new(raw);
    if p.is_absolute() { p.to_path_buf() } else { Path::new(cwd).join(p) }
}

fn mutation_path(raw: &str, cwd: &str, home: &str) -> Result<PathBuf, String> {
    if raw.is_empty() || raw.contains('\0') {
        return Err("expected a nonempty path without NUL bytes".to_owned());
    }
    Ok(resolve_path(raw, cwd, home))
}

fn removal_path(raw: &str, cwd: &str, home: &str) -> Result<PathBuf, String> {
    // Path::components normalizes away a final dot. Inspect the original
    // operand before resolution, then guard the expanded HOME as well.
    let reserved = |s: &str| matches!(s.trim_end_matches('/').rsplit('/').next(), Some("" | "." | ".."));
    let path = mutation_path(raw, cwd, home)?;
    if reserved(raw) || !path.to_str().is_some_and(|s| !reserved(s)) {
        return Err(format!("refusing to remove or move root, . or .. in `{raw}`"));
    }
    Ok(path)
}

fn file_kind_from_meta(meta: &fs::Metadata) -> FileKind {
    let ft = meta.file_type();
    if ft.is_symlink() {
        FileKind::Symlink
    } else if ft.is_dir() {
        FileKind::Dir
    } else if ft.is_file() {
        FileKind::File
    } else {
        FileKind::Other
    }
}

fn system_time_to_datetime(t: SystemTime, offset_secs: i32) -> DateTime {
    let ns = match t.duration_since(UNIX_EPOCH) {
        Ok(d) => nanos_of(d),
        Err(e) => -nanos_of(e.duration()),
    };
    DateTime { utc_ns: ns, offset_secs }
}

fn sniff_entry_label(entry_path: &Path, name: &str, kind: FileKind) -> String {
    let res = match kind {
        FileKind::Dir => {
            let markers = blaze_sniff::DirMarkers {
                has_cargo_toml: entry_path.join("Cargo.toml").exists(),
                has_package_json: entry_path.join("package.json").exists(),
                has_pyproject: entry_path.join("pyproject.toml").exists(),
                has_go_mod: entry_path.join("go.mod").exists(),
                has_flake_nix: entry_path.join("flake.nix").exists(),
                has_git: entry_path.join(".git").exists(),
            };
            blaze_sniff::sniff_dir(name, markers)
        }
        FileKind::Symlink => blaze_sniff::sniff_symlink(),
        FileKind::File => {
            let mut head = [0u8; blaze_sniff::SNIFF_HEAD_BYTES];
            let n = fs::File::open(entry_path)
                .and_then(|mut f| f.read(&mut head))
                .unwrap_or(0);
            blaze_sniff::sniff_file(name, head.get(..n).unwrap_or_default())
        }
        FileKind::Other => blaze_sniff::sniff_file(name, &[]),
    };
    let mut s = String::new();
    let _ = res.format_label(&mut s);
    s
}

fn read_dir_entries(
    path: &Path,
    show_hidden: bool,
) -> Result<Scoped<'static, CapVec<DirEntry<'static>>>, String> using alloc: Alloc<'static> {
    let rd = fs::read_dir(path).map_err(|e| format!("ls `{}`: {e}", path.display()))?;
    let tz = local_tz_offset_secs();
    let mut rows = Scoped::new(CapVec::new(), alloc);
    for item in rd {
        let Ok(ent) = item else { continue };
        let name = ent.file_name().to_string_lossy().into_owned();
        if !show_hidden && name.starts_with('.') {
            continue;
        }
        let ent_path = ent.path();
        let meta = match fs::symlink_metadata(&ent_path) {
            Ok(m) => m,
            Err(_) => continue,
        };
        if rows.as_slice().len() == MAX_DIR_ENTRIES {
            return Err(format!("ls `{}`: more than {MAX_DIR_ENTRIES} entries", path.display()));
        }
        rows.inner_mut().push(dir_entry(&ent_path, &name, &meta, tz));
    }
    // Deterministic ordering by name (rule 25).
    crate::sort_owned_rows(rows.as_mut_slice(), |a, b| a.name.as_str().cmp(b.name.as_str()));
    Ok(rows)
}

fn stat_entry(path: &Path) -> Result<DirEntry<'static>, String> using alloc: Alloc<'static> {
    let meta = fs::symlink_metadata(path).map_err(|e| format!("stat `{}`: {e}", path.display()))?;
    let name = path
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| path.to_string_lossy().into_owned());
    Ok(dir_entry(path, &name, &meta, local_tz_offset_secs()))
}

fn dir_entry(
    path: &Path,
    name: &str,
    meta: &fs::Metadata,
    tz: i32,
) -> DirEntry<'static> using alloc: Alloc<'static> {
    let kind = file_kind_from_meta(meta);
    let analysis = sniff_entry_label(path, name, kind);
    DirEntry {
        name: Scoped::new(CapString::from_str(name), alloc),
        kind,
        analysis: Some(Scoped::new(CapString::from_str(&analysis), alloc)),
        size: Bytes(i64::try_from(meta.len()).unwrap_or(i64::MAX)),
        modified: meta
            .modified()
            .map(|t| system_time_to_datetime(t, tz))
            .unwrap_or_default(),
        readonly: meta.permissions().readonly(),
    }
}

fn read_file_bounded(path: &Path) -> Result<Scoped<'static, CapVec<u8>>, String>
using alloc: Alloc<'static> {
    let data = crate::prompt::read_limited(path, MAX_READ_BYTES)
        .map_err(|e| format!("open `{}`: {e}", path.display()))?;
    Ok(Scoped::new(CapVec::from_slice(&data), alloc))
}

fn write_file_bytes(path: &Path, bytes: &[u8], append: bool) -> Result<(), String> {
    let mut f = OpenOptions::new()
        .create(true)
        .write(true)
        .append(append)
        .truncate(!append)
        .open(path)
        .map_err(|e| format!("save `{}`: {e}", path.display()))?;
    f.write_all(bytes)
        .map_err(|e| format!("save `{}`: {e}", path.display()))
}

fn run_fs_op(op: &FsOp<'_>, cwd: &str, home: &str) -> Result<(), String> {
    match op {
        FsOp::Cp { src, dst, recursive } => {
            let s = mutation_path(src.as_str(), cwd, home)?;
            let d = mutation_path(dst.as_str(), cwd, home)?;
            if s.is_dir() {
                if !*recursive {
                    return Err(format!("cp: `{}` is a directory (pass -r)", s.display()));
                }
                copy_dir_recursive(&s, &d, MAX_COPY_DEPTH)
            } else {
                let target = if d.is_dir() {
                    if let Some(name) = s.file_name() { d.join(name) } else { d }
                } else {
                    d
                };
                fs::copy(&s, &target)
                    .map(|_| ())
                    .map_err(|e| format!("cp `{}` -> `{}`: {e}", s.display(), target.display()))
            }
        }
        FsOp::Mv { src, dst } => {
            let s = removal_path(src.as_str(), cwd, home)?;
            let d = mutation_path(dst.as_str(), cwd, home)?;
            let target = if d.is_dir() {
                if let Some(name) = s.file_name() { d.join(name) } else { d }
            } else {
                d
            };
            fs::rename(&s, &target)
                .map_err(|e| format!("mv `{}` -> `{}`: {e}", s.display(), target.display()))
        }
        FsOp::Rm { path, recursive, force, permanent } => {
            let p = removal_path(path.as_str(), cwd, home)?;
            let meta = match fs::symlink_metadata(&p) {
                Ok(m) => m,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    return if *force {
                        Ok(())
                    } else {
                        Err(format!("rm: `{}`: not found", p.display()))
                    };
                }
                Err(e) => return Err(format!("rm `{}`: {e}", p.display())),
            };
            let is_dir = meta.file_type().is_dir();
            if is_dir && !*recursive {
                return Err(format!("rm: `{}`: is a directory; pass -r", p.display()));
            }
            #[cfg(target_os = "macos")]
            if !*permanent {
                return move_to_macos_trash(&p, is_dir).map(|_| ());
            }
            #[cfg(not(target_os = "macos"))]
            let _ = permanent;
            if is_dir {
                fs::remove_dir_all(&p).map_err(|e| format!("rm `{}`: {e}", p.display()))
            } else {
                fs::remove_file(&p).map_err(|e| format!("rm `{}`: {e}", p.display()))
            }
        }
        FsOp::Mkdir { path, parents } => {
            let p = mutation_path(path.as_str(), cwd, home)?;
            if *parents {
                fs::create_dir_all(&p).map_err(|e| format!("mkdir `{}`: {e}", p.display()))
            } else {
                fs::create_dir(&p).map_err(|e| format!("mkdir `{}`: {e}", p.display()))
            }
        }
        FsOp::Touch { path } => {
            let p = mutation_path(path.as_str(), cwd, home)?;
            OpenOptions::new()
                .create(true)
                .append(true)
                .open(&p)
                .map(|_| ())
                .map_err(|e| format!("touch `{}`: {e}", p.display()))
        }
    }
}

#[cfg(target_os = "macos")]
fn move_to_macos_trash(path: &Path, is_dir: bool) -> Result<Option<PathBuf>, String> {
    use blaze_objc::{Bool, Id, NO, YES, cls, msg0, msg2, msg3, ns_string_from_str, pool, sel, utf8};

    let Some(path_str) = path.to_str() else {
        return Err(format!(
            "rm: `{}`: non-UTF-8 path cannot be moved to macOS Trash (pass -P/--permanent to delete)",
            path.display()
        ));
    };
    let failure = |err: &str| format!(
        "rm (trash) `{}`: {err} (pass -P/--permanent to delete permanently)",
        path.display()
    );
    // SAFETY: Foundation lends both out parameters until pool drain.
    // Copy the path or error before leaving the pool.
    pool(|| unsafe {
        let name = ns_string_from_str(path_str);
        if name.is_null() {
            return Err(failure("cannot create path string"));
        }
        let url: Id = msg2(cls(c"NSURL"), sel(c"fileURLWithPath:isDirectory:"), name, if is_dir { YES } else { NO });
        let manager: Id = msg0(cls(c"NSFileManager"), sel(c"defaultManager"));
        if url.is_null() || manager.is_null() {
            return Err(failure("cannot prepare file URL or file manager"));
        }
        let mut resulting: Id = core::ptr::null_mut();
        let mut error: Id = core::ptr::null_mut();
        let ok: Bool = msg3(manager, sel(c"trashItemAtURL:resultingItemURL:error:"),
            url, &raw mut resulting, &raw mut error);
        if ok == NO {
            let description: Id = msg0(error, sel(c"localizedDescription"));
            return Err(failure(utf8(description).unwrap_or("Trash operation failed")));
        }
        Ok(utf8(msg0(resulting, sel(c"path"))).map(PathBuf::from))
    })
}

fn copy_dir_recursive(src: &Path, dst: &Path, remaining: usize) -> Result<(), String> {
    let child_depth = remaining.checked_sub(1)
        .ok_or_else(|| format!("cp `{}`: exceeded {MAX_COPY_DEPTH} directory levels", src.display()))?;
    fs::create_dir_all(dst).map_err(|e| format!("cp mkdir `{}`: {e}", dst.display()))?;
    for entry in fs::read_dir(src).map_err(|e| format!("cp read `{}`: {e}", src.display()))? {
        let entry = entry.map_err(|e| format!("cp entry: {e}"))?;
        let ty = entry.file_type().map_err(|e| format!("cp type: {e}"))?;
        let dest_path = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_recursive(&entry.path(), &dest_path, child_depth)?;
        } else {
            fs::copy(entry.path(), &dest_path)
                .map_err(|e| format!("cp `{}`: {e}", entry.path().display()))?;
        }
    }
    Ok(())
}

pub(crate) fn which_lookup(name: &str, path_env: Option<&str>) -> Option<PathBuf> {
    let ambient;
    let path = match path_env {
        Some(path) => path,
        None => {
            ambient = std::env::var_os("PATH")?;
            ambient.to_str()?
        }
    };
    which_lookup_at(name, path, Path::new(""))
}

pub(crate) fn which_lookup_at(name: &str, path: &str, cwd: &Path) -> Option<PathBuf> {
    if name.contains('/') {
        let p = cwd.join(name);
        return if is_exec(&p) { Some(p) } else { None };
    }
    for dir in std::env::split_paths(path) {
        let candidate = cwd.join(dir).join(name);
        if is_exec(&candidate) {
            return Some(candidate);
        }
    }
    None
}

fn is_exec(p: &Path) -> bool {
    let Ok(meta) = fs::metadata(p) else { return false };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

pub fn now_datetime() -> DateTime {
    system_time_to_datetime(SystemTime::now(), local_tz_offset_secs())
}

fn local_tz_offset_secs() -> i32 {
    #[cfg(target_os = "macos")]
    {
        let now_secs = match SystemTime::now().duration_since(UNIX_EPOCH) {
            Ok(d) => i64::try_from(d.as_secs()).unwrap_or(i64::MAX),
            Err(e) => -i64::try_from(e.duration().as_secs()).unwrap_or(i64::MAX),
        };
        blaze_sys::posix::io::localtime(now_secs).map_or(0, |tm| i32::try_from(tm.gmtoff).unwrap_or(0))
    }
    #[cfg(not(target_os = "macos"))]
    {
        0
    }
}

fn collect_sys_snapshot() -> SysSnapshot<'static> using alloc: Alloc<'static> {
    let host = read_hostname();
    let cpu_count = thread::available_parallelism()
        .map(|n| u32::try_from(n.get()).unwrap_or(u32::MAX))
        .unwrap_or(1);
    let (mem_total, mem_used, uptime_ns) = read_os_mem_uptime();
    SysSnapshot {
        host: Scoped::new(CapString::from_str(&host), alloc),
        os: Scoped::new(CapString::from_str(std::env::consts::OS), alloc),
        arch: Scoped::new(CapString::from_str(std::env::consts::ARCH), alloc),
        cpu_count,
        mem_total: Bytes(mem_total),
        mem_used: Bytes(mem_used),
        uptime_ns,
    }
}

fn read_hostname() -> String {
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    if let Ok(uts) = blaze_sys::posix::thread::system_name() {
        #[cfg(target_os = "macos")]
        let bytes: Vec<u8> = uts
            .nodename
            .iter()
            .take_while(|&&c| c != 0)
            .flat_map(|&c| c.to_ne_bytes())
            .collect();
        #[cfg(target_os = "linux")]
        let bytes: Vec<u8> = uts
            .nodename
            .iter()
            .take_while(|&&b| b != 0)
            .copied()
            .collect();
        if let Ok(s) = String::from_utf8(bytes) {
            if !s.is_empty() {
                return s;
            }
        }
    }
    std::env::var("HOSTNAME").unwrap_or_else(|_| "localhost".to_owned())
}

fn read_os_mem_uptime() -> (i64, i64, i64) {
    #[cfg(target_os = "macos")]
    {
        let (mem_total, mem_used) = match blaze_sys::macos_proc::vm_mem_info() {
            Ok(vm) => {
                let used = vm
                    .active_bytes
                    .saturating_add(vm.wired_bytes)
                    .saturating_add(vm.compressed_bytes);
                (
                    i64::try_from(vm.total_bytes).unwrap_or(i64::MAX),
                    i64::try_from(used).unwrap_or(i64::MAX),
                )
            }
            Err(_) => (0, 0),
        };
        let uptime_ns = blaze_sys::macos_proc::boot_time_secs()
            .ok()
            .and_then(|boot_secs| {
                let now_secs = SystemTime::now().duration_since(UNIX_EPOCH).ok()?.as_secs();
                Some(now_secs.saturating_sub(boot_secs).saturating_mul(1_000_000_000))
            })
            .map_or(0, |ns| i64::try_from(ns).unwrap_or(i64::MAX));
        (mem_total, mem_used, uptime_ns)
    }
    #[cfg(not(target_os = "macos"))]
    {
        (0, 0, 0)
    }
}

/// `ps <args>` run to its end under [`PS_TIMEOUT`]: its stdout, or why there is none (a spawn
/// that failed, a deadline that passed, an exit other than 0).
fn run_ps(args: &[&str]) -> Result<Vec<u8>, ExternalError> {
    let mut cmd = Command::new("ps");
    cmd.args(args);
    let run = run_child(cmd, "ps", None, RunBound::Deadline(PS_TIMEOUT), None, Snapshot::Skip)?;
    match run.end.outcome {
        ExternalOutcome::Exited(0) => {}
        outcome @ (ExternalOutcome::Exited(_) | ExternalOutcome::Signaled(_)
        | ExternalOutcome::Cancelled { .. } | ExternalOutcome::DeadlinePassed { .. }
        | ExternalOutcome::SpawnFailed { .. } | ExternalOutcome::AttachedToTerminal) => {
            return Err(ExternalError::Failed {
                program: "ps".to_owned(),
                outcome,
                stderr: String::from_utf8_lossy(&run.stream_bytes(OutputStream::Stderr)).into_owned(),
            });
        }
    }
    Ok(run.stream_bytes(OutputStream::Stdout))
}

fn collect_process_list() -> Result<Scoped<'static, CapVec<ProcEntry<'static>>>, ExternalError>
using alloc: Alloc<'static> {
    let bytes = run_ps(&["-axo", "pid=,ppid=,pcpu=,rss=,state=,comm="])?;
    let text = String::from_utf8_lossy(&bytes);
    let mut out = Scoped::new(CapVec::new(), alloc);
    for line in text.lines() {
        let mut parts = line.split_whitespace();
        let (Some(pid_s), Some(ppid_s), Some(cpu_s), Some(rss_s), Some(state_s)) =
            (parts.next(), parts.next(), parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        let rest: Vec<&str> = parts.collect();
        let name = rest.join(" ");
        let Ok(pid) = pid_s.parse::<u32>() else { continue };
        let ppid = ppid_s.parse::<u32>().unwrap_or(0);
        let cpu_pct = cpu_s.parse::<f64>().unwrap_or(0.0);
        let rss_kb = rss_s.parse::<i64>().unwrap_or(0);
        out.inner_mut().push(ProcEntry {
            pid,
            ppid,
            name: Scoped::new(CapString::from_str(&name), alloc),
            status: Scoped::new(CapString::from_str(state_s), alloc),
            cpu_pct,
            mem: Bytes(rss_kb.saturating_mul(1024)),
        });
    }
    Ok(out)
}

/// One external program to run captured, as `Request::SpawnExternal` asked for it.
struct ExternalRun<'r> {
    program: &'r str,
    args: &'r [Scoped<'static, CapString>],
    cwd: &'r str,
    env: &'r [(blaze_own::ARc<'static, str>, blaze_own::ARc<'static, str>)],
    stdin: Option<&'r [u8]>,
    /// Its output is shown to the user (the foreground position), not piped on: ask the
    /// program for colour and wide tables.
    rich_color: bool,
    bound: RunBound,
    watch: Option<&'r RunWatch>,
}

/// Run `run` captured: its output reaches `run.watch` as it arrives and is all kept (also when
/// a deadline or a cancel ends it), and [`ExternalEnd`] says how it ended.
fn run_external_captured(
    run: ExternalRun<'_>,
) -> Result<(ExternalResult<'static>, ExternalEnd), ExternalError> using alloc: Alloc<'static> {
    let ExternalRun { program, args, cwd, env, stdin: stdin_bytes, rich_color, bound, watch } = run;
    let mut cmd = Command::new(program);
    for a in args.iter() {
        cmd.arg(a.as_str());
    }
    cmd.current_dir(cwd);
    let mut has_no_color = false;
    let mut has_term = false;
    let mut has_colorterm = false;
    let mut has_clicolor = false;
    let mut has_clicolor_force = false;
    let mut has_force_color = false;
    let mut has_cargo_color = false;
    let mut has_gh_tty = false;
    let mut has_columns = false;
    let mut has_git_pager = false;
    let mut has_git_cfg = false;
    cmd.env_clear().env("PATH", DEFAULT_EXEC_PATH);
    for (k, v) in env.iter() {
        if k.as_ref().is_empty() || k.as_ref().contains('=') {
            return Err(ExternalError::Spawn {
                program: program.to_owned(),
                errno: None,
                kind: std::io::ErrorKind::InvalidInput,
            });
        }
        match k.as_ref() {
            "NO_COLOR" if !v.as_ref().is_empty() => has_no_color = true,
            "TERM" => has_term = true,
            "COLORTERM" => has_colorterm = true,
            "CLICOLOR" => has_clicolor = true,
            "CLICOLOR_FORCE" => has_clicolor_force = true,
            "FORCE_COLOR" => has_force_color = true,
            "CARGO_TERM_COLOR" => has_cargo_color = true,
            "GH_FORCE_TTY" => has_gh_tty = true,
            "COLUMNS" => has_columns = true,
            "GIT_PAGER" => has_git_pager = true,
            "GIT_CONFIG_COUNT" => has_git_cfg = true,
            _ => {}
        }
        cmd.env(k.as_ref(), v.as_ref());
    }
    if !has_term {
        cmd.env("TERM", "xterm-256color");
    }
    if !has_colorterm {
        cmd.env("COLORTERM", "truecolor");
    }
    if !has_clicolor {
        cmd.env("CLICOLOR", "1");
    }
    cmd.env("TERM_PROGRAM", "blaze-shell");
    // When this command's output is rendered directly to the user (not piped into another
    // blaze-sh stage), tell modern CLIs (`rg`, `cargo`, `git`, `gh`, `bun`, `pytest`, `bat`,
    // `eza`, `npm`) to emit full ANSI 24-bit color & pretty tables while we still capture
    // clean, separate, time-interleaved `stdout`, `stderr`, and `exit_code`!
    if rich_color && !has_no_color {
        if !has_clicolor_force {
            cmd.env("CLICOLOR_FORCE", "1");
        }
        if !has_force_color {
            cmd.env("FORCE_COLOR", "1");
        }
        if !has_cargo_color {
            cmd.env("CARGO_TERM_COLOR", "always");
        }
        if !has_gh_tty {
            cmd.env("GH_FORCE_TTY", "120");
        }
        if !has_columns {
            cmd.env("COLUMNS", "120");
        }
        cmd.env("PY_COLORS", "1");
        if program_base(program) == "git" {
            if !has_git_pager {
                cmd.env("GIT_PAGER", "cat");
            }
            if !has_git_cfg {
                cmd.env("GIT_CONFIG_COUNT", "1");
                cmd.env("GIT_CONFIG_KEY_0", "color.ui");
                cmd.env("GIT_CONFIG_VALUE_0", "always");
            }
        }
    }
    let snapshot = Snapshot::Take { blaze_profile_in: cwd };
    let run = run_child(cmd, program, stdin_bytes, bound, watch, snapshot)?;

    let mut stdout = Scoped::new(CapVec::new(), alloc);
    let mut stderr = Scoped::new(CapVec::new(), alloc);
    // Each of the two pipe readers emits at most MAX_PIPE_CHUNKS events.
    let mut chunks = Scoped::new(CapVec::with_capacity(run.chunks.len().min(4096)), alloc);
    for chunk in &run.chunks {
        match chunk.stream {
            OutputStream::Stdout => stdout.inner_mut().extend_from_slice(&chunk.bytes),
            OutputStream::Stderr => stderr.inner_mut().extend_from_slice(&chunk.bytes),
        }
        chunks.inner_mut().push(OutputChunk {
            at: Nanos(chunk.at_ns),
            stream: chunk.stream,
            bytes: Rc::from_slice_in(&chunk.bytes, alloc),
        });
    }
    let result = ExternalResult {
        exit_code: run.end.outcome.exit_code(),
        duration_ns: nanos_of(run.end.elapsed),
        stdout,
        stderr,
        chunks,
        interactive: false,
    };
    Ok((result, run.end))
}

fn nanos_of(d: Duration) -> i64 {
    i64::try_from(d.as_nanos()).unwrap_or(i64::MAX)
}

/// How a captured run is bounded (rule 18).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RunBound {
    /// Someone watches it in its block: it runs until it ends or they cancel it.
    Watched,
    /// Nobody watches it: stopped (status first, then `SIGTERM`, `SIGKILL`) once this passes.
    Deadline(Duration),
}

/// Whether a run's stop takes the child's status first (rule 69).
#[derive(Clone, Copy)]
enum Snapshot<'c> {
    /// Take it, and when the program is `blaze` name the profile it writes under this
    /// working directory.
    Take { blaze_profile_in: &'c str },
    /// Do not: the run is the `ps` that takes a status.
    Skip,
}

/// One piece of a run's output, as it arrived.
struct RunChunk {
    /// Nanoseconds since the run began.
    at_ns: i64,
    stream: OutputStream,
    bytes: Vec<u8>,
}

/// Everything a captured run printed, and how it ended.
struct ChildRun {
    /// In arrival order (one channel carries both streams, so the order is the order read).
    chunks: Vec<RunChunk>,
    end: ExternalEnd,
}

impl ChildRun {
    fn stream_bytes(&self, stream: OutputStream) -> Vec<u8> {
        let mut out = Vec::new();
        for chunk in self.chunks.iter().filter(|c| c.stream == stream) {
            out.extend_from_slice(&chunk.bytes);
        }
        out
    }
}

/// What the run's wait wakes for: one channel carries all of it, so the wait blocks on it
/// (to the next stop step's time at most) and never polls.
enum RunEvent {
    Chunk(RunChunk),
    /// Only EOF proves this stream is complete.
    PipeClosed(Result<(), String>),
    /// Keep the leader waitable until group signalling ends, pinning its PGID.
    ExitObserved(std::io::Result<()>, PendingChild),
    /// [`RunWatch::cancel`].
    Cancel,
}

/// Why a run is being stopped, and how far the stop has gone.
#[derive(Clone, Copy)]
struct Stop {
    why: StopWhy,
    /// The last signal sent to the child's process group.
    signal: i32,
    /// When the next signal is due (or, after `SIGKILL`, when the run reports the child
    /// unreaped).
    next_at: Instant,
}

#[derive(Clone, Copy)]
enum StopWhy {
    Cancelled,
    CaptureFailed,
    DeadlinePassed { after: Duration, limit: Duration },
}

/// Spawn `cmd` (its own process group, stdout and stderr piped, `stdin` written then closed)
/// and wait for it, blocking on one channel: each chunk is kept and handed to `watch` as it
/// arrives; the run ends when the child is reaped and both pipes are closed. A cancel through
/// `watch`, or the deadline of `bound`, stops it: the child's status is taken first (rule 69,
/// unless `snapshot` is [`Snapshot::Skip`]), then the group gets `SIGINT` (a cancel only),
/// `SIGTERM` and `SIGKILL`, [`STOP_GRACE`] apart. The output read before the stop is kept.
fn run_child(
    mut cmd: Command,
    program: &str,
    stdin_bytes: Option<&[u8]>,
    bound: RunBound,
    watch: Option<&RunWatch>,
    snapshot: Snapshot<'_>,
) -> Result<ChildRun, ExternalError> {
    cmd.stdin(if stdin_bytes.is_some() { Stdio::piped() } else { Stdio::null() });
    cmd.stdout(Stdio::piped());
    cmd.stderr(Stdio::piped());
    // Its own group, led by the child, so a stop reaches what it started too (`cargo`'s
    // `rustc`s, a shell script's commands) and the shell's own group is never signalled.
    cmd.process_group(0);

    let started = Instant::now();
    // Public RunOpts callers can supply durations beyond the config parser's range.
    // Reject them before starting a child that would have no enforceable deadline.
    let deadline = match bound {
        RunBound::Watched => None,
        RunBound::Deadline(limit) => {
            let at = started.checked_add(limit).ok_or_else(|| ExternalError::Spawn {
                program: program.to_owned(),
                errno: None,
                kind: std::io::ErrorKind::InvalidInput,
            })?;
            Some((at, limit))
        }
    };
    let spawn_error = |e: std::io::Error| ExternalError::Spawn {
        program: program.to_owned(),
        errno: e.raw_os_error(),
        kind: e.kind(),
    };
    // Closing the peer wakes every pipe worker, including on partial startup
    // and when a descendant outside the process group keeps a pipe open.
    let (wake, _run_lifetime) = UnixStream::pair().map_err(spawn_error)?;
    let wake = Arc::new(wake);
    let mut child = cmd.spawn().map_err(spawn_error)?;
    let pid = child.id();
    let stdin = child.stdin.take();
    let stdout = child.stdout.take();
    let stderr = child.stderr.take();
    let mut child = PendingChild(Some(child), ChildScope::Group);

    let (tx, rx) = mpsc::channel::<RunEvent>();

    if let (Some(input), Some(pipe)) = (stdin_bytes, stdin) {
        let mut pipe = RunPipe::new(pipe, &wake).map_err(spawn_error)?;
        let data = input.to_vec();
        // Early exit and run teardown both close the pipe. Report other write failures.
        thread::Builder::new().spawn(move || {
            if let Err(error) = pipe.write_all(&data) {
                if error.kind() != std::io::ErrorKind::BrokenPipe {
                    let _ = writeln!(std::io::stderr(), "blaze-shell: writing stdin for PID {pid}: {error}");
                }
            }
        }).map_err(spawn_error)?;
    }
    let mut pipes_open = 0u8;
    if let Some(pipe) = stdout {
        let pipe = RunPipe::new(pipe, &wake).map_err(spawn_error)?;
        pipes_open += 1;
        spawn_reader(pipe, OutputStream::Stdout, MAX_STDOUT_BYTES, started, tx.clone()).map_err(spawn_error)?;
    }
    if let Some(pipe) = stderr {
        let pipe = RunPipe::new(pipe, &wake).map_err(spawn_error)?;
        pipes_open += 1;
        spawn_reader(pipe, OutputStream::Stderr, MAX_STDERR_BYTES, started, tx.clone()).map_err(spawn_error)?;
    }
    {
        let tx = tx.clone();
        thread::Builder::new().spawn(move || {
            let result = child.observe_exit();
            let _ = tx.send(RunEvent::ExitObserved(result, child));
        }).map_err(spawn_error)?;
    }
    let cancel_first = watch.is_some_and(|w| w.attach(program, pid, tx.clone()));
    // `tx` stays alive here, so the channel never disconnects: the wait ends by its events.

    let mut chunks: Vec<RunChunk> = Vec::new();
    let mut capture_errors = Vec::new();
    let mut exited: Option<PendingChild> = None;
    let mut stop: Option<Stop> = None;
    let mut status_before_stop: Option<Result<ChildStatus, Box<ExternalError>>> = None;
    let mut begin_stop = |why: StopWhy, signal: i32, exited: bool| -> Result<Stop, ExternalError> {
        if !exited && matches!(snapshot, Snapshot::Take { .. }) {
            status_before_stop = Some(child_status(pid).map_err(Box::new));
        }
        signal_group(program, pid, signal)?;
        Ok(Stop { why, signal, next_at: Instant::now() + STOP_GRACE })
    };
    // An earlier cancel takes precedence even if the workers already sent EOF.
    let mut first = cancel_first.then_some(RunEvent::Cancel);

    let result = loop {
        if exited.is_some() && pipes_open == 0 {
            break Ok(());
        }
        let wake_at = match stop {
            Some(s) => Some(s.next_at),
            None => deadline.map(|(at, _)| at),
        };
        let event = match first.take() {
            Some(cancel) => Ok(cancel),
            None => match wake_at {
                Some(at) => rx.recv_timeout(at.saturating_duration_since(Instant::now())),
                None => rx.recv().map_err(RecvTimeoutError::from),
            },
        };
        match event {
            Ok(RunEvent::Chunk(chunk)) => {
                if let Some(w) = watch {
                    w.feed(chunk.stream, &chunk.bytes);
                }
                chunks.push(chunk);
            }
            Ok(RunEvent::PipeClosed(result)) => {
                pipes_open -= 1;
                if let Err(reason) = result {
                    capture_errors.push(reason);
                    // A watched child can ignore a broken pipe and keep running indefinitely.
                    if stop.is_none() {
                        match begin_stop(StopWhy::CaptureFailed, SIGTERM, exited.is_some()) {
                            Ok(s) => stop = Some(s),
                            Err(e) => break Err(e),
                        }
                    }
                }
            }
            Ok(RunEvent::ExitObserved(Ok(()), child)) => exited = Some(child),
            Ok(RunEvent::ExitObserved(Err(e), _child)) => {
                break Err(ExternalError::Wait { program: program.to_owned(), pid, errno: e.raw_os_error() });
            }
            Ok(RunEvent::Cancel) => {
                // A second cancel while stopping changes nothing: the steps are already due.
                // After the child exits, a cancel still reaches what it left in its group
                // holding the pipes open.
                if stop.is_none() {
                    match begin_stop(StopWhy::Cancelled, SIGINT, exited.is_some()) {
                        Ok(s) => stop = Some(s),
                        Err(e) => break Err(e),
                    }
                }
            }
            Err(RecvTimeoutError::Timeout) => match stop {
                None => {
                    let Some((_, limit)) = deadline else { continue };
                    let why = StopWhy::DeadlinePassed { after: started.elapsed(), limit };
                    match begin_stop(why, SIGTERM, exited.is_some()) {
                        Ok(s) => stop = Some(s),
                        Err(e) => break Err(e),
                    }
                }
                Some(s) if Instant::now() < s.next_at => {}
                Some(s) if s.signal == SIGKILL => {
                    if exited.is_some() {
                        // Exited, but a process that left the group still holds a pipe: the
                        // output read so far is the run's. Dropping the wake peer ends the readers.
                        break Ok(());
                    }
                    break Err(ExternalError::Unreaped {
                        program: program.to_owned(),
                        pid,
                        after: started.elapsed(),
                    });
                }
                Some(s) => {
                    let (signal, wait) =
                        if s.signal == SIGINT { (SIGTERM, STOP_GRACE) } else { (SIGKILL, REAP_AFTER_KILL) };
                    if let Err(e) = signal_group(program, pid, signal) {
                        break Err(e);
                    }
                    stop = Some(Stop { why: s.why, signal, next_at: Instant::now() + wait });
                }
            },
            Err(RecvTimeoutError::Disconnected) => {
                break Err(ExternalError::Wait { program: program.to_owned(), pid, errno: None });
            }
        }
    };
    if let Some(w) = watch {
        w.detach();
    }
    result?;

    let elapsed = started.elapsed();
    let Some(mut child) = exited else {
        return Err(ExternalError::Wait { program: program.to_owned(), pid, errno: None });
    };
    // EOF does not prove that descendants honored the stop. The unreaped
    // leader still pins the group ID, even if all writers have closed.
    if stop.is_some_and(|s| s.signal != SIGKILL) {
        signal_group(program, pid, SIGKILL)?;
    }
    let status = child.wait().map_err(|e| ExternalError::Wait {
        program: program.to_owned(), pid, errno: e.raw_os_error(),
    })?;
    let outcome = match stop {
        Some(Stop { why: StopWhy::Cancelled, signal, .. }) => ExternalOutcome::Cancelled { signal },
        Some(Stop { why: StopWhy::DeadlinePassed { after, limit }, .. }) => {
            ExternalOutcome::DeadlinePassed { after: Nanos(nanos_of(after)), limit: Nanos(nanos_of(limit)) }
        }
        None | Some(Stop { why: StopWhy::CaptureFailed, .. }) => match (status.code(), status.signal()) {
            (Some(code), _) => ExternalOutcome::Exited(code),
            (None, Some(signal)) => ExternalOutcome::Signaled(signal),
            // A traced child can report a stop instead of a terminal wait status.
            (None, None) => return Err(ExternalError::Wait { program: program.to_owned(), pid, errno: None }),
        },
    };
    // Reap before reporting incomplete capture. A stopped run deliberately keeps its prefix.
    if matches!(stop, Some(Stop { why: StopWhy::CaptureFailed, .. })) {
        return Err(ExternalError::Failed {
            program: program.to_owned(),
            outcome,
            stderr: capture_errors.join("; "),
        });
    }
    let blaze_profile = match snapshot {
        Snapshot::Take { blaze_profile_in } if program_base(program) == "blaze" => {
            Some(Path::new(blaze_profile_in).join(blaze_paths::checkout::PROFILE))
        }
        Snapshot::Take { .. } | Snapshot::Skip => None,
    };
    let end = ExternalEnd {
        program: program.to_owned(),
        pid: Some(pid),
        outcome,
        elapsed,
        status_before_stop,
        blaze_profile,
    };
    Ok(ChildRun { chunks, end })
}

fn program_base(program: &str) -> &str {
    program.rsplit('/').next().unwrap_or(program)
}

/// Only the parent endpoint is nonblocking. Wait for either pipe readiness
/// or the end of the run whenever the operation would otherwise block.
struct RunPipe<P> {
    pipe: P,
    wake: Arc<UnixStream>,
}

impl<P: AsRawFd> RunPipe<P> {
    fn new(pipe: P, wake: &Arc<UnixStream>) -> std::io::Result<Self> {
        set_nonblocking(blaze_sys::Fd::new(pipe.as_raw_fd()), true)
            .map_err(|e| std::io::Error::from_raw_os_error(i32::from(e.raw())))?;
        Ok(Self { pipe, wake: Arc::clone(wake) })
    }

    fn transfer(
        &mut self,
        events: PollEvents,
        mut op: impl FnMut(&mut P) -> std::io::Result<usize>,
    ) -> std::io::Result<usize> {
        loop {
            match op(&mut self.pipe) {
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
                result => return result,
            }
            let mut fds = [
                PollFd::new(blaze_sys::Fd::new(self.pipe.as_raw_fd()), events),
                PollFd::new(blaze_sys::Fd::new(self.wake.as_raw_fd()), PollEvents::IN),
            ];
            poll(&mut fds, None).map_err(|e| std::io::Error::from_raw_os_error(i32::from(e.raw())))?;
            let [_, wake] = &fds;
            if wake.found() != PollEvents::NONE {
                return Err(std::io::Error::new(std::io::ErrorKind::BrokenPipe, "capture ended"));
            }
        }
    }
}

impl<P: AsRawFd + Read> Read for RunPipe<P> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        self.transfer(PollEvents::IN, |pipe| pipe.read(buf))
    }
}

impl<P: AsRawFd + Write> Write for RunPipe<P> {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.transfer(PollEvents::OUT, |pipe| pipe.write(buf))
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.pipe.flush()
    }
}

/// A thread reading `pipe` to its end (or `cap` bytes) into `tx`, then saying it closed.
fn spawn_reader(
    mut pipe: impl Read + Send + 'static,
    stream: OutputStream,
    cap: usize,
    started: Instant,
    tx: mpsc::Sender<RunEvent>,
) -> std::io::Result<()> {
    thread::Builder::new().spawn(move || {
        let mut total = 0usize;
        let mut chunks_left = MAX_PIPE_CHUNKS;
        let mut buf = [0u8; 8192];
        let result = loop {
            match pipe.read(&mut buf) {
                Ok(0) => break Ok(()),
                Ok(n) => {
                    let kept = n.min(cap - total);
                    if kept != 0 {
                        if chunks_left == 0 {
                            break Err(format!("{} exceeded the {MAX_PIPE_CHUNKS}-chunk capture limit", stream.as_str()));
                        }
                        let Some(bytes) = buf.get(..kept) else {
                            break Err(format!("{} reported {n} bytes for a {}-byte buffer", stream.as_str(), buf.len()));
                        };
                        chunks_left -= 1;
                        total += kept;
                        let chunk = RunChunk {
                            at_ns: nanos_of(started.elapsed()),
                            stream,
                            bytes: bytes.to_vec(),
                        };
                        if tx.send(RunEvent::Chunk(chunk)).is_err() {
                            return;
                        }
                    }
                    if kept != n {
                        break Err(format!("{} exceeded the {cap}-byte capture limit", stream.as_str()));
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => break Err(format!("reading {} failed: {e}", stream.as_str())),
            }
        };
        let _ = tx.send(RunEvent::PipeClosed(result));
    })?;
    Ok(())
}

fn signal_group(program: &str, pid: u32, signal: i32) -> Result<(), ExternalError> {
    crate::signal_group(pid, signal)
        .map_err(|errno| ExternalError::Signal { program: program.to_owned(), pid, signal, errno })
}

/// A child's status as `ps` reads it, taken before a stop signal (rule 69).
#[derive(Clone, Debug)]
pub struct ChildStatus {
    pub pid: u32,
    /// `ps`'s state letters (`R` running, `S` sleeping, `D` in the kernel, `T` stopped, `Z`
    /// a zombie; `+`, `s` and the rest as `ps(1)` says).
    pub state: String,
    /// CPU time used so far (`ps`'s `time`: user + system).
    pub cpu_time: String,
    /// CPU use now, in percent of one core (`ps`'s `pcpu`).
    pub cpu_pct: String,
    /// Resident memory in KiB.
    pub rss_kib: u64,
}

fn child_status(pid: u32) -> Result<ChildStatus, ExternalError> {
    let pid_arg = pid.to_string();
    let bytes = run_ps(&["-o", "state=,time=,pcpu=,rss=", "-p", &pid_arg])?;
    let text = String::from_utf8_lossy(&bytes);
    let mut parts = text.split_whitespace();
    let (Some(state), Some(cpu_time), Some(cpu_pct), Some(rss)) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return Err(ExternalError::PsUnreadable { pid, output: text.into_owned() });
    };
    let Ok(rss_kib) = rss.parse::<u64>() else {
        return Err(ExternalError::PsUnreadable { pid, output: text.into_owned() });
    };
    Ok(ChildStatus {
        pid,
        state: state.to_owned(),
        cpu_time: cpu_time.to_owned(),
        cpu_pct: cpu_pct.to_owned(),
        rss_kib,
    })
}

/// How one captured external program ended: the block states it under the output it kept.
#[derive(Debug)]
pub struct ExternalEnd {
    pub program: String,
    /// `None` when it never started.
    pub pid: Option<u32>,
    pub outcome: ExternalOutcome,
    /// From its spawn to its end.
    pub elapsed: Duration,
    /// Its status just before the first stop signal (`None`: nothing stopped it, or it was
    /// already reaped), or why `ps` could not read it.
    pub status_before_stop: Option<Result<ChildStatus, Box<ExternalError>>>,
    /// The profile a `blaze` run writes (`<cwd>/.blaze/profile.txt`), which says what a slow
    /// one did (`blaze explain`); `None` for other programs.
    pub blaze_profile: Option<PathBuf>,
}

impl ExternalEnd {
    /// True when the block should say how the program ended (an exit 0 or a code needs no line:
    /// the exit badge shows it).
    pub fn needs_statement(&self) -> bool {
        !matches!(self.outcome, ExternalOutcome::Exited(_))
    }
}

fn signal_name(signal: i32) -> &'static str {
    use blaze_sys::posix::signal::{SIGABRT, SIGHUP, SIGPIPE, SIGSEGV};
    match signal {
        SIGINT => "SIGINT",
        SIGTERM => "SIGTERM",
        SIGKILL => "SIGKILL",
        SIGHUP => "SIGHUP",
        SIGPIPE => "SIGPIPE",
        SIGABRT => "SIGABRT",
        SIGSEGV => "SIGSEGV",
        _ => "signal",
    }
}

/// Where a full stack sample of a running process is taken.
#[cfg(target_os = "macos")]
const SAMPLE_TOOL: &str = "sample";
#[cfg(not(target_os = "macos"))]
const SAMPLE_TOOL: &str = "eu-stack -p";

impl core::fmt::Display for ExternalEnd {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let secs = self.elapsed.as_secs_f64();
        let program = &self.program;
        match self.outcome {
            ExternalOutcome::Exited(code) => write!(f, "`{program}` exited {code} after {secs:.1}s")?,
            ExternalOutcome::Signaled(signal) => {
                write!(f, "`{program}` was ended by {} ({signal}) after {secs:.1}s", signal_name(signal))?;
            }
            ExternalOutcome::Cancelled { signal } => write!(
                f,
                "`{program}` cancelled after {secs:.1}s (stopped by {} to its process group)",
                signal_name(signal)
            )?,
            ExternalOutcome::DeadlinePassed { after, limit } => write!(
                f,
                "`{program}` stopped: its deadline passed after {:.1}s (limit {}s, `[external] capture_deadline_secs`)",
                Duration::from_nanos(u64::try_from(after.0).unwrap_or(0)).as_secs_f64(),
                Duration::from_nanos(u64::try_from(limit.0).unwrap_or(0)).as_secs()
            )?,
            ExternalOutcome::SpawnFailed { errno } => write!(f, "`{program}` did not start (errno {errno})")?,
            ExternalOutcome::AttachedToTerminal => write!(f, "`{program}` runs in its terminal block")?,
        }
        match &self.status_before_stop {
            Some(Ok(st)) => write!(
                f,
                "; before the stop pid {} was in state {}, {} CPU time, {}% CPU, {} KiB resident \
                 (while one runs, `{SAMPLE_TOOL} {}` takes its stacks)",
                st.pid, st.state, st.cpu_time, st.cpu_pct, st.rss_kib, st.pid
            )?,
            Some(Err(e)) => write!(f, "; its status before the stop could not be read: {e}")?,
            None => {}
        }
        if let Some(profile) = &self.blaze_profile {
            write!(f, "; what blaze was doing: {} (`blaze explain`)", profile.display())?;
        }
        Ok(())
    }
}

/// Why an external program's run produced no [`ExternalEnd`] (or, from [`run_ps`], no output).
#[derive(Debug)]
pub enum ExternalError {
    /// `spawn` failed (not found, not executable, a bad working directory).
    Spawn { program: String, errno: Option<i32>, kind: std::io::ErrorKind },
    /// `wait` on the child failed.
    Wait { program: String, pid: u32, errno: Option<i32> },
    /// A stop signal could not be sent to the child's group.
    Signal { program: String, pid: u32, signal: i32, errno: blaze_sys::Errno },
    /// `SIGKILL` reached the group and the child was still not reaped [`REAP_AFTER_KILL`] later.
    Unreaped { program: String, pid: u32, after: Duration },
    /// Output capture failed, or a program the shell runs for itself failed.
    Failed { program: String, outcome: ExternalOutcome, stderr: String },
    /// `ps -p <pid>` printed something other than the four fields asked for.
    PsUnreadable { pid: u32, output: String },
    /// A line with two foreground programs (`a; b`) in the GUI: the first waits for a PTY block.
    SecondForegroundCommand { first: String, second: String },
}

impl ExternalError {
    /// The outcome this error is, for a block that states one.
    pub fn outcome(&self) -> Option<ExternalOutcome> {
        match self {
            ExternalError::Spawn { errno, .. } => Some(ExternalOutcome::SpawnFailed { errno: errno.unwrap_or(0) }),
            ExternalError::Failed { outcome, .. } => Some(*outcome),
            ExternalError::Wait { .. }
            | ExternalError::Signal { .. }
            | ExternalError::Unreaped { .. }
            | ExternalError::PsUnreadable { .. }
            | ExternalError::SecondForegroundCommand { .. } => None,
        }
    }
}

impl core::fmt::Display for ExternalError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ExternalError::Spawn { program, errno: Some(errno), kind } => {
                write!(f, "failed to run `{program}`: {kind} (errno {errno})")
            }
            ExternalError::Spawn { program, errno: None, kind } => write!(f, "failed to run `{program}`: {kind}"),
            ExternalError::Wait { program, pid, errno } => match errno {
                Some(errno) => write!(f, "waiting on `{program}` (pid {pid}) failed: errno {errno}"),
                None => write!(f, "waiting on `{program}` (pid {pid}) failed"),
            },
            ExternalError::Signal { program, pid, signal, errno } => write!(
                f,
                "sending {} to the process group of `{program}` (pid {pid}) failed: {errno}",
                signal_name(*signal)
            ),
            ExternalError::Unreaped { program, pid, after } => write!(
                f,
                "`{program}` (pid {pid}) was sent SIGKILL and is still not reaped after {:.1}s: \
                 it is stuck in the kernel; `{SAMPLE_TOOL} {pid}` or `ps -o state,wchan -p {pid}` shows where",
                after.as_secs_f64()
            ),
            ExternalError::Failed { program, outcome, stderr } => {
                write!(f, "`{program}` ended with exit {}", outcome.exit_code())?;
                if !stderr.trim().is_empty() {
                    write!(f, ": {}", stderr.trim())?;
                }
                Ok(())
            }
            ExternalError::PsUnreadable { pid, output } => {
                write!(f, "`ps -p {pid}` printed {output:?}, not its state, time, pcpu and rss")
            }
            ExternalError::SecondForegroundCommand { first, second } => write!(
                f,
                "`{second}` is a second foreground program on this line after `{first}`, which runs \
                 in a terminal block once the line ends; put `{second}` on a line of its own"
            ),
        }
    }
}

/// The live view one command line's run shares with its block: the pid of the external program
/// running captured, the last line it printed, and the cancel that stops it. The job thread
/// running the line writes it; the UI reads it each frame and calls [`RunWatch::cancel`].
pub struct RunWatch {
    started: Instant,
    /// The running program's pid; 0 when none runs (before the first spawn, between programs,
    /// or for in-process work).
    pid: AtomicU32,
    state: Mutex<WatchState>,
}

#[derive(Default)]
struct WatchState {
    program: String,
    /// Wakes the running program's wait for a cancel; `None` when no program runs.
    wake: Option<mpsc::Sender<RunEvent>>,
    cancel_requested: bool,
    tail: LiveTail,
}

impl RunWatch {
    /// A watch for a line that started at `started` (the elapsed time a block shows counts
    /// from there).
    pub fn new(started: Instant) -> Self {
        Self { started, pid: AtomicU32::new(0), state: Mutex::new(WatchState::default()) }
    }

    /// The pid of the external program running now.
    pub fn pid(&self) -> Option<u32> {
        match self.pid.load(Ordering::Relaxed) {
            0 => None,
            pid => Some(pid),
        }
    }

    /// Stop this line's run: the program running now gets `SIGINT` to its process group, then
    /// `SIGTERM` and `SIGKILL` [`STOP_GRACE`] apart. Pending host requests stop before
    /// starting new work. What the program printed is kept.
    pub fn cancel(&self) {
        let mut state = self.lock();
        state.cancel_requested = true;
        if let Some(wake) = &state.wake {
            // The run ended between the lock and the send: nothing left to stop.
            let _ = wake.send(RunEvent::Cancel);
        }
    }

    /// What the block shows now.
    pub fn view(&self, now: Instant) -> RunView {
        let state = self.lock();
        RunView {
            elapsed: now.saturating_duration_since(self.started),
            pid: self.pid(),
            program: state.program.clone(),
            last_line: state.tail.last_line(),
            cancelling: state.cancel_requested,
        }
    }

    /// A poisoned lock means a panic while it was held; every field is whole after each
    /// statement, so the state is still the state.
    fn lock(&self) -> MutexGuard<'_, WatchState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// A program started; true when a cancel came before it (its run stops it at once).
    fn attach(&self, program: &str, pid: u32, wake: mpsc::Sender<RunEvent>) -> bool {
        let mut state = self.lock();
        program.clone_into(&mut state.program);
        state.wake = Some(wake);
        self.pid.store(pid, Ordering::Relaxed);
        state.cancel_requested
    }

    fn detach(&self) {
        let mut state = self.lock();
        state.wake = None;
        self.pid.store(0, Ordering::Relaxed);
    }

    fn feed(&self, stream: OutputStream, bytes: &[u8]) {
        self.lock().tail.feed(stream, bytes);
    }
}

/// A running block's state at one moment ([`RunWatch::view`]).
#[derive(Clone, Debug)]
pub struct RunView {
    pub elapsed: Duration,
    pub pid: Option<u32>,
    /// The program running now or last (empty before the first one starts).
    pub program: String,
    /// The last line of output (terminal escapes removed), and its stream; `None` before any.
    pub last_line: Option<(OutputStream, String)>,
    /// A cancel was asked for and the stop is under way.
    pub cancelling: bool,
}

impl RunView {
    /// The block's one status line: `12s · blaze · pid 4242 · <last line>` (or `no output
    /// yet`). Whole seconds, so it changes once a second and nothing else moves.
    pub fn status_line(&self) -> String {
        let mut out = format!("{}s", self.elapsed.as_secs());
        if self.cancelling {
            out.push_str(" · cancelling");
        }
        if !self.program.is_empty() {
            out.push_str(" · ");
            out.extend(program_base(&self.program).chars().filter(|c| !c.is_control()));
        }
        if let Some(pid) = self.pid {
            out.push_str(&format!(" · pid {pid}"));
        }
        out.push_str(" · ");
        match &self.last_line {
            Some((_, line)) => out.push_str(line),
            None => out.push_str("no output yet"),
        }
        out
    }
}

/// The last line of a run's output, kept per stream as it arrives, with terminal escapes
/// (colour, cursor moves, titles) removed; a `\r` ends a line as `\n` does, so a progress line
/// that redraws itself shows its latest state.
#[derive(Default)]
struct LiveTail {
    lines: [StreamTail; 2],
    /// The stream that printed last.
    latest: Option<OutputStream>,
}

#[derive(Default)]
struct StreamTail {
    /// The line being printed now (at most [`LIVE_LINE_MAX_BYTES`]).
    current: Vec<u8>,
    /// The last line that ended.
    done: Vec<u8>,
    esc: Esc,
    pending_c2: bool,
}

/// Where a stream is inside a terminal escape sequence.
#[derive(Clone, Copy, Default)]
enum Esc {
    #[default]
    Text,
    /// After `ESC`.
    Escape,
    /// One or more intermediate bytes, e.g. the '(' of ESC ( B.
    Intermediate,
    /// Inside `ESC [ …` up to its final byte.
    Csi,
    /// Inside `ESC ] …` up to `BEL` or `ESC \`.
    Osc,
    /// `ESC` inside an OSC (the start of its `ESC \` end).
    OscEscape,
    /// DCS, SOS, PM and APC strings end only at ST (or cancellation).
    String,
    StringEscape,
}

impl LiveTail {
    fn feed(&mut self, stream: OutputStream, bytes: &[u8]) {
        let [stdout, stderr] = &mut self.lines;
        let tail = match stream {
            OutputStream::Stdout => stdout,
            OutputStream::Stderr => stderr,
        };
        for &b in bytes {
            // A UTF-8 C1 control can straddle reads. Feed its ESC equivalent
            // through the same state machine, preserving ordinary C2 scalars.
            if core::mem::take(&mut tail.pending_c2) {
                if (0x80..=0x9f).contains(&b) {
                    tail.feed_byte(0x1b);
                    tail.feed_byte(b - 0x40);
                    continue;
                }
                tail.feed_byte(0xc2);
            }
            if b == 0xc2 {
                tail.pending_c2 = true;
            } else {
                tail.feed_byte(b);
            }
        }
        self.latest = Some(stream);
    }
}

impl StreamTail {
    fn feed_byte(&mut self, b: u8) {
        // A malformed prefix must not consume a UTF-8 lead byte, a line
        // break or the start of the next escape. Reprocess it as text.
        if matches!(self.esc, Esc::Escape | Esc::Intermediate | Esc::Csi)
            && !(0x20..=0x7e).contains(&b)
        {
            self.esc = Esc::Text;
        }
        self.esc = match (self.esc, b) {
            (Esc::Osc | Esc::OscEscape | Esc::String | Esc::StringEscape, 0x18 | 0x1a) => Esc::Text,
            (Esc::Text, 0x1b) => Esc::Escape,
            (Esc::Text, b'\n' | b'\r') => {
                if !self.current.is_empty() {
                    core::mem::swap(&mut self.done, &mut self.current);
                    self.current.clear();
                }
                Esc::Text
            }
            (Esc::Text, b) if b == b'\t' || (b >= 0x20 && b != 0x7f) => {
                if self.current.len() < LIVE_LINE_MAX_BYTES {
                    self.current.push(if b == b'\t' { b' ' } else { b });
                }
                Esc::Text
            }
            (Esc::Text, _) => Esc::Text,
            (Esc::Escape, b'[') => Esc::Csi,
            (Esc::Escape, b']') => Esc::Osc,
            (Esc::Escape, b'P' | b'X' | b'^' | b'_') => Esc::String,
            (Esc::Escape | Esc::Intermediate, 0x20..=0x2f) => Esc::Intermediate,
            (Esc::Escape | Esc::Intermediate, _) => Esc::Text,
            (Esc::Csi, 0x40..=0x7e) => Esc::Text,
            (Esc::Csi, _) => Esc::Csi,
            (Esc::OscEscape | Esc::StringEscape, b'\\') => Esc::Text,
            (Esc::Osc | Esc::OscEscape, 0x07) => Esc::Text,
            (Esc::Osc | Esc::OscEscape, 0x1b) => Esc::OscEscape,
            (Esc::Osc | Esc::OscEscape, _) => Esc::Osc,
            (Esc::String | Esc::StringEscape, 0x1b) => Esc::StringEscape,
            (Esc::String | Esc::StringEscape, _) => Esc::String,
        };
    }
}

impl LiveTail {
    fn last_line(&self) -> Option<(OutputStream, String)> {
        let stream = self.latest?;
        let [stdout, stderr] = &self.lines;
        let tail = match stream {
            OutputStream::Stdout => stdout,
            OutputStream::Stderr => stderr,
        };
        let line = if tail.current.is_empty() { &tail.done } else { &tail.current };
        if line.is_empty() {
            return None;
        }
        // A read or the line cap can split a scalar. Keep the bytes for the next
        // read without rendering a replacement character for a partial suffix.
        let mut text = match core::str::from_utf8(line) {
            Ok(text) => text.to_owned(),
            Err(err) if err.error_len().is_none() => {
                String::from_utf8_lossy(line.get(..err.valid_up_to())?).into_owned()
            }
            Err(_) => String::from_utf8_lossy(line).into_owned(),
        };
        text.retain(|c| !c.is_control());
        Some((stream, text))
    }
}

/// Runs `bgit` and natively-backed `git` commands directly in-process via `libbgit` (zero
/// `fork`/`exec`, microsecond latency, thread-safe captured stdout/stderr).
fn try_run_in_process_bgit(
    program: &str,
    args: &[Scoped<'static, CapString>],
    cwd: &str,
    rich_color: bool,
) -> Option<ExternalResult<'static>> using alloc: Alloc<'static> {
    let prog_base = program.rsplit('/').next().unwrap_or(program);
    if prog_base != "bgit" && prog_base != "git" {
        return None;
    }
    let arg_refs: Vec<&str> = args.iter().map(|arg| arg.as_str()).collect();
    let cwd_path = Path::new(cwd);
    if let Err(error) = bgit::ensure_fsmonitor_watching(cwd_path) {
        // The command fails with the monitor's error, as a failed external command reports
        // (exit 1, the message on stderr); nothing runs without the monitor (rule 3).
        let message = format!("blaze-shell: {prog_base}: the fsmonitor of {cwd} did not start: {error}\n");
        let stderr = Scoped::new(CapVec::from_slice(message.as_bytes()), alloc);
        let mut chunks = Scoped::new(CapVec::new(), alloc);
        chunks.inner_mut().push(OutputChunk {
            at: Nanos(0),
            stream: OutputStream::Stderr,
            bytes: Rc::from_slice_in(message.as_bytes(), alloc),
        });
        return Some(ExternalResult {
            exit_code: 1,
            duration_ns: 0,
            stdout: Scoped::new(CapVec::new(), alloc),
            stderr,
            chunks,
            interactive: false,
        });
    }
    let started = Instant::now();

    let exec = if prog_base == "bgit" {
        if bgit::is_streaming_bgit_command(&arg_refs) {
            return None;
        }
        bgit::run_bgit_in_process(&arg_refs, cwd_path, rich_color, alloc)
    } else {
        bgit::try_run_git_via_bgit(&arg_refs, cwd_path, rich_color, alloc)?
    };

    let duration_ns = nanos_of(started.elapsed());
    let stdout = Scoped::new(CapVec::from_slice(&exec.stdout), alloc);
    let stderr = Scoped::new(CapVec::from_slice(&exec.stderr), alloc);
    let mut chunks = Scoped::new(CapVec::new(), alloc);
    if !exec.stdout.is_empty() {
        chunks.inner_mut().push(OutputChunk {
            at: Nanos(duration_ns),
            stream: OutputStream::Stdout,
            bytes: Rc::from_slice_in(&exec.stdout, alloc),
        });
    }
    if !exec.stderr.is_empty() {
        chunks.inner_mut().push(OutputChunk {
            at: Nanos(duration_ns),
            stream: OutputStream::Stderr,
            bytes: Rc::from_slice_in(&exec.stderr, alloc),
        });
    }

    Some(ExternalResult {
        exit_code: exec.exit_code,
        duration_ns,
        stdout,
        stderr,
        chunks,
        interactive: false,
    })
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, Arc, CapString, ChildRun, Command, DEFAULT_EXEC_PATH, Duration, EngineState,
        ExternalOutcome, FsOp, Instant, LIVE_LINE_MAX_BYTES, LiveTail, Nanos, OutputStream,
        PathBuf, Read, RunBound, RunEvent, RunOpts, RunPipe, RunWatch, Scoped, Snapshot,
        SystemTime, UNIX_EPOCH, UnixStream, fs, mpsc, mutation_path, nanos_of, removal_path,
        resolve_path, run_child, run_command_line, run_fs_op, spawn_reader, thread,
    };
    #[cfg(target_os = "macos")]
    use super::move_to_macos_trash;

    #[test]
    fn mutation_operands_do_not_default_to_the_working_directory() {
        assert!(mutation_path("", "/work", "/home").is_err());
        for raw in ["", ".", "..", "dir/./", "dir/..//", "/", "///", "~"] {
            assert!(removal_path(raw, "/work", "/").is_err());
        }
        assert_eq!(resolve_path("~//file", "/work", "/home"), PathBuf::from("/home/file"));
    }

    #[test]
    fn live_line_hides_fragmented_control_strings() {
        let mut tail = LiveTail::default();
        let stream = OutputStream::Stdout;
        tail.feed(stream, b"a\x1b]title\x1b");
        tail.feed(stream, b"xhidden\x07b\x1bPdata\x1b");
        tail.feed(stream, b"\\c\x7f\xc2\x85d");
        assert_eq!(tail.last_line(), Some((stream, "abcd".to_owned())));
        tail.feed(stream, b"\xc2");
        tail.feed(stream, b"\x9dtitle\xc2");
        tail.feed(stream, b"\x9c\xc2\x90data\xc2\x9c\xc2");
        tail.feed(stream, b"\xa3");
        assert_eq!(tail.last_line(), Some((stream, "abcd£".to_owned())));
    }

    #[test]
    fn ending_capture_interrupts_an_idle_pipe_with_a_live_writer() {
        let Ok((wake, lifetime)) = UnixStream::pair() else {
            panic!("create wake socket pair");
        };
        let Ok((reader, _writer)) = UnixStream::pair() else {
            panic!("create pipe socket pair");
        };
        let Ok(mut pipe) = RunPipe::new(reader, &Arc::new(wake)) else {
            panic!("create run pipe");
        };
        drop(lifetime);
        let Err(err) = pipe.read(&mut [0u8; 1]) else {
            panic!("idle pipe read succeeded");
        };
        assert_eq!(err.kind(), std::io::ErrorKind::BrokenPipe);
    }

    fn unique_temp_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!(
            "blaze_shell_rm_{tag}_{}_{}",
            std::process::id(),
            nanos
        ));
        if let Err(error) = fs::create_dir_all(&dir) {
            panic!("create temp test dir: {error}");
        }
        dir
    }

    #[test]
    fn rm_missing_respects_force_and_dir_requires_recursive() {
        let dir = unique_temp_dir("flags");
        let sub = dir.join("subdir");
        if let Err(error) = fs::create_dir(&sub) {
            panic!("create subdir: {error}");
        }
        let Some(cwd) = dir.to_str() else {
            panic!("utf8 cwd");
        };
        let alloc = blaze_own::testing::heap().alloc();

        // Missing file without -f fails.
        let op_missing = FsOp::Rm {
            path: with alloc = alloc { Scoped::new(CapString::from_str("nope.txt"), alloc) },
            recursive: false,
            force: false,
            permanent: true,
        };
        let Err(err) = run_fs_op(&op_missing, cwd, "") else {
            panic!("missing must fail");
        };
        assert!(err.contains("not found"), "unexpected err: {err}");

        // Missing file with -f succeeds silently (both Trash and permanent).
        let op_force = FsOp::Rm {
            path: with alloc = alloc { Scoped::new(CapString::from_str("nope.txt"), alloc) },
            recursive: false,
            force: true,
            permanent: false,
        };
        if let Err(error) = run_fs_op(&op_force, cwd, "") {
            panic!("-f on missing must succeed: {error}");
        }

        // Directory without -r fails with `is a directory; pass -r`.
        let op_dir = FsOp::Rm {
            path: with alloc = alloc { Scoped::new(CapString::from_str("subdir"), alloc) },
            recursive: false,
            force: false,
            permanent: false,
        };
        let Err(dir_err) = run_fs_op(&op_dir, cwd, "") else {
            panic!("dir without -r must fail");
        };
        assert!(
            dir_err.contains("is a directory; pass -r"),
            "unexpected err: {dir_err}"
        );
        assert!(sub.exists(), "subdir must not have been deleted");

        // Directory with -r and --permanent deletes permanently.
        let op_dir_perm = FsOp::Rm {
            path: with alloc = alloc { Scoped::new(CapString::from_str("subdir"), alloc) },
            recursive: true,
            force: false,
            permanent: true,
        };
        if let Err(error) = run_fs_op(&op_dir_perm, cwd, "") {
            panic!("-r -P must remove dir: {error}");
        }
        assert!(!sub.exists());

        if let Err(error) = fs::remove_dir_all(&dir) {
            panic!("remove host test directory: {error}");
        }
    }

    #[test]
    fn rm_permanent_deletes_file() {
        let dir = unique_temp_dir("perm");
        let file = dir.join("gone.txt");
        if let Err(error) = fs::write(&file, b"bye") {
            panic!("write test file: {error}");
        }
        let Some(cwd) = dir.to_str() else {
            panic!("utf8 cwd");
        };
        let alloc = blaze_own::testing::heap().alloc();

        let op = FsOp::Rm {
            path: with alloc = alloc { Scoped::new(CapString::from_str("gone.txt"), alloc) },
            recursive: false,
            force: false,
            permanent: true,
        };
        if let Err(error) = run_fs_op(&op, cwd, "") {
            panic!("permanent rm must succeed: {error}");
        }
        assert!(!file.exists());

        if let Err(error) = fs::remove_dir_all(&dir) {
            panic!("remove host test directory: {error}");
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn rm_default_moves_to_macos_trash_and_cleans_up() {
        let dir = unique_temp_dir("trash");
        let file = dir.join("trash_me.txt");
        if let Err(error) = fs::write(&file, b"recoverable") {
            panic!("write test file: {error}");
        }

        let Ok(trashed) = move_to_macos_trash(&file, false) else {
            panic!("NSFileManager::trashItemAtURL should succeed");
        };
        assert!(!file.exists(), "source file should be moved out of original dir");
        if let Some(ref trashed_path) = trashed {
            assert!(
                trashed_path.exists(),
                "trashed item should exist at {}",
                trashed_path.display()
            );
            // Clean up test file from Trash so unit tests leave no clutter.
            if let Err(error) = fs::remove_file(trashed_path) {
                panic!("remove test file from Trash: {error}");
            }
        }

        if let Err(error) = fs::remove_dir_all(&dir) {
            panic!("remove host test directory: {error}");
        }
    }

    #[test]
    fn blaze_shell_routes_git_and_bgit_in_process_via_libbgit_and_respects_caret_escape() {
        let dir = unique_temp_dir("libbgit");
        let run_real_git = |args: &[&str]| {
            let Ok(st) = Command::new("git")
                .current_dir(&dir)
                .env("GIT_AUTHOR_NAME", "Test")
                .env("GIT_AUTHOR_EMAIL", "test@ix.dev")
                .env("GIT_COMMITTER_NAME", "Test")
                .env("GIT_COMMITTER_EMAIL", "test@ix.dev")
                .args(args)
                .output()
            else { panic!("failed to run git {args:?}") };
            assert!(st.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&st.stderr));
        };
        run_real_git(&["init", "-b", "main"]);
        if let Err(error) = fs::write(dir.join("hello.txt"), "hi\n") {
            panic!("write git fixture: {error}");
        }
        run_real_git(&["add", "."]);
        run_real_git(&["commit", "-m", "initial commit"]);
        if let Err(error) = fs::write(dir.join("dirty.txt"), "untracked\n") {
            panic!("write git fixture: {error}");
        }

        let alloc = blaze_own::testing::heap().alloc();
        let Some(cwd) = dir.to_str() else {
            panic!("utf8 cwd");
        };
        let path_val = std::env::var("PATH").unwrap_or_default();
        let env_pairs = [("PATH", path_val.as_str())];

        let run = |cmd: &str| {
            let state = EngineState::new(cwd, &env_pairs, alloc);
            let opts = RunOpts {
                allow_interactive_pty: false,
                watch: None,
                capture_deadline: Duration::from_secs(60),
            };
            run_command_line(cmd, state, opts)
        };

        let value_stdout = |v: &blaze_sh::Value<'static>| -> String {
            match v {
                blaze_sh::Value::Output(o) => {
                    String::from_utf8_lossy(o.stdout_bytes(alloc).as_slice()).into_owned()
                }
                blaze_sh::Value::String(s) => s.as_ref().to_owned(),
                other => format!("{other:?}"),
            }
        };

        // 1. `bgit infect` runs directly in-process via `libbgit` through `blaze-sh` host dispatch.
        let res_infect = run("bgit infect");
        assert_eq!(res_infect.outcome.exit_code, 0);
        assert!(dir.join(".bgit/VERSION").is_file());

        // 2. `git status --porcelain | lines` runs in-process via `libbgit` and feeds structured pipeline!
        let res_pipe = run("git status --porcelain | lines");
        assert_eq!(res_pipe.outcome.exit_code, 0);
        if let blaze_sh::Value::List(items) = &res_pipe.outcome.value {
            assert_eq!(items.len(), 1);
            let Some(first) = items.iter().next() else {
                panic!("first line");
            };
            assert_eq!(value_stdout(first), "?? dirty.txt");
        } else {
            panic!("expected List from `git status --porcelain | lines`, got {:?}", res_pipe.outcome.value);
        }

        // 3. `git rev-parse --abbrev-ref HEAD` and `git log --oneline -n 1` run in-process via `libbgit`.
        let res_br = run("git rev-parse --abbrev-ref HEAD");
        assert_eq!(res_br.outcome.exit_code, 0);
        assert_eq!(value_stdout(&res_br.outcome.value).trim(), "main");

        let res_log = run("git log --oneline -n 1");
        assert_eq!(res_log.outcome.exit_code, 0);
        let log_str = value_stdout(&res_log.outcome.value);
        assert!(log_str.contains("initial commit"), "unexpected log: {log_str}");

        // 4. Explicit `^git --version` bypasses `libbgit` and invokes external `git`.
        let res_ext = run("^git --version");
        assert_eq!(res_ext.outcome.exit_code, 0);
        let ver_str = value_stdout(&res_ext.outcome.value);
        assert!(ver_str.contains("git version"), "expected external git version, got: {ver_str}");

        // 5. `try_native_git_command` returns a rich structured Table for `git log` / `bgit log`!
        let Some(log_tbl) = crate::prompt::try_native_git_command("git log -n 1", cwd) else {
            panic!("git log should return rich table");
        };
        assert!(matches!(log_tbl, blaze_sh::Value::Table(t) if t.nrows == 1));

        if let Err(error) = fs::remove_dir_all(&dir) {
            panic!("remove host test directory: {error}");
        }
    }

    /// `sh -c <script>` as a command for [`run_child`].
    fn sh(script: &str) -> Command {
        let mut cmd = Command::new("sh");
        cmd.args(["-c", script]);
        cmd
    }

    fn text_of(run: &ChildRun, stream: OutputStream) -> String {
        String::from_utf8_lossy(&run.stream_bytes(stream)).into_owned()
    }

    /// Waits (test-only, bounded) until `watch` shows `line` as its last line of output.
    fn await_live_line(watch: &RunWatch, line: &str) {
        let give_up = Instant::now() + Duration::from_secs(20);
        loop {
            let view = watch.view(Instant::now());
            if view.last_line.as_ref().is_some_and(|(_, l)| l == line) {
                return;
            }
            assert!(Instant::now() < give_up, "the block never showed {line:?}; it shows {view:?}");
            thread::sleep(Duration::from_millis(10));
        }
    }

    fn is_gone(pid: u32) -> bool {
        let Ok(pid) = i32::try_from(pid) else {
            panic!("a pid fits pid_t");
        };
        blaze_sys::posix::signal::kill(pid, 0) == Err(blaze_sys::Errno::Srch)
    }

    #[test]
    fn capture_requires_eof_at_the_limit() {
        for input in [b"abc".as_slice(), b"abcd".as_slice()] {
            let (tx, rx) = mpsc::channel();
            if let Err(error) = spawn_reader(input, OutputStream::Stdout, 3, Instant::now(), tx) {
                panic!("spawn capture reader: {error}");
            }
            let Ok(RunEvent::Chunk(chunk)) = rx.recv() else { panic!("missing output") };
            assert_eq!(chunk.bytes.as_slice(), b"abc");
            let Ok(RunEvent::PipeClosed(result)) = rx.recv() else { panic!("missing close") };
            assert_eq!(result.is_ok(), input.len() == 3);
        }
    }

    #[test]
    fn capture_reports_read_failure_instead_of_eof() {
        struct Broken;
        impl Read for Broken {
            fn read(&mut self, _buf: &mut [u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("pipe failed"))
            }
        }
        let (tx, rx) = mpsc::channel();
        if let Err(error) = spawn_reader(Broken, OutputStream::Stderr, 3, Instant::now(), tx) {
            panic!("spawn capture reader: {error}");
        }
        let Ok(RunEvent::PipeClosed(Err(reason))) = rx.recv() else { panic!("missing error") };
        assert!(reason.contains("stderr") && reason.contains("pipe failed"));
    }

    #[test]
    fn external_output_reaches_the_block_before_the_program_exits() {
        let dir = unique_temp_dir("live");
        let gate = dir.join("gate");
        let gate_arg = gate.clone();
        let watch = std::sync::Arc::new(RunWatch::new(Instant::now()));
        let job = {
            let watch = std::sync::Arc::clone(&watch);
            thread::spawn(move || {
                // The program cannot exit until the test makes the gate, so a first line seen
                // before that was delivered while it ran.
                let mut cmd = sh(r#"echo one; while [ ! -e "$1" ]; do sleep 0.01; done; echo two"#);
                cmd.arg("sh").arg(gate_arg);
                run_child(cmd, "sh", None, RunBound::Watched, Some(&*watch), Snapshot::Skip)
            })
        };
        await_live_line(&watch, "one");
        let view = watch.view(Instant::now());
        assert!(view.pid.is_some(), "the program is still running when its first line shows: {view:?}");
        assert!(view.status_line().ends_with(" · one"), "status line: {}", view.status_line());
        if let Err(error) = fs::write(&gate, b"") {
            panic!("open the gate: {error}");
        }

        let run = match job.join() {
            Ok(Ok(run)) => run,
            Ok(Err(error)) => panic!("child run failed: {error:?}"),
            Err(payload) => std::panic::resume_unwind(payload),
        };
        assert_eq!(run.end.outcome, ExternalOutcome::Exited(0));
        assert_eq!(text_of(&run, OutputStream::Stdout), "one\ntwo\n");
        assert_eq!(watch.pid(), None, "the watch lets go of the pid when the run ends");
        if let Err(error) = fs::remove_dir_all(&dir) {
            panic!("remove host test directory: {error}");
        }
    }

    #[test]
    fn external_deadline_keeps_the_output_takes_the_status_and_reaps() {
        let limit = Duration::from_millis(200);
        let snapshot = Snapshot::Take { blaze_profile_in: "/nonexistent" };
        let Ok(run) = run_child(sh("echo early; sleep 30"), "sh", None, RunBound::Deadline(limit), None, snapshot) else {
            panic!("the run ends");
        };
        let ExternalOutcome::DeadlinePassed { after, limit: said_limit } = run.end.outcome else {
            panic!("expected DeadlinePassed, got {:?}", run.end.outcome);
        };
        assert_eq!(said_limit, Nanos(nanos_of(limit)));
        assert!(after >= Nanos(nanos_of(limit)), "stopped at {after:?}, before its limit");
        assert!(run.end.elapsed < Duration::from_secs(20), "the stop took {:?}", run.end.elapsed);
        assert_eq!(text_of(&run, OutputStream::Stdout), "early\n", "the output before the stop is kept");
        let Some(pid) = run.end.pid else {
            panic!("it started");
        };
        match &run.end.status_before_stop {
            Some(Ok(st)) => assert_eq!(st.pid, pid),
            other => panic!("expected the status taken before the stop, got {other:?}"),
        }
        assert!(is_gone(pid), "pid {pid} was reaped");
        assert_eq!(run.end.blaze_profile, None, "`sh` is not blaze");
        let said = run.end.to_string();
        assert!(said.contains("deadline passed") && said.contains(&format!("pid {pid}")), "{said}");
    }

    #[test]
    fn external_cancel_keeps_the_output_and_says_cancelled() {
        let watch = std::sync::Arc::new(RunWatch::new(Instant::now()));
        let job = {
            let watch = std::sync::Arc::clone(&watch);
            thread::spawn(move || {
                let snapshot = Snapshot::Take { blaze_profile_in: "/nonexistent" };
                run_child(sh("echo before; sleep 30"), "sh", None, RunBound::Watched, Some(&*watch), snapshot)
            })
        };
        await_live_line(&watch, "before");
        let Some(pid) = watch.pid() else {
            panic!("running");
        };
        watch.cancel();
        let run = match job.join() {
            Ok(Ok(run)) => run,
            Ok(Err(error)) => panic!("child run failed: {error:?}"),
            Err(payload) => std::panic::resume_unwind(payload),
        };
        assert!(
            matches!(run.end.outcome, ExternalOutcome::Cancelled { .. }),
            "expected Cancelled, got {:?}",
            run.end.outcome
        );
        assert_eq!(text_of(&run, OutputStream::Stdout), "before\n");
        assert!(run.end.elapsed < Duration::from_secs(20), "the stop took {:?}", run.end.elapsed);
        assert!(is_gone(pid), "pid {pid} was reaped");
    }

    #[test]
    fn cancelled_pipeline_keeps_the_first_capture_and_rolls_back_the_line() {
        let watch = std::sync::Arc::new(RunWatch::new(Instant::now()));
        let canceller = {
            let watch = std::sync::Arc::clone(&watch);
            thread::spawn(move || {
                await_live_line(&watch, "before");
                watch.cancel();
            })
        };
        let alloc = Alloc::global();
        let result = run_command_line(
            "$env.X = 'changed'; ^sh -c 'echo before; sleep 30' | ^cat",
            EngineState::new("/", &[("PATH", DEFAULT_EXEC_PATH)], alloc),
            RunOpts { allow_interactive_pty: true, watch: Some(&watch), capture_deadline: Duration::from_secs(60) },
        );
        if let Err(payload) = canceller.join() {
            std::panic::resume_unwind(payload);
        }
        let [end] = result.external_ends.as_slice() else { panic!("only sh should start") };
        assert!(matches!(end.outcome, ExternalOutcome::Cancelled { .. }));
        assert!(end.needs_statement());
        assert_eq!(result.outcome.exit_code, 130);
        assert_eq!(result.outcome.state.last_exit, 130);
        assert_eq!(result.outcome.state.get_env("X"), None);
        assert!(result.interactive_spawn.is_none());
        let blaze_sh::Value::Output(output) = result.outcome.value else { panic!("lost capture") };
        assert_eq!(output.stdout_bytes(alloc).as_slice(), b"before\n");
    }

    #[test]
    fn which_observes_same_line_path_and_pane_directory() {
        let state = EngineState::new("/", &[("PATH", "/dev/null")], Alloc::global());
        let opts = RunOpts { allow_interactive_pty: false, watch: None, capture_deadline: Duration::from_secs(2) };
        let result = run_command_line("$env.PATH = 'bin'; which sh", state, opts);
        let blaze_sh::Value::Table(table) = result.outcome.value else { panic!("expected which table") };
        assert_eq!(table.nrows(), 1);
        assert_eq!(table.get_by_name(0, "path").and_then(blaze_sh::Value::as_str), Some("/bin/sh"));
    }

    #[test]
    fn rolled_back_line_does_not_publish_a_pending_fork() {
        let state = EngineState::new("/", &[], Alloc::global());
        let opts = RunOpts { allow_interactive_pty: false, watch: None, capture_deadline: Duration::from_secs(2) };
        let result = run_command_line("fork branch; 1 / 0", state, opts);
        assert_eq!(result.outcome.exit_code, 1);
        assert!(result.forked_label.is_none());
    }

    #[test]
    fn catch_restores_only_the_pre_try_fork_intent() {
        let state = EngineState::new("/", &[], Alloc::global());
        let opts = RunOpts { allow_interactive_pty: false, watch: None, capture_deadline: Duration::from_secs(2) };
        let result = run_command_line("try { fork branch; 1 / 0 } catch { 42 }", state.fork(), opts);
        assert_eq!(result.outcome.exit_code, 0);
        assert!(result.forked_label.is_none());
        let result = run_command_line("fork kept; try { fork lost; 1 / 0 } catch { 42 }", state, opts);
        assert_eq!(result.outcome.exit_code, 0);
        assert_eq!(result.forked_label.as_deref(), Some("kept"));
    }

    #[test]
    fn failed_spawn_rolls_back_and_reports_127() {
        let state = EngineState::new("/", &[("PATH", "/dev/null")], Alloc::global());
        let opts = RunOpts { allow_interactive_pty: false, watch: None, capture_deadline: Duration::from_secs(2) };
        let result = run_command_line("$env.X = 'changed'; ^missing", state.fork(), opts);
        assert!(matches!(result.outcome.value, blaze_sh::Value::Error(_)));
        assert_eq!(result.outcome.exit_code, 127);
        assert_eq!(result.outcome.state.last_exit, 127);
        assert_eq!(result.outcome.state.get_env("X"), None);

        let caught = run_command_line("try { ^missing } catch { 42 }", state, opts);
        assert_eq!(caught.outcome.exit_code, 0);
    }

    #[test]
    fn catch_cannot_commit_a_cancelled_sleep() {
        let watch = std::sync::Arc::new(RunWatch::new(Instant::now()));
        let canceller = {
            let watch = std::sync::Arc::clone(&watch);
            thread::spawn(move || {
                thread::sleep(Duration::from_millis(50));
                watch.cancel();
            })
        };
        let result = run_command_line(
            "$env.X = 'changed'; try { sleep 30sec } catch { 42 }",
            EngineState::new("/", &[], Alloc::global()),
            RunOpts { allow_interactive_pty: false, watch: Some(&watch), capture_deadline: Duration::from_secs(2) },
        );
        if let Err(payload) = canceller.join() {
            std::panic::resume_unwind(payload);
        }
        assert_eq!(result.outcome.exit_code, 130);
        assert_eq!(result.outcome.state.last_exit, 130);
        assert_eq!(result.outcome.state.get_env("X"), None);
        assert!(result.forked_label.is_none());
    }

    #[test]
    fn cancelled_line_never_starts_a_sleep_or_deferred_pty() {
        let watch = RunWatch::new(Instant::now());
        watch.cancel();
        let opts = RunOpts { allow_interactive_pty: true, watch: Some(&watch), capture_deadline: Duration::from_secs(2) };
        for line in ["sleep 1sec", "^sh"] {
            let result = run_command_line(line, EngineState::new("/", &[], Alloc::global()), opts);
            assert_eq!(result.outcome.exit_code, 130);
            assert_eq!(result.outcome.state.last_exit, 130);
            assert!(result.interactive_spawn.is_none());
        }
    }

    #[test]
    fn live_line_does_not_split_utf8_at_read_or_capacity() {
        let mut tail = LiveTail::default();
        let stream = OutputStream::Stdout;
        tail.feed(stream, b"x\xc3");
        assert_eq!(tail.last_line(), Some((stream, "x".to_owned())));
        tail.feed(stream, b"\xa9\n");
        assert_eq!(tail.last_line(), Some((stream, "xé".to_owned())));
        let prefix = "x".repeat(LIVE_LINE_MAX_BYTES - 1);
        tail.feed(stream, prefix.as_bytes());
        tail.feed(stream, "é".as_bytes());
        assert_eq!(tail.last_line(), Some((stream, prefix)));
    }

    #[test]
    fn external_exit_code_is_the_outcome() {
        let alloc = blaze_own::testing::heap().alloc();
        let path_val = std::env::var("PATH").unwrap_or_default();
        let env_pairs = [("PATH", path_val.as_str())];
        let state = EngineState::new("/", &env_pairs, alloc);
        let opts = RunOpts { allow_interactive_pty: false, watch: None, capture_deadline: Duration::from_secs(60) };
        let res = run_command_line("sh -c 'echo out; exit 3'", state, opts);
        assert_eq!(res.outcome.exit_code, 3);
        let [end] = res.external_ends.as_slice() else {
            panic!("expected one external end, got {:?}", res.external_ends);
        };
        assert_eq!(end.outcome, ExternalOutcome::Exited(3));
        assert!(!end.needs_statement());
    }

    #[test]
    fn live_tail_recovers_unicode_and_newlines_after_broken_escapes() {
        let mut tail = LiveTail::default();
        for byte in "a\x1bé\x1b[3🦀\x1b(Bz".as_bytes() {
            tail.feed(OutputStream::Stdout, core::slice::from_ref(byte));
        }
        assert_eq!(tail.last_line(), Some((OutputStream::Stdout, "aé🦀z".to_owned())));
        tail.feed(OutputStream::Stdout, b"\x1b[1;\nnext");
        assert_eq!(tail.last_line(), Some((OutputStream::Stdout, "next".to_owned())));
    }

    #[test]
    fn external_live_line_drops_escapes_and_follows_carriage_returns() {
        let mut tail = LiveTail::default();
        assert_eq!(tail.last_line(), None);
        tail.feed(OutputStream::Stderr, b"\x1b[1;32m   Compiling\x1b[0m foo\n\x1b]0;title\x07[==  ] 40%");
        assert_eq!(tail.last_line(), Some((OutputStream::Stderr, "[==  ] 40%".to_owned())));
        tail.feed(OutputStream::Stderr, b"\r[====] 100%\r");
        assert_eq!(tail.last_line(), Some((OutputStream::Stderr, "[====] 100%".to_owned())));
        tail.feed(OutputStream::Stdout, b"done\n");
        assert_eq!(tail.last_line(), Some((OutputStream::Stdout, "done".to_owned())));
    }
}
