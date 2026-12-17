//! Sans-IO request/answer protocol between [`crate::machine::Machine`] and its host driver.
//!
//! `blaze-sh` never touches the filesystem, clock, environment, or OS processes directly: every
//! external effect comes out as a [`Request`] from [`Step::Need`] and resumes via
//! `Machine::answer(Answer)`.

use blaze_own::ARc;
use blaze_own::cap::{String, Vec};

use crate::Scoped;
use crate::error::ShellError;
use crate::state::EngineState;
use crate::value::{Bytes, DateTime, Nanos, OutputChunk, Value};

/// One step produced by driving [`crate::machine::Machine::step`].
#[derive(Debug)]
pub enum Step<'a> {
    /// Evaluation finished (either a value or an error) with the committed state.
    Done(EvalOutcome<'a>),
    /// Evaluation needs the host to fulfill an external IO / clock / process / Rust-cell request.
    Need(Request<'a>),
    /// Incremental output emitted before completion (e.g. `print`).
    Stream(StreamChunk<'a>),
}

/// Final outcome of executing a submitted line.
#[derive(Clone, Debug)]
pub struct EvalOutcome<'a> {
    pub value: Value<'a>,
    pub state: EngineState<'a>,
    pub exit_code: i32,
    /// When the line itself was an interactive external command rendered on a PTY terminal block.
    pub terminal_passthrough: bool,
}

/// Incremental chunk emitted during evaluation.
#[derive(Clone, Debug)]
pub enum StreamChunk<'a> {
    Value(Value<'a>),
    Text { text: Scoped<'a, String>, newline: bool },
}

/// How an external command should run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExternalMode {
    /// Captured stdout/stderr piped into the next shell stage.
    Capture,
    /// Final stage attached to a PTY / `blaze-vt` terminal block in `blaze-shell`.
    Interactive,
}

/// Filesystem mutation requested by `cp`, `mv`, `rm`, `mkdir`, `touch`.
#[derive(Clone, Debug)]
pub enum FsOp<'a> {
    Cp { src: Scoped<'a, String>, dst: Scoped<'a, String>, recursive: bool },
    Mv { src: Scoped<'a, String>, dst: Scoped<'a, String> },
    Rm { path: Scoped<'a, String>, recursive: bool, force: bool, permanent: bool },
    Mkdir { path: Scoped<'a, String>, parents: bool },
    Touch { path: Scoped<'a, String> },
}

/// Effect requested by the sans-IO shell machine.
#[derive(Clone, Debug)]
pub enum Request<'a> {
    ReadDir {
        path: Scoped<'a, String>,
        show_hidden: bool,
    },
    Stat {
        path: Scoped<'a, String>,
    },
    ReadFile {
        path: Scoped<'a, String>,
    },
    WriteFile {
        path: Scoped<'a, String>,
        bytes: Scoped<'a, Vec<u8>>,
        append: bool,
    },
    FsOp(FsOp<'a>),
    ChangeDir {
        path: Scoped<'a, String>,
    },
    Which {
        name: Scoped<'a, String>,
    },
    Now,
    Sleep {
        duration: Nanos,
    },
    SysInfo,
    ProcessList,
    SpawnExternal {
        program: Scoped<'a, String>,
        args: Scoped<'a, Vec<Scoped<'a, String>>>,
        cwd: Scoped<'a, String>,
        env: Scoped<'a, Vec<(ARc<'a, str>, ARc<'a, str>)>>,
        stdin: Option<Scoped<'a, Vec<u8>>>,
        mode: ExternalMode,
        /// `true` when invoked with an explicit `^cmd` external escape hatch (bypasses host
        /// in-process tool accelerators like `libbgit`).
        forced_external: bool,
    },
    /// Execute a live Rust cell (`rust { ... }` or `:rs ...`) via blaze.
    EvalRust {
        prior_cells: Scoped<'a, Vec<ARc<'a, str>>>,
        code: Scoped<'a, String>,
        input_json: Scoped<'a, String>,
        cwd: Scoped<'a, String>,
    },
    /// Request the host to fork the active session branch (returned as branch name/id).
    ForkSession {
        label: Option<Scoped<'a, String>>,
    },
}

/// Entry returned by [`Answer::DirEntries`].
#[derive(Clone, Debug)]
pub struct DirEntry<'a> {
    pub name: Scoped<'a, String>,
    pub kind: FileKind,
    /// Optional rich file/directory classification from `blaze-sniff` (e.g. `"Git worktree"`, `"Rust crate"`).
    pub analysis: Option<Scoped<'a, String>>,
    pub size: Bytes,
    pub modified: DateTime,
    pub readonly: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FileKind {
    File,
    Dir,
    Symlink,
    Other,
}

impl FileKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            FileKind::File => "file",
            FileKind::Dir => "dir",
            FileKind::Symlink => "symlink",
            FileKind::Other => "other",
        }
    }
}

/// Process entry returned by [`Answer::Processes`].
#[derive(Clone, Debug)]
pub struct ProcEntry<'a> {
    pub pid: u32,
    pub ppid: u32,
    pub name: Scoped<'a, String>,
    pub status: Scoped<'a, String>,
    pub cpu_pct: f64,
    pub mem: Bytes,
}

/// System summary returned by [`Answer::Sys`].
#[derive(Clone, Debug)]
pub struct SysSnapshot<'a> {
    pub host: Scoped<'a, String>,
    pub os: Scoped<'a, String>,
    pub arch: Scoped<'a, String>,
    pub cpu_count: u32,
    pub mem_total: Bytes,
    pub mem_used: Bytes,
    pub uptime_ns: i64,
}

/// Result of running an external command.
#[derive(Clone, Debug)]
pub struct ExternalResult<'a> {
    pub exit_code: i32,
    pub duration_ns: i64,
    pub stdout: Scoped<'a, Vec<u8>>,
    pub stderr: Scoped<'a, Vec<u8>>,
    /// Optional time-ordered interleaved `stdout` + `stderr` chunks; if empty, `Machine`
    /// synthesizes chunks from `stdout` / `stderr`.
    pub chunks: Scoped<'a, Vec<OutputChunk<'a>>>,
    /// True if the host attached stdout to an interactive `blaze-vt` terminal block.
    pub interactive: bool,
}

/// How an external command's run ended: the one statement a block makes about it.
///
/// The host decides it once, when the run ends; [`ExternalOutcome::exit_code`] is the shell's
/// `$env.LAST_EXIT` reading of it (the conventions of `sh` and `timeout(1)`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExternalOutcome {
    /// The program exited by itself with this code.
    Exited(i32),
    /// The program was ended by this signal, which the shell did not send.
    Signaled(i32),
    /// The user cancelled it. `signal` records the last cancellation signal
    /// (`SIGINT`, then `SIGTERM`, then `SIGKILL` after a grace each). Final descendant
    /// cleanup after the leader exits and the pipes close does not change it.
    Cancelled { signal: i32 },
    /// A deadline (a run nobody watches) passed: stopped `after` the run began, `limit` the bound.
    DeadlinePassed { after: Nanos, limit: Nanos },
    /// The program could not be started; `errno` is the OS error (0 when the OS gave none).
    SpawnFailed { errno: i32 },
    /// Handed to a PTY terminal block, which reports the program's own exit when it comes.
    AttachedToTerminal,
}

impl ExternalOutcome {
    /// The exit code the shell records: the code itself, `128 + signal` for a signal (sent by
    /// the shell or not), 124 for a passed deadline (`timeout(1)`), 127 for a failed spawn.
    pub const fn exit_code(self) -> i32 {
        match self {
            ExternalOutcome::Exited(code) => code,
            ExternalOutcome::Signaled(signal) | ExternalOutcome::Cancelled { signal } => {
                signal.saturating_add(128)
            }
            ExternalOutcome::DeadlinePassed { .. } => 124,
            ExternalOutcome::SpawnFailed { .. } => 127,
            ExternalOutcome::AttachedToTerminal => 0,
        }
    }
}

/// Result of compiling and running a `rust { ... }` cell via blaze.
#[derive(Clone, Debug)]
pub struct RustEvalResult<'a> {
    pub ok: bool,
    /// Structured JSON value returned by the cell (or raw stdout if not structured).
    pub output_json: Option<Scoped<'a, String>>,
    pub stdout: Scoped<'a, String>,
    pub stderr: Scoped<'a, String>,
    pub compile_ms: u64,
    pub run_ms: u64,
}

/// Host's reply to a [`Request`].
#[derive(Clone, Debug)]
pub enum Answer<'a> {
    DirEntries(Scoped<'a, Vec<DirEntry<'a>>>),
    Stat(DirEntry<'a>),
    FileBytes(Scoped<'a, Vec<u8>>),
    Ok,
    ChangedDir(Scoped<'a, String>),
    FoundPath(Option<Scoped<'a, String>>),
    Now(DateTime),
    Sys(SysSnapshot<'a>),
    Processes(Scoped<'a, Vec<ProcEntry<'a>>>),
    External(ExternalResult<'a>),
    Rust(RustEvalResult<'a>),
    Forked(Scoped<'a, String>),
    Err(ShellError<'a>),
}

/// Metadata for a builtin command (single source of truth for `help` and editor autocomplete).
#[derive(Clone, Copy, Debug)]
pub struct BuiltinSpec {
    pub name: &'static str,
    pub signature: &'static str,
    pub summary: &'static str,
    pub flags: &'static [&'static str],
}
