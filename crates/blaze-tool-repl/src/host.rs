//! Host utilities shared by `blaze-repl` and `blaze-mcp`: sibling core `blaze` locator &
//! process capture, `CliError`, `Phases`, `$BLAZE_HOME` opening, workspace member discovery,
//! and `blaze store --json` -> `blaze_repl::TableValue` conversion.

use core::fmt;

use blaze_own::cap::{BTreeSet, CompactString, CompactVec, String, Vec};
use blaze_own::fixed::FixedString;
use blaze_own::{Alloc, SharedAlloc};
use blaze_repl::{CellValue, MAX_SESSION_FRAME_BYTES, OutputFormat, StoreUsageQuery, TableValue};
use blaze_tool_rt::cli_util::{EnvReadError, format_usage_text};
use blaze_tool_rt::guarded::{Guarded, Scratch, format_scratch, guard};
use blaze_tool_rt::sibling::candidate_paths;
use blaze_toml::{Document, Limits};
use bstd::Cx;
use bstd::clock::{Clock, Instant};
use bstd::data::Value;
use bstd::env::Env;
use bstd::fs::{Dir, EntryKind, FsError, ReadWrite};
use bstd::glob::Pattern;
use bstd::io::Missing;
use bstd::mem::Bytes;
use bstd::out::OutError;
use bstd::path::{Path, PathError};

#[cfg(windows)]
const EXE_SUFFIX: &str = ".exe";
#[cfg(not(windows))]
const EXE_SUFFIX: &str = "";

/// Unified error type for `blaze-repl` and `blaze-mcp` sibling binaries.
#[derive(Debug)]
pub enum CliError {
    Usage(&'static str),
    UsageText(FixedString<160>),
    Missing(Missing),
    EnvName(bstd::env::VarNameError),
    EnvNotAllowed(bstd::env::NotAllowed),
    Path(PathError),
    Fs(FsError),
    Out(OutError),
    Text { what: &'static str },
    Signals(bstd::procs::SignalError),
}

impl CliError {
    pub(crate) fn context(what: &'static str, error: impl fmt::Debug) -> Self {
        Self::UsageText(format_usage_text(&format_args!("{what}: {error:?}")))
    }
}

impl fmt::Display for CliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CliError::Usage(what) => f.write_str(what),
            CliError::UsageText(what) => f.write_str(what.as_str()),
            CliError::Missing(err) => write!(f, "{err}"),
            CliError::EnvName(err) => write!(f, "{err}"),
            CliError::EnvNotAllowed(err) => write!(f, "{err}"),
            CliError::Path(err) => write!(f, "{err}"),
            CliError::Fs(err) => write!(f, "{err}"),
            CliError::Out(err) => write!(f, "{err}"),
            CliError::Text { what } => f.write_str(what),
            CliError::Signals(err) => write!(f, "command signal handler: {err}"),
        }
    }
}

impl core::error::Error for CliError {}

impl From<Missing> for CliError {
    fn from(err: Missing) -> Self {
        Self::Missing(err)
    }
}

impl From<PathError> for CliError {
    fn from(err: PathError) -> Self {
        Self::Path(err)
    }
}

impl From<FsError> for CliError {
    fn from(err: FsError) -> Self {
        Self::Fs(err)
    }
}

impl From<OutError> for CliError {
    fn from(err: OutError) -> Self {
        Self::Out(err)
    }
}

pub fn parse_error_to_cli(error: bstd::cli::CliError<'_>) -> CliError {
    CliError::UsageText(format_usage_text(&error))
}

pub fn user_home<'e>(env: Option<&'e Env>) -> Result<Option<&'e str>, CliError> {
    blaze_tool_rt::cli_util::user_home(env).map_err(|err| match err {
        EnvReadError::Name(e) => CliError::EnvName(e),
        EnvReadError::NotAllowed(e) => CliError::EnvNotAllowed(e),
    })
}

pub fn blaze_home<'e>(env: Option<&'e Env>) -> Result<Option<&'e str>, CliError> {
    blaze_tool_rt::cli_util::blaze_home(env).map_err(|err| match err {
        EnvReadError::Name(e) => CliError::EnvName(e),
        EnvReadError::NotAllowed(e) => CliError::EnvNotAllowed(e),
    })
}

/// Minimal wall-clock timer matching the `Phases` interface used by REPL and MCP turns.
pub struct Phases {
    clock: Clock,
}

impl Phases {
    pub fn new(clock: Clock) -> Self {
        Self { clock }
    }

    pub fn now(&self) -> Instant {
        self.clock.now()
    }

    pub fn since(&self, from: Instant) -> u64 {
        self.clock
            .now()
            .since(from)
            .map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX))
    }
}

pub mod store {
    use bstd::Cx;
    use bstd::env::Env;
    use bstd::fs::{Dir, Fs, ReadWrite};
    use blaze_tool_rt::home::HomeRoot;

    use crate::host::{CliError, format_usage_text};

    pub const HOME_FOLDER: &str = blaze_paths::ROOT;

    pub struct Home {
        dir: Dir<ReadWrite>,
    }

    impl Home {
        pub fn of_env(cx: &Cx, fs: &Fs, env: Option<&Env>) -> Result<Self, CliError> {
            let root = HomeRoot::from_env(env)
                .map_err(|err| CliError::UsageText(format_usage_text(&err)))?
                .ok_or(CliError::Usage("set BLAZE_HOME or HOME to locate the Blaze home"))?;
            let dir = root.open_private(cx, fs)
                .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
            Ok(Self { dir })
        }

        pub fn dir(&self) -> &Dir<ReadWrite> {
            &self.dir
        }
    }
}

// Both pipe readers transfer their buffers to the caller through the worker channel.
type PipeText = blaze_own::String<SharedAlloc<'static>>;

pub struct SiblingBlazeOutput {
    pub exit_code: i32,
    pub stdout: PipeText,
    pub stderr: PipeText,
}

fn pipe_error(alloc: SharedAlloc<'static>, args: fmt::Arguments<'_>) -> std::io::Error {
    #[derive(Debug)]
    struct Detail(PipeText);
    impl fmt::Display for Detail {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(self.0.as_str())
        }
    }
    impl core::error::Error for Detail {}

    std::io::Error::other(Detail(blaze_own::text::format(alloc, args)))
}

/// Locates the sibling core `blaze` binary beside `current_exe()`, in `$BLAZE_HOME/bin`, or on PATH.
pub fn locate_sibling_blaze<'a>(
    host: &bstd::host::Host,
    env: Option<&Env>,
) -> Result<Guarded<'a, String>, Guarded<'a, String>> using alloc: Alloc<'a> {
    let exe = host.exe()
        .map_err(|e| format_scratch(alloc, format_args!("locating sibling tool: {e}")))?;
    let bh = blaze_home(env).map_err(|e| format_scratch(alloc, format_args!("reading BLAZE_HOME: {e}")))?;
    let uh = if bh.is_none() {
        user_home(env).map_err(|e| format_scratch(alloc, format_args!("reading home: {e}")))?
    } else {
        None
    };
    let path = blaze_tool_rt::cli_util::env_var(env, "PATH")
        .map_err(|e| format_scratch(alloc, format_args!("reading PATH: {e}")))?;
    let mut candidates = candidate_paths(Some(exe.as_ref()), bh, uh, path, "blaze", EXE_SUFFIX, alloc);
    candidates.take_first(|path| std::path::Path::new(path).is_file())
        .ok_or_else(|| format_scratch(alloc, format_args!("cannot locate core `blaze` binary{candidates}")))
}

fn read_sibling_pipe(
    pipe: impl std::io::Read,
    name: &str,
    max_bytes: usize,
    alloc: SharedAlloc<'static>,
) -> std::io::Result<PipeText> {
    use std::io::{Error, ErrorKind, Read};

    let limit = u64::try_from(max_bytes).map_err(Error::other)?;
    let mut bounded = pipe.take(limit.checked_add(1).ok_or_else(|| Error::other("invalid pipe limit"))?);
    let mut bytes = blaze_own::Vec::new_in(alloc);
    let mut chunk = [0; 8192];
    let mut retries = crate::MAX_INTERRUPTED_READS;
    loop {
        let n = match bounded.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == ErrorKind::Interrupted && retries > 0 => {
                retries -= 1;
                continue;
            }
            Err(e) => return Err(pipe_error(alloc, format_args!("reading {name}: {e}"))),
        };
        retries = crate::MAX_INTERRUPTED_READS;
        if n > max_bytes.saturating_sub(bytes.len()) {
            return Err(pipe_error(alloc, format_args!("{name} exceeds {max_bytes} bytes")));
        }
        let part = chunk.get(..n).ok_or_else(|| Error::other("invalid pipe read count"))?;
        bytes.try_extend_from_slice(part).map_err(Error::other)?;
    }
    blaze_own::String::from_utf8(bytes)
        .map_err(|e| pipe_error(alloc, format_args!("reading {name}: {e}")))
}

/// Run the core process with bounded UTF-8 output on each pipe.
/// Drain both outputs while writing stdin and stop on the first pipe error.
pub fn capture_sibling(
    exe: &str,
    argv: &[&str],
    input: Option<&[u8]>,
    max_bytes: usize,
    alloc: SharedAlloc<'static>,
) -> std::io::Result<(i32, PipeText, PipeText)> {
    use std::io::{Error, Write};
    use std::process::{Command, Stdio};
    use std::thread::Builder;

    enum Pipe {
        Written,
        Stdout(PipeText),
        Stderr(PipeText),
    }

    fn worker_panic(alloc: SharedAlloc<'static>, payload: std::boxed::Box<dyn core::any::Any + Send>) -> Error {
        let message = payload.downcast_ref::<&str>().copied()
            .or_else(|| payload.downcast_ref::<std::string::String>().map(|s| s.as_str()));
        match message {
            Some(detail) => pipe_error(alloc, format_args!("sibling pipe worker panicked: {detail}")),
            None => pipe_error(alloc, format_args!("sibling pipe worker panicked with {:?}", payload.as_ref().type_id())),
        }
    }

    // Report panics immediately. Other senders may be blocked on the child,
    // so waiting for channel disconnect alone can deadlock.
    fn run_pipe(alloc: SharedAlloc<'static>, work: impl FnOnce() -> std::io::Result<Pipe>) -> std::io::Result<Pipe> {
        std::panic::catch_unwind(core::panic::AssertUnwindSafe(work)).map_err(|payload| worker_panic(alloc, payload))?
    }

    let mut child = Command::new(exe)
        .args(argv)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let result = std::thread::scope(|scope| {
        let (tx, rx) = std::sync::mpsc::channel();
        let (mut out, mut err, mut writer) = (None, None, None);
        let mut exchange = (|| {
            let mut stdin = child.stdin.take().ok_or_else(|| Error::other("missing stdin"))?;
            let stdout = child.stdout.take().ok_or_else(|| Error::other("missing stdout"))?;
            let stderr = child.stderr.take().ok_or_else(|| Error::other("missing stderr"))?;
            let out_tx = tx.clone();
            let err_tx = tx.clone();
            out = Some(Builder::new().spawn_scoped(scope, move || {
                out_tx.send(run_pipe(alloc, || read_sibling_pipe(stdout, "stdout", max_bytes, alloc).map(Pipe::Stdout)))
            })?);
            err = Some(Builder::new().spawn_scoped(scope, move || {
                err_tx.send(run_pipe(alloc, || read_sibling_pipe(stderr, "stderr", max_bytes, alloc).map(Pipe::Stderr)))
            })?);
            writer = Some(Builder::new().spawn_scoped(scope, move || {
                tx.send(run_pipe(alloc, || {
                    let written = stdin.write_all(input.unwrap_or_default());
                    drop(stdin);
                    written.map(|()| Pipe::Written)
                }))
            })?);
            let mut output = None;
            let mut diagnostic = None;
            for _ in 0..3 {
                let result = rx.recv().map_err(Error::other)?;
                match result? {
                    Pipe::Written => {}
                    Pipe::Stdout(s) => output = Some(s),
                    Pipe::Stderr(s) => diagnostic = Some(s),
                }
            }
            Ok::<_, Error>((
                output.ok_or_else(|| Error::other("missing stdout result"))?,
                diagnostic.ok_or_else(|| Error::other("missing stderr result"))?,
            ))
        })();
        // Even a partial spawn can leave a blocked reader. Keep rx alive
        // until every worker has sent its result and been explicitly joined.
        if let Err(cause) = &exchange {
            if let Err(kill) = child.kill() {
                exchange = Err(pipe_error(alloc, format_args!("{cause}; stopping sibling: {kill}")));
            }
        }
        for worker in [out, err, writer].into_iter().flatten() {
            let joined = worker.join().map_err(|payload| worker_panic(alloc, payload))
                .and_then(|sent| sent.map_err(Error::other));
            if let Err(failure) = joined {
                exchange = Err(match exchange {
                    Err(cause) => pipe_error(alloc, format_args!("{cause}; {failure}")),
                    Ok(_) => failure,
                });
            }
        }
        exchange
    });
    let (status, (stdout, stderr)) = match (child.wait(), result) {
        (Ok(status), result) => (status, result?),
        (Err(wait), Err(cause)) => return Err(pipe_error(alloc, format_args!("{cause}; reaping sibling: {wait}"))),
        (Err(wait), Ok(_)) => return Err(wait),
    };
    let code = status.code().ok_or_else(|| pipe_error(alloc, format_args!("sibling terminated: {status}")))?;
    Ok((code, stdout, stderr))
}

/// Executes the sibling core `blaze` binary with `argv` and optional `stdin_bytes`, returning
/// its exit status and captured UTF-8 stdout/stderr.
pub fn run_sibling_blaze_capture(
    host: &bstd::host::Host,
    env: Option<&Env>,
    argv: &[&str],
    stdin_bytes: Option<&[u8]>,
    shared: SharedAlloc<'static>,
) -> Result<SiblingBlazeOutput, PipeText> {
    let exe = with alloc = shared.local() { locate_sibling_blaze(host, env) }
        .map_err(|msg| PipeText::from_str_in(msg.as_str(), shared))?;
    let (exit_code, stdout, stderr) =
        capture_sibling(exe.as_str(), argv, stdin_bytes, MAX_SESSION_FRAME_BYTES, shared)
            .map_err(|err| blaze_own::text::format(shared, format_args!("running core `blaze` at `{}`: {err}", exe.as_str())))?;
    Ok(SiblingBlazeOutput { exit_code, stdout, stderr })
}

/// Converts `blaze store --json` output into a typed [`blaze_repl::TableValue`].
pub fn parse_store_usage_json_to_table(
    json_text: &str,
    tty_view: Option<&str>,
) -> Result<TableValue, CompactString> using alloc: Alloc<'_> {
    let limits = bstd::json::Limits {
        most_bytes: MAX_SESSION_FRAME_BYTES,
        most_depth: 8,
        ..bstd::json::Limits::SHIPPED
    };
    let invalid = |err: bstd::json::Error| {
        CompactString::from_str(format_usage_text(&format_args!(
            "invalid JSON from `blaze store --json`: {err}"
        )).as_str())
    };
    // Small scalars and unknown fields can cost far more in a Value tree than on the wire.
    let mut reader = bstd::json::Reader::new_in(json_text.as_bytes(), limits, alloc).map_err(invalid)?;
    let mut remaining = 65_536usize;
    while reader.next().map_err(invalid)?.is_some() {
        remaining = remaining.checked_sub(1)
            .ok_or_else(|| CompactString::from_str("store report exceeds the JSON event limit"))?;
    }
    let parsed = bstd::json::read_in(json_text.as_bytes(), limits, alloc).map_err(invalid)?;
    let Value::Map(ref root) = parsed else {
        return Err(CompactString::from_str(
            "expected JSON object from `blaze store --json`",
        ));
    };
    let Some(Value::List(row_vals)) = root.get("rows") else {
        return Err(CompactString::from_str(
            "missing `rows` array in `blaze store --json` output",
        ));
    };

    // Validate the complete wire report before constructing any linear table cells.
    if row_vals.len() > 4096 || tty_view.is_some_and(|text| text.len() > MAX_SESSION_FRAME_BYTES) {
        return Err(CompactString::from_str("store report exceeds the row or display limit"));
    }
    let mut checked = Scratch::new();
    for item in row_vals.iter() {
        let Value::Map(ref m) = *item else {
            return Err(CompactString::from_str("expected an object in `blaze store --json` rows"));
        };
        let text = |key: &str| {
            m.get(key).and_then(Value::as_str).ok_or_else(|| {
                CompactString::from_str("missing or invalid text field in `blaze store --json` row")
            })
        };
        let number = |key: &str| {
            m.get(key).and_then(Value::as_i64).filter(|n| *n >= 0).ok_or_else(|| {
                CompactString::from_str("missing or out-of-range integer in `blaze store --json` row")
            })
        };
        let pct = number("pct")?;
        if pct > 100 {
            return Err(CompactString::from_str("invalid percentage in `blaze store --json` row"));
        }
        checked.push((
            text("path")?, text("kind")?, number("bytes")?, text("human")?,
            pct, number("records")?, number("reclaimable_bytes")?,
        ));
    }

    let col_names = ["path", "kind", "bytes", "human", "pct", "records", "reclaimable_bytes"];
    let mut columns = CompactVec::with_capacity(col_names.len());
    for c in col_names {
        columns.push(CompactString::from_str(c));
    }
    let mut rows = CompactVec::new();
    for &(path, kind, bytes, human, pct, records, reclaimable) in checked.iter() {
        let mut row = CompactVec::with_capacity(col_names.len());
        row.push(CellValue::Text(CompactString::from_str(path)));
        row.push(CellValue::Text(CompactString::from_str(kind)));
        row.push(CellValue::Int(bytes));
        row.push(CellValue::Text(CompactString::from_str(human)));
        row.push(CellValue::Int(pct));
        row.push(CellValue::Int(records));
        row.push(CellValue::Int(reclaimable));
        rows.push(row);
    }

    let tty_owned = tty_view.map(|s| CompactString::from_str(s.trim_end_matches('\n')));
    Ok(TableValue::with_tty_view(columns, rows, tty_owned))
}

/// Runs sibling `blaze store --json` for `store.usage(...)` inside `blaze repl` / `blaze eval`.
pub fn collect_store_usage_via_blaze(
    shared: SharedAlloc<'static>,
    host: &bstd::host::Host,
    env: Option<&Env>,
    query: &StoreUsageQuery,
    format: OutputFormat,
) -> Result<TableValue, CompactString> using alloc: Alloc<'_> {
    let depth_s = format_scratch(alloc, format_args!("{}", query.depth));
    let top_s = format_scratch(alloc, format_args!("{}", query.top.max(1)));
    let by_s = query.by.as_str();

    let json_args = ["store", "--json", "-d", depth_s.0.as_str(), "--top", top_s.0.as_str(), "--by", by_s];
    let json_out = run_sibling_blaze_capture(host, env, &json_args, None, shared)
        .map_err(|msg| CompactString::from_str(msg.as_str()))?;
    if json_out.exit_code != 0 {
        let detail = if !json_out.stderr.as_str().trim().is_empty() {
            json_out.stderr.as_str().trim()
        } else {
            "`blaze store --json` failed"
        };
        return Err(CompactString::from_str(detail));
    }

    let tty_out = if format == OutputFormat::Tty {
        let tty_args = ["store", "-d", depth_s.0.as_str(), "--top", top_s.0.as_str(), "--by", by_s];
        let out = run_sibling_blaze_capture(host, env, &tty_args, None, shared)
            .map_err(|msg| CompactString::from_str(msg.as_str()))?;
        if out.exit_code != 0 || out.stdout.as_str().trim().is_empty() {
            return Err(CompactString::from_str(if out.stderr.as_str().trim().is_empty() {
                "`blaze store` failed to produce a TTY report"
            } else {
                out.stderr.as_str().trim()
            }));
        }
        Some(out.stdout)
    } else {
        None
    };

    parse_store_usage_json_to_table(
        json_out.stdout.as_str(),
        tty_out.as_ref().map(|text| text.as_str()),
    )
}

pub mod pkg_selector {
    use super::{
        Alloc, BTreeSet, Bytes, CliError, CompactString, Cx, Dir, Document, EntryKind, Guarded,
        Limits, Path, Pattern, ReadWrite, Scratch, String, Vec, format_scratch, format_usage_text, guard,
    };

    pub const MAX_WORKSPACE_MEMBERS: usize = 512;
    pub const MAX_MANIFEST_BYTES: usize = 256 * 1024;

    pub fn read_utf8_bounded<'a, W: bstd::error::Why>(
        cx: &Cx,
        root: &Dir<ReadWrite>,
        rel_path: &str,
        max_bytes: usize,
        read_buf: &mut Bytes<'_>,
        ignore: W,
    ) -> Option<Guarded<'a, CompactString>> using alloc: Alloc<'a> {
        match try_read_utf8_bounded(cx, root, rel_path, max_bytes, read_buf) {
            Ok(text) => text,
            Err(err) => {
                bstd::error::ignored(err, ignore);
                None
            }
        }
    }

    pub(crate) fn try_read_utf8_bounded<'a>(
        cx: &Cx,
        root: &Dir<ReadWrite>,
        rel_path: &str,
        max_bytes: usize,
        read_buf: &mut Bytes<'_>,
    ) -> Result<Option<Guarded<'a, CompactString>>, CliError> using alloc: Alloc<'a> {
        let path = Path::new(rel_path)?;
        read_buf.clear();
        let probe = max_bytes.checked_add(1).ok_or(CliError::Usage("invalid file read limit"))?;
        match root.read_range_confined(cx, &path, 0, probe, read_buf) {
            Ok(_) => {}
            Err(err) if err.kind == bstd::fs::FsKind::NotFound => return Ok(None),
            Err(err) => return Err(CliError::Fs(err)),
        }
        if read_buf.as_slice().len() > max_bytes {
            return Err(CliError::UsageText(format_usage_text(&format_args!(
                "{rel_path} exceeds the {max_bytes}-byte read limit"
            ))));
        }
        let text = core::str::from_utf8(read_buf.as_slice()).map_err(|err| {
            CliError::UsageText(format_usage_text(&format_args!("invalid UTF-8 in {rel_path}: {err}")))
        })?;
        Ok(Some(guard(CompactString::from_str(text), alloc)))
    }

    pub fn discover_workspace_member_dirs(
        cx: &Cx,
        root: &Dir<ReadWrite>,
        root_toml: &str,
    ) -> Result<Vec<String>, CliError> using alloc: Alloc<'_> {
        Document::with_parsed(root_toml, Limits::CARGO, alloc, |doc| {
            let Some(ws) = doc.root().get("workspace") else {
                return Ok(Vec::new());
            };
            let Some(members) = ws.get("members") else {
                return Ok(Vec::new());
            };
            if !members.is_array() {
                return Err(CliError::Usage("workspace.members must be an array"));
            }

            // Charge misses, duplicates and exclusions too. Byte lengths bound the
            // glob matcher's token-by-character table, including its empty row.
            const MAX_SPECS: usize = 4096;
            let mut listings_left = MAX_WORKSPACE_MEMBERS;
            let mut entries_left = 256 * 1024usize;
            let mut work_left = 128 * 1024 * 1024usize;
            let bounded_match = |pat: &Pattern<'_, Alloc<'_>>, text: &str, left: &mut usize| {
                let raw = pat.as_str();
                let cost = if pat.has_metachars() {
                    (raw.len() + 1).saturating_mul(text.len() + 1)
                } else {
                    raw.len().min(text.len()) + 1
                };
                *left = left.checked_sub(cost)
                    .ok_or(CliError::Usage("workspace pattern matching limit exceeded"))?;
                Ok::<bool, CliError>(if pat.has_metachars() { pat.matches(text) } else { raw == text })
            };

            // Patterns borrow the document only while it is alive.
            let mut exclude_pats = Scratch::new();
            if let Some(excludes) = ws.get("exclude") {
                if !excludes.is_array() {
                    return Err(CliError::Usage("workspace.exclude must be an array"));
                }
                for (i, item) in excludes.children().enumerate() {
                    if i >= MAX_SPECS {
                        return Err(CliError::Usage("too many workspace exclusions"));
                    }
                    let raw = item.as_str().ok_or(CliError::Usage("expected workspace exclusion string"))?;
                    let clean = raw.strip_prefix("./").unwrap_or(raw).trim_end_matches('/');
                    let pat = Pattern::new_in(clean, alloc)
                        .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
                    exclude_pats.push(pat);
                }
            }

            // Never fingerprint a truncated workspace as a complete catalog.
            let mut dirs = guard(BTreeSet::<Guarded<'_, String>>::new(), alloc);
            let mut add_member = |full, left: &mut usize| -> Result<(), CliError> {
                for pat in exclude_pats.iter() {
                    if bounded_match(pat, Guarded::as_str(&full), left)? {
                        return Ok(());
                    }
                }
                dirs.0.insert(full);
                if dirs.0.len() > MAX_WORKSPACE_MEMBERS {
                    return Err(CliError::Usage("workspace exceeds the REPL catalog member limit"));
                }
                Ok(())
            };
            for (i, item) in members.children().enumerate() {
                if i >= MAX_SPECS {
                    return Err(CliError::Usage("too many workspace member specifications"));
                }
                let raw = item.as_str().ok_or(CliError::Usage("expected workspace member string"))?;
                let clean = raw.trim_end_matches('/');
                if clean == "." {
                    continue;
                }
                let clean = clean.strip_prefix("./").unwrap_or(clean);
                Path::new(clean)?;
                if !clean.contains(['*', '?', '[']) {
                    add_member(guard(String::from_str(clean), alloc), &mut work_left)?;
                    continue;
                }
                let (parent, leaf_pat) = clean.rsplit_once('/').unwrap_or(("", clean));
                if parent.contains(['*', '?', '[']) {
                    return Err(CliError::Usage("workspace glob must be in the final path component"));
                }
                listings_left = listings_left.checked_sub(1)
                    .ok_or(CliError::Usage("workspace glob listing limit exceeded"))?;
                let pat = Pattern::new_in(leaf_pat, alloc)
                    .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
                let entries = if parent.is_empty() {
                    root.own_entries(cx)?
                } else if let Some(entries) = root.entries_confined(cx, &Path::new(parent)?)? {
                    entries
                } else {
                    continue;
                };
                entries_left = entries_left.checked_sub(entries.len())
                    .ok_or(CliError::Usage("workspace directory entry limit exceeded"))?;
                for idx in 0..entries.len() {
                    if !matches!(entries.kind(idx), EntryKind::Dir) {
                        continue;
                    }
                    let name = entries.name(idx);
                    if !bounded_match(&pat, name, &mut work_left)? {
                        continue;
                    }
                    let full = if parent.is_empty() {
                        guard(String::from_str(name), alloc)
                    } else {
                        format_scratch(alloc, format_args!("{parent}/{name}"))
                    };
                    add_member(full, &mut work_left)?;
                }
            }
            let mut out = Vec::with_capacity(dirs.0.len().min(MAX_WORKSPACE_MEMBERS));
            while let Some(dir) = dirs.0.pop_first() {
                out.push(dir.dismiss().0);
            }
            Ok(out)
        })
        .map_err(|err| CliError::UsageText(format_usage_text(&format_args!(
            "cannot parse workspace `Cargo.toml`: {err}"
        ))))?
    }
}

#[cfg(test)]
mod tests {
    use super::{MAX_SESSION_FRAME_BYTES, OutputFormat, Vec, guard, parse_store_usage_json_to_table, read_sibling_pipe};

    #[test]
    fn sibling_pipe_rejects_invalid_utf8_and_excess_bytes() {
        let shared = blaze_own::testing::heap().shared();
        assert!(read_sibling_pipe(&b"bad\xfe"[..], "stdout", MAX_SESSION_FRAME_BYTES, shared).is_err());
        let alloc = blaze_own::testing::heap().alloc();
        let oversized = with alloc = alloc { guard(Vec::from_elem(b' ', MAX_SESSION_FRAME_BYTES + 1), alloc) };
        let bytes = oversized.0.as_slice();
        assert!(read_sibling_pipe(bytes, "stderr", MAX_SESSION_FRAME_BYTES, shared).is_err());
        assert!(read_sibling_pipe(bytes, "stdout", bytes.len(), shared).is_ok());
    }

    #[test]
    fn rejects_malformed_store_rows_instead_of_returning_partial_data() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for json in [
                r#"{"rows":[null]}"#,
                r#"{"rows":[{}]}"#,
                r#"{"rows":[],"extra":[[[[[[[[0]]]]]]]]}"#,
                r#"{"rows":[{"pct":101,"path":"x","kind":"file","bytes":1,"human":"1","records":0,"reclaimable_bytes":0}]}"#,
                r#"{"rows":[{"pct":0,"path":"x","kind":"file","bytes":9223372036854775808,"human":"1","records":0,"reclaimable_bytes":0}]}"#,
                r#"{"rows":[{"pct":0,"path":"x","kind":"file","bytes":1,"human":"1","records":-1,"reclaimable_bytes":0}]}"#,
            ] {
                let parsed = parse_store_usage_json_to_table(json, None)
                    .map(|table| guard(table, alloc))
                    .map_err(|msg| guard(msg, alloc));
                assert!(parsed.is_err(), "accepted malformed store report");
            }
        }
    }

    #[test]
    fn parses_store_usage_json_into_seven_column_repl_table() {
        let alloc = blaze_own::testing::heap().alloc();
        let json = r#"{"root":"~/.blaze","total_bytes":16384,"rows":[{"path":"~/.blaze","kind":"home","bytes":16384,"human":"16.0K","pct":100,"records":2,"reclaimable_bytes":3072},{"path":"store/CodeRecord","kind":"record","bytes":4096,"human":"4.0K","pct":25,"records":1,"reclaimable_bytes":0}]}"#;
        with alloc = alloc {
            let tbl = match parse_store_usage_json_to_table(json, Some("└── ~/.blaze\n")) {
                Ok(table) => guard(table, alloc),
                Err(msg) => panic!("store JSON failed: {}", guard(msg, alloc).0.as_str()),
            };
            assert_eq!(tbl.0.columns.len(), 7);
            assert_eq!(tbl.0.rows.len(), 2);
            let tab_s = guard(tbl.0.render_in(OutputFormat::Tab), alloc);
            assert!(!tab_s.0.as_str().contains('\x1b'));
            assert!(tab_s.0.as_str().contains("store/CodeRecord"));
            let tty_s = guard(tbl.0.render_in(OutputFormat::Tty), alloc);
            assert!(tty_s.0.as_str().contains("└── ~/.blaze"));
        }
    }
}
