//! Host utilities shared by `blaze-repl` and `blaze-mcp`: sibling core `blaze` locator &
//! process capture, `CliError`, `Phases`, `$BLAZE_HOME` opening, workspace member discovery,
//! and `blaze store --json` -> `blaze_repl::TableValue` conversion.

use core::fmt;
use std::io::Write as _;
use std::process::{Command, Stdio};

use blaze_own::cap::{BTreeSet, CompactString, CompactVec, String, Vec};
use blaze_own::fixed::FixedString;
use blaze_own::Alloc;
use blaze_repl::{CellValue, OutputFormat, StoreUsageQuery, TableValue};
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

blaze_own::enum_from!(CliError {
    Missing(Missing),
    Path(PathError),
    Fs(FsError),
    Out(OutError),
});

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

/// Captured output from invoking the sibling core `blaze` binary.
/// The MCP tool consumes these strings outside the allocator scope of the capture.
pub struct SiblingBlazeOutput<'a> {
    pub exit_code: i32,
    pub stdout: Guarded<'a, String>,
    pub stderr: Guarded<'a, String>,
}

/// Locates the sibling core `blaze` binary beside `current_exe()`, in `$BLAZE_HOME/bin`, or on PATH.
pub fn locate_sibling_blaze<'a>(
    env: Option<&Env>,
) -> Result<Guarded<'a, String>, Guarded<'a, String>> using alloc: Alloc<'a> {
    let exe = std::env::current_exe()
        .map_err(|e| format_scratch(alloc, format_args!("locating sibling tool: {e}")))?;
    let exe_str = exe.to_str().ok_or_else(|| format_scratch(alloc, format_args!("tool path is not UTF-8")))?;
    let bh = blaze_home(env).map_err(|e| format_scratch(alloc, format_args!("reading BLAZE_HOME: {e}")))?;
    let uh = if bh.is_none() {
        user_home(env).map_err(|e| format_scratch(alloc, format_args!("reading home: {e}")))?
    } else {
        None
    };
    let path = blaze_tool_rt::cli_util::env_var(env, "PATH")
        .map_err(|e| format_scratch(alloc, format_args!("reading PATH: {e}")))?;
    let mut candidates = candidate_paths(Some(exe_str), bh, uh, path, "blaze", EXE_SUFFIX, alloc);
    candidates.take_first(|path| std::path::Path::new(path).is_file())
        .ok_or_else(|| format_scratch(alloc, format_args!("cannot locate core `blaze` binary{candidates}")))
}

/// Executes the sibling core `blaze` binary with `argv` and optional `stdin_bytes`, returning
/// its exit status and captured UTF-8 stdout/stderr.
pub fn run_sibling_blaze_capture<'a>(
    env: Option<&Env>,
    argv: &[&str],
    stdin_bytes: Option<&[u8]>,
    alloc: Alloc<'a>,
) -> Result<SiblingBlazeOutput<'a>, Guarded<'a, String>> {
    let exe = with alloc = alloc { locate_sibling_blaze(env) }?;
    let mut cmd = Command::new(exe.as_str());
    cmd.args(argv);
    cmd.stdout(Stdio::piped());
    cmd.stderr(Stdio::piped());
    if stdin_bytes.is_some() {
        cmd.stdin(Stdio::piped());
    } else {
        cmd.stdin(Stdio::null());
    }
    let mut child = cmd.spawn().map_err(|err| {
        format_scratch(alloc, format_args!("failed to launch core `blaze` at `{}`: {err}", exe.as_str()))
    })?;
    // A sibling may fill its output pipe before consuming the entire request.
    // Drain both pipes concurrently with the write and reap even on broken stdin.
    let output = std::thread::scope(|scope| {
        let writer = stdin_bytes.map(|input| {
            let pipe = child.stdin.take();
            std::thread::Builder::new().spawn_scoped(scope, move || {
                let mut pipe = pipe.ok_or_else(|| std::io::Error::other("missing child stdin pipe"))?;
                pipe.write_all(input)
            })
        });
        let output = child.wait_with_output();
        if let Some(writer) = writer {
            let writer = writer.map_err(|err| {
                format_scratch(alloc, format_args!("starting core `blaze` stdin writer: {err}"))
            })?;
            writer.join().map_err(|_| {
                format_scratch(alloc, format_args!("core `blaze` stdin writer panicked"))
            })?.map_err(|err| {
                format_scratch(alloc, format_args!("failed writing stdin to core `blaze`: {err}"))
            })?;
        }
        output.map_err(|err| {
            format_scratch(alloc, format_args!("failed waiting on core `blaze`: {err}"))
        })
    })?;
    let exit_code = output.status.code().unwrap_or(1);
    // Replacement characters can silently change a structurally valid JSON reply.
    let stdout = core::str::from_utf8(&output.stdout).map_err(|err| {
        format_scratch(alloc, format_args!("invalid UTF-8 on core `blaze` stdout: {err}"))
    })?;
    let stderr = core::str::from_utf8(&output.stderr).map_err(|err| {
        format_scratch(alloc, format_args!("invalid UTF-8 on core `blaze` stderr: {err}"))
    })?;
    with alloc = alloc {
        Ok(SiblingBlazeOutput {
            exit_code,
            stdout: guard(String::from_str(stdout), alloc),
            stderr: guard(String::from_str(stderr), alloc),
        })
    }
}

/// Converts `blaze store --json` output into a typed [`blaze_repl::TableValue`].
pub fn parse_store_usage_json_to_table(
    json_text: &str,
    tty_view: Option<&str>,
) -> Result<TableValue, CompactString> using alloc: Alloc<'_> {
    let parsed = bstd::json::read_in(json_text.as_bytes(), bstd::json::Limits::SHIPPED, alloc)
        .map_err(|err| CompactString::from_str(format_usage_text(&format_args!(
            "invalid JSON from `blaze store --json`: {err}"
        )).as_str()))?;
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
    let mut checked = Scratch::with_capacity(row_vals.len());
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
    let mut rows = CompactVec::with_capacity(checked.len());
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
    env: Option<&Env>,
    query: &StoreUsageQuery,
    format: OutputFormat,
) -> Result<TableValue, CompactString> using alloc: Alloc<'_> {
    let depth_s = format_scratch(alloc, format_args!("{}", query.depth));
    let top_s = format_scratch(alloc, format_args!("{}", query.top.max(1)));
    let by_s = query.by.as_str();

    let json_args = ["store", "--json", "-d", depth_s.0.as_str(), "--top", top_s.0.as_str(), "--by", by_s];
    let json_out = run_sibling_blaze_capture(env, &json_args, None, alloc)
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
        let out = run_sibling_blaze_capture(env, &tty_args, None, alloc)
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
    use super::*;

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
        match root.read_range_confined(cx, &path, 0, max_bytes.saturating_add(1), read_buf) {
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

            // Patterns borrow the document only while it is alive.
            let mut exclude_pats = Scratch::new();
            if let Some(excludes) = ws.get("exclude") {
                if !excludes.is_array() {
                    return Err(CliError::Usage("workspace.exclude must be an array"));
                }
                for item in excludes.children() {
                    let raw = item.as_str().ok_or(CliError::Usage("expected workspace exclusion string"))?;
                    let clean = raw.strip_prefix("./").unwrap_or(raw).trim_end_matches('/');
                    let pat = Pattern::new_in(clean, alloc)
                        .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
                    exclude_pats.push(pat);
                }
            }

            // Entries are sorted by name. Preserve manifest priority up to the catalog cap.
            let mut dirs = guard(BTreeSet::<Guarded<'_, String>>::new(), alloc);
            for item in members.children() {
                if dirs.0.len() == MAX_WORKSPACE_MEMBERS {
                    break;
                }
                let raw = item.as_str().ok_or(CliError::Usage("expected workspace member string"))?;
                let clean = raw.trim_end_matches('/');
                if clean == "." {
                    continue;
                }
                let clean = clean.strip_prefix("./").unwrap_or(clean);
                Path::new(clean)?;
                if !clean.contains(['*', '?', '[']) {
                    if !dirs.0.contains(clean) && !exclude_pats.iter().any(|p| p.matches(clean)) {
                        dirs.0.insert(guard(String::from_str(clean), alloc));
                    }
                    continue;
                }
                let (parent, leaf_pat) = clean.rsplit_once('/').unwrap_or(("", clean));
                if parent.contains(['*', '?', '[']) {
                    return Err(CliError::Usage("workspace glob must be in the final path component"));
                }
                let pat = Pattern::new_in(leaf_pat, alloc)
                    .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
                let entries = if parent.is_empty() {
                    root.own_entries(cx)?
                } else if let Some(entries) = root.entries_confined(cx, &Path::new(parent)?)? {
                    entries
                } else {
                    continue;
                };
                for idx in 0..entries.len() {
                    if dirs.0.len() == MAX_WORKSPACE_MEMBERS {
                        break;
                    }
                    if !matches!(entries.kind(idx), EntryKind::Dir) {
                        continue;
                    }
                    let name = entries.name(idx);
                    if !pat.matches(name) {
                        continue;
                    }
                    let full = if parent.is_empty() {
                        guard(String::from_str(name), alloc)
                    } else {
                        format_scratch(alloc, format_args!("{parent}/{name}"))
                    };
                    if !exclude_pats.iter().any(|p| p.matches(full.as_str())) {
                        dirs.0.insert(full);
                    }
                }
            }
            let mut out = Vec::with_capacity(dirs.0.len());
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
    use super::*;

    #[test]
    fn rejects_malformed_store_rows_instead_of_returning_partial_data() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for json in [
                r#"{"rows":[null]}"#,
                r#"{"rows":[{}]}"#,
                r#"{"rows":[{"pct":101,"path":"x","kind":"file","bytes":1,"human":"1","records":0,"reclaimable_bytes":0}]}"#,
                r#"{"rows":[{"pct":0,"path":"x","kind":"file","bytes":9223372036854775808,"human":"1","records":0,"reclaimable_bytes":0}]}"#,
                r#"{"rows":[{"pct":0,"path":"x","kind":"file","bytes":1,"human":"1","records":-1,"reclaimable_bytes":0}]}"#,
            ] {
                match parse_store_usage_json_to_table(json, None) {
                    Err(msg) => drop(guard(msg, alloc)),
                    Ok(table) => {
                        drop(guard(table, alloc));
                        panic!("accepted malformed store report");
                    }
                }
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
