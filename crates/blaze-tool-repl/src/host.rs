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
use bstd::fs::{Dir, EntryKind, Fs, FsError, ReadWrite};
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
    use bstd::path::Path;

    use crate::host::{CliError, blaze_home, user_home};

    pub const HOME_FOLDER: &str = blaze_paths::ROOT;

    pub struct Home {
        dir: Dir<ReadWrite>,
    }

    impl Home {
        pub fn of_env(cx: &Cx, fs: &Fs, env: Option<&Env>) -> Result<Self, CliError> {
            if let Some(explicit) = blaze_home(env)? {
                let trimmed = explicit.trim_end_matches(['/', '\\']);
                let parts = trimmed.rsplit_once(['/', '\\']).filter(|(_, leaf)| !leaf.is_empty());
                if let Some((parent, leaf)) = parts {
                    let base = if parent.is_empty() { "/" } else { parent };
                    let dir = fs.home(cx, base, &Path::new(leaf)?)?;
                    return Ok(Self { dir });
                }
            }
            let Some(home) = user_home(env)? else {
                return Err(CliError::Text {
                    what: "neither `BLAZE_HOME` nor `HOME` is set; cannot locate Blaze home",
                });
            };
            let dir = fs.home(cx, home, &Path::new(HOME_FOLDER)?)?;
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
    if let (Some(input), Some(mut child_stdin)) = (stdin_bytes, child.stdin.take()) {
        child_stdin.write_all(input).map_err(|err| {
            format_scratch(alloc, format_args!("failed writing stdin to core `blaze`: {err}"))
        })?;
    }
    let output = child.wait_with_output().map_err(|err| {
        format_scratch(alloc, format_args!("failed waiting on core `blaze`: {err}"))
    })?;
    let exit_code = output.status.code().unwrap_or(1);
    with alloc = alloc {
        let capture = |bytes: &[u8]| {
            let mut text = guard(String::with_capacity(bytes.len()), alloc);
            for chunk in bytes.utf8_chunks() {
                text.0.push_str(chunk.valid());
                if !chunk.invalid().is_empty() {
                    text.0.push(char::REPLACEMENT_CHARACTER);
                }
            }
            text
        };
        Ok(SiblingBlazeOutput { exit_code, stdout: capture(&output.stdout), stderr: capture(&output.stderr) })
    }
}

/// Converts `blaze store --json` output into a typed [`blaze_repl::TableValue`].
pub fn parse_store_usage_json_to_table(
    json_text: &str,
    tty_view: Option<&str>,
) -> Result<TableValue, CompactString> using alloc: Alloc<'_> {
    let parsed = bstd::json::read_in(json_text.as_bytes(), bstd::json::Limits::SHIPPED, alloc)
        .map_err(|_| CompactString::from_str("invalid JSON from `blaze store --json`"))?;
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

    let col_names = ["path", "kind", "bytes", "human", "pct", "records", "reclaimable_bytes"];
    let mut columns = CompactVec::with_capacity(col_names.len());
    for c in col_names {
        columns.push(CompactString::from_str(c));
    }

    let mut rows = CompactVec::with_capacity(row_vals.len());
    for item in row_vals.iter() {
        let Value::Map(ref m) = *item else {
            continue;
        };
        let get_str = |k: &str| {
            if let Some(Value::Text(s)) = m.get(k) { s.as_str() } else { "" }
        };
        let get_i64 = |k: &str| {
            if let Some(Value::Int(n)) = m.get(k) {
                n.as_u64().map_or(0, |v| v.min(i64::MAX as u64) as i64)
            } else {
                0
            }
        };
        let mut row = CompactVec::with_capacity(col_names.len());
        row.push(CellValue::Text(CompactString::from_str(get_str("path"))));
        row.push(CellValue::Text(CompactString::from_str(get_str("kind"))));
        row.push(CellValue::Int(get_i64("bytes")));
        row.push(CellValue::Text(CompactString::from_str(get_str("human"))));
        row.push(CellValue::Int(get_i64("pct").min(100)));
        row.push(CellValue::Int(get_i64("records")));
        row.push(CellValue::Int(get_i64("reclaimable_bytes")));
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
        let detail = if !json_out.stderr.is_empty() {
            json_out.stderr.as_str().trim()
        } else {
            "`blaze store --json` failed"
        };
        return Err(CompactString::from_str(detail));
    }

    let tty_out = if format == OutputFormat::Tty {
        let tty_args = ["store", "-d", depth_s.0.as_str(), "--top", top_s.0.as_str(), "--by", by_s];
        run_sibling_blaze_capture(env, &tty_args, None, alloc)
            .ok()
            .filter(|out| out.exit_code == 0 && !out.stdout.is_empty())
            .map(|out| out.stdout)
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
        let path = Path::new(rel_path).ok()?;
        read_buf.clear();
        match root.read_range_confined(cx, &path, 0, max_bytes.saturating_add(1), read_buf) {
            Ok(_) if read_buf.as_slice().len() <= max_bytes => core::str::from_utf8(read_buf.as_slice())
                .ok()
                .map(|text| guard(CompactString::from_str(text), alloc)),
            Ok(_) => None,
            Err(err) => {
                bstd::error::ignored(err, ignore);
                None
            }
        }
    }

    pub fn discover_workspace_member_dirs(
        cx: &Cx,
        root: &Dir<ReadWrite>,
        root_toml: &str,
    ) -> Result<Vec<String>, CliError> using alloc: Alloc<'_> {
        Document::with_parsed(root_toml, Limits::CARGO, alloc, |doc| {
            let Some(ws) = doc.root().get("workspace") else {
                return Vec::new();
            };
            let Some(members) = ws.get("members").filter(|item| item.is_array()) else {
                return Vec::new();
            };

            // Patterns borrow the document only while it is alive.
            let mut exclude_pats = Scratch::new();
            if let Some(excludes) = ws.get("exclude").filter(|item| item.is_array()) {
                for raw in excludes.children().filter_map(|item| item.as_str()) {
                    if let Ok(pat) = Pattern::new_in(raw.trim_matches('/'), alloc) {
                        exclude_pats.push(pat);
                    }
                }
            }

            // Keep the first MAX_WORKSPACE_MEMBERS unique names, then emit them in order.
            let mut dirs = BTreeSet::<Guarded<'_, String>>::new();
            for raw in members.children().filter_map(|item| item.as_str()) {
                if dirs.len() == MAX_WORKSPACE_MEMBERS {
                    break;
                }
                let clean = raw.trim_matches('/');
                if clean.is_empty() || clean == "." {
                    continue;
                }
                if !clean.contains(['*', '?', '[']) {
                    if !dirs.contains(clean) {
                        dirs.insert(guard(String::from_str(clean), alloc));
                    }
                    continue;
                }
                // Single-level glob expansion (e.g. `crates/*`).
                let Some((parent, leaf_pat)) = clean.rsplit_once('/') else { continue };
                if parent.contains(['*', '?', '[']) {
                    continue;
                }
                let Ok(pat) = Pattern::new_in(leaf_pat, alloc) else { continue };
                let Ok(parent_path) = Path::new(parent) else { continue };
                let Ok(Some(entries)) = root.entries(cx, &parent_path) else { continue };
                for idx in 0..entries.len() {
                    if dirs.len() == MAX_WORKSPACE_MEMBERS {
                        break;
                    }
                    if !matches!(entries.kind(idx), EntryKind::Dir) {
                        continue;
                    }
                    let name = entries.name(idx);
                    if !pat.matches(name) {
                        continue;
                    }
                    let full = format_scratch(alloc, format_args!("{parent}/{name}"));
                    if !exclude_pats.iter().any(|p| p.matches(full.as_str())) {
                        dirs.insert(full);
                    }
                }
            }
            let mut out = Vec::with_capacity(dirs.len());
            while let Some(dir) = dirs.pop_first() {
                out.push(dir.dismiss().0);
            }
            dirs.free();
            out
        })
        .map_err(|_| CliError::Text { what: "cannot parse workspace `Cargo.toml`" })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
