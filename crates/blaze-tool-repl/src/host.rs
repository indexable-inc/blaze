//! Host utilities shared by `blaze-repl` and `blaze-mcp`: sibling core `blaze` locator &
//! process capture, `CliError`, `Phases`, `$BLAZE_HOME` opening, workspace member discovery,
//! and `blaze store --json` -> `blaze_repl::TableValue` conversion.

use core::fmt;
use std::io::Write as _;
use std::process::{Command, Stdio};

use blaze_own::fixed::FixedString;
use blaze_own::{
    AString, AVec, Alloc, BrandedAlloc, String as OwnString, UnmanagedString, UnmanagedVec,
    Vec as OwnVec,
};
use blaze_repl::{CellValue, OutputFormat, StoreUsageQuery, TableValue};
use blaze_tool_rt::cli_util::{EnvReadError, format_usage_text};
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
                if let Some((parent, leaf)) = trimmed.rsplit_once(['/', '\\'])
                    && !leaf.is_empty()
                {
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
pub struct SiblingBlazeOutput<'a> {
    pub exit_code: i32,
    pub stdout: AString<'a>,
    pub stderr: AString<'a>,
}

/// Locates the sibling core `blaze` binary beside `current_exe()` or in `$BLAZE_HOME/bin`.
pub fn locate_sibling_blaze<'a>(
    env: Option<&Env>,
    alloc: Alloc<'a>,
) -> Result<AString<'a>, AString<'a>> {
    let exe_owned = std::env::current_exe().ok();
    let exe_str = exe_owned.as_ref().and_then(|p| p.to_str());
    let bh = blaze_home(env).ok().flatten();
    let uh = user_home(env).ok().flatten();

    let candidates = candidate_paths(exe_str, bh, uh, "blaze", EXE_SUFFIX, alloc);
    for cand in candidates.paths.as_slice() {
        if std::path::Path::new(cand.as_str()).is_file() {
            return Ok(AString::from_str_in(cand.as_str(), alloc));
        }
    }

    let mut msg = AString::from_str_in(
        "cannot locate core `blaze` binary beside sibling tool (searched: ",
        alloc,
    );
    for (idx, cand) in candidates.paths.as_slice().iter().enumerate() {
        if idx > 0 {
            msg.push_str(", ");
        }
        msg.push_str(cand.as_str());
    }
    msg.push(')');
    Err(msg)
}

/// Executes the sibling core `blaze` binary with `argv` and optional `stdin_bytes`, returning
/// its exit status and captured UTF-8 stdout/stderr.
pub fn run_sibling_blaze_capture<'a>(
    env: Option<&Env>,
    argv: &[&str],
    stdin_bytes: Option<&[u8]>,
    alloc: Alloc<'a>,
) -> Result<SiblingBlazeOutput<'a>, AString<'a>> {
    let exe = locate_sibling_blaze(env, alloc)?;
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
        blaze_own::format_in!(alloc, "failed to launch core `blaze` at `{}`: {err}", exe.as_str())
    })?;
    if let Some(input) = stdin_bytes
        && let Some(mut child_stdin) = child.stdin.take()
        && let Err(err) = child_stdin.write_all(input)
    {
        return Err(blaze_own::format_in!(alloc, "failed writing stdin to core `blaze`: {err}"));
    }
    let output = child.wait_with_output().map_err(|err| {
        blaze_own::format_in!(alloc, "failed waiting on core `blaze`: {err}")
    })?;
    let exit_code = output.status.code().unwrap_or(1);
    let stdout = AString::from_str_in(&std::string::String::from_utf8_lossy(&output.stdout), alloc);
    let stderr = AString::from_str_in(&std::string::String::from_utf8_lossy(&output.stderr), alloc);
    Ok(SiblingBlazeOutput { exit_code, stdout, stderr })
}

/// Converts `blaze store --json` output into a typed [`blaze_repl::TableValue`].
pub fn parse_store_usage_json_to_table<'id>(
    json_text: &str,
    tty_view: Option<&str>,
    raw_alloc: Alloc<'static>,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<TableValue<'id>, UnmanagedString<'id>> {
    let parsed = bstd::json::read_in(json_text.as_bytes(), bstd::json::Limits::SHIPPED, raw_alloc)
        .map_err(|_| UnmanagedString::from_str_in(alloc, "invalid JSON from `blaze store --json`"))?;
    let Value::Map(ref root) = parsed else {
        return Err(UnmanagedString::from_str_in(
            alloc,
            "expected JSON object from `blaze store --json`",
        ));
    };
    let Some(Value::List(ref row_vals)) = root.get("rows") else {
        return Err(UnmanagedString::from_str_in(
            alloc,
            "missing `rows` array in `blaze store --json` output",
        ));
    };

    let col_names = ["path", "kind", "bytes", "human", "pct", "records", "reclaimable_bytes"];
    let mut columns = UnmanagedVec::with_capacity_in(alloc, col_names.len());
    for c in col_names {
        columns.push(alloc, UnmanagedString::from_str_in(alloc, c));
    }

    let mut rows = UnmanagedVec::with_capacity_in(alloc, row_vals.len());
    for item in row_vals.iter() {
        let Value::Map(ref m) = *item else {
            continue;
        };
        let get_str = |k: &str| match m.get(k) {
            Some(Value::Text(s)) => s.as_str(),
            _ => "",
        };
        let get_i64 = |k: &str| match m.get(k) {
            Some(Value::Int(n)) => n.as_u64().map_or(0, |v| v.min(i64::MAX as u64) as i64),
            _ => 0,
        };
        let mut row = UnmanagedVec::with_capacity_in(alloc, col_names.len());
        row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, get_str("path"))));
        row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, get_str("kind"))));
        row.push(alloc, CellValue::Int(get_i64("bytes")));
        row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, get_str("human"))));
        row.push(alloc, CellValue::Int(get_i64("pct").min(100)));
        row.push(alloc, CellValue::Int(get_i64("records")));
        row.push(alloc, CellValue::Int(get_i64("reclaimable_bytes")));
        rows.push(alloc, row);
    }

    let tty_owned = tty_view.map(|s| UnmanagedString::from_str_in(alloc, s.trim_end_matches('\n')));
    Ok(TableValue::with_tty_view(columns, rows, tty_owned))
}

/// Runs sibling `blaze store --json` for `store.usage(...)` inside `blaze repl` / `blaze eval`.
pub fn collect_store_usage_via_blaze<'id>(
    env: Option<&Env>,
    query: &StoreUsageQuery,
    format: OutputFormat,
    raw_alloc: Alloc<'static>,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<TableValue<'id>, UnmanagedString<'id>> {
    let depth_s = blaze_own::format_in!(raw_alloc, "{}", query.depth);
    let top_s = blaze_own::format_in!(raw_alloc, "{}", query.top.max(1));
    let by_s = query.by.as_str();

    let json_args = ["store", "--json", "-d", depth_s.as_str(), "--top", top_s.as_str(), "--by", by_s];
    let json_out = run_sibling_blaze_capture(env, &json_args, None, raw_alloc)
        .map_err(|msg| UnmanagedString::from_str_in(alloc, msg.as_str()))?;
    if json_out.exit_code != 0 {
        let detail = if !json_out.stderr.is_empty() {
            json_out.stderr.as_str().trim()
        } else {
            "`blaze store --json` failed"
        };
        return Err(UnmanagedString::from_str_in(alloc, detail));
    }

    let tty_out = if format == OutputFormat::Tty {
        let tty_args = ["store", "-d", depth_s.as_str(), "--top", top_s.as_str(), "--by", by_s];
        run_sibling_blaze_capture(env, &tty_args, None, raw_alloc)
            .ok()
            .filter(|out| out.exit_code == 0 && !out.stdout.is_empty())
            .map(|out| out.stdout)
    } else {
        None
    };

    parse_store_usage_json_to_table(
        json_out.stdout.as_str(),
        tty_out.as_ref().map(AString::as_str),
        raw_alloc,
        alloc,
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
        alloc: Alloc<'a>,
        ignore: W,
    ) -> Option<OwnString<Alloc<'a>>> {
        let path = Path::new(rel_path).ok()?;
        read_buf.clear();
        match root.read_range_confined(cx, &path, 0, max_bytes.saturating_add(1), read_buf) {
            Ok(_) if read_buf.as_slice().len() <= max_bytes => core::str::from_utf8(read_buf.as_slice())
                .ok()
                .map(|text| OwnString::from_str_in(text, alloc)),
            Ok(_) => None,
            Err(err) => {
                bstd::error::ignored(err, ignore);
                None
            }
        }
    }

    fn string_array<'a>(
        table: Option<blaze_toml::Item<'_>>,
        key: &str,
        alloc: Alloc<'a>,
    ) -> AVec<'a, AString<'a>> {
        let mut out = OwnVec::new_in(alloc);
        let Some(arr) = table.and_then(|t| t.get(key)).and_then(|v| v.as_array()) else {
            return out;
        };
        for item in arr.iter() {
            if let Some(s) = item.as_str() {
                out.push(AString::from_str_in(s, alloc));
            }
        }
        out
    }

    pub fn discover_workspace_member_dirs(
        cx: &Cx,
        root: &Dir<ReadWrite>,
        root_toml: &str,
        alloc: Alloc<'static>,
    ) -> Result<AVec<'static, AString<'static>>, CliError> {
        let (has_workspace, raw_members, raw_excludes) =
            Document::with_parsed(root_toml, Limits::CARGO, alloc, |doc| {
                let ws = doc.root().get("workspace");
                (
                    ws.is_some(),
                    string_array(ws, "members", alloc),
                    string_array(ws, "exclude", alloc),
                )
            })
            .map_err(|_| CliError::Text { what: "cannot parse workspace `Cargo.toml`" })?;
        if !has_workspace {
            return Ok(OwnVec::new_in(alloc));
        }

        let mut exclude_pats: OwnVec<Pattern<'_, Alloc<'static>>, Alloc<'static>> =
            OwnVec::with_capacity_in(raw_excludes.len(), alloc);
        for raw in raw_excludes.iter() {
            if let Ok(pat) = Pattern::new_in(raw.as_str().trim_matches('/'), alloc) {
                exclude_pats.push(pat);
            }
        }

        let mut dirs = OwnVec::new_in(alloc);
        let is_excluded = |d: &str| exclude_pats.iter().any(|p| p.matches(d));

        for raw in raw_members.iter() {
            let clean = raw.as_str().trim_matches('/');
            if clean.is_empty() || clean == "." {
                continue;
            }
            if !clean.contains(['*', '?', '[']) {
                if dirs.len() < MAX_WORKSPACE_MEMBERS
                    && !dirs.iter().any(|d: &AString<'static>| d.as_str() == clean)
                {
                    dirs.push(AString::from_str_in(clean, alloc));
                }
                continue;
            }
            // Single-level glob expansion (e.g. `crates/*`).
            if let Some((parent, leaf_pat)) = clean.rsplit_once('/')
                && !parent.contains(['*', '?', '['])
                && let Ok(pat) = Pattern::new_in(leaf_pat, alloc)
                && let Ok(parent_path) = Path::new(parent)
                && let Ok(Some(entries)) = root.entries(cx, &parent_path)
            {
                for idx in 0..entries.len() {
                    if !matches!(entries.kind(idx), EntryKind::Dir) {
                        continue;
                    }
                    let name = entries.name(idx);
                    if !pat.matches(name) {
                        continue;
                    }
                    let full = blaze_own::format_in!(alloc, "{parent}/{name}");
                    if !is_excluded(full.as_str())
                        && dirs.len() < MAX_WORKSPACE_MEMBERS
                        && !dirs.iter().any(|d: &AString<'static>| d.as_str() == full.as_str())
                    {
                        dirs.push(full);
                    }
                }
            }
        }
        dirs.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        Ok(dirs)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::with_brand;

    use super::*;

    #[test]
    fn parses_store_usage_json_into_seven_column_repl_table() {
        let alloc = blaze_own::testing::heap().alloc();
        let json = r#"{"root":"~/.blaze","total_bytes":16384,"rows":[{"path":"~/.blaze","kind":"home","bytes":16384,"human":"16.0K","pct":100,"records":2,"reclaimable_bytes":3072},{"path":"store/CodeRecord","kind":"record","bytes":4096,"human":"4.0K","pct":25,"records":1,"reclaimable_bytes":0}]}"#;
        with_brand(|brand| {
            let b_alloc = BrandedAlloc::new(alloc, brand);
            let tbl = parse_store_usage_json_to_table(json, Some("└── ~/.blaze\n"), alloc, &b_alloc)
                .expect("valid JSON must parse into TableValue");
            assert_eq!(tbl.columns.len(), 7);
            assert_eq!(tbl.rows.len(), 2);
            let tab_s = tbl.render_in(OutputFormat::Tab, &b_alloc);
            assert!(!tab_s.as_str().contains('\x1b'));
            assert!(tab_s.as_str().contains("store/CodeRecord"));
            let tty_s = tbl.render_in(OutputFormat::Tty, &b_alloc);
            assert!(tty_s.as_str().contains("└── ~/.blaze"));
            tab_s.free(&b_alloc);
            tty_s.free(&b_alloc);
            tbl.free(&b_alloc);
        });
    }
}
