//! Runnable stdio MCP JSON-RPC 2.0 server binary for Blaze (`blaze-mcp`).
//!
//! Thin `#![forbid(unsafe_code)]` IO driver over two pure `#![no_std]` `#![blaze::sans_io]` cores:
//! - [`blaze_mcp::McpCore`]: JSON-RPC 2.0 framing, `initialize`, `ping`, `tools/list`, `tools/call`.
//! - [`blaze_repl::ReplSession`]: persistent multi-turn Rust/bstd REPL with layout-hashed slots,
//!   incremental per-turn cell modules, and transactional rollback on compile error or panic.
//!
//! Protocol guarantees:
//! - Only single-line JSON-RPC 2.0 replies are ever written to `stdout`, flushed after every reply.
//! - Input frames are strictly bounded to [`blaze_mcp::MAX_MESSAGE_BYTES`] (4 MiB).
//! - Every spawned `blaze` subprocess is bounded by a wall-clock deadline (`BLAZE_MCP_TIMEOUT_SECS`,
//!   default 120s) and output cap (2 MiB per stream).
//! - Ambient environment variables (`BLAZE_BIN`, `BLAZE_HOME`, `BLAZE_WORKSPACE`,
//!   `BLAZE_MCP_TIMEOUT_SECS`) are read once in `main` into [`DriverConfig`].

#![feature(allocator_api)]
#![forbid(unsafe_code)]

use std::alloc::Global;
use std::env;
use std::fs;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use blaze_api::{
    Request, Response, ResponseError, decode_response_json, encode_request_json,
};
use blaze_data::ToValue;
use blaze_mcp::{
    DEFAULT_SERVER_VERSION, MAX_MESSAGE_BYTES, McpCore, Step, encode_tool_result_in,
    format_eval_summary_in, format_rpc_summary_in, parse_blaze_diagnostics,
    resolve_blaze_home_dir,
};
use blaze_own::{
    Alloc, BrandedAlloc, Erased, LinearGuard, String as BlazeString, UnmanagedString,
    UnmanagedVec, Vec as BlazeVec, replace_linear, with_brand,
};
use blaze_repl::{
    EvalDiagnostic, EvalResponse, EvictReason, MetaCommand, RenderOpts, ReplEdition, ReplSession,
    Snippet, VarAccess, render_session_main_rs, split_repl_output, split_snippet_units,
};

const DEFAULT_TIMEOUT_SECS: u64 = 120;
const MAX_TIMEOUT_SECS: u64 = 600;
const MAX_CHILD_OUTPUT_BYTES: usize = 2 * 1024 * 1024;
const TURN_MARKER: &str = "__BLAZE_REPL_TURN_START_7F3A9C__";
const VALUE_MARKER: &str = "__BLAZE_REPL_VALUE_7F3A9C__:";

struct DriverConfig {
    blaze_bin: PathBuf,
    blaze_home_env: Option<String>,
    child_home: Option<PathBuf>,
    rpc_cwd: PathBuf,
    session_dir: PathBuf,
    timeout: Duration,
}

impl DriverConfig {
    fn from_process_env() -> Result<Self, String> {
        let blaze_bin = match env::var_os("BLAZE_BIN").filter(|v| !v.is_empty()) {
            Some(v) => PathBuf::from(v),
            None => env::current_exe()
                .ok()
                .and_then(|exe| exe.parent().map(|dir| dir.join("blaze")))
                .filter(|candidate| candidate.is_file())
                .unwrap_or_else(|| PathBuf::from("blaze")),
        };

        let blaze_home_env = env::var("BLAZE_HOME").ok().filter(|v| !v.is_empty());
        let child_home = blaze_home_env
            .as_deref()
            .map(|raw| PathBuf::from(resolve_blaze_home_dir(raw)));

        let rpc_cwd = match env::var_os("BLAZE_WORKSPACE").filter(|v| !v.is_empty()) {
            Some(v) => PathBuf::from(v),
            None => env::current_dir()
                .map_err(|err| format!("failed to determine current working directory: {err}"))?,
        };

        let timeout_secs = match env::var("BLAZE_MCP_TIMEOUT_SECS") {
            Ok(raw) if !raw.trim().is_empty() => raw
                .trim()
                .parse::<u64>()
                .map_err(|_| format!("invalid BLAZE_MCP_TIMEOUT_SECS `{raw}`: expected integer"))?
                .clamp(1, MAX_TIMEOUT_SECS),
            _ => DEFAULT_TIMEOUT_SECS,
        };

        let pid = std::process::id();
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let sessions_base = match &child_home {
            Some(home) => home.join(".blaze").join("mcp-sessions"),
            None => env::temp_dir().join("blaze-mcp-sessions"),
        };
        let session_dir = sessions_base.join(format!("s-{pid}-{stamp}"));

        Ok(Self {
            blaze_bin,
            blaze_home_env,
            child_home,
            rpc_cwd,
            session_dir,
            timeout: Duration::from_secs(timeout_secs),
        })
    }

    fn apply_env(&self, cmd: &mut Command) {
        if let Some(ref home) = self.child_home {
            cmd.env("HOME", home);
        }
        if let Some(ref bh) = self.blaze_home_env {
            cmd.env("BLAZE_HOME", bh);
        }
    }
}

struct SessionDirGuard {
    dir: PathBuf,
}

impl Drop for SessionDirGuard {
    fn drop(&mut self) {
        if self.dir.exists() {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }
}

#[derive(Clone)]
struct CommittedCell {
    turn: u64,
    bound_var: Option<String>,
    used_vars: Vec<String>,
    pure_binding: bool,
}

struct CachedFiles {
    cargo_toml: String,
    defs_rs: String,
    state_rt_rs: String,
}

impl CachedFiles {
    fn new() -> Self {
        Self { cargo_toml: String::new(), defs_rs: String::new(), state_rt_rs: String::new() }
    }

    fn clear(&mut self) {
        self.cargo_toml.clear();
        self.defs_rs.clear();
        self.state_rt_rs.clear();
    }
}

struct ChildOutput {
    exit_code: i32,
    stdout: String,
    stderr: String,
    timed_out: bool,
}

fn run_command_bounded(
    cmd: &mut Command,
    scratch_dir: &Path,
    timeout: Duration,
    label: &str,
) -> Result<ChildOutput, String> {
    let _ = fs::create_dir_all(scratch_dir);
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let out_path = scratch_dir.join(format!(".mcp_out_{stamp}.tmp"));
    let err_path = scratch_dir.join(format!(".mcp_err_{stamp}.tmp"));

    let out_file = fs::File::create(&out_path)
        .map_err(|err| format!("failed creating stdout capture file `{}`: {err}", out_path.display()))?;
    let err_file = fs::File::create(&err_path)
        .map_err(|err| format!("failed creating stderr capture file `{}`: {err}", err_path.display()))?;

    // Redirect stdout/stderr to regular files instead of pipes so background helpers spawned by
    // `blaze` (such as `blaze journal-helper`) cannot hold pipe write ends open past child exit.
    cmd.stdin(Stdio::null())
        .stdout(Stdio::from(out_file))
        .stderr(Stdio::from(err_file));
    let mut child = cmd.spawn().map_err(|err| {
        let _ = fs::remove_file(&out_path);
        let _ = fs::remove_file(&err_path);
        format!("failed to spawn `{label}`: {err}")
    })?;

    let started = Instant::now();
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if started.elapsed() >= timeout {
                    timed_out = true;
                    let _ = child.kill();
                    break child
                        .wait()
                        .map_err(|err| format!("failed waiting after killing `{label}`: {err}"))?;
                }
                thread::sleep(Duration::from_millis(5));
            }
            Err(err) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = fs::remove_file(&out_path);
                let _ = fs::remove_file(&err_path);
                return Err(format!("failed polling `{label}`: {err}"));
            }
        }
    };

    let stdout_bytes = fs::File::open(&out_path)
        .map(|f| read_bounded_stream(f, MAX_CHILD_OUTPUT_BYTES))
        .unwrap_or_default();
    let stderr_bytes = fs::File::open(&err_path)
        .map(|f| read_bounded_stream(f, MAX_CHILD_OUTPUT_BYTES))
        .unwrap_or_default();
    let _ = fs::remove_file(&out_path);
    let _ = fs::remove_file(&err_path);

    let stdout = String::from_utf8_lossy(&stdout_bytes).into_owned();
    let stderr = String::from_utf8_lossy(&stderr_bytes).into_owned();
    let exit_code = status.code().unwrap_or(if timed_out { 124 } else { 1 });

    Ok(ChildOutput { exit_code, stdout, stderr, timed_out })
}

fn read_bounded_stream<R: Read>(mut reader: R, cap: usize) -> Vec<u8> {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 8192];
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                if buf.len() < cap {
                    let take = n.min(cap - buf.len());
                    buf.extend_from_slice(&chunk[..take]);
                }
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    buf
}

fn write_if_changed(path: &Path, content: &str, cache: &mut String) -> io::Result<()> {
    if cache.as_str() == content && path.is_file() {
        return Ok(());
    }
    fs::write(path, content)?;
    cache.clear();
    cache.push_str(content);
    Ok(())
}

fn remove_all_cell_files(src_dir: &Path) {
    let Ok(entries) = fs::read_dir(src_dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if name_str.starts_with("cell_") && name_str.ends_with(".rs") {
            let _ = fs::remove_file(entry.path());
        }
    }
}

struct LiveReplDriver<'id> {
    session: ReplSession<'id>,
    committed_cells: Vec<CommittedCell>,
    cached_files: CachedFiles,
    dir_initialized: bool,
}

impl<'id> LiveReplDriver<'id> {
    fn new() -> Self {
        // Default to Rust 2024 so standalone MCP sessions compile cleanly anywhere without
        // requiring an ambient `bstd` path; callers can switch via `edition: "blaze-2026.11"`.
        Self {
            session: ReplSession::new(ReplEdition::Rust2024),
            committed_cells: Vec::new(),
            cached_files: CachedFiles::new(),
            dir_initialized: false,
        }
    }

    fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.session.free(alloc);
    }

    fn reset_state(&mut self, cfg: &DriverConfig, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        let evicted = self.session.reset(alloc);
        evicted.free_elements_with(alloc);
        self.committed_cells.clear();
        self.cached_files.clear();
        if self.dir_initialized {
            remove_all_cell_files(&cfg.session_dir.join("src"));
        }
    }

    fn ensure_workspace(&mut self, cfg: &DriverConfig) -> Result<PathBuf, String> {
        let src_dir = cfg.session_dir.join("src");
        if !self.dir_initialized {
            fs::create_dir_all(&src_dir).map_err(|err| {
                format!("failed to create REPL session dir `{}`: {err}", src_dir.display())
            })?;
            self.dir_initialized = true;
        }
        Ok(src_dir)
    }

    fn eval(
        &mut self,
        code: &str,
        reset: bool,
        edition: Option<ReplEdition>,
        cfg: &DriverConfig,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> EvalResponse<'id> {
        let started = Instant::now();

        if reset {
            self.reset_state(cfg, alloc);
        }
        if let Some(ed) = edition {
            self.session.set_edition(ed);
        }

        let units = split_snippet_units(code, alloc);
        if units.is_empty() {
            units.free_elements_with(alloc);
            return EvalResponse::ok(
                self.session.turn(),
                None,
                UnmanagedString::new(),
                UnmanagedString::new(),
                elapsed_ms(started),
            );
        }

        // Fast-path meta-commands (`:help`, `:reset`, `:items`, `:bindings`, `:edition`, `:quit`).
        if units.len() == 1 && units[0].as_str().starts_with(':') && !units[0].as_str().starts_with("::") {
            let cmd_text = units[0].clone_in(alloc);
            units.free_elements_with(alloc);
            let resp = self.eval_meta_command(cmd_text.as_str(), cfg, started, alloc);
            cmd_text.free(alloc);
            return resp;
        }

        let src_dir = match self.ensure_workspace(cfg) {
            Ok(d) => d,
            Err(msg) => {
                units.free_elements_with(alloc);
                return error_eval_response(self.session.turn(), &msg, "", "", elapsed_ms(started), alloc);
            }
        };

        // Transactionally clone session & committed cell list so compile/panic failures roll back cleanly.
        let mut candidate = self.session.clone_in(alloc);
        let mut cand_committed = self.committed_cells.clone();
        let mut active_turns: Vec<u64> = Vec::new();
        let mut written_cell_files: Vec<(u64, PathBuf, bool)> = Vec::new();
        let mut last_cargo_toml: Option<String> = None;
        let mut last_defs_rs: Option<String> = None;
        let mut last_state_rt_rs: Option<String> = None;

        for unit in units.iter() {
            let staged = match candidate.stage(unit.as_str(), RenderOpts::default(), alloc) {
                Ok(s) => s,
                Err(err) => {
                    let msg = format!("{err}");
                    err.free(alloc);
                    candidate.free(alloc);
                    units.free_elements_with(alloc);
                    cleanup_written_cells(&written_cell_files);
                    return error_eval_response(
                        self.session.turn(),
                        &msg,
                        "",
                        "",
                        elapsed_ms(started),
                        alloc,
                    );
                }
            };

            let is_binding = matches!(staged.snippet, Snippet::Binding { .. });
            let is_stmts = matches!(staged.snippet, Snippet::Stmts { .. });
            let mutates_any = staged
                .var_uses
                .iter()
                .any(|u| matches!(u.access, VarAccess::BorrowMut | VarAccess::Move));
            let is_stateful = is_binding || is_stmts || mutates_any;
            let bound_var = staged.new_binding.as_ref().map(|b| b.name.as_str().to_owned());
            let used_vars: Vec<String> =
                staged.var_uses.iter().map(|u| u.name.as_str().to_owned()).collect();

            if let Some(ref rc) = staged.rendered {
                let turn = rc.turn;
                let cell_path = src_dir.join(format!("cell_{turn}.rs"));
                if let Err(err) = fs::write(&cell_path, rc.cell_rs.as_str()) {
                    staged.free(alloc);
                    candidate.free(alloc);
                    units.free_elements_with(alloc);
                    cleanup_written_cells(&written_cell_files);
                    let msg = format!("failed writing `{}`: {err}", cell_path.display());
                    return error_eval_response(
                        self.session.turn(),
                        &msg,
                        "",
                        "",
                        elapsed_ms(started),
                        alloc,
                    );
                }
                written_cell_files.push((turn, cell_path, is_stateful));
                active_turns.push(turn);
                last_cargo_toml = Some(rc.cargo_toml.as_str().to_owned());
                last_defs_rs = Some(rc.defs_rs.as_str().to_owned());
                last_state_rt_rs = Some(rc.state_rt_rs.as_str().to_owned());
            }

            let outcome = candidate.commit(staged, alloc);
            for ev in outcome.evicted_slots.iter() {
                if ev.reason == EvictReason::StaleType {
                    let evicted_name = ev.name.as_str();
                    cand_committed.retain(|c| {
                        c.bound_var.as_deref() != Some(evicted_name)
                            && !c.used_vars.iter().any(|u| u.as_str() == evicted_name)
                    });
                }
            }
            if is_stateful {
                let Some(&turn) = active_turns.last() else {
                    outcome.free(alloc);
                    continue;
                };
                let pure_binding = is_binding && !mutates_any;
                if pure_binding {
                    if let Some(ref bv) = bound_var {
                        cand_committed.retain(|c| {
                            !(c.pure_binding && c.bound_var.as_deref() == Some(bv.as_str()))
                        });
                    }
                }
                cand_committed.push(CommittedCell { turn, bound_var, used_vars, pure_binding });
            }
            outcome.free(alloc);
        }
        units.free_elements_with(alloc);

        // Only replay previously committed cells that remain live in `cand_committed`.
        let replay_turns: Vec<u64> = self
            .committed_cells
            .iter()
            .filter(|old| cand_committed.iter().any(|c| c.turn == old.turn))
            .map(|c| c.turn)
            .collect();

        if let Some(ref toml) = last_cargo_toml {
            if let Err(err) =
                write_if_changed(&cfg.session_dir.join("Cargo.toml"), toml, &mut self.cached_files.cargo_toml)
            {
                candidate.free(alloc);
                cleanup_written_cells(&written_cell_files);
                let msg = format!("failed writing Cargo.toml: {err}");
                return error_eval_response(self.session.turn(), &msg, "", "", elapsed_ms(started), alloc);
            }
        }
        if let Some(ref rt) = last_state_rt_rs {
            if let Err(err) =
                write_if_changed(&src_dir.join("state_rt.rs"), rt, &mut self.cached_files.state_rt_rs)
            {
                candidate.free(alloc);
                cleanup_written_cells(&written_cell_files);
                let msg = format!("failed writing src/state_rt.rs: {err}");
                return error_eval_response(self.session.turn(), &msg, "", "", elapsed_ms(started), alloc);
            }
        }
        let defs_changed = match last_defs_rs {
            Some(ref defs) => {
                let changed = self.cached_files.defs_rs.as_str() != defs.as_str();
                if let Err(err) =
                    write_if_changed(&src_dir.join("defs.rs"), defs, &mut self.cached_files.defs_rs)
                {
                    candidate.free(alloc);
                    cleanup_written_cells(&written_cell_files);
                    let msg = format!("failed writing src/defs.rs: {err}");
                    return error_eval_response(
                        self.session.turn(),
                        &msg,
                        "",
                        "",
                        elapsed_ms(started),
                        alloc,
                    );
                }
                changed
            }
            None => false,
        };

        let main_rs =
            render_session_main_rs(&replay_turns, &active_turns, TURN_MARKER, VALUE_MARKER, alloc);
        if let Err(err) = fs::write(src_dir.join("main.rs"), main_rs.as_str()) {
            main_rs.free(alloc);
            candidate.free(alloc);
            cleanup_written_cells(&written_cell_files);
            let msg = format!("failed writing src/main.rs: {err}");
            return error_eval_response(self.session.turn(), &msg, "", "", elapsed_ms(started), alloc);
        }
        main_rs.free(alloc);

        // Compile & execute incrementally via `blaze run --quiet`.
        let mut cmd = Command::new(&cfg.blaze_bin);
        cmd.arg("run").arg("--quiet").current_dir(&cfg.session_dir);
        cfg.apply_env(&mut cmd);

        let run_out = match run_command_bounded(&mut cmd, &cfg.session_dir, cfg.timeout, "blaze run") {
            Ok(out) => out,
            Err(msg) => {
                candidate.free(alloc);
                cleanup_written_cells(&written_cell_files);
                if defs_changed {
                    self.cached_files.defs_rs.clear();
                }
                return error_eval_response(self.session.turn(), &msg, "", "", elapsed_ms(started), alloc);
            }
        };

        let wall_ms = elapsed_ms(started);

        if run_out.timed_out {
            candidate.free(alloc);
            cleanup_written_cells(&written_cell_files);
            if defs_changed {
                self.cached_files.defs_rs.clear();
            }
            let (clean_stdout, _) = split_repl_output(&run_out.stdout, TURN_MARKER, VALUE_MARKER);
            let msg = format!(
                "blaze_eval timed out after {}s; session state rolled back",
                cfg.timeout.as_secs()
            );
            return error_eval_response(
                self.session.turn(),
                &msg,
                clean_stdout,
                &run_out.stderr,
                wall_ms,
                alloc,
            );
        }

        if run_out.exit_code != 0 {
            // Transactional rollback: discard candidate, remove new cell files, preserve committed session.
            candidate.free(alloc);
            cleanup_written_cells(&written_cell_files);
            if defs_changed {
                self.cached_files.defs_rs.clear();
            }
            let (clean_stdout, _) = split_repl_output(&run_out.stdout, TURN_MARKER, VALUE_MARKER);
            let mut diags = parse_blaze_diagnostics(&run_out.stderr, alloc);
            if diags.is_empty() && !clean_stdout.is_empty() {
                let extra = parse_blaze_diagnostics(clean_stdout, alloc);
                diags.free_elements_with(alloc);
                diags = extra;
            }
            if diags.is_empty() {
                let fallback_msg = if run_out.exit_code == 101 {
                    "REPL cell panicked at runtime (exit 101); session state rolled back".to_owned()
                } else {
                    let detail = run_out.stderr.trim();
                    if detail.is_empty() {
                        format!("blaze run exited with code {}; session state rolled back", run_out.exit_code)
                    } else {
                        detail.to_owned()
                    }
                };
                diags.push(
                    alloc,
                    EvalDiagnostic {
                        severity: blaze_api::DiagnosticSeverity::Error,
                        code: None,
                        message: UnmanagedString::from_str_in(alloc, &fallback_msg),
                        file: None,
                        line: None,
                        column: None,
                    },
                );
            }
            return EvalResponse {
                ok: false,
                turn: self.session.turn(),
                value: None,
                stdout: UnmanagedString::from_str_in(alloc, clean_stdout),
                stderr: UnmanagedString::from_str_in(alloc, &run_out.stderr),
                diagnostics: diags,
                wall_ms,
            };
        }

        // Commit transaction! Remove any non-stateful cell files and evicted stale cell files.
        for (_, path, is_stateful) in &written_cell_files {
            if !*is_stateful {
                let _ = fs::remove_file(path);
            }
        }
        for old in &self.committed_cells {
            if !cand_committed.iter().any(|c| c.turn == old.turn) {
                let _ = fs::remove_file(src_dir.join(format!("cell_{}.rs", old.turn)));
            }
        }

        let old_session = replace_linear(&mut self.session, candidate);
        old_session.free(alloc);
        self.committed_cells = cand_committed;

        let (turn_stdout, value_opt) =
            split_repl_output(&run_out.stdout, TURN_MARKER, VALUE_MARKER);

        EvalResponse::ok(
            self.session.turn(),
            value_opt.map(|v| UnmanagedString::from_str_in(alloc, v)),
            UnmanagedString::from_str_in(alloc, turn_stdout),
            UnmanagedString::from_str_in(alloc, &run_out.stderr),
            wall_ms,
        )
    }

    fn eval_meta_command(
        &mut self,
        cmd_text: &str,
        cfg: &DriverConfig,
        started: Instant,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> EvalResponse<'id> {
        let staged = match self.session.stage(cmd_text, RenderOpts::default(), alloc) {
            Ok(s) => s,
            Err(err) => {
                let msg = format!("{err}");
                err.free(alloc);
                return error_eval_response(self.session.turn(), &msg, "", "", elapsed_ms(started), alloc);
            }
        };

        let reply_text = match &staged.snippet {
            Snippet::Meta(MetaCommand::Help) => {
                "REPL meta-commands: :help, :reset, :items, :bindings, :edition <blaze-2026.11|2024>, :quit".to_owned()
            }
            Snippet::Meta(MetaCommand::Reset) => {
                self.committed_cells.clear();
                self.cached_files.clear();
                if self.dir_initialized {
                    remove_all_cell_files(&cfg.session_dir.join("src"));
                }
                "session reset".to_owned()
            }
            Snippet::Meta(MetaCommand::Items) => {
                if self.session.items().is_empty() {
                    "(no persistent items)".to_owned()
                } else {
                    let mut buf = String::new();
                    for (i, it) in self.session.items().iter().enumerate() {
                        if i > 0 {
                            buf.push('\n');
                        }
                        buf.push_str(it.key.kind.as_str());
                        buf.push(' ');
                        buf.push_str(it.key.name.as_str());
                    }
                    buf
                }
            }
            Snippet::Meta(MetaCommand::Bindings) => {
                if self.session.vars().is_empty() {
                    "(no persistent bindings)".to_owned()
                } else {
                    let mut buf = String::new();
                    for (i, v) in self.session.vars().iter().enumerate() {
                        if i > 0 {
                            buf.push('\n');
                        }
                        if v.mutable {
                            buf.push_str("mut ");
                        }
                        buf.push_str(v.name.as_str());
                        buf.push_str(": ");
                        buf.push_str(v.ty_text.as_str());
                    }
                    buf
                }
            }
            Snippet::Meta(MetaCommand::Edition(ed)) => {
                format!("edition set to {}", ed.as_str())
            }
            Snippet::Meta(MetaCommand::Quit) => "quit acknowledged".to_owned(),
            _ => String::new(),
        };

        let outcome = self.session.commit(staged, alloc);
        outcome.free(alloc);

        EvalResponse::ok(
            self.session.turn(),
            Some(UnmanagedString::from_str_in(alloc, &reply_text)),
            UnmanagedString::new(),
            UnmanagedString::new(),
            elapsed_ms(started),
        )
    }
}

fn cleanup_written_cells(written: &[(u64, PathBuf, bool)]) {
    for (_, path, _) in written {
        let _ = fs::remove_file(path);
    }
}

fn elapsed_ms(started: Instant) -> u64 {
    u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX)
}

fn error_eval_response<'id>(
    turn: u64,
    message: &str,
    stdout: &str,
    stderr: &str,
    wall_ms: u64,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> EvalResponse<'id> {
    let mut diagnostics = UnmanagedVec::with_capacity_in(alloc, 1);
    diagnostics.push(
        alloc,
        EvalDiagnostic {
            severity: blaze_api::DiagnosticSeverity::Error,
            code: None,
            message: UnmanagedString::from_str_in(alloc, message),
            file: None,
            line: None,
            column: None,
        },
    );
    EvalResponse {
        ok: false,
        turn,
        value: None,
        stdout: UnmanagedString::from_str_in(alloc, stdout),
        stderr: UnmanagedString::from_str_in(alloc, stderr),
        diagnostics,
        wall_ms,
    }
}

fn execute_rpc<'a>(
    request: &Request<Alloc<'a>>,
    cfg: &DriverConfig,
    alloc: Alloc<'a>,
) -> Response<Alloc<'a>> {
    let req_json = encode_request_json(request, alloc);
    let mut cmd = Command::new(&cfg.blaze_bin);
    cmd.arg("rpc").arg(req_json.as_str()).current_dir(&cfg.rpc_cwd);
    cfg.apply_env(&mut cmd);

    let out = match run_command_bounded(&mut cmd, &cfg.session_dir, cfg.timeout, "blaze rpc") {
        Ok(o) => o,
        Err(msg) => {
            return Response::Err {
                error: ResponseError {
                    code: BlazeString::from_str_in("rpc_spawn_failed", alloc),
                    message: BlazeString::from_str_in(&msg, alloc),
                    path: None,
                },
                diagnostics: BlazeVec::new_in(alloc),
            };
        }
    };

    if out.timed_out {
        let msg = format!("blaze rpc timed out after {}s", cfg.timeout.as_secs());
        return Response::Err {
            error: ResponseError {
                code: BlazeString::from_str_in("rpc_timeout", alloc),
                message: BlazeString::from_str_in(&msg, alloc),
                path: None,
            },
            diagnostics: BlazeVec::new_in(alloc),
        };
    }

    // `blaze rpc` writes its single-line canonical JSON Response to stdout (possibly after a banner line).
    for line in out.stdout.lines().rev() {
        let trimmed = line.trim();
        if trimmed.starts_with('{') {
            if let Ok(resp) = decode_response_json(trimmed, alloc) {
                return resp;
            }
        }
    }

    let detail = if !out.stderr.trim().is_empty() {
        out.stderr.trim().to_owned()
    } else if !out.stdout.trim().is_empty() {
        out.stdout.trim().to_owned()
    } else {
        format!("blaze rpc exited with code {} and produced no Response JSON", out.exit_code)
    };
    Response::Err {
        error: ResponseError {
            code: BlazeString::from_str_in("rpc_exec_failed", alloc),
            message: BlazeString::from_str_in(&detail, alloc),
            path: None,
        },
        diagnostics: BlazeVec::new_in(alloc),
    }
}

/// Read one newline-delimited frame from `reader` bounded to `MAX_MESSAGE_BYTES + 1`.
/// Returns `Ok(false)` on clean EOF.
fn read_bounded_line<R: BufRead>(reader: &mut R, out: &mut Vec<u8>) -> io::Result<bool> {
    out.clear();
    let max_keep = MAX_MESSAGE_BYTES + 1;
    let mut saw_any = false;
    loop {
        let available = match reader.fill_buf() {
            Ok(b) => b,
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(err),
        };
        if available.is_empty() {
            return Ok(saw_any);
        }
        saw_any = true;
        if let Some(nl_pos) = available.iter().position(|&b| b == b'\n') {
            let chunk = &available[..=nl_pos];
            if out.len() < max_keep {
                let take = chunk.len().min(max_keep - out.len());
                out.extend_from_slice(&chunk[..take]);
            }
            reader.consume(nl_pos + 1);
            return Ok(true);
        }
        let len = available.len();
        if out.len() < max_keep {
            let take = len.min(max_keep - out.len());
            out.extend_from_slice(&available[..take]);
        }
        reader.consume(len);
    }
}

fn write_reply(stdout: &mut io::StdoutLock<'_>, line: &str) -> io::Result<()> {
    stdout.write_all(line.as_bytes())?;
    stdout.write_all(b"\n")?;
    stdout.flush()
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if let Some(arg) = args.get(1) {
        match arg.as_str() {
            "-h" | "--help" => {
                println!(
                    "blaze-mcp {DEFAULT_SERVER_VERSION} — stdio MCP JSON-RPC 2.0 server (`blaze_eval` + `blaze_rpc`)\n\n\
                     USAGE:\n\
                     \x20 blaze-mcp\n\n\
                     ENVIRONMENT:\n\
                     \x20 BLAZE_BIN               Path to `blaze` binary (default: sibling `blaze` or PATH)\n\
                     \x20 BLAZE_HOME              Isolated Blaze home directory for store/cache\n\
                     \x20 BLAZE_WORKSPACE         Working directory for `blaze_rpc` (default: cwd)\n\
                     \x20 BLAZE_MCP_TIMEOUT_SECS  Per-command timeout in seconds (default: {DEFAULT_TIMEOUT_SECS}, max: {MAX_TIMEOUT_SECS})"
                );
                return ExitCode::SUCCESS;
            }
            "-V" | "--version" => {
                println!("blaze-mcp {DEFAULT_SERVER_VERSION}");
                return ExitCode::SUCCESS;
            }
            other => {
                eprintln!("blaze-mcp: unexpected argument `{other}` (run `blaze-mcp --help`)");
                return ExitCode::from(2);
            }
        }
    }

    let cfg = match DriverConfig::from_process_env() {
        Ok(c) => c,
        Err(err) => {
            eprintln!("blaze-mcp: configuration error: {err}");
            return ExitCode::FAILURE;
        }
    };
    let _dir_guard = SessionDirGuard { dir: cfg.session_dir.clone() };

    let erased = Erased::new(Global);
    let raw_alloc = erased.handle();

    let exit = with_brand(|brand| {
        let alloc = BrandedAlloc::new(raw_alloc, brand);
        let mut core = McpCore::new();
        let mut repl = LinearGuard::new(LiveReplDriver::new(), |r| r.free(&alloc));

        let stdin = io::stdin();
        let mut reader = BufReader::new(stdin.lock());
        let stdout = io::stdout();
        let mut stdout_lock = stdout.lock();
        let mut line_buf: Vec<u8> = Vec::with_capacity(4096);

        loop {
            match read_bounded_line(&mut reader, &mut line_buf) {
                Ok(false) => break ExitCode::SUCCESS,
                Ok(true) => {}
                Err(err) => {
                    eprintln!("blaze-mcp: stdin read error: {err}");
                    break ExitCode::FAILURE;
                }
            }

            if line_buf.iter().all(u8::is_ascii_whitespace) {
                continue;
            }

            match core.step(&line_buf, &alloc) {
                no @ Step::NoReply => no.free(&alloc),
                Step::Reply(reply) => {
                    let res = write_reply(&mut stdout_lock, reply.as_str());
                    reply.free(&alloc);
                    if let Err(err) = res {
                        eprintln!("blaze-mcp: stdout write error: {err}");
                        break ExitCode::FAILURE;
                    }
                }
                Step::CallEval { id, code, reset, edition } => {
                    let eval_resp = repl.eval(code.as_str(), reset, edition, &cfg, &alloc);
                    let is_error = !eval_resp.ok;
                    let summary = format_eval_summary_in(&eval_resp, &alloc);
                    let structured = eval_resp.to_value(raw_alloc);
                    let reply =
                        encode_tool_result_in(&id, summary.as_str(), &structured, is_error, &alloc);
                    let res = write_reply(&mut stdout_lock, reply.as_str());
                    reply.free(&alloc);
                    summary.free(&alloc);
                    eval_resp.free(&alloc);
                    code.free(&alloc);
                    id.free(&alloc);
                    if let Err(err) = res {
                        eprintln!("blaze-mcp: stdout write error: {err}");
                        break ExitCode::FAILURE;
                    }
                }
                Step::CallRpc { id, request } => {
                    let rpc_resp = execute_rpc(&request, &cfg, raw_alloc);
                    let is_error = match &rpc_resp {
                        Response::Err { .. } => true,
                        Response::Ok { exit_code, .. } => *exit_code != 0,
                    };
                    let summary = format_rpc_summary_in(&rpc_resp, &alloc);
                    let structured = rpc_resp.to_value(raw_alloc);
                    let reply =
                        encode_tool_result_in(&id, summary.as_str(), &structured, is_error, &alloc);
                    let res = write_reply(&mut stdout_lock, reply.as_str());
                    reply.free(&alloc);
                    summary.free(&alloc);
                    id.free(&alloc);
                    drop(request);
                    if let Err(err) = res {
                        eprintln!("blaze-mcp: stdout write error: {err}");
                        break ExitCode::FAILURE;
                    }
                }
            }
        }
    });

    exit
}
