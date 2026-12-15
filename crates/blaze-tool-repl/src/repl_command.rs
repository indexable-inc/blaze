//! Primary typed Blaze REPL & stateful `blaze eval --session <name>` driver (`repl_command.rs`).
//!
//! Architecture (Rules 30, 42, 51, 70):
//! - **One unified core** shared by interactive `blaze repl`, one-shot `blaze repl -e` /
//!   `blaze eval`, stateful `--session <name>` workers, and `blaze mcp` (`blaze_eval`).
//! - **File-backed first (`.blzrepl`, Rule 51)**:
//!   - Named sessions persist versioned `BLZREPL1` snapshots to
//!     `~/.blaze/repl/<ws-hash>-<name>.blzrepl` inside a private `0700` directory with `0600`
//!     owner-only permissions (pure values + relocatable closures + workspace fingerprint;
//!     ephemeral OS/runtime handles are explicitly typed non-persistent and skipped cleanly).
//!   - An optional warm-process background daemon (`blaze repl --serve-session <name>`) listens
//!     on `~/.blaze/repl/<ws-hash>-<name>.sock` (`0600` in `0700` dir) with a 30-minute idle
//!     auto-exit timeout (`SESSION_IDLE_TIMEOUT_SECS`). If the daemon idles out or the machine
//!     restarts, the next `blaze eval --session <name>` seamlessly reloads `.blzrepl` with zero
//!     lost state!
//! - **Dual front ends over ONE typed core**:
//!   - Non-TTY `blaze repl` / `blaze eval` / `blaze_eval` MCP output token-efficient **`blaze-tab`**
//!     directly (zero ANSI, zero verbose repeated-key JSON).
//!   - Interactive TTY `blaze repl` renders a clean aligned human table over the exact same rows.

use core::time::Duration;

use blaze_api::{BuildSpec, CheckSpec, DiagnosticSeverity, TestSpec};
use blaze_own::cap::{CompactString, CompactVec, String};
use blaze_own::{Alloc, DropWith, Heap, LinearGuard};
use blaze_tool_rt::guarded::{Scratch, guard};
use bstd::cap::Set;
use blaze_repl::{
    AbPairObs, AbRequest, ActionExecution, CellValue, CrateRecord, EvalDiagnostic, EvalResponse,
    KpiLedger, MAX_SESSION_FRAME_BYTES, OutputFormat, PipelineEnv, PipelineHost,
    REPL_SESSION_FOLDER, ReplEdition, RunTelemetry, SESSION_IDLE_TIMEOUT_SECS, SessionReply,
    SessionRequest, StoreUsageQuery, TableValue, WorkspaceCatalog, decode_session_reply,
    decode_session_request, decode_session_snapshot_json, encode_eval_response_json,
    encode_session_reply, encode_session_request, encode_session_snapshot_json, eval_pipeline,
    interleaved_schedule_in, parse_cargo_toml_crate_record, parse_workspace_edition,
    session_snapshot_rel, session_socket_rel, validate_session_name, workspace_hash_hex,
};
use bstd::Cx;
use bstd::Stopped;
use bstd::args::Args;
use bstd::clock::Clock;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, EntryKind, Fs, FsKind, ReadWrite, Unsynced};
use bstd::host::Host;
use bstd::local::{Local, SOCKET_PATH_MOST};
use bstd::mem::{Bytes, Frame};
use bstd::net::{Conn, NetKind};
use bstd::out::Out;
use bstd::path::Path;
use bstd::rng::Rng;

use crate::Phases;
use crate::CliError;
use crate::host::pkg_selector::{
    MAX_MANIFEST_BYTES, MAX_WORKSPACE_MEMBERS, discover_workspace_member_dirs, read_utf8_bounded,
};
use crate::repl_driver::ReplDriver;

const CONNECT_TIMEOUT: Duration = Duration::from_millis(60);
const RPC_TIMEOUT: Duration = Duration::from_secs(300);
const PING_TIMEOUT: Duration = Duration::from_millis(150);
const WORKER_ACCEPT_TICK: Duration = Duration::from_secs(1);
const WORKER_START_POLL_STEPS: usize = 30;
const WORKER_START_POLL_DELAY: Duration = Duration::from_millis(50);

#[derive(Clone, Copy)]
enum Ignore {
    ManifestScan,
    TelemetryRead,
    CleanupSocket,
    FinishConn,
    SaidInSessionReply,
    WorkerConnRead,
    SaveOnClose,
    SecondaryOutputError,
    SpawnWorkerEnv,
    ProbeSession,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::ManifestScan => "repl-manifest-scan: absent or unreadable member manifest",
            Ignore::TelemetryRead => "repl-telemetry-read: absent or unreadable optional profile/KPI ledger file",
            Ignore::CleanupSocket => "repl-cleanup-socket: best-effort removal of stale or closed session socket",
            Ignore::FinishConn => "repl-finish-conn: best-effort socket hang-up after frame exchange",
            Ignore::SaidInSessionReply => "repl-said-in-session-reply: snapshot error formatted into structured SessionReply::Error",
            Ignore::WorkerConnRead => "repl-worker-conn-read: client connection closed or errored while reading session request frame",
            Ignore::SaveOnClose => "repl-save-on-close: best-effort snapshot save while shutting down session worker",
            Ignore::SecondaryOutputError => "repl-secondary-output-error: secondary output write error dropped while propagating primary snapshot save error",
            Ignore::SpawnWorkerEnv => "repl-spawn-worker-env: HOME unavailable when spawning optional background session worker",
            Ignore::ProbeSession => "repl-probe-session: best-effort ping failed while listing workspace sessions",
        }
    }
}

// ---------------------------------------------------------------------------
// Workspace catalog loader (shared by `blaze repl`, `blaze eval`, and `blaze mcp`)
// ---------------------------------------------------------------------------

/// Load the workspace crate catalog (name, path, edition, is_proc_macro, has_bin, has_lib, deps)
/// from `Cargo.toml` and all member manifests under `root`.
pub fn load_workspace_catalog(
    cx: &Cx,
    root: &Dir<ReadWrite>,
) -> Result<WorkspaceCatalog, CliError> using alloc: Alloc<'_> {
    let mut read_buf = Bytes::new_in(cx.frame(), "repl workspace catalog read");
    let Some(root_toml) = read_utf8_bounded(
        cx,
        root,
        "Cargo.toml",
        MAX_MANIFEST_BYTES,
        &mut read_buf,
        Ignore::ManifestScan,
    ) else {
        return Ok(WorkspaceCatalog::empty());
    };

    let ws_edition = parse_workspace_edition(root_toml.0.as_str());
    let member_dirs = LinearGuard::new(
        discover_workspace_member_dirs(cx, root, root_toml.0.as_str())?,
        |dirs| dirs.drop_with_alloc_elems(alloc),
    );
    let mut records: CompactVec<CrateRecord> = CompactVec::new();

    let (root_has_lib, root_has_bin) = probe_crate_targets(cx, root, "");
    if let Some(rec) = parse_cargo_toml_crate_record(
        "",
        root_toml.0.as_str(),
        ws_edition,
        root_has_lib,
        root_has_bin,
    ) {
        records.push(rec);
    }

    let mut total_bytes = 0usize;
    let max_total = MAX_MANIFEST_BYTES.saturating_mul(MAX_WORKSPACE_MEMBERS);
    for dir_name in member_dirs.as_slice() {
        let mp = bstd::mem::format_in!(cx.frame(), "{}/Cargo.toml", dir_name.as_str());
        if let Some(toml) = read_utf8_bounded(
            cx,
            root,
            mp.as_str(),
            MAX_MANIFEST_BYTES,
            &mut read_buf,
            Ignore::ManifestScan,
        ) {
            total_bytes = total_bytes.saturating_add(toml.0.len());
            if total_bytes > max_total {
                break;
            }
            let (has_lib, has_bin) = probe_crate_targets(cx, root, dir_name.as_str());
            if let Some(rec) = parse_cargo_toml_crate_record(
                dir_name.as_str(),
                toml.0.as_str(),
                ws_edition,
                has_lib,
                has_bin,
            ) {
                records.push(rec);
            }
        }
    }

    // Keep the first manifest for each name. The catalog sorts the retained records.
    let mut seen = Set::with_capacity(records.len());
    let mut duplicates = CompactVec::new();
    for (i, record) in records.iter().enumerate() {
        if !seen.insert(record.name.as_str()) {
            duplicates.push(i);
        }
    }
    seen.free();
    while let Some(i) = duplicates.pop() {
        records.remove_swap(i).free();
    }
    duplicates.free();
    Ok(WorkspaceCatalog::from_crates(records))
}

fn probe_crate_targets(cx: &Cx, root: &Dir<ReadWrite>, dir: &str) -> (bool, bool) {
    let lib_rel = if dir.is_empty() {
        bstd::mem::format_in!(cx.frame(), "src/lib.rs")
    } else {
        bstd::mem::format_in!(cx.frame(), "{dir}/src/lib.rs")
    };
    let bin_rel = if dir.is_empty() {
        bstd::mem::format_in!(cx.frame(), "src/main.rs")
    } else {
        bstd::mem::format_in!(cx.frame(), "{dir}/src/main.rs")
    };
    let has_lib = Path::new(lib_rel.as_str())
        .ok()
        .and_then(|p| root.stat(cx, &p).ok().flatten())
        .is_some_and(|m| !m.dir);
    let has_bin = Path::new(bin_rel.as_str())
        .ok()
        .and_then(|p| root.stat(cx, &p).ok().flatten())
        .is_some_and(|m| !m.dir);
    (has_lib, has_bin)
}

// ---------------------------------------------------------------------------
// In-process PipelineHost dispatching ONE parallel Blaze invocation per action
// ---------------------------------------------------------------------------

pub(crate) struct CliPipelineHost<'a> {
    pub(crate) cx: &'a Cx,
    pub(crate) fs: &'a Fs,
    pub(crate) env: Option<&'a Env>,
    pub(crate) host: &'a Host,
    pub(crate) clock: &'a Clock,
    pub(crate) phases: &'a mut Phases,
    pub(crate) heap: &'static Heap,
}

impl PipelineHost for CliPipelineHost<'_> {
    fn changed_files(
        &mut self,
        git_ref: Option<&str>,
    ) -> Result<CompactVec<CompactString>, CompactString> using alloc: Alloc<'_> {
        if self.cx.is_simulated() {
            return Err(CompactString::from_str("`.changed()` requires a real git checkout"));
        }
        let ws_dir = guard(resolve_workspace_root(self.cx, self.env), alloc);
        let status_out = run_git_bounded(
            self.cx,
            ws_dir.0.as_str(),
            self.clock,
            self.host,
            &["status", "--porcelain=v1", "-uall"],
        )?;
        let status = guard(status_out, alloc);
        let diff = if let Some(name) = git_ref.filter(|name| !name.is_empty() && *name != "HEAD") {
            guard(run_git_diff_names(self.cx, ws_dir.0.as_str(), self.clock, self.host, name)?, alloc)
        } else {
            guard(CompactString::new(), alloc)
        };
        let paths = status.0.as_str().lines().filter_map(|line| line.get(3..));
        let other_paths = diff.0.as_str().lines().map(str::trim).filter(|s| !s.is_empty());
        let mut seen = Set::new();
        let mut out = CompactVec::new();
        for path in paths.chain(other_paths) {
            if seen.insert(path) {
                out.push(CompactString::from_str(path));
            }
        }
        seen.free();
        Ok(out)
    }

    fn execute_check(&mut self, spec: &CheckSpec<Alloc<'_>>) -> ActionExecution using alloc: Alloc<'_> {
        let raw_alloc = self.heap.alloc();
        let argv = spec.to_cli_argv_in(raw_alloc);
        self.dispatch_single_batch(argv.as_slice())
    }

    fn execute_build(&mut self, spec: &BuildSpec<Alloc<'_>>) -> ActionExecution using alloc: Alloc<'_> {
        let raw_alloc = self.heap.alloc();
        let argv = spec.to_cli_argv_in(raw_alloc);
        self.dispatch_single_batch(argv.as_slice())
    }

    fn execute_test(&mut self, spec: &TestSpec<Alloc<'_>>) -> ActionExecution using alloc: Alloc<'_> {
        let raw_alloc = self.heap.alloc();
        let argv = spec.to_cli_argv_in(raw_alloc);
        self.dispatch_single_batch(argv.as_slice())
    }

    fn store_usage(
        &mut self,
        query: &StoreUsageQuery,
        format: OutputFormat,
    ) -> Result<TableValue, CompactString> using alloc: Alloc<'_> {
        crate::host::collect_store_usage_via_blaze(self.env, query, format)
    }

    fn load_run_telemetry(&mut self) -> Result<RunTelemetry, CompactString> using alloc: Alloc<'_> {
        let root = self.fs.root();
        let mut read_buf = Bytes::new_in(self.cx.frame(), "repl runs telemetry read");
        let profile_txt = read_utf8_bounded(
            self.cx,
            &root,
            blaze_paths::checkout::PROFILE,
            MAX_TELEMETRY_BYTES,
            &mut read_buf,
            Ignore::TelemetryRead,
        )
        .map(|s| s.dismiss().0);
        let start_txt = read_utf8_bounded(
            self.cx,
            &root,
            blaze_paths::checkout::START,
            MAX_TELEMETRY_BYTES,
            &mut read_buf,
            Ignore::TelemetryRead,
        )
        .map(|s| s.dismiss().0);
        let logical_cores = u32::try_from(self.host.cores().get()).unwrap_or(16);
        Ok(RunTelemetry { profile_txt, start_txt, logical_cores })
    }

    fn load_kpi_ledger(&mut self) -> Result<KpiLedger, CompactString> using alloc: Alloc<'_> {
        let root = self.fs.root();
        let mut read_buf = Bytes::new_in(self.cx.frame(), "repl kpi ledger read");
        let repo_tab = read_utf8_bounded(
            self.cx,
            &root,
            "tools/orc/kpis.tab",
            MAX_TELEMETRY_BYTES,
            &mut read_buf,
            Ignore::TelemetryRead,
        )
        .map(|s| s.dismiss().0);
        let local_tab = match crate::store::Home::of_env(self.cx, self.fs, self.env) {
            Ok(home) => read_utf8_bounded(
                self.cx,
                home.dir(),
                "orc/kpis.tab",
                MAX_TELEMETRY_BYTES,
                &mut read_buf,
                Ignore::TelemetryRead,
            )
            .map(|s| s.dismiss().0),
            Err(err) => {
                bstd::error::ignored(err, Ignore::TelemetryRead);
                None
            }
        };
        Ok(KpiLedger { repo_tab, local_tab })
    }

    fn run_ab(
        &mut self,
        req: &AbRequest,
    ) -> Result<CompactVec<AbPairObs>, CompactString> using alloc: Alloc<'_> {
        if self.cx.is_simulated() {
            return Err(CompactString::from_str("`runs.ab(...)` requires a real host to execute interleaved revisions"));
        }
        if req.rev_a.as_str().starts_with('-') || req.rev_b.as_str().starts_with('-') {
            return Err(CompactString::from_str("`runs.ab(...)` revision names must not start with `-`"));
        }
        let ws_dir = guard(resolve_workspace_root(self.cx, self.env), alloc);
        let schedule = interleaved_schedule_in(req.pairs, req.seed);
        let mut obs = CompactVec::with_capacity(schedule.len());

        for (pair_index, &order_ab) in schedule.iter().enumerate() {
            let (first_rev, first_side, second_rev, second_side) = if order_ab {
                (req.rev_a.as_str(), "A", req.rev_b.as_str(), "B")
            } else {
                (req.rev_b.as_str(), "B", req.rev_a.as_str(), "A")
            };
            let first_ms = match run_ab_single_command(
                self.cx,
                ws_dir.0.as_str(),
                self.env,
                self.clock,
                self.host,
                self.phases,
                req.cmd.as_str(),
                first_rev,
                first_side,
            ) {
                Ok(ms) => ms,
                Err(err) => {
                    obs.free();
                    schedule.free();
                    return Err(err);
                }
            };
            let second_ms = match run_ab_single_command(
                self.cx,
                ws_dir.0.as_str(),
                self.env,
                self.clock,
                self.host,
                self.phases,
                req.cmd.as_str(),
                second_rev,
                second_side,
            ) {
                Ok(ms) => ms,
                Err(err) => {
                    obs.free();
                    schedule.free();
                    return Err(err);
                }
            };
            let (a_wall_ms, b_wall_ms) = if order_ab {
                (first_ms, second_ms)
            } else {
                (second_ms, first_ms)
            };
            obs.push(AbPairObs { pair_index, order_ab, a_wall_ms, b_wall_ms });
        }

        schedule.free();
        Ok(obs)
    }
}

impl CliPipelineHost<'_> {
    fn dispatch_single_batch(
        &mut self,
        argv_owned: &[impl AsRef<str>],
    ) -> ActionExecution using alloc: Alloc<'_> {
        let raw_alloc = self.heap.alloc();
        // Keep machine output clean and preserve arguments after the passthrough marker.
        let mut final_argv: Scratch<'_, &str> = Scratch::with_capacity(argv_owned.len() + 2);
        let insert_at = argv_owned.iter().position(|w| w.as_ref() == "--").unwrap_or(argv_owned.len());
        final_argv.extend_from_iter(argv_owned[..insert_at].iter().map(|w| w.as_ref()));
        final_argv.push("--color");
        final_argv.push("never");
        final_argv.extend_from_iter(argv_owned[insert_at..].iter().map(|w| w.as_ref()));

        let started = self.phases.now();
        let sub_args = final_argv.as_slice().get(1..).unwrap_or(&[]);
        let result = crate::host::run_sibling_blaze_capture(self.env, sub_args, None, raw_alloc);
        let wall_ms = self.phases.since(started) / 1_000_000;

        match result {
            Ok(out) => {
                let ok = out.exit_code == 0;
                let summary_src = first_meaningful_line(out.stderr.as_str())
                    .or_else(|| first_meaningful_line(out.stdout.as_str()))
                    .unwrap_or(if ok { "ok" } else { "failed" });
                ActionExecution {
                    ok,
                    exit_code: out.exit_code,
                    summary: CompactString::from_str(summary_src),
                    wall_ms,
                }
            }
            Err(msg) => ActionExecution::err_in(1, msg.as_str(), wall_ms),
        }
    }
}

fn first_meaningful_line(text: &str) -> Option<&str> {
    text.lines().map(str::trim).find(|l| !l.is_empty())
}

const MAX_GIT_OUTPUT_BYTES: usize = 4 * 1024 * 1024;
const MAX_TELEMETRY_BYTES: usize = 4 * 1024 * 1024;
const AB_SINGLE_RUN_TIMEOUT: Duration = Duration::from_secs(120);

#[expect(clippy::too_many_arguments, reason = "explicit capability seam for one bounded A/B command run")]
fn run_ab_single_command(
    cx: &Cx,
    ws_dir: &str,
    host_env: Option<&Env>,
    clock: &Clock,
    host: &Host,
    phases: &Phases,
    cmd: &str,
    rev: &str,
    side: &str,
) -> Result<f64, CompactString> using alloc: Alloc<'_> {
    let spawner = host
        .spawner()
        .map_err(|_| CompactString::from_str("cannot spawn command for `runs.ab(...)`"))?;
    let args = ["-c", cmd];
    let mut env_pairs: CompactVec<(&str, &str)> = CompactVec::with_capacity(5);
    env_pairs.push(("BLAZE_AB_REV", rev));
    env_pairs.push(("BLAZE_AB_SIDE", side));
    if let Some(e) = host_env {
        for key in ["PATH", "HOME", "BLAZE_HOME"] {
            if let Ok(var) = bstd::env::VarName::new(key)
                && let Ok(Some(val)) = e.get(&var)
            {
                env_pairs.push((key, val));
            }
        }
    }
    let spec = bstd::procs::RunSpec {
        program: "/bin/sh",
        arg0: None,
        args: &args,
        env: env_pairs.as_slice(),
        dir: ws_dir,
        streams: bstd::procs::Streams {
            stdin: bstd::procs::Input::Null,
            stdout: bstd::procs::Output::Null,
            stderr: bstd::procs::Output::Null,
        },
        own_group: false,
        parent_death: bstd::procs::ParentDeath::STRONGEST,
    };
    let started = phases.now();
    let started_res = spawner.start(cx, &spec);
    env_pairs.free();
    let bstd::procs::Started { child, .. } = started_res
        .map_err(|_| CompactString::from_str("failed to invoke command for `runs.ab(...)`"))?;
    let deadline = clock.after(AB_SINGLE_RUN_TIMEOUT);
    let exit = match child.wait(deadline) {
        Ok(bstd::procs::Waited::Ended(exit)) => exit,
        Ok(bstd::procs::Waited::Running(still)) => {
            let _ = still.kill();
            return Err(CompactString::from_str("`runs.ab(...)` single run timed out after 120s"));
        }
        Err(_) => {
            return Err(CompactString::from_str("failed waiting on `runs.ab(...)` command"));
        }
    };
    let elapsed_ms = (phases.since(started) as f64) / 1_000_000.0;
    if exit != bstd::procs::Exit::Exited(0) {
        let mut msg = CompactString::from_str("`runs.ab(...)` command exited non-zero for rev `");
        msg.push_str(rev);
        msg.push('`');
        return Err(msg);
    }
    Ok(elapsed_ms)
}

fn resolve_workspace_root(cx: &Cx, env: Option<&Env>) -> String using alloc: Alloc<'_> {
    if !cx.is_simulated()
        && let Ok(cwd) = std::env::current_dir()
        && let Some(root) = cwd.to_str()
        && !root.is_empty()
    {
        return String::from_str(root);
    }
    if let Some(e) = env
        && let Ok(key) = bstd::env::VarName::new("PWD")
        && let Ok(Some(pwd)) = e.get(&key)
        && !pwd.is_empty()
    {
        return String::from_str(pwd);
    }
    String::from_str(".")
}

fn run_git_bounded(
    cx: &Cx,
    ws_dir: &str,
    clock: &Clock,
    host: &Host,
    args: &[&str],
) -> Result<CompactString, CompactString> using alloc: Alloc<'_> {
    let spawner = host
        .spawner()
        .map_err(|_| CompactString::from_str("cannot spawn git for `.changed(ref)`"))?;
    let spec = bstd::procs::RunSpec {
        program: "git",
        arg0: None,
        args,
        env: &[],
        dir: ws_dir,
        streams: bstd::procs::Streams::PIPED,
        own_group: false,
        parent_death: bstd::procs::ParentDeath::STRONGEST,
    };
    let bstd::procs::Started { child, pipes } = spawner
        .start(cx, &spec)
        .map_err(|_| CompactString::from_str("failed to invoke `git`"))?;
    let deadline = clock.after(Duration::from_secs(5));
    let mut stdout_buf = Bytes::new_in(cx.frame(), "git stdout");
    let mut stderr_buf = Bytes::new_in(cx.frame(), "git stderr");
    let mut chunk = [0u8; 8192];
    let mut read_err: Option<&'static str> = None;
    if let Some(out_pipe) = pipes.stdout {
        loop {
            match out_pipe.read(&mut chunk, deadline) {
                Ok(bstd::procs::Read::Bytes(n)) => {
                    if stdout_buf.len().saturating_add(n) > MAX_GIT_OUTPUT_BYTES {
                        read_err = Some("`git` stdout exceeded 4 MiB limit");
                        break;
                    }
                    if stdout_buf.try_extend(&chunk[..n]).is_err() {
                        read_err = Some("`git` stdout exceeded scratch frame budget");
                        break;
                    }
                }
                Ok(bstd::procs::Read::Closed) => break,
                Ok(bstd::procs::Read::Deadline) => {
                    read_err = Some("`git` timed out after 5s reading stdout");
                    break;
                }
                Err(_) => {
                    read_err = Some("failed reading `git` stdout");
                    break;
                }
            }
        }
    }
    if read_err.is_none()
        && let Some(err_pipe) = pipes.stderr
    {
        loop {
            match err_pipe.read(&mut chunk, deadline) {
                Ok(bstd::procs::Read::Bytes(n)) => {
                    if stderr_buf.len().saturating_add(n) > MAX_GIT_OUTPUT_BYTES {
                        read_err = Some("`git` stderr exceeded 4 MiB limit");
                        break;
                    }
                    if stderr_buf.try_extend(&chunk[..n]).is_err() {
                        read_err = Some("`git` stderr exceeded scratch frame budget");
                        break;
                    }
                }
                Ok(bstd::procs::Read::Closed) => break,
                Ok(bstd::procs::Read::Deadline) => {
                    read_err = Some("`git` timed out after 5s reading stderr");
                    break;
                }
                Err(_) => {
                    read_err = Some("failed reading `git` stderr");
                    break;
                }
            }
        }
    }
    let exit = match child.wait(deadline) {
        Ok(bstd::procs::Waited::Ended(exit)) => exit,
        Ok(bstd::procs::Waited::Running(still)) => {
            let _ = still.kill();
            return Err(CompactString::from_str("`git` timed out after 5s"));
        }
        Err(_) => {
            return Err(CompactString::from_str("failed waiting on `git`"));
        }
    };
    if let Some(msg) = read_err {
        return Err(CompactString::from_str(msg));
    }
    if exit != bstd::procs::Exit::Exited(0) {
        let detail = core::str::from_utf8(stderr_buf.as_slice()).unwrap_or("").trim();
        let mut msg = CompactString::from_str("`git` failed");
        if !detail.is_empty() {
            msg.push_str(": ");
            msg.push_str(detail);
        }
        return Err(msg);
    }
    let out_str = core::str::from_utf8(stdout_buf.as_slice())
        .map_err(|_| CompactString::from_str("`git` stdout was not valid UTF-8"))?;
    Ok(CompactString::from_str(out_str))
}

fn run_git_diff_names(
    cx: &Cx,
    ws_dir: &str,
    clock: &Clock,
    host: &Host,
    git_ref: &str,
) -> Result<CompactString, CompactString> using alloc: Alloc<'_> {
    if git_ref.is_empty() || git_ref.starts_with('-') {
        return Err(CompactString::from_str("invalid git ref for `.changed(ref)` (must be non-empty and not start with `-`)"));
    }
    // Resolve the user-supplied ref to a verified commit OID before invoking `git diff`.
    let oid_out = run_git_bounded(
        cx,
        ws_dir,
        clock,
        host,
        &["rev-parse", "--verify", "--end-of-options", git_ref],
    )?;
    let resolved_oid = oid_out.as_str().trim();
    if resolved_oid.is_empty() || resolved_oid.starts_with('-') {
        oid_out.free();
        return Err(CompactString::from_str("invalid resolved git commit OID"));
    }
    let diff_res = run_git_bounded(
        cx,
        ws_dir,
        clock,
        host,
        &["diff", "--name-only", resolved_oid, "--"],
    );
    oid_out.free();
    diff_res
}

/// Shared pipeline evaluator used by BOTH `blaze repl`/`blaze eval` AND `blaze mcp` (`blaze_eval`).
#[expect(clippy::too_many_arguments, reason = "in-process pipeline evaluator with explicit capabilities")]
pub fn eval_pipeline_in_process(
    cx: &Cx,
    code: &str,
    turn: u64,
    catalog: &WorkspaceCatalog,
    pipeline_env: &mut PipelineEnv,
    format: OutputFormat,
    fs: &Fs,
    env: Option<&Env>,
    _net: Option<&bstd::net::Net>,
    host: &Host,
    clock: &Clock,
    _rng: &mut Rng,
    phases: &mut Phases,
    heap: &'static Heap,
) -> EvalResponse using alloc: Alloc<'_> {
    let started = phases.now();
    let mut cli_host = CliPipelineHost { cx, fs, env, host, clock, phases, heap };
    let res = eval_pipeline(code, catalog, pipeline_env, &mut cli_host, format);
    let wall_ms = cli_host.phases.since(started) / 1_000_000;
    match res {
        Ok(outcome) => {
            let blaze_repl::PipelineOutcome { ok, rendered, bound_name, actions_dispatched: _ } = outcome;
            bound_name.drop_with(alloc);
            let value = if rendered.is_empty() {
                rendered.free();
                None
            } else {
                Some(rendered)
            };
            EvalResponse {
                ok,
                turn,
                value,
                stdout: CompactString::new(),
                stderr: CompactString::new(),
                diagnostics: CompactVec::new(),
                wall_ms,
            }
        }
        Err(err) => {
            let blaze_repl::PipelineError { message } = err;
            let mut diags = CompactVec::with_capacity(1);
            diags.push(EvalDiagnostic {
                severity: DiagnosticSeverity::Error,
                code: Some(CompactString::from_str("pipeline")),
                message,
                file: None,
                line: None,
                column: None,
            });
            EvalResponse {
                ok: false,
                turn,
                value: None,
                stdout: CompactString::new(),
                stderr: CompactString::new(),
                diagnostics: diags,
                wall_ms,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// File-backed `.blzrepl` snapshot IO + optional private 0600 Unix socket accelerator
// ---------------------------------------------------------------------------

fn chmod_0600_if_unix(home_text: Option<&str>, rel_under_blaze: &str) -> Result<(), CliError> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        if let Some(home) = home_text {
            let abs = std::format!("{}/{}/{rel_under_blaze}", home.trim_end_matches('/'), crate::store::HOME_FOLDER);
            std::fs::set_permissions(&abs, std::fs::Permissions::from_mode(0o600)).map_err(|_| {
                CliError::Text { what: "failed setting private 0600 permissions on REPL session file/socket" }
            })?;
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (home_text, rel_under_blaze);
    }
    Ok(())
}

fn ensure_private_repl_dir(cx: &Cx, home_dir: &Dir<ReadWrite>) -> Result<(), CliError> {
    let repl_folder = Path::new(REPL_SESSION_FOLDER)?;
    let _private = home_dir.make_private(cx, &repl_folder).map_err(|_| {
        CliError::Text { what: "cannot create or verify private 0700 ~/.blaze/repl directory" }
    })?;
    Ok(())
}

fn socket_fits_home(home_text: Option<&str>, sock_rel: &str) -> bool {
    let Some(home) = home_text else { return false };
    let total = home.trim_end_matches('/').len() + 1 + crate::store::HOME_FOLDER.len() + 1 + sock_rel.len() + 1;
    total <= SOCKET_PATH_MOST
}

fn load_snapshot_into_driver(
    cx: &Cx,
    home_dir: &Dir<ReadWrite>,
    snap_rel: &str,
    driver: &mut ReplDriver<'_, 'static>,
) -> Result<(), CliError> using alloc: Alloc<'static> {
    let path = Path::new(snap_rel)?;
    let mut bytes = Bytes::new_in(cx.frame(), "read blzrepl snapshot");
    match home_dir.read_all(cx, &path, &mut bytes) {
        Ok(_) => {}
        Err(err) if err.kind == FsKind::NotFound => return Ok(()),
        Err(err) => return Err(CliError::from(err)),
    }
    if bytes.len() > MAX_SESSION_FRAME_BYTES {
        return Err(CliError::Text { what: "REPL `.blzrepl` snapshot exceeds MAX_SESSION_FRAME_BYTES" });
    }
    let text = core::str::from_utf8(bytes.as_slice())
        .map_err(|_| CliError::Text { what: "corrupt `.blzrepl` snapshot: invalid UTF-8" })?;
    let Some(catalog) = driver.workspace_catalog() else {
        return Ok(());
    };
    match decode_session_snapshot_json(text, catalog) {
        Ok(restored) => {
            driver.restore_pipeline_state(restored);
            Ok(())
        }
        Err(err) => {
            let msg = crate::format_usage_text(&err.message.as_str());
            err.free();
            Err(CliError::UsageText(msg))
        }
    }
}

fn save_snapshot_from_driver(
    cx: &Cx,
    home_dir: &Dir<ReadWrite>,
    home_text: Option<&str>,
    snap_rel: &str,
    driver: &ReplDriver<'_, 'static>,
) -> Result<(), CliError> using alloc: Alloc<'_> {
    let Some(catalog) = driver.workspace_catalog() else { return Ok(()) };
    let path = Path::new(snap_rel)?;
    let (json, _stats) = encode_session_snapshot_json(
        driver.pipeline_env(),
        catalog,
        driver.edition(),
        driver.turn(),
    );
    let pub_res = home_dir.publish_unsynced(cx, &path, Content::bytes(json.as_bytes()), Unsynced::No);
    json.free();
    pub_res?;
    if !cx.is_simulated() {
        chmod_0600_if_unix(home_text, snap_rel)?;
    }
    Ok(())
}

fn read_conn_line<'f>(cx: &Cx, conn: &Conn, frame: &'f Frame) -> Result<Option<Bytes<'f>>, CliError> {
    let mut buf = Bytes::new_in(frame, "repl socket frame");
    let mut checked = 0;
    let max_with_nl = MAX_SESSION_FRAME_BYTES + 1;
    loop {
        if let Some(offset) = buf.as_slice()[checked..].iter().position(|&b| b == b'\n') {
            let pos = checked + offset;
            if pos > MAX_SESSION_FRAME_BYTES {
                return Err(CliError::Text { what: "REPL session frame exceeded MAX_SESSION_FRAME_BYTES" });
            }
            buf.truncate(pos);
            return Ok(Some(buf));
        }
        if buf.len() >= max_with_nl {
            return Err(CliError::Text { what: "REPL session frame exceeded MAX_SESSION_FRAME_BYTES" });
        }
        checked = buf.len();
        let ask = (max_with_nl - checked).min(8192);
        let n = conn
            .recv(cx, ask, &mut buf)
            .map_err(|_| CliError::Text { what: "failed receiving REPL session frame" })?;
        if n == 0 {
            if buf.is_empty() {
                return Ok(None);
            }
            return Err(CliError::Text { what: "truncated REPL session frame before newline" });
        }
    }
}

enum SessionRpcError {
    ConnectFailed,
    Failed(CliError),
}

fn send_session_rpc(
    cx: &Cx,
    home_dir: &Dir<ReadWrite>,
    clock: &Clock,
    sock_rel: &str,
    req: &SessionRequest,
    timeout: Duration,
) -> Result<SessionReply, SessionRpcError> using alloc: Alloc<'_> {
    let sock_path = Path::new(sock_rel).map_err(|e| SessionRpcError::Failed(CliError::from(e)))?;
    let local = Local::beneath(home_dir).connect_only();
    let conn = local
        .connect(&cx.until(clock.after(CONNECT_TIMEOUT)), &sock_path)
        .map_err(|_| SessionRpcError::ConnectFailed)?;
    let payload = match encode_session_request(req) {
        Ok(p) => p,
        Err(err) => {
            let _ = conn.finish(&cx.until(clock.after(CONNECT_TIMEOUT)));
            let msg = crate::format_usage_text(&err.as_str());
            err.free();
            return Err(SessionRpcError::Failed(CliError::UsageText(msg)));
        }
    };
    let send_res = conn.send_vectored(&cx.until(clock.after(timeout)), &[payload.as_bytes(), b"\n"]);
    payload.free();
    if send_res.is_err() {
        let _ = conn.finish(&cx.until(clock.after(CONNECT_TIMEOUT)));
        return Err(SessionRpcError::Failed(CliError::Text {
            what: "failed sending request to REPL session worker",
        }));
    }
    let read_res = read_conn_line(&cx.until(clock.after(timeout)), &conn, cx.frame());
    let _ = conn.finish(&cx.until(clock.after(CONNECT_TIMEOUT)));
    let raw_reply = match read_res {
        Ok(reply) => reply,
        Err(err) => return Err(SessionRpcError::Failed(err)),
    };
    let Some(bytes) = raw_reply else {
        return Err(SessionRpcError::Failed(CliError::Text {
            what: "REPL session worker closed connection without reply",
        }));
    };
    match decode_session_reply(bytes.as_slice()) {
        Ok(reply) => Ok(reply),
        Err(err) => {
            let msg = crate::format_usage_text(&err.as_str());
            err.free();
            Err(SessionRpcError::Failed(CliError::UsageText(msg)))
        }
    }
}

fn try_spawn_session_worker(
    cx: &Cx,
    host: &Host,
    env: Option<&Env>,
    workspace_root: &str,
    session_name: &str,
) -> bool {
    let Ok(spawner) = host.spawner() else { return false };
    let Ok(exe) = host.exe() else { return false };
    let home_val = match crate::user_home(env) {
        Ok(val) => val,
        Err(err) => {
            bstd::error::ignored(err, Ignore::SpawnWorkerEnv);
            None
        }
    };
    let env_pair = home_val.map(|h| [("HOME", h)]);
    let env_slice: &[(&str, &str)] = match &env_pair {
        Some(p) => p.as_slice(),
        None => &[],
    };
    let args = ["repl", "--serve-session", session_name, "--workspace", workspace_root];
    let spec = bstd::procs::DetachedSpec {
        program: exe.as_ref(),
        args: &args,
        env: env_slice,
        dir: workspace_root,
    };
    spawner.start_detached(cx, &spec).is_ok()
}

// ---------------------------------------------------------------------------
// Top-level `blaze repl` & `blaze eval` entrypoint
// ---------------------------------------------------------------------------

#[expect(clippy::too_many_arguments, reason = "top-level repl/eval command: explicit capabilities")]
pub fn run(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&bstd::net::Net>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let raw_alloc = heap.alloc();
    let frame = blaze_own::Erased::new(cx.frame());
    let argv = with alloc = frame.handle() {
        let mut argv = Scratch::with_capacity(args.len());
        argv.extend_from_iter(args.each());
        argv
    };
    let parsed = match bstd::cli::parse_in(
        &blaze_cli_spec::blaze_app::BLAZE_APP,
        argv.as_slice().get(1..).unwrap_or(&[]),
        raw_alloc,
    ) {
        Ok(bstd::cli::ParseOutcome::Matched(p)) => p,
        Ok(bstd::cli::ParseOutcome::Help { .. } | bstd::cli::ParseOutcome::Version { .. }) => {
            return Ok(Status::OK);
        }
        Err(error) => return Err(crate::parse_error_to_cli(error)),
    };

    drop(argv);
    let sub = parsed.active_command().name;
    let json_mode = parsed.flag("json");
    let flag_reset = parsed.flag("reset");
    let flag_close = parsed.flag("close");
    let flag_sessions = parsed.flag("sessions");
    let edition = match parsed.opt("edition") {
        Some(ed) => {
            let Some(parsed_ed) = ReplEdition::parse(ed) else {
                return Err(CliError::Usage("`--edition` must be `blaze-2026.11` or `2024`"));
            };
            Some(parsed_ed)
        }
        None => None,
    };

    let resolved_ws_root = with alloc = raw_alloc {
        guard(resolve_workspace_root(cx, env), raw_alloc)
    };

    // Hidden internal daemon mode: `blaze repl --serve-session <name> --workspace <dir>`.
    if let Some(serve_name) = parsed.opt("serve-session") {
        validate_session_name(serve_name).map_err(CliError::Usage)?;
        let Some(ws_root) = parsed.opt("workspace") else {
            return Err(CliError::Usage("`--serve-session` requires `--workspace <dir>`"));
        };
        if !cx.is_simulated() && ws_root != resolved_ws_root.0.as_str() {
            return Err(CliError::Usage("`--workspace` must match the worker's canonical workspace root"));
        }
        return serve_session_worker(
            cx, serve_name, ws_root, fs, env, net, host, clock, rng, out, err, phases, heap,
        );
    }
    if parsed.opt("workspace").is_some() {
        return Err(CliError::Usage("`--workspace` is only valid with `--serve-session`"));
    }

    let env_session = env.and_then(|e| {
        let key = bstd::env::VarName::new("BLAZE_SESSION").ok()?;
        e.get(&key).ok().flatten()
    });
    let session_name: Option<&str> = parsed
        .opt("session")
        .or_else(|| env_session.filter(|s| !s.is_empty()));
    if let Some(name) = session_name {
        validate_session_name(name).map_err(CliError::Usage)?;
    }

    let has_eval_opt = parsed.opt("eval").is_some();
    let has_pos_expr = sub == "eval" && parsed.positional(0).is_some();
    if has_eval_opt && has_pos_expr {
        return Err(CliError::Usage("cannot pass both `-e <EXPR>` and a positional `<EXPR>`"));
    }
    if flag_sessions && (flag_close || flag_reset || has_eval_opt || has_pos_expr) {
        return Err(CliError::Usage(
            "`--sessions` cannot be combined with `--close`, `--reset`, `-e`, or an expression",
        ));
    }
    if flag_close && (flag_reset || has_eval_opt || has_pos_expr) {
        return Err(CliError::Usage(
            "`--close` cannot be combined with `--reset`, `-e`, or an expression",
        ));
    }

    let format = if out.is_terminal() && !json_mode {
        OutputFormat::Tty
    } else {
        OutputFormat::Tab
    };

    let ws_root_name = resolved_ws_root.0.as_str();
    let ws_hex = workspace_hash_hex(ws_root_name);

    // `--sessions`: list active & file-backed sessions for this workspace.
    if flag_sessions {
        return list_sessions(cx, fs, env, clock, &ws_hex, format, json_mode, out, heap);
    }

    // `--close`: shut down warm background worker for `--session <name>` (preserving `.blzrepl`).
    if flag_close {
        let Some(name) = session_name else {
            return Err(CliError::Usage("`--close` requires `--session <name>` or `BLAZE_SESSION`"));
        };
        return close_session(cx, fs, env, clock, &ws_hex, name, out, heap);
    }

    // Determine code snippet for `-e` / `blaze eval <expr>`.
    let mut buf = std::string::String::new();
    let eval_code = if let Some(expr) = parsed.opt("eval") {
        Some(expr)
    } else if sub == "eval" {
        if let Some(pos) = parsed.positional(0) {
            Some(pos)
        } else if flag_reset {
            None
        } else {
            // Read expression from stdin for `echo '...' | blaze eval`.
            use std::io::Read as _;
            let _ = std::io::stdin().lock().read_to_string(&mut buf);
            Some(buf.as_str())
        }
    } else {
        None
    };

    // `--reset` alone without an expression: reset named session snapshot + warm worker.
    if flag_reset && eval_code.is_none() {
        let Some(name) = session_name else {
            return Err(CliError::Usage("`--reset` without an expression requires `--session <name>`"));
        };
        return reset_named_session(cx, fs, env, clock, &ws_hex, name, out, heap);
    }

    // Non-interactive single-expression evaluation (`blaze repl -e '...'` or `blaze eval '...'`).
    if let Some(code) = eval_code {
        if let Some(name) = session_name {
            return eval_in_named_session(
                cx,
                name,
                ws_root_name,
                &ws_hex,
                code,
                flag_reset,
                edition,
                format,
                json_mode,
                fs,
                env,
                net,
                host,
                clock,
                rng,
                out,
                phases,
                heap,
            );
        }
        return eval_ephemeral_once(
            cx,
            code,
            edition,
            format,
            json_mode,
            fs,
            env,
            net,
            host,
            clock,
            rng,
            out,
            phases,
            heap,
        );
    }

    // Interactive `blaze repl` loop (line-by-line over stdin, with optional `--session <name>`
    // file-backed `.blzrepl` persistence!).
    run_interactive_repl(
        cx,
        session_name,
        &ws_hex,
        flag_reset,
        edition,
        format,
        json_mode,
        fs,
        env,
        net,
        host,
        clock,
        rng,
        out,
        phases,
        heap,
    )
}

#[expect(clippy::too_many_arguments, reason = "ephemeral one-shot eval with explicit capabilities")]
fn eval_ephemeral_once(
    cx: &Cx,
    code: &str,
    edition: Option<ReplEdition>,
    format: OutputFormat,
    json_mode: bool,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&bstd::net::Net>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
    phases: &mut Phases,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let raw_alloc = heap.alloc();
    let session_id = rng.next_u64();
    let session_rel =
        crate::guarded::format_scratch(raw_alloc, format_args!(".blaze/repl-sessions/e-{session_id}"));

    with alloc = raw_alloc {
        let mut repl = LinearGuard::new(
            ReplDriver::new(session_rel, raw_alloc),
            |mut r| {
                r.cleanup_scratch(cx, fs, raw_alloc);
                r.drop_with(raw_alloc);
            },
        );
        let resp = repl.eval_formatted(
            cx, code, false, edition, format, fs, env, net, host, clock, rng, phases, heap,
        );
        let ok = resp.ok;
        let write_res = emit_eval_output(cx, out, &resp, json_mode);
        resp.drop_with(raw_alloc);
        write_res?;
        Ok::<Status, CliError>(if ok { Status::OK } else { Status::FAILED })
    }
}

#[expect(clippy::too_many_arguments, reason = "stateful named-session eval with explicit capabilities")]
fn eval_in_named_session(
    cx: &Cx,
    session_name: &str,
    ws_root_name: &str,
    ws_hex: &[u8; blaze_repl::WORKSPACE_HASH_HEX_LEN],
    code: &str,
    reset: bool,
    edition: Option<ReplEdition>,
    format: OutputFormat,
    json_mode: bool,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&bstd::net::Net>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
    phases: &mut Phases,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let raw_alloc = heap.alloc();
    let home_text = crate::user_home(env)?;
    let home = crate::store::Home::of_env(cx, fs, env)?;
    let home_dir = home.dir();
    ensure_private_repl_dir(cx, home_dir)?;

    with alloc = raw_alloc {
        let snap_rel = LinearGuard::new(
            session_snapshot_rel(ws_hex, session_name).map_err(CliError::Usage)?,
            |s| s.drop_with(raw_alloc),
        );
        let sock_rel = LinearGuard::new(
            session_socket_rel(ws_hex, session_name).map_err(CliError::Usage)?,
            |s| s.drop_with(raw_alloc),
        );

        // 1. Fast warm path: try connecting to an already-running private 0600 Unix socket daemon.
        let req = LinearGuard::new(
            SessionRequest::Eval {
                code: CompactString::from_str(code),
                reset,
                edition,
                format,
            },
            |r| r.drop_with(raw_alloc),
        );
        if !cx.is_simulated() && socket_fits_home(home_text, sock_rel.as_str()) {
            match send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, RPC_TIMEOUT) {
                Ok(reply) => return finish_session_reply(cx, out, reply, json_mode),
                Err(SessionRpcError::Failed(err)) => {
                    // Request may already have been delivered to the live worker — never retry or
                    // unlink a live socket!
                    return Err(err);
                }
                Err(SessionRpcError::ConnectFailed) => {}
            }

            // Connect refused/missing: remove stale dead socket and auto-spawn a detached worker.
            if let Ok(sp) = Path::new(sock_rel.as_str()) {
                if let Err(e) = home_dir.remove_unsynced(cx, &sp, Unsynced::No) {
                    bstd::error::ignored(e, Ignore::CleanupSocket);
                }
            }
            if try_spawn_session_worker(cx, host, env, ws_root_name, session_name) {
                for _ in 0..WORKER_START_POLL_STEPS {
                    match send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, RPC_TIMEOUT) {
                        Ok(reply) => return finish_session_reply(cx, out, reply, json_mode),
                        Err(SessionRpcError::Failed(err)) => return Err(err),
                        Err(SessionRpcError::ConnectFailed) => {
                            let _ = clock.sleep(cx, WORKER_START_POLL_DELAY);
                        }
                    }
                }
            }
        }
        drop(req);

        // 2. Direct file-backed `.blzrepl` fallback (always works — including SimWorld and
        //    non-Unix hosts — loading persisted bindings, evaluating in-process, and atomically
        //    persisting updated `.blzrepl` with 0600 permissions!).
        let session_id = rng.next_u64();
        let session_rel = crate::guarded::format_scratch(
            raw_alloc,
            format_args!(".blaze/repl-sessions/s-{session_id}"),
        );
        let mut repl = LinearGuard::new(
            ReplDriver::new(session_rel, raw_alloc),
            |mut r| {
                r.cleanup_scratch(cx, fs, raw_alloc);
                r.drop_with(raw_alloc);
            },
        );
        let catalog = load_workspace_catalog(cx, &fs.root())?;
        repl.set_workspace_catalog(catalog);
        if !reset {
            load_snapshot_into_driver(cx, home_dir, snap_rel.as_str(), &mut repl)?;
        }
        let resp = repl.eval_formatted(
            cx, code, reset, edition, format, fs, env, net, host, clock, rng, phases, heap,
        );
        let save_res = save_snapshot_from_driver(cx, home_dir, home_text, snap_rel.as_str(), &repl);

        let ok = resp.ok;
        let write_res = emit_eval_output(cx, out, &resp, json_mode);
        resp.drop_with(raw_alloc);
        match (save_res, write_res) {
            (Ok(()), Ok(())) => {}
            (Err(save_err), Ok(())) => return Err(save_err),
            (Ok(()), Err(write_err)) => return Err(write_err),
            (Err(save_err), Err(write_err)) => {
                bstd::error::ignored(write_err, Ignore::SecondaryOutputError);
                return Err(save_err);
            }
        }
        Ok(if ok { Status::OK } else { Status::FAILED })
    }
}

fn finish_session_reply(
    cx: &Cx,
    out: &Out,
    reply: SessionReply,
    json_mode: bool,
) -> Result<Status, CliError> using alloc: Alloc<'_> {
    match reply {
        SessionReply::Eval(resp) => {
            let ok = resp.ok;
            let res = emit_eval_output(cx, out, &resp, json_mode);
            resp.drop_with(alloc);
            res?;
            Ok(if ok { Status::OK } else { Status::FAILED })
        }
        SessionReply::Error(msg) => {
            let err = CliError::UsageText(crate::format_usage_text(&msg.as_str()));
            msg.free();
            Err(err)
        }
        other @ (SessionReply::Closed | SessionReply::Pong { .. }) => {
            other.free();
            Err(CliError::Text { what: "unexpected reply kind from REPL session worker" })
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "background session worker with explicit capabilities")]
fn serve_session_worker(
    cx: &Cx,
    session_name: &str,
    ws_root_name: &str,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&bstd::net::Net>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    _out: &Out,
    _err: &Out,
    phases: &mut Phases,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let raw_alloc = heap.alloc();
    let home_text = crate::user_home(env)?;
    let home = crate::store::Home::of_env(cx, fs, env)?;
    let home_dir = home.dir();
    ensure_private_repl_dir(cx, home_dir)?;

    let ws_hex = workspace_hash_hex(ws_root_name);
    with alloc = raw_alloc {
        let snap_rel = LinearGuard::new(
            session_snapshot_rel(&ws_hex, session_name).map_err(CliError::Usage)?,
            |s| s.drop_with(raw_alloc),
        );
        let sock_rel = LinearGuard::new(
            session_socket_rel(&ws_hex, session_name).map_err(CliError::Usage)?,
            |s| s.drop_with(raw_alloc),
        );

        if !socket_fits_home(home_text, sock_rel.as_str()) {
            return Err(CliError::Text { what: "REPL session socket path exceeds sun_path limit" });
        }

        let sock_path = Path::new(sock_rel.as_str())?;
        if let Err(e) = home_dir.remove_unsynced(cx, &sock_path, Unsynced::No) {
            bstd::error::ignored(e, Ignore::CleanupSocket);
        }

        let local = Local::beneath(home_dir);
        let mut listener = LinearGuard::new(
            local
                .listen(cx, &sock_path)
                .map_err(|_| CliError::Text { what: "failed binding REPL session socket" })?,
            |l| {
                let _ = l.close(&cx.until(clock.after(CONNECT_TIMEOUT)));
                if let Err(e) = home_dir.remove_unsynced(cx, &sock_path, Unsynced::No) {
                    bstd::error::ignored(e, Ignore::CleanupSocket);
                }
            },
        );
        if !cx.is_simulated() {
            chmod_0600_if_unix(home_text, sock_rel.as_str())?;
        }

        let session_id = rng.next_u64();
        let session_rel = crate::guarded::format_scratch(
            raw_alloc,
            format_args!(".blaze/repl-sessions/w-{session_id}"),
        );
        let mut repl = LinearGuard::new(
            ReplDriver::new(session_rel, raw_alloc),
            |mut r| {
                r.cleanup_scratch(cx, fs, raw_alloc);
                r.drop_with(raw_alloc);
            },
        );
        let catalog = load_workspace_catalog(cx, &fs.root())?;
        repl.set_workspace_catalog(catalog);
        load_snapshot_into_driver(cx, home_dir, snap_rel.as_str(), &mut repl)?;

        let mut last_activity = clock.now();
        let idle_limit = Duration::from_secs(SESSION_IDLE_TIMEOUT_SECS);
        let mut conns_frame = Frame::new(bstd::mem::Tag::Other)
            .map_err(|_| CliError::Text { what: "cannot allocate REPL worker connection frame" })?;

        loop {
            let idle_dur = clock.now().since(last_activity).unwrap_or(Duration::ZERO);
            if idle_dur >= idle_limit {
                break;
            }
            let conn = match listener.accept(&cx.until(clock.after(WORKER_ACCEPT_TICK))) {
                Ok(c) => c,
                Err(e) if matches!(e.kind, NetKind::Stopped(Stopped::Deadline { .. })) => continue,
                Err(_) => break,
            };
            last_activity = clock.now();

            let mut should_close = false;
            let _ = conns_frame.scope(|frame| {
                let raw_line = match read_conn_line(&cx.until(clock.after(RPC_TIMEOUT)), &conn, frame) {
                    Ok(Some(b)) => b,
                    Ok(None) => return,
                    Err(err) => {
                        bstd::error::ignored(err, Ignore::WorkerConnRead);
                        return;
                    }
                };
                let reply = match decode_session_request(raw_line.as_slice()) {
                    Ok(req) => {
                        let out_reply = match &req {
                            SessionRequest::Eval { code, reset, edition, format } => {
                                let resp = repl.eval_formatted(
                                    cx,
                                    code.as_str(),
                                    *reset,
                                    *edition,
                                    *format,
                                    fs,
                                    env,
                                    net,
                                    host,
                                    clock,
                                    rng,
                                    phases,
                                    heap,
                                );
                                if let Err(err) = save_snapshot_from_driver(
                                    cx, home_dir, home_text, snap_rel.as_str(), &repl,
                                ) {
                                    resp.drop_with(raw_alloc);
                                    let msg = bstd::mem::format_in!(frame, "failed saving session snapshot: {err}");
                                    bstd::error::ignored(err, Ignore::SaidInSessionReply);
                                    SessionReply::Error(CompactString::from_str(msg.as_str()))
                                } else {
                                    SessionReply::Eval(resp)
                                }
                            }
                            SessionRequest::Reset => {
                                repl.reset_all(cx, fs);
                                if let Err(err) = save_snapshot_from_driver(
                                    cx, home_dir, home_text, snap_rel.as_str(), &repl,
                                ) {
                                    let msg = bstd::mem::format_in!(frame, "failed saving reset snapshot: {err}");
                                    bstd::error::ignored(err, Ignore::SaidInSessionReply);
                                    SessionReply::Error(CompactString::from_str(msg.as_str()))
                                } else {
                                    SessionReply::Eval(EvalResponse::ok(
                                        0,
                                        Some(CompactString::from_str("session reset")),
                                        CompactString::new(),
                                        CompactString::new(),
                                        0,
                                    ))
                                }
                            }
                            SessionRequest::Ping => {
                                let idle_secs = clock.now().since(last_activity).unwrap_or(Duration::ZERO).as_secs();
                                SessionReply::Pong {
                                    turn: repl.turn(),
                                    bindings: repl.total_bindings() as u64,
                                    items: repl.items_count() as u64,
                                    idle_secs,
                                }
                            }
                            SessionRequest::Close => {
                                if let Err(err) = save_snapshot_from_driver(
                                    cx, home_dir, home_text, snap_rel.as_str(), &repl,
                                ) {
                                    bstd::error::ignored(err, Ignore::SaveOnClose);
                                }
                                should_close = true;
                                SessionReply::Closed
                            }
                        };
                        req.free();
                        out_reply
                    }
                    Err(msg) => SessionReply::Error(msg),
                };
                match encode_session_reply(&reply) {
                    Ok(encoded) => {
                        reply.free();
                        let _ = conn.send_vectored(&cx.until(clock.after(RPC_TIMEOUT)), &[encoded.as_bytes(), b"\n"]);
                        encoded.free();
                    }
                    Err(enc_err) => {
                        reply.free();
                        let err_reply = SessionReply::Error(enc_err);
                        match encode_session_reply(&err_reply) {
                            Ok(encoded) => {
                                let _ = conn.send_vectored(
                                    &cx.until(clock.after(RPC_TIMEOUT)),
                                    &[encoded.as_bytes(), b"\n"],
                                );
                                encoded.free();
                            }
                            Err(err2) => err2.free(),
                        }
                        err_reply.free();
                    }
                }
            });
            if let Err(e) = conn.finish(&cx.until(clock.after(CONNECT_TIMEOUT))) {
                bstd::error::ignored(e, Ignore::FinishConn);
            }
            if should_close {
                break;
            }
        }

        Ok(Status::OK)
    }
}

#[expect(clippy::too_many_arguments, reason = "interactive repl loop with explicit capabilities")]
fn run_interactive_repl(
    cx: &Cx,
    session_name: Option<&str>,
    ws_hex: &[u8; blaze_repl::WORKSPACE_HASH_HEX_LEN],
    reset: bool,
    edition: Option<ReplEdition>,
    format: OutputFormat,
    json_mode: bool,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&bstd::net::Net>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
    phases: &mut Phases,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    use std::io::BufRead as _;

    let raw_alloc = heap.alloc();
    let home_text = crate::user_home(env)?;
    let home = if session_name.is_some() {
        let h = crate::store::Home::of_env(cx, fs, env)?;
        ensure_private_repl_dir(cx, h.dir())?;
        Some(h)
    } else {
        None
    };

    let session_id = rng.next_u64();
    let session_rel =
        crate::guarded::format_scratch(raw_alloc, format_args!(".blaze/repl-sessions/i-{session_id}"));

    with alloc = raw_alloc {
        let snap_rel_val = match session_name {
            Some(n) => Some(session_snapshot_rel(ws_hex, n).map_err(CliError::Usage)?),
            None => None,
        };
        let snap_rel = LinearGuard::new(snap_rel_val, |opt| opt.drop_with(raw_alloc));

        let mut repl = LinearGuard::new(
            ReplDriver::new(session_rel, raw_alloc),
            |mut r| {
                r.cleanup_scratch(cx, fs, raw_alloc);
                r.drop_with(raw_alloc);
            },
        );
        let catalog = load_workspace_catalog(cx, &fs.root())?;
        repl.set_workspace_catalog(catalog);
        if let (Some(h), Some(sr)) = (&home, snap_rel.as_ref())
            && !reset
        {
            load_snapshot_into_driver(cx, h.dir(), sr.as_str(), &mut repl)?;
        }
        if let Some(ed) = edition {
            repl.set_edition(ed);
        }

        let is_tty = out.is_terminal() && !json_mode;
        if is_tty {
            out.line(
                cx,
                "blaze repl — typed relational pipelines (`crates`, `fixpoint`, `sccs`, `BuildSpec`) + persistent JIT Rust (:help, :quit)",
            )?;
        }

        let stdin = std::io::stdin();
        let mut reader = std::io::BufReader::new(stdin.lock());
        let mut line = std::string::String::new();
        loop {
            if is_tty {
                out.write_all(cx, b"blaze> ")?;
                out.flush(cx)?;
            }
            line.clear();
            let n = match reader.read_line(&mut line) {
                Ok(n) => n,
                Err(_) => break,
            };
            if n == 0 {
                break;
            }
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if matches!(trimmed, ":quit" | ":q" | ":exit") {
                break;
            }
            let resp = repl.eval_formatted(
                cx, trimmed, false, None, format, fs, env, net, host, clock, rng, phases, heap,
            );
            let save_res = if let (Some(h), Some(sr)) = (&home, snap_rel.as_ref()) {
                save_snapshot_from_driver(cx, h.dir(), home_text, sr.as_str(), &repl)
            } else {
                Ok(())
            };
            let write_res = emit_eval_output(cx, out, &resp, json_mode);
            resp.drop_with(raw_alloc);
            match (save_res, write_res) {
                (Ok(()), Ok(())) => {}
                (Err(save_err), Ok(())) => return Err(save_err),
                (Ok(()), Err(write_err)) => return Err(write_err),
                (Err(save_err), Err(write_err)) => {
                    bstd::error::ignored(write_err, Ignore::SecondaryOutputError);
                    return Err(save_err);
                }
            }
        }
        Ok(Status::OK)
    }
}

#[expect(clippy::too_many_arguments, reason = "session listing with explicit capabilities")]
fn list_sessions(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    ws_hex: &[u8; blaze_repl::WORKSPACE_HASH_HEX_LEN],
    format: OutputFormat,
    json_mode: bool,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let raw_alloc = heap.alloc();
    let home = crate::store::Home::of_env(cx, fs, env)?;
    let home_dir = home.dir();
    ensure_private_repl_dir(cx, home_dir)?;
    let repl_folder = Path::new(REPL_SESSION_FOLDER)?;
    let ws_prefix = core::str::from_utf8(ws_hex).unwrap_or("");

    with alloc = raw_alloc {
        let mut names: CompactVec<CompactString> = CompactVec::new();
        if let Ok(Some(entries)) = home_dir.entries(cx, &repl_folder) {
            let mut seen = Set::new();
            for i in 0..entries.len() {
                if entries.kind(i) == EntryKind::Dir {
                    continue;
                }
                let fname = entries.name(i);
                let Some(rest) = fname.strip_prefix(ws_prefix).and_then(|s| s.strip_prefix('-')) else {
                    continue;
                };
                let sname = rest
                    .strip_suffix(".blzrepl")
                    .or_else(|| rest.strip_suffix(".sock"));
                if let Some(sname) = sname
                    && validate_session_name(sname).is_ok()
                    && seen.insert(sname)
                {
                    names.push(CompactString::from_str(sname));
                }
            }
            seen.free();
        }
        fn sort_linear_slice<T, F: FnMut(&T, &T) -> core::cmp::Ordering>(
            #[blaze::consumes] slice: &mut [T],
            compare: F,
        ) {
            slice.sort_unstable_by(compare);
        }
        // Pop in ascending order so each row takes ownership of its name.
        sort_linear_slice(names.as_mut_slice(), |a, b| b.as_str().cmp(a.as_str()));

        let cols = ["session", "status", "turn", "bindings", "items", "snapshot"];
        let mut columns = CompactVec::with_capacity(cols.len());
        for c in cols {
            columns.push(CompactString::from_str(c));
        }
        let mut rows = CompactVec::with_capacity(names.len());
        while let Some(name) = names.pop() {
            let Ok(snap_rel) = session_snapshot_rel(ws_hex, name.as_str()) else {
                name.free();
                continue;
            };
            let Ok(sock_rel) = session_socket_rel(ws_hex, name.as_str()) else {
                snap_rel.free();
                name.free();
                continue;
            };
            let has_snap = Path::new(snap_rel.as_str())
                .ok()
                .and_then(|p| home_dir.stat(cx, &p).ok().flatten())
                .is_some();
            let ping = SessionRequest::Ping;
            let ping_res = send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &ping, PING_TIMEOUT);
            ping.free();

            let (status, turn, bindings, items) = match ping_res {
                Ok(reply) => {
                    let info = match &reply {
                        SessionReply::Pong { turn, bindings, items, .. } => {
                            ("warm", *turn as i64, *bindings as i64, *items as i64)
                        }
                        SessionReply::Eval(_) | SessionReply::Closed | SessionReply::Error(_) => {
                            ("persisted", 0, 0, 0)
                        }
                    };
                    reply.free();
                    info
                }
                Err(SessionRpcError::ConnectFailed) => {
                    (if has_snap { "persisted" } else { "stale" }, 0, 0, 0)
                }
                Err(SessionRpcError::Failed(err)) => {
                    bstd::error::ignored(err, Ignore::ProbeSession);
                    (if has_snap { "persisted" } else { "stale" }, 0, 0, 0)
                }
            };
            let mut row = CompactVec::with_capacity(6);
            row.push(CellValue::Text(name));
            row.push(CellValue::Text(CompactString::from_str(status)));
            row.push(CellValue::Int(turn));
            row.push(CellValue::Int(bindings));
            row.push(CellValue::Int(items));
            row.push(CellValue::Bool(has_snap));
            rows.push(row);
            snap_rel.free();
            sock_rel.free();
        }
        names.drop_with_alloc_elems(raw_alloc);

        let tbl = TableValue::new(columns, rows);
        let write_res: Result<(), CliError> = if json_mode {
            let val = tbl.to_data_value(raw_alloc);
            match bstd::json::to_string_in(
                &val,
                bstd::json::WriteOptions::COMPACT,
                raw_alloc,
            ) {
                Ok(rendered) => out.line(cx, rendered.as_str()).map_err(CliError::from),
                Err(_) => Err(CliError::Text { what: "cannot encode sessions as JSON" }),
            }
        } else {
            let rendered = tbl.render_in(format);
            let res = out.line(cx, rendered.as_str()).map_err(CliError::from);
            rendered.free();
            res
        };
        tbl.free();
        write_res?;
        Ok(Status::OK)
    }
}

fn close_session(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    ws_hex: &[u8; blaze_repl::WORKSPACE_HASH_HEX_LEN],
    name: &str,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let raw_alloc = heap.alloc();
    let home = crate::store::Home::of_env(cx, fs, env)?;
    let home_dir = home.dir();
    ensure_private_repl_dir(cx, home_dir)?;
    with alloc = raw_alloc {
        let sock_rel = LinearGuard::new(
            session_socket_rel(ws_hex, name).map_err(CliError::Usage)?,
            |s| s.drop_with(raw_alloc),
        );
        let req = SessionRequest::Close;
        let close_res = send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, PING_TIMEOUT);
        req.free();
        match close_res {
            Ok(reply) => {
                let is_closed = matches!(&reply, SessionReply::Closed);
                reply.free();
                if !is_closed {
                    return Err(CliError::Text { what: "REPL session worker did not acknowledge close" });
                }
            }
            Err(SessionRpcError::ConnectFailed) => {}
            Err(SessionRpcError::Failed(err)) => return Err(err),
        }
        if let Ok(sp) = Path::new(sock_rel.as_str()) {
            let _ = home_dir.remove_unsynced(cx, &sp, Unsynced::No);
        }
        out.line(cx, format_args!("closed session `{name}` (persisted `.blzrepl` retained)"))?;
        Ok(Status::OK)
    }
}

fn reset_named_session(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    ws_hex: &[u8; blaze_repl::WORKSPACE_HASH_HEX_LEN],
    name: &str,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let raw_alloc = heap.alloc();
    let home = crate::store::Home::of_env(cx, fs, env)?;
    let home_dir = home.dir();
    ensure_private_repl_dir(cx, home_dir)?;
    with alloc = raw_alloc {
        let snap_rel = LinearGuard::new(
            session_snapshot_rel(ws_hex, name).map_err(CliError::Usage)?,
            |s| s.drop_with(raw_alloc),
        );
        let sock_rel = LinearGuard::new(
            session_socket_rel(ws_hex, name).map_err(CliError::Usage)?,
            |s| s.drop_with(raw_alloc),
        );
        let req = SessionRequest::Reset;
        let reset_res = send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, PING_TIMEOUT);
        req.free();
        match reset_res {
            Ok(reply) => {
                let outcome = match &reply {
                    SessionReply::Eval(resp) => {
                        if resp.ok {
                            Ok(())
                        } else {
                            Err(CliError::Text { what: "REPL session worker failed to reset session" })
                        }
                    }
                    SessionReply::Error(msg) => {
                        Err(CliError::UsageText(crate::format_usage_text(&msg.as_str())))
                    }
                    SessionReply::Pong { .. } | SessionReply::Closed => {
                        Err(CliError::Text { what: "unexpected reply from REPL session worker on reset" })
                    }
                };
                reply.free();
                outcome?;
            }
            Err(SessionRpcError::ConnectFailed) => {}
            Err(SessionRpcError::Failed(err)) => return Err(err),
        }
        if let Ok(sp) = Path::new(snap_rel.as_str()) {
            match home_dir.remove_unsynced(cx, &sp, Unsynced::No) {
                Ok(()) => {}
                Err(err) if err.kind == FsKind::NotFound => {}
                Err(err) => return Err(CliError::from(err)),
            }
        }
        out.line(cx, format_args!("reset session `{name}`"))?;
        Ok(Status::OK)
    }
}

fn emit_eval_output(
    cx: &Cx,
    out: &Out,
    resp: &EvalResponse,
    json_mode: bool,
) -> Result<(), CliError> using alloc: Alloc<'_> {
    if json_mode {
        let encoded = encode_eval_response_json(resp);
        let res = out.line(cx, encoded.as_str());
        encoded.free();
        res?;
        return Ok(());
    }
    if !resp.stdout.is_empty() {
        out.write_all(cx, resp.stdout.as_bytes())?;
        if !resp.stdout.as_str().ends_with('\n') {
            out.write_all(cx, b"\n")?;
        }
    }
    if let Some(val) = &resp.value {
        out.line(cx, val.as_str())?;
    } else if !resp.ok {
        for d in resp.diagnostics.iter() {
            out.line(cx, format_args!("{}: {}", d.severity.as_str(), d.message.as_str()))?;
        }
        if resp.diagnostics.is_empty() && !resp.stderr.is_empty() {
            out.line(cx, resp.stderr.as_str().trim())?;
        }
    }
    Ok(())
}
