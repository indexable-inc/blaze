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
use bstd::fs::{Dir, EntryKind, FileLock, Fs, FsKind, ReadWrite, Unsynced};
use bstd::host::Host;
use bstd::local::{Local, SOCKET_PATH_MOST};
use bstd::mem::{Bytes, Frame};
use bstd::net::{Conn, NetError, NetKind};
use bstd::out::Out;
use bstd::path::Path;
use bstd::rng::Rng;

use crate::Phases;
use crate::CliError;
use crate::host::pkg_selector::{
    MAX_MANIFEST_BYTES, discover_workspace_member_dirs, try_read_utf8_bounded,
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
    CleanupSocket,
    FinishConn,
    SaidInSessionReply,
    WorkerConnRead,
    SecondaryOutputError,
    SpawnWorkerEnv,
    ProbeSession,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::CleanupSocket => "repl-cleanup-socket: best-effort removal of stale or closed session socket",
            Ignore::FinishConn => "repl-finish-conn: best-effort socket hang-up after frame exchange",
            Ignore::SaidInSessionReply => "repl-said-in-session-reply: snapshot error formatted into structured SessionReply::Error",
            Ignore::WorkerConnRead => "repl-worker-conn-read: client connection closed or errored while reading session request frame",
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
    let Some(root_toml) = try_read_utf8_bounded(
        cx,
        root,
        "Cargo.toml",
        MAX_MANIFEST_BYTES,
        &mut read_buf,
    )? else {
        return Ok(WorkspaceCatalog::empty());
    };

    let ws_edition = parse_workspace_edition(root_toml.0.as_str());
    let member_dirs = LinearGuard::new(
        discover_workspace_member_dirs(cx, root, root_toml.0.as_str())?,
        |dirs| dirs.drop_with_alloc_elems(alloc),
    );
    let mut records = LinearGuard::new(CompactVec::<CrateRecord>::new(), |v| v.drop_with_alloc_elems(alloc));

    let (root_has_lib, root_has_bin) = probe_crate_targets(cx, root, "")?;
    if let Some(rec) = parse_cargo_toml_crate_record(
        "",
        root_toml.0.as_str(),
        ws_edition,
        root_has_lib,
        root_has_bin,
    ) {
        records.push(rec);
    }

    for dir_name in member_dirs.as_slice() {
        let mp = crate::guarded::format_scratch(alloc, format_args!("{}/Cargo.toml", dir_name.as_str()));
        if let Some(toml) = try_read_utf8_bounded(
            cx,
            root,
            mp.as_str(),
            MAX_MANIFEST_BYTES,
            &mut read_buf,
        )? {
            let (has_lib, has_bin) = probe_crate_targets(cx, root, dir_name.as_str())?;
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
    Ok(WorkspaceCatalog::from_crates(LinearGuard::dismiss(records)))
}

fn probe_crate_targets(cx: &Cx, root: &Dir<ReadWrite>, dir: &str) -> Result<(bool, bool), CliError> using alloc: Alloc<'_> {
    let sep = if dir.is_empty() { "" } else { "/" };
    let lib_rel = crate::guarded::format_scratch(alloc, format_args!("{dir}{sep}src/lib.rs"));
    let bin_rel = crate::guarded::format_scratch(alloc, format_args!("{dir}{sep}src/main.rs"));
    let mut probe = Bytes::new_in(cx.frame(), "REPL target probe");
    let mut regular_file = |rel: &str| -> Result<bool, CliError> {
        probe.clear();
        match root.read_range_confined(cx, &Path::new(rel)?, 0, 1, &mut probe) {
            Ok(_) => Ok(true),
            Err(err) if err.kind == FsKind::NotFound => Ok(false),
            Err(err) => Err(err.into()),
        }
    };
    Ok((regular_file(lib_rel.as_str())?, regular_file(bin_rel.as_str())?))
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
        if git_ref.is_some_and(|name| {
            name.is_empty() || name.starts_with('-') || name.len() > 4096 || name.contains('\0')
        }) {
            return Err(CompactString::from_str(
                "invalid git ref for `.changed(ref)` (expected 1–4096 bytes, no NUL or leading dash)",
            ));
        }
        let ws_dir = guard(resolve_workspace_root(self.cx, self.env).map_err(|err| pipeline_error(err))?, alloc);
        let path = blaze_tool_rt::cli_util::env_var(self.env, "PATH")
            .map_err(|err| pipeline_error(err))?
            .filter(|path| !path.is_empty())
            .ok_or_else(|| CompactString::from_str("PATH is required to locate git"))?;
        let status_out = run_git_bounded(
            self.cx,
            ws_dir.0.as_str(),
            path,
            self.clock,
            self.host,
            &["status", "--porcelain=v1", "-uall", "--no-renames", "-z"],
        )?;
        let status = guard(status_out, alloc);
        let base = git_ref.filter(|name| *name != "HEAD");
        let diff = if let Some(name) = base {
            guard(run_git_diff_names(self.cx, ws_dir.0.as_str(), path, self.clock, self.host, name)?, alloc)
        } else {
            guard(CompactString::new(), alloc)
        };
        changed_paths(status.0.as_str(), diff.0.as_str())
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
        crate::host::collect_store_usage_via_blaze(self.heap.shared(), self.host, self.env, query, format)
    }

    fn load_run_telemetry(&mut self) -> Result<RunTelemetry, CompactString> using alloc: Alloc<'_> {
        let root = self.fs.root();
        let mut read_buf = Bytes::new_in(self.cx.frame(), "repl runs telemetry read");
        let profile = try_read_utf8_bounded(
            self.cx, &root, blaze_paths::checkout::PROFILE, MAX_TELEMETRY_BYTES, &mut read_buf,
        ).map_err(|err| pipeline_error(err))?;
        let start = try_read_utf8_bounded(
            self.cx, &root, blaze_paths::checkout::START, MAX_TELEMETRY_BYTES, &mut read_buf,
        ).map_err(|err| pipeline_error(err))?;
        let logical_cores = u32::try_from(self.host.cores().get()).map_err(|err| pipeline_error(err))?;
        Ok(RunTelemetry {
            profile_txt: profile.map(|s| s.dismiss().0),
            start_txt: start.map(|s| s.dismiss().0),
            logical_cores,
        })
    }

    fn load_kpi_ledger(&mut self) -> Result<KpiLedger, CompactString> using alloc: Alloc<'_> {
        let root = self.fs.root();
        let mut read_buf = Bytes::new_in(self.cx.frame(), "repl kpi ledger read");
        let repo = try_read_utf8_bounded(
            self.cx, &root, "tools/orc/kpis.tab", MAX_TELEMETRY_BYTES, &mut read_buf,
        ).map_err(|err| pipeline_error(err))?;
        let local = if crate::host::blaze_home(self.env).map_err(|err| pipeline_error(err))?.is_some()
            || crate::user_home(self.env).map_err(|err| pipeline_error(err))?.is_some()
        {
            let home = crate::store::Home::of_env(self.cx, self.fs, self.env).map_err(|err| pipeline_error(err))?;
            try_read_utf8_bounded(
                self.cx, home.dir(), "orc/kpis.tab", MAX_TELEMETRY_BYTES, &mut read_buf,
            ).map_err(|err| pipeline_error(err))?
        } else {
            None
        };
        Ok(KpiLedger {
            repo_tab: repo.map(|s| s.dismiss().0),
            local_tab: local.map(|s| s.dismiss().0),
        })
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
        let ws_dir = guard(resolve_workspace_root(self.cx, self.env).map_err(|err| pipeline_error(err))?, alloc);
        let schedule = interleaved_schedule_in(req.pairs, req.seed);
        let mut obs = CompactVec::new();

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
        // Keep machine output clean and preserve arguments after the passthrough marker.
        let mut final_argv: Scratch<'_, &str> = Scratch::new();
        let insert_at = argv_owned.iter().position(|w| w.as_ref() == "--").unwrap_or(argv_owned.len());
        final_argv.extend_from_iter(argv_owned.iter().take(insert_at).map(|w| w.as_ref()));
        final_argv.push("--color");
        final_argv.push("never");
        final_argv.extend_from_iter(argv_owned.iter().skip(insert_at).map(|w| w.as_ref()));

        let started = self.phases.now();
        let sub_args = final_argv.as_slice().get(1..).unwrap_or(&[]);
        let result = crate::host::run_sibling_blaze_capture(self.host, self.env, sub_args, None, self.heap.shared());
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

// -z keeps spaces, tabs and embedded newlines verbatim. --no-renames makes
// each side of a rename an independent record, including cross-crate moves.
fn changed_paths(status: &str, diff: &str) -> Result<CompactVec<CompactString>, CompactString> using alloc: Alloc<'_> {
    let mut paths = Scratch::new();
    for (mut text, has_status) in [(status, true), (diff, false)] {
        while !text.is_empty() {
            let (record, rest) = text.split_once('\0')
                .ok_or_else(|| CompactString::from_str("unterminated git path record"))?;
            let path = if has_status {
                record.get(2..).and_then(|s| s.strip_prefix(' '))
            } else {
                Some(record)
            }.filter(|s| !s.is_empty()).ok_or_else(|| CompactString::from_str("invalid git path record"))?;
            if paths.len() >= MAX_GIT_PATHS {
                return Err(CompactString::from_str("git path record limit exceeded"));
            }
            paths.push(path);
            text = rest;
        }
    }
    paths.as_mut_slice().sort_unstable();
    paths.dedup();
    let mut out = CompactVec::new();
    for &path in paths.iter() {
        out.push(CompactString::from_str(path));
    }
    Ok(out)
}

#[cfg(test)]
#[test]
fn changed_paths_preserve_git_framing() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        match changed_paths("?? z\nfile\0 M  x \0", " x \0") {
            Ok(paths) => {
                let framed = paths.iter().map(|s| s.as_str()).eq([" x ", "z\nfile"]);
                paths.drop_with_alloc_elems(alloc);
                assert!(framed);
            }
            Err(err) => panic!("{}", guard(err, alloc).0.as_str()),
        }
        let mut repeated = guard(String::new(), alloc);
        for _ in 0..=MAX_GIT_PATHS {
            repeated.0.push_str("x\0");
        }
        for (status, diff) in [(" M truncated", ""), ("", repeated.as_str())] {
            match changed_paths(status, diff) {
                Ok(paths) => {
                    paths.drop_with_alloc_elems(alloc);
                    panic!("accepted invalid git path records");
                }
                Err(err) => err.drop_with(alloc),
            }
        }
    }
}

fn first_meaningful_line(text: &str) -> Option<&str> {
    text.lines().map(str::trim).find(|l| !l.is_empty())
}

const MAX_GIT_OUTPUT_BYTES: usize = 4 * 1024 * 1024;
const MAX_GIT_PATHS: usize = 65_536;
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
    let spawner = host.spawner().map_err(|err| pipeline_error(err))?;
    let args = ["-c", cmd];
    let mut env_pairs = Scratch::with_capacity(5);
    env_pairs.push(("BLAZE_AB_REV", rev));
    env_pairs.push(("BLAZE_AB_SIDE", side));
    for key in ["PATH", "HOME", "BLAZE_HOME"] {
        if let Some(val) = blaze_tool_rt::cli_util::env_var(host_env, key).map_err(|err| pipeline_error(err))? {
            env_pairs.push((key, val));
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
        own_group: true,
        parent_death: bstd::procs::ParentDeath::STRONGEST,
    };
    let started = phases.now();
    let bstd::procs::Started { child, .. } = spawner.start(cx, &spec).map_err(|err| pipeline_error(err))?;
    let deadline = clock.after(AB_SINGLE_RUN_TIMEOUT);
    let exit = match child.wait(deadline) {
        Ok(bstd::procs::Waited::Ended(exit)) => exit,
        Ok(bstd::procs::Waited::Running(still)) => {
            still.kill().map_err(|err| pipeline_error(err))?;
            return Err(CompactString::from_str("`runs.ab(...)` single run timed out after 120s"));
        }
        Err(err) => return Err(pipeline_error(err)),
    };
    let elapsed_ms = Duration::from_nanos(phases.since(started)).as_secs_f64() * 1_000.0;
    if exit != bstd::procs::Exit::Exited(0) {
        let mut msg = CompactString::from_str("`runs.ab(...)` command exited non-zero for rev `");
        msg.push_str(rev);
        msg.push('`');
        return Err(msg);
    }
    Ok(elapsed_ms)
}

fn pipeline_error(err: impl core::fmt::Display) -> CompactString using alloc: Alloc<'_> {
    CompactString::from_str(crate::format_usage_text(&err).as_str())
}

fn resolve_workspace_root(cx: &Cx, env: Option<&Env>) -> Result<String, CliError> using alloc: Alloc<'_> {
    if cx.is_simulated() {
        let pwd = blaze_tool_rt::cli_util::env_var(env, "PWD")
            .map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;
        return Ok(String::from_str(pwd.filter(|s| !s.is_empty()).unwrap_or(".")));
    }
    let cwd = std::env::current_dir().map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;
    let root = cwd.to_str().ok_or(CliError::Usage("workspace path is not UTF-8"))?;
    Ok(String::from_str(root))
}

fn run_git_bounded(
    cx: &Cx,
    ws_dir: &str,
    path: &str,
    clock: &Clock,
    host: &Host,
    args: &[&str],
) -> Result<CompactString, CompactString> using alloc: Alloc<'_> {
    let spawner = host.spawner().map_err(|err| pipeline_error(err))?;
    let spec = bstd::procs::RunSpec {
        program: "git",
        arg0: None,
        args,
        env: &[("PATH", path)],
        dir: ws_dir,
        streams: bstd::procs::Streams::PIPED,
        own_group: true,
        parent_death: bstd::procs::ParentDeath::STRONGEST,
    };
    let bstd::procs::Started { child, pipes } = spawner
        .start(cx, &spec)
        .map_err(|err| pipeline_error(err))?;
    let deadline = clock.after(Duration::from_secs(5));
    let mut stdout_buf = Bytes::new_in(cx.frame(), "git stdout");
    let mut stderr_buf = Bytes::new_in(cx.frame(), "git stderr");
    let mut chunk = [0u8; 8192];
    // Drain both pipes in bounded turns so a full stderr cannot stall stdout.
    // A linked Run kills and reaps its process group if dropped on a read error.
    let (Some(stdout), Some(stderr)) = (pipes.stdout, pipes.stderr) else {
        return Err(CompactString::from_str("missing git output pipe"));
    };
    let mut streams = [(Some(stdout), &mut stdout_buf), (Some(stderr), &mut stderr_buf)];
    while streams.iter().any(|(pipe, _)| pipe.is_some()) {
        for (pipe, buf) in &mut streams {
            let Some(open) = pipe.as_ref() else { continue };
            if clock.now().deadline() >= deadline {
                return Err(CompactString::from_str("`git` timed out after 5s reading output"));
            }
            let slice = clock.after(Duration::from_millis(2)).min(deadline);
            match open.read(&mut chunk, slice).map_err(|err| pipeline_error(err))? {
                bstd::procs::Read::Bytes(n) => {
                    if buf.len().saturating_add(n) > MAX_GIT_OUTPUT_BYTES {
                        return Err(CompactString::from_str("`git` output exceeded 4 MiB limit"));
                    }
                    let bytes = chunk.get(..n).ok_or_else(|| CompactString::from_str("invalid git pipe read length"))?;
                    buf.try_extend(bytes).map_err(|err| pipeline_error(err))?;
                }
                bstd::procs::Read::Closed => *pipe = None,
                bstd::procs::Read::Deadline => {}
            }
        }
    }
    drop(streams);
    let exit = match child.wait(deadline) {
        Ok(bstd::procs::Waited::Ended(exit)) => exit,
        Ok(bstd::procs::Waited::Running(still)) => {
            still.kill().map_err(|err| pipeline_error(err))?;
            return Err(CompactString::from_str("`git` timed out after 5s"));
        }
        Err(err) => return Err(pipeline_error(err)),
    };
    if exit != bstd::procs::Exit::Exited(0) {
        let detail = core::str::from_utf8(stderr_buf.as_slice())
            .map_err(|err| pipeline_error(format_args!("`git` failed with invalid UTF-8 on stderr: {err}")))?
            .trim();
        let mut msg = CompactString::from_str("`git` failed");
        if !detail.is_empty() {
            msg.push_str(": ");
            msg.push_str(detail);
        }
        return Err(msg);
    }
    let out_str = core::str::from_utf8(stdout_buf.as_slice())
        .map_err(|err| pipeline_error(format_args!("`git` stdout was not valid UTF-8: {err}")))?;
    Ok(CompactString::from_str(out_str))
}

fn run_git_diff_names(
    cx: &Cx,
    ws_dir: &str,
    path: &str,
    clock: &Clock,
    host: &Host,
    git_ref: &str,
) -> Result<CompactString, CompactString> using alloc: Alloc<'_> {
    // Resolve the user-supplied ref to a verified commit OID before invoking `git diff`.
    let commit = crate::guarded::format_scratch(alloc, format_args!("{git_ref}^{{commit}}"));
    let oid_out = run_git_bounded(
        cx,
        ws_dir,
        path,
        clock,
        host,
        &["rev-parse", "--verify", "--end-of-options", commit.as_str()],
    )?;
    let resolved_oid = oid_out.as_str().trim();
    if !matches!(resolved_oid.len(), 40 | 64) || !resolved_oid.bytes().all(|b| b.is_ascii_hexdigit()) {
        oid_out.free();
        return Err(CompactString::from_str("invalid resolved git commit OID"));
    }
    let diff_res = run_git_bounded(
        cx,
        ws_dir,
        path,
        clock,
        host,
        &["diff", "--name-only", "--no-renames", "-z", resolved_oid, "--"],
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

fn session_home<'a>(
    env: Option<&Env>,
    alloc: Alloc<'a>,
) -> Result<Option<crate::guarded::Guarded<'a, String>>, CliError> {
    if let Some(path) = crate::host::blaze_home(env)? {
        return Ok(Some(with alloc = alloc { guard(String::from_str(path.trim_end_matches('/')), alloc) }));
    }
    Ok(crate::user_home(env)?.map(|home| {
        crate::guarded::format_scratch(alloc, format_args!("{}/{}", home.trim_end_matches('/'), crate::store::HOME_FOLDER))
    }))
}

// Hold ownership across load, mutation and publication. A failed connection
// alone never proves the socket is stale or that disk state can be modified.
fn lock_session(
    cx: &Cx,
    clock: &Clock,
    home: &Dir<ReadWrite>,
    socket: &str,
    connect_error: Option<NetError>,
) -> Result<bstd::fs::FileLock, CliError> {
    let name = blaze_own::text::format(cx.frame(), format_args!("{socket}.lock"));
    let path = Path::new(name.as_str())?;
    home.lock_exclusive(&cx.until(clock.after(PING_TIMEOUT)), &path).map_err(|err| {
        match connect_error {
            Some(cause) => CliError::UsageText(crate::format_usage_text(&format_args!(
                "session lock: {err}, connecting to worker: {cause}",
            ))),
            None => CliError::from(err),
        }
    })
}

#[cfg(unix)]
fn private_mode() -> Result<bstd::fs::FileMode, CliError> {
    bstd::fs::FileMode::new(0o600)
        .map_err(|err| CliError::context("invalid private session mode", err))
}

fn ensure_private_repl_dir(cx: &Cx, home_dir: &Dir<ReadWrite>) -> Result<(), CliError> {
    let repl_folder = Path::new(REPL_SESSION_FOLDER)?;
    if !matches!(home_dir.look(cx, &repl_folder)?.look.kind, EntryKind::Dir | EntryKind::Gone) {
        return Err(CliError::Usage("expected a real directory for REPL sessions"));
    }
    home_dir.make_private(cx, &repl_folder)
        .map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;
    Ok(())
}

fn socket_fits_home(home_text: Option<&str>, sock_rel: &str) -> bool {
    let Some(home) = home_text else { return false };
    let total = home.len().saturating_add(sock_rel.len()).saturating_add(2);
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
    match home_dir.read_range_confined(cx, &path, 0, MAX_SESSION_FRAME_BYTES + 1, &mut bytes) {
        Ok(_) => {}
        Err(err) if err.kind == FsKind::NotFound => return Ok(()),
        Err(err) => return Err(CliError::from(err)),
    }
    if bytes.len() > MAX_SESSION_FRAME_BYTES {
        return Err(CliError::Text { what: "REPL `.blzrepl` snapshot exceeds MAX_SESSION_FRAME_BYTES" });
    }
    let text = core::str::from_utf8(bytes.as_slice())
        .map_err(|err| CliError::context("corrupt `.blzrepl` snapshot: invalid UTF-8", err))?;
    let catalog = driver.workspace_catalog().ok_or(CliError::Text { what: "missing REPL snapshot catalog" })?;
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
    owner: &FileLock,
    snap_rel: &str,
    driver: &ReplDriver<'_, 'static>,
) -> Result<(), CliError> using alloc: Alloc<'_> {
    let catalog = driver.workspace_catalog().ok_or(CliError::Text { what: "missing REPL snapshot catalog" })?;
    let path = Path::new(snap_rel)?;
    let (json, _stats) = encode_session_snapshot_json(
        driver.pipeline_env(),
        catalog,
        driver.edition(),
        driver.turn(),
    );
    if json.as_bytes().len() > MAX_SESSION_FRAME_BYTES {
        json.free();
        return Err(CliError::Text { what: "REPL snapshot exceeds the session size limit" });
    }
    // The native lock publishes via a private 0600 temporary under the pinned root.
    let pub_res = owner.publish_synced(cx, &path, json.as_bytes());
    json.free();
    pub_res?;
    Ok(())
}

#[cfg(test)]
#[test]
fn corrupt_snapshot_does_not_replace_live_state() {
    use bstd::io::{Io, Limits, SimWorld};
    let io = Io::simulated(SimWorld::new(73, Limits::USUAL));
    let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
    let Ok(fs) = io.need_fs() else { panic!("filesystem") };
    let root = fs.root();
    let alloc = blaze_own::testing::heap().alloc();
    let rel = "session.blzrepl";
    let Ok(path) = Path::new(rel) else { panic!("snapshot path") };
    with alloc = alloc {
        let scratch = crate::guarded::format_scratch(alloc, format_args!("scratch"));
        let mut driver = LinearGuard::new(ReplDriver::new(scratch, alloc), |d| d.drop_with(alloc));
        driver.set_workspace_catalog(WorkspaceCatalog::empty());
        driver.set_edition(ReplEdition::Blaze2026_11);
        let Ok(lock) = Path::new("session.lock") else { panic!("lock path") };
        let Ok(owner) = root.lock_exclusive(&cx, &lock) else { panic!("lock") };
        assert!(save_snapshot_from_driver(&cx, &owner, rel, &driver).is_ok(), "save");
        assert!(owner.unlock(&cx).is_ok(), "unlock");
        driver.set_edition(ReplEdition::Rust2024);
        assert!(load_snapshot_into_driver(&cx, &root, rel, &mut driver).is_ok(), "reload");
        assert_eq!(driver.edition(), ReplEdition::Blaze2026_11);
        for bad in [b"{".as_slice(), &[0xff]] {
            assert!(root.publish_unsynced(&cx, &path, bstd::fs::Content::bytes(bad), Unsynced::No).is_ok(),
                "seed corruption");
            assert!(load_snapshot_into_driver(&cx, &root, rel, &mut driver).is_err());
            assert_eq!(driver.edition(), ReplEdition::Blaze2026_11);
            assert!(driver.workspace_catalog().is_some());
        }
    }
}

fn read_conn_line<'f>(cx: &Cx, conn: &Conn, frame: &'f Frame) -> Result<Option<Bytes<'f>>, CliError> {
    let mut buf = Bytes::new_in(frame, "repl socket frame");
    let mut checked = 0;
    let max_with_nl = MAX_SESSION_FRAME_BYTES + 1;
    loop {
        if let Some(pos) = buf.as_slice().iter().enumerate().skip(checked)
            .find_map(|(i, &b)| (b == b'\n').then_some(i))
        {
            if pos > MAX_SESSION_FRAME_BYTES {
                return Err(CliError::Text { what: "REPL session frame exceeded MAX_SESSION_FRAME_BYTES" });
            }
            if pos + 1 != buf.len() {
                return Err(CliError::Text { what: "unexpected data after REPL session frame" });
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
            .map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;
        if n == 0 {
            if buf.is_empty() {
                return Ok(None);
            }
            return Err(CliError::Text { what: "truncated REPL session frame before newline" });
        }
    }
}

enum SessionRpcError {
    ConnectFailed(Option<NetError>),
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
    let entry = home_dir.look(cx, &sock_path)
        .map_err(|err| SessionRpcError::Failed(CliError::from(err)))?;
    match entry.look.kind {
        EntryKind::Gone => return Err(SessionRpcError::ConnectFailed(None)),
        EntryKind::Other => {}
        EntryKind::Dir | EntryKind::File | EntryKind::Link | EntryKind::Unknown => {
            return Err(SessionRpcError::Failed(CliError::Usage("invalid REPL socket entry")));
        }
    }
    let local = Local::beneath(home_dir).connect_only();
    let conn = local
        .connect(&cx.until(clock.after(CONNECT_TIMEOUT)), &sock_path)
        .map_err(|err| SessionRpcError::ConnectFailed(Some(err)))?;
    let payload = match encode_session_request(req) {
        Ok(p) => p,
        Err(err) => {
            if let Err(e) = conn.finish(&cx.until(clock.after(CONNECT_TIMEOUT))) {
                bstd::error::ignored(e, Ignore::FinishConn);
            }
            let msg = crate::format_usage_text(&err.as_str());
            err.free();
            return Err(SessionRpcError::Failed(CliError::UsageText(msg)));
        }
    };
    let send_res = conn.send_vectored(&cx.until(clock.after(timeout)), &[payload.as_bytes(), b"\n"]);
    payload.free();
    if let Err(err) = send_res {
        if let Err(e) = conn.finish(&cx.until(clock.after(CONNECT_TIMEOUT))) {
            bstd::error::ignored(e, Ignore::FinishConn);
        }
        return Err(SessionRpcError::Failed(CliError::UsageText(crate::format_usage_text(&err))));
    }
    let read_res = read_conn_line(&cx.until(clock.after(timeout)), &conn, cx.frame());
    let finish = conn.finish(&cx.until(clock.after(CONNECT_TIMEOUT)));
    let raw_reply = match read_res {
        Ok(reply) => reply,
        Err(err) => {
            if let Err(e) = finish {
                bstd::error::ignored(e, Ignore::FinishConn);
            }
            return Err(SessionRpcError::Failed(err));
        }
    };
    finish.map_err(|err| SessionRpcError::Failed(CliError::UsageText(crate::format_usage_text(&err))))?;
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
) -> bool using alloc: Alloc<'_> {
    let Ok(spawner) = host.spawner() else { return false };
    let Ok(exe) = host.exe() else { return false };
    let mut vars = Scratch::with_capacity(3);
    for key in ["HOME", "BLAZE_HOME", "PATH"] {
        match blaze_tool_rt::cli_util::env_var(env, key) {
            Ok(Some(value)) => vars.push((key, value)),
            Ok(None) => {}
            Err(err) => {
                bstd::error::ignored(err, Ignore::SpawnWorkerEnv);
                return false;
            }
        }
    }
    let args = ["repl", "--serve-session", session_name, "--workspace", workspace_root];
    let spec = bstd::procs::DetachedSpec {
        program: exe.as_ref(),
        args: &args,
        env: vars.as_slice(),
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
    input: Option<&bstd::input::In>,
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
    let parsed = match blaze_tool_rt::entry::parse::<core::convert::Infallible>(args, raw_alloc) {
        Ok(bstd::cli::ParseOutcome::Matched(p)) => p,
        Ok(bstd::cli::ParseOutcome::Help { command, path }) => {
            let help = bstd::cli::format_help_with_path_in(command, path.as_slice(), out.is_terminal(), raw_alloc)
                .map_err(|err| CliError::context("cannot allocate REPL help", err))?;
            out.write_all(cx, help.as_bytes())?;
            return Ok(Status::OK);
        }
        Ok(bstd::cli::ParseOutcome::Version { name, version }) => {
            out.line(cx, format_args!("{name} {version}"))?;
            return Ok(Status::OK);
        }
        Err(error) => return Err(CliError::UsageText(crate::format_usage_text(&error))),
    };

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
        guard(resolve_workspace_root(cx, env)?, raw_alloc)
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

    let env_session = blaze_tool_rt::cli_util::env_var(env, "BLAZE_SESSION")
        .map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;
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
        return close_session(cx, fs, env, clock, &ws_hex, name, json_mode, out, heap);
    }

    // Determine code snippet for `-e` / `blaze eval <expr>`.
    let mut buf = Bytes::new_in(cx.frame(), "eval stdin");
    let eval_code = if let Some(expr) = parsed.opt("eval") {
        Some(expr)
    } else if sub == "eval" {
        if let Some(pos) = parsed.positional(0) {
            Some(pos)
        } else if flag_reset {
            None
        } else {
            // Read expression from stdin for `echo '...' | blaze eval`.
            use bstd::io::ReadSome;
            let mut input = crate::ToolInput(input.ok_or(bstd::io::Missing { capability: "input" })?);
            while buf.len() <= MAX_SESSION_FRAME_BYTES {
                let start = buf.len();
                let remaining = MAX_SESSION_FRAME_BYTES + 1 - start;
                let slot = buf.grow_zeroed(remaining.min(8192))
                    .map_err(|err| CliError::context("reserving eval input", err))?;
                let n = input.read_some(cx, slot)?;
                buf.truncate(start + n);
                if n == 0 {
                    break;
                }
            }
            Some(core::str::from_utf8(buf.as_slice())
                .map_err(|err| CliError::context("eval input is not UTF-8", err))?)
        }
    } else {
        None
    };

    // `--reset` alone without an expression: reset named session snapshot + warm worker.
    if flag_reset && eval_code.is_none() {
        let Some(name) = session_name else {
            return Err(CliError::Usage("`--reset` without an expression requires `--session <name>`"));
        };
        return reset_named_session(cx, fs, env, clock, &ws_hex, name, json_mode, out, heap);
    }

    // Non-interactive single-expression evaluation (`blaze repl -e '...'` or `blaze eval '...'`).
    if let Some(code) = eval_code {
        if code.len() > MAX_SESSION_FRAME_BYTES {
            return Err(CliError::Usage("REPL input exceeds the session frame limit"));
        }
        // Reject before a direct --reset can replace the previous snapshot.
        blaze_repl::validate_session_code(code).map_err(CliError::Usage)?;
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
        input.ok_or(bstd::io::Missing { capability: "input" })?,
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
        let resp = LinearGuard::new(resp, |r| r.drop_with(raw_alloc));
        emit_eval_output(cx, out, &resp, json_mode)?;
        Ok::<Status, CliError>(if resp.ok { Status::OK } else { Status::FAILED })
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
    let home_path = session_home(env, raw_alloc)?;
    let home_text = home_path.as_ref().map(|path| path.as_str());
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
        let mut connect_error = None;
        if !cx.is_simulated() && socket_fits_home(home_text, sock_rel.as_str()) {
            match send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, RPC_TIMEOUT) {
                Ok(reply) => return finish_session_reply(cx, out, reply, json_mode),
                Err(SessionRpcError::Failed(err)) => {
                    // Request may already have been delivered to the live worker — never retry or
                    // unlink a live socket!
                    return Err(err);
                }
                Err(SessionRpcError::ConnectFailed(cause)) => connect_error = cause,
            }

            if try_spawn_session_worker(cx, host, env, ws_root_name, session_name) {
                for _ in 0..WORKER_START_POLL_STEPS {
                    match send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, RPC_TIMEOUT) {
                        Ok(reply) => return finish_session_reply(cx, out, reply, json_mode),
                        Err(SessionRpcError::Failed(err)) => return Err(err),
                        Err(SessionRpcError::ConnectFailed(cause)) => {
                            connect_error = cause.or(connect_error);
                            clock.sleep(cx, WORKER_START_POLL_DELAY)
                                .map_err(|err| CliError::context("session worker startup interrupted", err))?;
                        }
                    }
                }
            }
        }
        drop(req);
        let owner = lock_session(cx, clock, home_dir, sock_rel.as_str(), connect_error)?;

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
        let save_res = save_snapshot_from_driver(cx, &owner, snap_rel.as_str(), &repl);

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
        owner.unlock(cx)?;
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
    let home_path = session_home(env, raw_alloc)?;
    let home_text = home_path.as_ref().map(|path| path.as_str());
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

        let owner = lock_session(cx, clock, home_dir, sock_rel.as_str(), None)?;
        let sock_path = Path::new(sock_rel.as_str())?;
        match home_dir.look(cx, &sock_path)?.look.kind {
            EntryKind::Gone => {}
            EntryKind::Other => match home_dir.remove_unsynced(cx, &sock_path, Unsynced::No) {
                Ok(()) => {}
                Err(err) if err.kind == FsKind::NotFound => {}
                Err(err) => return Err(err.into()),
            },
            EntryKind::Dir | EntryKind::File | EntryKind::Link | EntryKind::Unknown => {
                return Err(CliError::Usage("invalid REPL socket entry"));
            }
        }

        let local = Local::beneath(home_dir);
        let mut listener = LinearGuard::new(
            local
                .listen(cx, &sock_path)
                .map_err(|err| CliError::context("failed binding REPL session socket", err))?,
            |l| {
                if let Err(err) = l.close(&cx.until(clock.after(CONNECT_TIMEOUT))) {
                    bstd::error::ignored(err, Ignore::FinishConn);
                }
                if let Err(e) = home_dir.remove_unsynced(cx, &sock_path, Unsynced::No) {
                    bstd::error::ignored(e, Ignore::CleanupSocket);
                }
            },
        );
        #[cfg(unix)]
        home_dir.set_mode_unsynced(cx, &sock_path, private_mode()?, Unsynced::No)?;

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
            .map_err(|err| CliError::context("cannot allocate REPL worker connection frame", err))?;

        loop {
            let idle_dur = clock.now().since(last_activity).unwrap_or(Duration::ZERO);
            if idle_dur >= idle_limit {
                break;
            }
            let conn = match listener.accept(&cx.until(clock.after(WORKER_ACCEPT_TICK))) {
                Ok(c) => c,
                Err(e) if matches!(e.kind, NetKind::Stopped(Stopped::Deadline { .. })) => continue,
                Err(err) => return Err(CliError::UsageText(crate::format_usage_text(&err))),
            };
            let idle_secs = clock.now().since(last_activity).unwrap_or(Duration::ZERO).as_secs();
            last_activity = clock.now();

            let mut shutdown = None;
            let sent = conns_frame.scope(|frame| -> Result<(), CliError> {
                let raw_line = match read_conn_line(&cx.until(clock.after(RPC_TIMEOUT)), &conn, frame) {
                    Ok(Some(b)) => b,
                    Ok(None) => return Ok(()),
                    Err(err) => {
                        bstd::error::ignored(err, Ignore::WorkerConnRead);
                        return Ok(());
                    }
                };
                let reply = match decode_session_request(raw_line.as_slice()) {
                    Ok(req) => {
                        let out_reply = match &req {
                            SessionRequest::Eval { code, reset, edition, format } => {
                                // A cold reset starts with a fresh driver's edition.
                                if *reset {
                                    repl.set_edition(ReplEdition::Rust2024);
                                }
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
                                    cx, &owner, snap_rel.as_str(), &repl,
                                ) {
                                    shutdown = Some(Status::FAILED);
                                    resp.drop_with(raw_alloc);
                                    let msg = crate::guarded::format_scratch(raw_alloc, format_args!("failed saving session snapshot: {err}"));
                                    bstd::error::ignored(err, Ignore::SaidInSessionReply);
                                    SessionReply::Error(CompactString::from_str(msg.as_str()))
                                } else {
                                    SessionReply::Eval(resp)
                                }
                            }
                            SessionRequest::Reset => {
                                repl.reset_all(cx, fs);
                                repl.set_edition(ReplEdition::Rust2024);
                                if let Err(err) = save_snapshot_from_driver(
                                    cx, &owner, snap_rel.as_str(), &repl,
                                ) {
                                    shutdown = Some(Status::FAILED);
                                    let msg = crate::guarded::format_scratch(raw_alloc, format_args!("failed saving reset snapshot: {err}"));
                                    bstd::error::ignored(err, Ignore::SaidInSessionReply);
                                    SessionReply::Error(CompactString::from_str(msg.as_str()))
                                } else {
                                    SessionReply::Eval(reset_response())
                                }
                            }
                            SessionRequest::Ping => {
                                match (u64::try_from(repl.total_bindings()), u64::try_from(repl.items_count())) {
                                    (Ok(bindings), Ok(items)) => SessionReply::Pong {
                                        turn: repl.turn(), bindings, items, idle_secs,
                                    },
                                    (Err(_), _) | (Ok(_), Err(_)) => SessionReply::Error(
                                        CompactString::from_str("session counts exceed the wire format"),
                                    ),
                                }
                            }
                            SessionRequest::Close => {
                                match save_snapshot_from_driver(cx, &owner, snap_rel.as_str(), &repl) {
                                    Ok(()) => {
                                        shutdown = Some(Status::OK);
                                        SessionReply::Closed
                                    }
                                    Err(err) => {
                                        shutdown = Some(Status::FAILED);
                                        let msg = crate::guarded::format_scratch(raw_alloc, format_args!("failed saving session on close: {err}"));
                                        bstd::error::ignored(err, Ignore::SaidInSessionReply);
                                        SessionReply::Error(CompactString::from_str(msg.as_str()))
                                    }
                                }
                            }
                        };
                        req.free();
                        out_reply
                    }
                    Err(msg) => SessionReply::Error(msg),
                };
                let encoded = encode_session_reply(&reply);
                reply.free();
                let payload = match encoded {
                    Ok(payload) => payload,
                    Err(msg) => {
                        let error = SessionReply::Error(msg);
                        let result = encode_session_reply(&error);
                        error.free();
                        result.map_err(|msg| {
                            let err = CliError::UsageText(crate::format_usage_text(&msg.as_str()));
                            msg.free();
                            err
                        })?
                    }
                };
                let result = conn.send_vectored(&cx.until(clock.after(RPC_TIMEOUT)), &[payload.as_bytes(), b"\n"]);
                payload.free();
                result.map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))
            });
            let finish = conn.finish(&cx.until(clock.after(CONNECT_TIMEOUT)));
            if let Some(status) = shutdown {
                sent?;
                finish.map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;
                drop(listener);
                owner.unlock(cx)?;
                return Ok(status);
            }
            // A timed-out probe must not evict a live worker and its ephemeral cells.
            if let Err(err) = sent {
                bstd::error::ignored(err, Ignore::FinishConn);
            }
            if let Err(err) = finish {
                bstd::error::ignored(err, Ignore::FinishConn);
            }
        }

        drop(listener);
        owner.unlock(cx)?;
        Ok(Status::OK)
    }
}

// Keep lexical state across physical lines so a long cell is scanned only once.
struct CellBalance<'a> {
    closers: Scratch<'a, char>,
    comments: usize,
    quoted: bool,
    raw_hashes: Option<usize>,
}

impl<'a> CellBalance<'a> {
    const MAX_DEPTH: usize = 256;

    fn new() -> Self using alloc: Alloc<'a> {
        Self { closers: Scratch::new(), comments: 0, quoted: false, raw_hashes: None }
    }

    fn needs_more(&mut self, line: &str) -> Result<bool, &'static str> using alloc: Alloc<'a> {
        let mut chars = line.chars().peekable();
        while let Some(c) = chars.next() {
            if self.comments != 0 {
                if c == '/' && chars.next_if_eq(&'*').is_some() {
                    if self.comments >= Self::MAX_DEPTH {
                        return Err("REPL comment nesting limit exceeded");
                    }
                    self.comments += 1;
                } else if c == '*' && chars.next_if_eq(&'/').is_some() {
                    self.comments -= 1;
                }
            } else if let Some(hashes) = self.raw_hashes {
                if c == '"' && (0..hashes).all(|_| chars.next_if_eq(&'#').is_some()) {
                    self.raw_hashes = None;
                }
            } else if self.quoted {
                if c == '\\' {
                    let _escaped = chars.next();
                } else if c == '"' {
                    self.quoted = false;
                }
            } else {
                match c {
                    '/' if chars.next_if_eq(&'/').is_some() => break,
                    '/' if chars.next_if_eq(&'*').is_some() => self.comments = 1,
                    '"' => self.quoted = true,
                    'r' => {
                        let mut hashes = 0;
                        while chars.next_if_eq(&'#').is_some() {
                            hashes += 1;
                        }
                        if chars.next_if_eq(&'"').is_some() {
                            self.raw_hashes = Some(hashes);
                        }
                    }
                    '\'' => {
                        // A lifetime lacks a closing apostrophe. Only consume literal payloads.
                        let mut probe = chars.clone();
                        if probe.next() == Some('\\') {
                            let _escaped = probe.next();
                        }
                        if probe.next() == Some('\'') {
                            chars = probe;
                        }
                    }
                    '(' | '[' | '{' if self.closers.len() >= Self::MAX_DEPTH => {
                        return Err("REPL delimiter nesting limit exceeded");
                    }
                    '(' => self.closers.push(')'),
                    '[' => self.closers.push(']'),
                    '{' => self.closers.push('}'),
                    ')' | ']' | '}' => {
                        if self.closers.pop() != Some(c) {
                            // Submit mismatches for diagnostics without consuming another cell.
                            self.closers.clear();
                            return Ok(false);
                        }
                    }
                    _ordinary_char => {}
                }
            }
        }
        Ok(self.quoted || self.raw_hashes.is_some() || self.comments != 0 || !self.closers.is_empty())
    }
}

#[cfg(test)]
#[test]
fn cell_balance_ignores_literals_lifetimes_and_nested_comments() {
    with alloc = blaze_own::testing::heap().alloc() {
        let mut cell = CellBalance::new();
        assert_eq!(cell.needs_more("fn f<'a>() { // }\n"), Ok(true));
        assert_eq!(cell.needs_more("/* /* */ } */ let c = '}'; let s = r##\"}\n"), Ok(true));
        assert_eq!(cell.needs_more("\"# }\n"), Ok(true));
        assert_eq!(cell.needs_more("\"##; }\n"), Ok(false));
        assert_eq!(cell.needs_more("\"\\\" {\n"), Ok(true));
        assert_eq!(cell.needs_more("\"\n"), Ok(false));
        assert_eq!(cell.needs_more("([)\n"), Ok(false));
        assert_eq!(cell.needs_more("42\n"), Ok(false));
    }
}

#[cfg(test)]
#[test]
fn cell_balance_bounds_nesting_across_lines() {
    with alloc = blaze_own::testing::heap().alloc() {
        for line in ["(\n", "/*\n"] {
            let mut cell = CellBalance::new();
            for _ in 0..CellBalance::MAX_DEPTH {
                assert_eq!(cell.needs_more(line), Ok(true));
            }
            assert!(cell.needs_more(line).is_err());
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "interactive repl loop with explicit capabilities")]
fn run_interactive_repl(
    cx: &Cx,
    input: &bstd::input::In,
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
    use bstd::io::{BufError, BufReader, BufReaderOpts};

    let raw_alloc = heap.alloc();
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
        let owner = if let (Some(h), Some(name)) = (&home, session_name) {
            let socket = guard(session_socket_rel(ws_hex, name).map_err(CliError::Usage)?, raw_alloc);
            Some(lock_session(cx, clock, h.dir(), socket.0.as_str(), None)?)
        } else {
            None
        };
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
        if !reset {
            if let (Some(h), Some(sr)) = (&home, snap_rel.as_ref()) {
                load_snapshot_into_driver(cx, h.dir(), sr.as_str(), &mut repl)?;
            }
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

        let mut buf = [0; 8192];
        let mut reader = BufReader::try_new(BufReaderOpts { inner: crate::ToolInput(input), buf: &mut buf })
            .map_err(|_| CliError::Text { what: "empty REPL input buffer" })?;
        let mut line = Bytes::new_in(cx.frame(), "REPL cell");
        let mut balance = CellBalance::new();
        let mut failed = false;
        loop {
            if is_tty {
                out.write_all(cx, if line.is_empty() { b"blaze> " } else { b"  ...> " })?;
                out.flush(cx)?;
            }
            let start = line.len();
            let remaining = MAX_SESSION_FRAME_BYTES + 1 - start;
            let n = reader.read_line(cx, remaining, &mut line).map_err(|err| match err {
                BufError::Read(err) => err,
                BufError::Full(err) => CliError::context("reading REPL cell", err),
                BufError::TooLong { .. } => CliError::Usage("REPL cell exceeds the session frame limit"),
            })?;
            if line.len() > MAX_SESSION_FRAME_BYTES {
                return Err(CliError::Usage("REPL cell exceeds the session frame limit"));
            }
            if n == 0 {
                if !line.is_empty() {
                    return Err(CliError::Text { what: "unexpected EOF in unfinished REPL cell" });
                }
                break;
            }
            let added = line.as_slice().get(start..).ok_or(CliError::Text { what: "invalid REPL line boundary" })?;
            let added = core::str::from_utf8(added)
                .map_err(|err| CliError::context("REPL input is not UTF-8", err))?;
            let command = start == 0 && added.trim_start().starts_with(':')
                && !added.trim_start().starts_with("::");
            if !command && balance.needs_more(added).map_err(CliError::Usage)? {
                continue;
            }
            let trimmed = core::str::from_utf8(line.as_slice())
                .map_err(|err| CliError::context("REPL cell is not UTF-8", err))?.trim();
            if trimmed.is_empty() {
                line.clear();
                continue;
            }
            if matches!(trimmed, ":quit" | ":q" | ":exit") {
                break;
            }
            let resp = repl.eval_formatted(
                cx, trimmed, false, None, format, fs, env, net, host, clock, rng, phases, heap,
            );
            line.clear();
            failed |= !resp.ok;
            let save_res = if let (Some(lock), Some(sr)) = (&owner, snap_rel.as_ref()) {
                save_snapshot_from_driver(cx, lock, sr.as_str(), &repl)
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
        if let Some(lock) = owner {
            lock.unlock(cx)?;
        }
        Ok(if failed { Status::FAILED } else { Status::OK })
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
    let ws_prefix = core::str::from_utf8(ws_hex)
        .map_err(|err| CliError::context("invalid REPL workspace hash", err))?;
    let entries = home_dir.entries_confined(cx, &repl_folder)?;
    // Both file kinds come from the same directory snapshot. Avoid a separate
    // (potentially racing) stat for each session.
    let mut names = guard(blaze_own::cap::BTreeMap::<&str, bool>::new(), raw_alloc);
    if let Some(entries) = &entries {
        for i in 0..entries.len() {
            if !matches!(entries.kind(i), EntryKind::File | EntryKind::Other) {
                continue;
            }
            let fname = entries.name(i);
            let Some(rest) = fname.strip_prefix(ws_prefix).and_then(|s| s.strip_prefix('-')) else {
                continue;
            };
            let snapshot = rest.strip_suffix(".blzrepl");
            if let Some(name) = snapshot.or_else(|| rest.strip_suffix(".sock")) {
                if validate_session_name(name).is_ok() {
                    if let Some(has_snap) = names.0.get_mut(name) {
                        *has_snap |= snapshot.is_some();
                    } else {
                        if names.0.len() >= 512 {
                            return Err(CliError::Usage("REPL session listing exceeds 512 sessions"));
                        }
                        with alloc = raw_alloc {
                            let _previous = names.0.insert(name, snapshot.is_some());
                        }
                    }
                }
            }
        }
    }

    with alloc = raw_alloc {
        let cols = ["session", "status", "turn", "bindings", "items", "snapshot"];
        let mut columns = CompactVec::with_capacity(cols.len());
        for c in cols {
            columns.push(CompactString::from_str(c));
        }
        let mut rows = CompactVec::new();
        for (&name, &has_snap) in names.0.iter() {
            let ping_res = match session_socket_rel(ws_hex, name) {
                Ok(sock_rel) => {
                    let ping = SessionRequest::Ping;
                    let result = send_session_rpc(
                        cx, home_dir, clock, sock_rel.as_str(), &ping, PING_TIMEOUT,
                    );
                    ping.free();
                    sock_rel.free();
                    result
                }
                Err(msg) => Err(SessionRpcError::Failed(CliError::Usage(msg))),
            };

            let (status, turn, bindings, items) = match ping_res {
                Ok(reply) => {
                    let info = match &reply {
                        SessionReply::Pong { turn, bindings, items, .. } => {
                            if let (Ok(turn), Ok(bindings), Ok(items)) = (
                                i64::try_from(*turn), i64::try_from(*bindings), i64::try_from(*items),
                            ) {
                                ("warm", turn, bindings, items)
                            } else {
                                ("invalid counters", 0, 0, 0)
                            }
                        }
                        SessionReply::Eval(_) | SessionReply::Closed | SessionReply::Error(_) => {
                            ("invalid reply", 0, 0, 0)
                        }
                    };
                    reply.free();
                    info
                }
                Err(SessionRpcError::ConnectFailed(cause)) => {
                    if let Some(err) = cause {
                        bstd::error::ignored(err, Ignore::ProbeSession);
                    }
                    (if has_snap { "persisted" } else { "stale" }, 0, 0, 0)
                }
                Err(SessionRpcError::Failed(err)) => {
                    bstd::error::ignored(err, Ignore::ProbeSession);
                    ("unreachable", 0, 0, 0)
                }
            };
            let mut row = CompactVec::with_capacity(6);
            row.push(CellValue::Text(CompactString::from_str(name)));
            row.push(CellValue::Text(CompactString::from_str(status)));
            row.push(CellValue::Int(turn));
            row.push(CellValue::Int(bindings));
            row.push(CellValue::Int(items));
            row.push(CellValue::Bool(has_snap));
            rows.push(row);
        }

        let tbl = TableValue::new(columns, rows);
        let write_res: Result<(), CliError> = if json_mode {
            let val = tbl.to_data_value(raw_alloc);
            match bstd::json::to_string_in(
                &val,
                bstd::json::WriteOptions::COMPACT,
                raw_alloc,
            ) {
                Ok(rendered) => out.line(cx, rendered.as_str()).map_err(CliError::from),
                Err(err) => Err(CliError::context("cannot encode sessions as JSON", err)),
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
    json_mode: bool,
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
        let close_res = send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, RPC_TIMEOUT);
        req.free();
        match close_res {
            Ok(reply) => {
                let reply = LinearGuard::new(reply, |r| r.drop_with(raw_alloc));
                match &*reply {
                    SessionReply::Closed => Ok(()),
                    SessionReply::Error(msg) => {
                        Err(CliError::UsageText(crate::format_usage_text(&msg.as_str())))
                    }
                    SessionReply::Eval(_) | SessionReply::Pong { .. } => {
                        Err(CliError::Text { what: "REPL session worker did not acknowledge close" })
                    }
                }?;
            }
            Err(SessionRpcError::ConnectFailed(connect_error)) => {
                lock_session(cx, clock, home_dir, sock_rel.as_str(), connect_error)?.unlock(cx)?;
            }
            Err(SessionRpcError::Failed(err)) => return Err(err),
        }
        // Only the worker owns the socket. Removing it here could unlink a new listener.
        if json_mode {
            let reply = SessionReply::Closed;
            let encoded = encode_session_reply(&reply);
            reply.free();
            let text = guard(encoded.map_err(|msg| {
                CliError::UsageText(crate::format_usage_text(&guard(msg, raw_alloc).0.as_str()))
            })?, raw_alloc);
            out.line(cx, text.0.as_str())?;
        } else {
            out.line(cx, format_args!("closed session `{name}` (persisted `.blzrepl` retained)"))?;
        }
        Ok(Status::OK)
    }
}

fn reset_response() -> EvalResponse using alloc: Alloc<'_> {
    EvalResponse::ok(
        0, Some(CompactString::from_str("session reset")),
        CompactString::new(), CompactString::new(), 0,
    )
}

fn reset_named_session(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    ws_hex: &[u8; blaze_repl::WORKSPACE_HASH_HEX_LEN],
    name: &str,
    json_mode: bool,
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
        let req = SessionRequest::Reset;
        let reset_res = send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, RPC_TIMEOUT);
        req.free();
        match reset_res {
            Ok(reply) => {
                let reply = LinearGuard::new(reply, |r| r.drop_with(raw_alloc));
                match &*reply {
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
                }?;
            }
            // A live worker already published its reset. Deleting that snapshot
            // here can race with the next successful evaluation.
            Err(SessionRpcError::ConnectFailed(connect_error)) => {
                let snap_rel = LinearGuard::new(
                    session_snapshot_rel(ws_hex, name).map_err(CliError::Usage)?,
                    |s| s.drop_with(raw_alloc),
                );
                let sp = Path::new(snap_rel.as_str())?;
                let owner = lock_session(cx, clock, home_dir, sock_rel.as_str(), connect_error)?;
                let removed = home_dir.remove_synced(cx, &sp);
                owner.unlock(cx)?;
                match removed {
                    Ok(()) => {}
                    Err(err) if err.kind == FsKind::NotFound => {}
                    Err(err) => return Err(CliError::from(err)),
                }
            }
            Err(SessionRpcError::Failed(err)) => return Err(err),
        }
        if json_mode {
            let response = guard(reset_response(), raw_alloc);
            emit_eval_output(cx, out, &response.0, true)?;
        } else {
            out.line(cx, format_args!("reset session `{name}`"))?;
        }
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
    }
    if !resp.ok {
        for d in resp.diagnostics.iter() {
            out.line(cx, format_args!("{}: {}", d.severity.as_str(), d.message.as_str()))?;
        }
        if resp.diagnostics.is_empty() && !resp.stderr.is_empty() {
            out.line(cx, resp.stderr.as_str().trim())?;
        }
    }
    Ok(())
}
