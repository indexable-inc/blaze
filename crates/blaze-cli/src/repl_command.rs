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
use blaze_own::{
    Alloc, BrandedAlloc, DropWith, Heap, LinearGuard, String as OwnString, UnmanagedString,
    UnmanagedVec, Vec as OwnVec, with_brand,
};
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

use crate::mcp_command::ReplDriver;
use crate::phases::Phases;
use crate::pkg_selector::{
    MAX_MANIFEST_BYTES, MAX_WORKSPACE_MEMBERS, detect_changed_files,
    discover_workspace_member_dirs, read_utf8_bounded,
};
use crate::{CapturePair, CliError, build, check_command, engine_start};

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
    SaidInPipeline,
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
            Ignore::SaidInPipeline => "repl-said-in-pipeline: command error captured into structured pipeline action row",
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
pub(crate) fn load_workspace_catalog<'id>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    heap: &'static Heap,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<WorkspaceCatalog<'id>, CliError> {
    let raw_alloc = heap.alloc();
    let mut read_buf = Bytes::new_in(cx.frame(), "repl workspace catalog read");
    let Some(root_toml) = read_utf8_bounded(
        cx,
        root,
        "Cargo.toml",
        MAX_MANIFEST_BYTES,
        &mut read_buf,
        raw_alloc,
        Ignore::ManifestScan,
    ) else {
        return Ok(WorkspaceCatalog::empty());
    };

    let ws_edition = parse_workspace_edition(root_toml.as_str());
    let member_dirs = discover_workspace_member_dirs(cx, root, root_toml.as_str(), raw_alloc)?;
    let mut records: UnmanagedVec<'id, CrateRecord<'id>> = UnmanagedVec::new();

    let (root_has_lib, root_has_bin) = probe_crate_targets(cx, root, "");
    if let Some(rec) = parse_cargo_toml_crate_record(
        "",
        root_toml.as_str(),
        ws_edition,
        root_has_lib,
        root_has_bin,
        alloc,
    ) {
        records.push(alloc, rec);
    }

    let mut manifest_paths: OwnVec<OwnString<Alloc<'static>>, Alloc<'static>> =
        OwnVec::with_capacity_in(member_dirs.len(), raw_alloc);
    for dir_name in member_dirs.as_slice() {
        let mut mp = OwnString::with_capacity_in(dir_name.len() + 11, raw_alloc);
        mp.push_str(dir_name.as_str());
        mp.push_str("/Cargo.toml");
        manifest_paths.push(mp);
    }
    let mut path_refs: OwnVec<&str, Alloc<'static>> =
        OwnVec::with_capacity_in(manifest_paths.len(), raw_alloc);
    for mp in manifest_paths.as_slice() {
        path_refs.push(mp.as_str());
    }

    let mut loader = crate::source_io::WorkspaceSourceLoader::open(cx, root);
    let mut total_bytes = 0usize;
    let max_total = MAX_MANIFEST_BYTES.saturating_mul(MAX_WORKSPACE_MEMBERS);
    loader.read_batch_utf8_lenient(
        cx,
        path_refs.as_slice(),
        MAX_MANIFEST_BYTES,
        max_total,
        &mut total_bytes,
        &mut read_buf,
        Ignore::ManifestScan,
        |idx, toml| {
            if let Some(dir_name) = member_dirs.as_slice().get(idx) {
                let (has_lib, has_bin) = probe_crate_targets(cx, root, dir_name.as_str());
                if let Some(rec) = parse_cargo_toml_crate_record(
                    dir_name.as_str(),
                    toml,
                    ws_edition,
                    has_lib,
                    has_bin,
                    alloc,
                ) {
                    if !records.iter().any(|existing| existing.name.as_str() == rec.name.as_str()) {
                        records.push(alloc, rec);
                    } else {
                        rec.free(alloc);
                    }
                }
            }
        },
    );

    Ok(WorkspaceCatalog::from_crates(records, alloc))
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
    pub(crate) net: Option<&'a bstd::net::Net>,
    pub(crate) host: &'a Host,
    pub(crate) clock: &'a Clock,
    pub(crate) rng: &'a mut Rng,
    pub(crate) phases: &'a mut Phases,
    pub(crate) heap: &'static Heap,
}

impl<'id> PipelineHost<'id, Alloc<'static>> for CliPipelineHost<'_> {
    fn changed_files(
        &mut self,
        git_ref: Option<&str>,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> Result<UnmanagedVec<'id, UnmanagedString<'id>>, UnmanagedString<'id>> {
        let raw_alloc = self.heap.alloc();
        let root = self.fs.root();
        let mut out = UnmanagedVec::new();

        // Always include working-tree dirty/untracked files via sans-IO git status.
        match detect_changed_files(self.cx, &root, self.cx.frame(), raw_alloc) {
            Ok(files) => {
                for f in files.iter() {
                    if !out.iter().any(|e: &UnmanagedString<'id>| e.as_str() == f.as_str()) {
                        out.push(alloc, UnmanagedString::from_str_in(alloc, f.as_str()));
                    }
                }
            }
            Err(err) => {
                let msg = bstd::mem::format_in!(self.cx.frame(), "{err}");
                bstd::error::ignored(err, Ignore::SaidInPipeline);
                out.free_elements_with(alloc);
                return Err(UnmanagedString::from_str_in(alloc, msg.as_str()));
            }
        }

        // If an explicit git ref (e.g. "origin/main") was requested, also diff against that ref
        // using a bounded `git diff --name-only <ref>` when running on a real host.
        if let Some(ref_name) = git_ref
            && !ref_name.is_empty()
            && ref_name != "HEAD"
        {
            if self.cx.is_simulated() {
                out.free_elements_with(alloc);
                return Err(UnmanagedString::from_str_in(
                    alloc,
                    "`.changed(git_ref)` with an explicit branch/commit ref requires a real git checkout",
                ));
            }
            let ws_dir = resolve_workspace_root(self.cx, self.env, raw_alloc);
            match run_git_diff_names(self.cx, ws_dir.as_str(), self.clock, self.host, ref_name, alloc) {
                Ok(diff_files) => {
                    for f in diff_files.iter() {
                        if !out.iter().any(|e: &UnmanagedString<'id>| e.as_str() == f.as_str()) {
                            out.push(alloc, f.clone_in(alloc));
                        }
                    }
                    diff_files.free_elements_with(alloc);
                }
                Err(msg) => {
                    out.free_elements_with(alloc);
                    return Err(msg);
                }
            }
        }

        Ok(out)
    }

    fn execute_check(
        &mut self,
        spec: &CheckSpec<Alloc<'_>>,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> ActionExecution<'id> {
        let raw_alloc = self.heap.alloc();
        let argv = spec.to_cli_argv_in(raw_alloc);
        self.dispatch_single_batch(argv.as_slice(), BatchKind::Check, alloc)
    }

    fn execute_build(
        &mut self,
        spec: &BuildSpec<Alloc<'_>>,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> ActionExecution<'id> {
        let raw_alloc = self.heap.alloc();
        let argv = spec.to_cli_argv_in(raw_alloc);
        self.dispatch_single_batch(argv.as_slice(), BatchKind::Build, alloc)
    }

    fn execute_test(
        &mut self,
        spec: &TestSpec<Alloc<'_>>,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> ActionExecution<'id> {
        let raw_alloc = self.heap.alloc();
        let argv = spec.to_cli_argv_in(raw_alloc);
        self.dispatch_single_batch(argv.as_slice(), BatchKind::Test, alloc)
    }

    fn store_usage(
        &mut self,
        query: &StoreUsageQuery,
        format: OutputFormat,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> Result<TableValue<'id>, UnmanagedString<'id>> {
        crate::store_usage::collect_for_repl(
            self.cx, self.fs, self.env, query, format, self.heap, alloc,
        )
    }

    fn load_run_telemetry(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> Result<RunTelemetry<'id>, UnmanagedString<'id>> {
        let raw_alloc = self.heap.alloc();
        let root = self.fs.root();
        let mut read_buf = Bytes::new_in(self.cx.frame(), "repl runs telemetry read");
        let profile_txt = read_utf8_bounded(
            self.cx,
            &root,
            blaze_paths::checkout::PROFILE,
            MAX_TELEMETRY_BYTES,
            &mut read_buf,
            raw_alloc,
            Ignore::TelemetryRead,
        )
        .map(|s| UnmanagedString::from_str_in(alloc, s.as_str()));
        let start_txt = read_utf8_bounded(
            self.cx,
            &root,
            blaze_paths::checkout::START,
            MAX_TELEMETRY_BYTES,
            &mut read_buf,
            raw_alloc,
            Ignore::TelemetryRead,
        )
        .map(|s| UnmanagedString::from_str_in(alloc, s.as_str()));
        let logical_cores = u32::try_from(self.host.cores().get()).unwrap_or(16);
        Ok(RunTelemetry { profile_txt, start_txt, logical_cores })
    }

    fn load_kpi_ledger(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> Result<KpiLedger<'id>, UnmanagedString<'id>> {
        let raw_alloc = self.heap.alloc();
        let root = self.fs.root();
        let mut read_buf = Bytes::new_in(self.cx.frame(), "repl kpi ledger read");
        let repo_tab = read_utf8_bounded(
            self.cx,
            &root,
            "tools/orc/kpis.tab",
            MAX_TELEMETRY_BYTES,
            &mut read_buf,
            raw_alloc,
            Ignore::TelemetryRead,
        )
        .map(|s| UnmanagedString::from_str_in(alloc, s.as_str()));
        let local_tab = match crate::store::Home::of_env(self.cx, self.fs, self.env) {
            Ok(home) => read_utf8_bounded(
                self.cx,
                home.dir(),
                "orc/kpis.tab",
                MAX_TELEMETRY_BYTES,
                &mut read_buf,
                raw_alloc,
                Ignore::TelemetryRead,
            )
            .map(|s| UnmanagedString::from_str_in(alloc, s.as_str())),
            Err(err) => {
                bstd::error::ignored(err, Ignore::TelemetryRead);
                None
            }
        };
        Ok(KpiLedger { repo_tab, local_tab })
    }

    fn run_ab(
        &mut self,
        req: &AbRequest<'id>,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> Result<UnmanagedVec<'id, AbPairObs>, UnmanagedString<'id>> {
        if self.cx.is_simulated() {
            return Err(UnmanagedString::from_str_in(
                alloc,
                "`runs.ab(...)` requires a real host to execute interleaved revisions",
            ));
        }
        if req.rev_a.as_str().starts_with('-') || req.rev_b.as_str().starts_with('-') {
            return Err(UnmanagedString::from_str_in(
                alloc,
                "`runs.ab(...)` revision names must not start with `-`",
            ));
        }
        let raw_alloc = self.heap.alloc();
        let ws_dir = resolve_workspace_root(self.cx, self.env, raw_alloc);
        let schedule = interleaved_schedule_in(req.pairs, req.seed, alloc);
        let mut obs = UnmanagedVec::with_capacity_in(alloc, schedule.len());

        for (pair_index, &order_ab) in schedule.iter().enumerate() {
            let (first_rev, first_side, second_rev, second_side) = if order_ab {
                (req.rev_a.as_str(), "A", req.rev_b.as_str(), "B")
            } else {
                (req.rev_b.as_str(), "B", req.rev_a.as_str(), "A")
            };
            let first_ms = match run_ab_single_command(
                self.cx,
                ws_dir.as_str(),
                self.env,
                self.clock,
                self.host,
                self.phases,
                req.cmd.as_str(),
                first_rev,
                first_side,
                alloc,
            ) {
                Ok(ms) => ms,
                Err(err) => {
                    obs.free(alloc);
                    schedule.free(alloc);
                    return Err(err);
                }
            };
            let second_ms = match run_ab_single_command(
                self.cx,
                ws_dir.as_str(),
                self.env,
                self.clock,
                self.host,
                self.phases,
                req.cmd.as_str(),
                second_rev,
                second_side,
                alloc,
            ) {
                Ok(ms) => ms,
                Err(err) => {
                    obs.free(alloc);
                    schedule.free(alloc);
                    return Err(err);
                }
            };
            let (a_wall_ms, b_wall_ms) = if order_ab {
                (first_ms, second_ms)
            } else {
                (second_ms, first_ms)
            };
            obs.push(alloc, AbPairObs { pair_index, order_ab, a_wall_ms, b_wall_ms });
        }

        schedule.free(alloc);
        Ok(obs)
    }
}

#[derive(Clone, Copy)]
enum BatchKind {
    Check,
    Build,
    Test,
}

impl CliPipelineHost<'_> {
    fn dispatch_single_batch<'id>(
        &mut self,
        argv_owned: &[OwnString<Alloc<'static>>],
        kind: BatchKind,
        alloc: &BrandedAlloc<'id, Alloc<'static>>,
    ) -> ActionExecution<'id> {
        let raw_alloc = self.heap.alloc();
        let mut refs: OwnVec<&str, Alloc<'static>> =
            OwnVec::with_capacity_in(argv_owned.len() + 4, raw_alloc);
        for s in argv_owned {
            refs.push(s.as_str());
        }
        // Keep machine output clean (no ANSI escapes in captured summaries).
        let passthrough_pos = refs.as_slice().iter().position(|&w| w == "--");
        let insert_at = passthrough_pos.unwrap_or(refs.len());
        let mut final_argv: OwnVec<&str, Alloc<'static>> =
            OwnVec::with_capacity_in(refs.len() + 2, raw_alloc);
        for &w in &refs.as_slice()[..insert_at] {
            final_argv.push(w);
        }
        final_argv.push("--color");
        final_argv.push("never");
        for &w in &refs.as_slice()[insert_at..] {
            final_argv.push(w);
        }

        let arg_list = bstd::args::ArgList::from_slices_in(final_argv.as_slice(), self.heap.shared());
        let synthetic_args = Args::from_list(arg_list);
        let capture = CapturePair::new(self.heap);
        let started = self.phases.now();

        let result = match kind {
            BatchKind::Check => check_command::run(
                self.cx,
                &synthetic_args,
                self.fs,
                self.env,
                self.net,
                self.host,
                self.clock,
                self.rng,
                &capture.out,
                &capture.err,
                self.phases,
                self.heap,
            ),
            BatchKind::Build => build::command(
                self.cx,
                &synthetic_args,
                self.fs,
                self.env,
                self.net,
                self.host,
                self.clock,
                self.rng,
                &capture.out,
                &capture.err,
                self.phases,
                self.heap,
            ),
            BatchKind::Test => engine_start::command(
                self.cx,
                &synthetic_args,
                self.fs,
                self.env,
                self.net,
                self.host,
                self.clock,
                self.rng,
                &capture.out,
                &capture.err,
                self.phases,
                self.heap,
                blaze_drive::Command::Test,
            ),
        };
        let wall_ms = self.phases.since(started) / 1_000_000;
        let (cap_out, cap_err) = capture.take_strings(raw_alloc);

        match result {
            Ok(status) => {
                let exit_code = i32::from(status.0);
                let ok = exit_code == 0;
                let summary_src = first_meaningful_line(cap_err.as_str())
                    .or_else(|| first_meaningful_line(cap_out.as_str()))
                    .unwrap_or(if ok { "ok" } else { "failed" });
                ActionExecution {
                    ok,
                    exit_code,
                    summary: UnmanagedString::from_str_in(alloc, summary_src),
                    wall_ms,
                }
            }
            Err(err) => {
                let msg = bstd::mem::format_in!(self.cx.frame(), "{err}");
                bstd::error::ignored(err, Ignore::SaidInPipeline);
                ActionExecution::err_in(1, msg.as_str(), wall_ms, alloc)
            }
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
fn run_ab_single_command<'id>(
    cx: &Cx,
    ws_dir: &str,
    host_env: Option<&Env>,
    clock: &Clock,
    host: &Host,
    phases: &Phases,
    cmd: &str,
    rev: &str,
    side: &str,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<f64, UnmanagedString<'id>> {
    let spawner = host
        .spawner()
        .map_err(|_| UnmanagedString::from_str_in(alloc, "cannot spawn command for `runs.ab(...)`"))?;
    let args = ["-c", cmd];
    let mut env_pairs: UnmanagedVec<'id, (&str, &str)> = UnmanagedVec::with_capacity_in(alloc, 5);
    env_pairs.push(alloc, ("BLAZE_AB_REV", rev));
    env_pairs.push(alloc, ("BLAZE_AB_SIDE", side));
    if let Some(e) = host_env {
        for key in ["PATH", "HOME", "BLAZE_HOME"] {
            if let Ok(var) = bstd::env::VarName::new(key)
                && let Ok(Some(val)) = e.get(&var)
            {
                env_pairs.push(alloc, (key, val));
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
    env_pairs.free(alloc);
    let bstd::procs::Started { child, .. } = started_res
        .map_err(|_| UnmanagedString::from_str_in(alloc, "failed to invoke command for `runs.ab(...)`"))?;
    let deadline = clock.after(AB_SINGLE_RUN_TIMEOUT);
    let exit = match child.wait(deadline) {
        Ok(bstd::procs::Waited::Ended(exit)) => exit,
        Ok(bstd::procs::Waited::Running(still)) => {
            let _ = still.kill();
            return Err(UnmanagedString::from_str_in(
                alloc,
                "`runs.ab(...)` single run timed out after 120s",
            ));
        }
        Err(_) => {
            return Err(UnmanagedString::from_str_in(
                alloc,
                "failed waiting on `runs.ab(...)` command",
            ));
        }
    };
    let elapsed_ms = (phases.since(started) as f64) / 1_000_000.0;
    if exit != bstd::procs::Exit::Exited(0) {
        let mut msg = UnmanagedString::from_str_in(alloc, "`runs.ab(...)` command exited non-zero for rev `");
        msg.push_str(alloc, rev);
        msg.push(alloc, '`');
        return Err(msg);
    }
    Ok(elapsed_ms)
}

fn resolve_workspace_root(cx: &Cx, env: Option<&Env>, alloc: Alloc<'static>) -> OwnString<Alloc<'static>> {
    if let Ok(served) = crate::engine_script_reads::Served::at_edge(cx.is_simulated(), ".", cx.frame())
        && let Some(root) = served.root_text()
        && !root.is_empty()
    {
        return OwnString::from_str_in(root, alloc);
    }
    if let Some(e) = env
        && let Ok(key) = bstd::env::VarName::new("PWD")
        && let Ok(Some(pwd)) = e.get(&key)
        && !pwd.is_empty()
    {
        return OwnString::from_str_in(pwd, alloc);
    }
    OwnString::from_str_in(".", alloc)
}

fn run_git_bounded<'id>(
    cx: &Cx,
    ws_dir: &str,
    clock: &Clock,
    host: &Host,
    args: &[&str],
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<(UnmanagedString<'id>, UnmanagedString<'id>), UnmanagedString<'id>> {
    let spawner = host
        .spawner()
        .map_err(|_| UnmanagedString::from_str_in(alloc, "cannot spawn git for `.changed(ref)`"))?;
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
        .map_err(|_| UnmanagedString::from_str_in(alloc, "failed to invoke `git`"))?;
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
            return Err(UnmanagedString::from_str_in(alloc, "`git` timed out after 5s"));
        }
        Err(_) => {
            return Err(UnmanagedString::from_str_in(alloc, "failed waiting on `git`"));
        }
    };
    if let Some(msg) = read_err {
        return Err(UnmanagedString::from_str_in(alloc, msg));
    }
    if exit != bstd::procs::Exit::Exited(0) {
        let detail = core::str::from_utf8(stderr_buf.as_slice()).unwrap_or("").trim();
        let mut msg = UnmanagedString::from_str_in(alloc, "`git` failed");
        if !detail.is_empty() {
            msg.push_str(alloc, ": ");
            msg.push_str(alloc, detail);
        }
        return Err(msg);
    }
    let out_str = core::str::from_utf8(stdout_buf.as_slice())
        .map_err(|_| UnmanagedString::from_str_in(alloc, "`git` stdout was not valid UTF-8"))?;
    let err_str = core::str::from_utf8(stderr_buf.as_slice()).unwrap_or("");
    Ok((
        UnmanagedString::from_str_in(alloc, out_str),
        UnmanagedString::from_str_in(alloc, err_str),
    ))
}

fn run_git_diff_names<'id>(
    cx: &Cx,
    ws_dir: &str,
    clock: &Clock,
    host: &Host,
    git_ref: &str,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<UnmanagedVec<'id, UnmanagedString<'id>>, UnmanagedString<'id>> {
    if git_ref.is_empty() || git_ref.starts_with('-') {
        return Err(UnmanagedString::from_str_in(
            alloc,
            "invalid git ref for `.changed(ref)` (must be non-empty and not start with `-`)",
        ));
    }
    // Resolve the user-supplied ref to a verified commit OID before invoking `git diff`.
    let (oid_out, oid_err) = run_git_bounded(
        cx,
        ws_dir,
        clock,
        host,
        &["rev-parse", "--verify", "--end-of-options", git_ref],
        alloc,
    )?;
    oid_err.free(alloc);
    let resolved_oid = oid_out.as_str().trim();
    if resolved_oid.is_empty() || resolved_oid.starts_with('-') {
        oid_out.free(alloc);
        return Err(UnmanagedString::from_str_in(alloc, "invalid resolved git commit OID"));
    }
    let diff_res = run_git_bounded(
        cx,
        ws_dir,
        clock,
        host,
        &["diff", "--name-only", resolved_oid, "--"],
        alloc,
    );
    oid_out.free(alloc);
    let (stdout, stderr) = diff_res?;
    stderr.free(alloc);
    let mut files = UnmanagedVec::new();
    for line in stdout.as_str().lines() {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            files.push(alloc, UnmanagedString::from_str_in(alloc, trimmed));
        }
    }
    stdout.free(alloc);
    Ok(files)
}

/// Shared pipeline evaluator used by BOTH `blaze repl`/`blaze eval` AND `blaze mcp` (`blaze_eval`).
#[expect(clippy::too_many_arguments, reason = "in-process pipeline evaluator with explicit capabilities")]
pub(crate) fn eval_pipeline_in_process<'id>(
    cx: &Cx,
    code: &str,
    turn: u64,
    catalog: &WorkspaceCatalog<'id>,
    pipeline_env: &mut PipelineEnv<'id>,
    format: OutputFormat,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&bstd::net::Net>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    phases: &mut Phases,
    heap: &'static Heap,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> EvalResponse<'id> {
    let started = phases.now();
    let mut cli_host = CliPipelineHost { cx, fs, env, net, host, clock, rng, phases, heap };
    let res = eval_pipeline(code, catalog, pipeline_env, &mut cli_host, format, alloc);
    let wall_ms = cli_host.phases.since(started) / 1_000_000;
    match res {
        Ok(outcome) => {
            let ok = outcome.ok;
            let value = if outcome.rendered.is_empty() {
                None
            } else {
                Some(outcome.rendered.clone_in(alloc))
            };
            outcome.free(alloc);
            EvalResponse {
                ok,
                turn,
                value,
                stdout: UnmanagedString::new(),
                stderr: UnmanagedString::new(),
                diagnostics: UnmanagedVec::new(),
                wall_ms,
            }
        }
        Err(err) => {
            let mut diags = UnmanagedVec::with_capacity_in(alloc, 1);
            diags.push(
                alloc,
                EvalDiagnostic {
                    severity: DiagnosticSeverity::Error,
                    code: Some(UnmanagedString::from_str_in(alloc, "pipeline")),
                    message: err.message,
                    file: None,
                    line: None,
                    column: None,
                },
            );
            EvalResponse {
                ok: false,
                turn,
                value: None,
                stdout: UnmanagedString::new(),
                stderr: UnmanagedString::new(),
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

fn load_snapshot_into_driver<'id>(
    cx: &Cx,
    home_dir: &Dir<ReadWrite>,
    snap_rel: &str,
    driver: &mut ReplDriver<'id, 'static>,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<(), CliError> {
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
    match decode_session_snapshot_json(text, catalog, alloc) {
        Ok(restored) => {
            driver.restore_pipeline_state(restored, alloc);
            Ok(())
        }
        Err(err) => {
            let msg = crate::format_usage_text(&err.message.as_str());
            err.free(alloc);
            Err(CliError::UsageText(msg))
        }
    }
}

fn save_snapshot_from_driver<'id>(
    cx: &Cx,
    home_dir: &Dir<ReadWrite>,
    home_text: Option<&str>,
    snap_rel: &str,
    driver: &ReplDriver<'id, 'static>,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<(), CliError> {
    let Some(catalog) = driver.workspace_catalog() else { return Ok(()) };
    let (json, _stats) = encode_session_snapshot_json(
        driver.pipeline_env(),
        catalog,
        driver.edition(),
        driver.turn(),
        alloc,
    );
    let path = match Path::new(snap_rel) {
        Ok(p) => p,
        Err(err) => {
            json.free(alloc);
            return Err(CliError::from(err));
        }
    };
    let pub_res = home_dir.publish_unsynced(cx, &path, Content::bytes(json.as_bytes()), Unsynced::No);
    json.free(alloc);
    pub_res?;
    if !cx.is_simulated() {
        chmod_0600_if_unix(home_text, snap_rel)?;
    }
    Ok(())
}

fn read_conn_line<'f>(cx: &Cx, conn: &Conn, frame: &'f Frame) -> Result<Option<Bytes<'f>>, CliError> {
    let mut buf = Bytes::new_in(frame, "repl socket frame");
    let max_with_nl = MAX_SESSION_FRAME_BYTES + 1;
    loop {
        if let Some(pos) = buf.as_slice().iter().position(|&b| b == b'\n') {
            if pos > MAX_SESSION_FRAME_BYTES {
                return Err(CliError::Text { what: "REPL session frame exceeded MAX_SESSION_FRAME_BYTES" });
            }
            buf.truncate(pos);
            return Ok(Some(buf));
        }
        if buf.len() >= max_with_nl {
            return Err(CliError::Text { what: "REPL session frame exceeded MAX_SESSION_FRAME_BYTES" });
        }
        let ask = (max_with_nl - buf.len()).min(8192);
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

fn send_session_rpc<'id>(
    cx: &Cx,
    home_dir: &Dir<ReadWrite>,
    clock: &Clock,
    sock_rel: &str,
    req: &SessionRequest<'id>,
    timeout: Duration,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<SessionReply<'id>, SessionRpcError> {
    let sock_path = Path::new(sock_rel).map_err(|e| SessionRpcError::Failed(CliError::from(e)))?;
    let local = Local::beneath(home_dir).connect_only();
    let conn = local
        .connect(&cx.until(clock.after(CONNECT_TIMEOUT)), &sock_path)
        .map_err(|_| SessionRpcError::ConnectFailed)?;
    let payload = match encode_session_request(req, alloc) {
        Ok(p) => p,
        Err(err) => {
            let _ = conn.finish(&cx.until(clock.after(CONNECT_TIMEOUT)));
            let msg = crate::format_usage_text(&err.as_str());
            err.free(alloc);
            return Err(SessionRpcError::Failed(CliError::UsageText(msg)));
        }
    };
    let send_res = conn.send_vectored(&cx.until(clock.after(timeout)), &[payload.as_bytes(), b"\n"]);
    payload.free(alloc);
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
    match decode_session_reply(bytes.as_slice(), alloc) {
        Ok(reply) => Ok(reply),
        Err(err) => {
            let msg = crate::format_usage_text(&err.as_str());
            err.free(alloc);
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
pub(crate) fn run(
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
    let mut argv = OwnVec::with_capacity_in(args.len(), cx.frame());
    argv.extend(args.each());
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

    let resolved_ws_root = resolve_workspace_root(cx, env, raw_alloc);

    // Hidden internal daemon mode: `blaze repl --serve-session <name> --workspace <dir>`.
    if let Some(serve_name) = parsed.opt("serve-session") {
        validate_session_name(serve_name).map_err(CliError::Usage)?;
        let Some(ws_root) = parsed.opt("workspace") else {
            return Err(CliError::Usage("`--serve-session` requires `--workspace <dir>`"));
        };
        if !cx.is_simulated() && ws_root != resolved_ws_root.as_str() {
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

    let ws_root_name = resolved_ws_root.as_str();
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
    let eval_code: Option<OwnString<Alloc<'static>>> = if let Some(expr) = parsed.opt("eval") {
        Some(OwnString::from_str_in(expr, raw_alloc))
    } else if sub == "eval" {
        if let Some(pos) = parsed.positional(0) {
            Some(OwnString::from_str_in(pos, raw_alloc))
        } else if flag_reset {
            None
        } else {
            // Read expression from stdin for `echo '...' | blaze eval`.
            use std::io::Read as _;
            let mut buf = std::string::String::new();
            let _ = std::io::stdin().lock().read_to_string(&mut buf);
            Some(OwnString::from_str_in(buf.as_str(), raw_alloc))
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
                code.as_str(),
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
            code.as_str(),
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

    let status = with_brand(|brand| {
        let alloc = BrandedAlloc::new(raw_alloc, brand);
        let mut repl = LinearGuard::new(
            ReplDriver::new(
                with alloc = raw_alloc {
                    crate::guarded::guard(
                        blaze_own::cap::String::from_str(session_rel.0.as_str()),
                        raw_alloc,
                    )
                },
                raw_alloc,
                heap,
            ),
            |mut r| {
                r.cleanup_scratch(cx, fs, raw_alloc);
                r.free(&alloc);
            },
        );
        let resp = repl.eval_formatted(
            cx, code, false, edition, format, fs, env, net, host, clock, rng, phases, heap, &alloc,
        );
        let ok = resp.ok;
        let write_res = emit_eval_output(cx, out, &resp, json_mode, &alloc);
        resp.free(&alloc);
        write_res?;
        Ok::<Status, CliError>(if ok { Status::OK } else { Status::FAILED })
    });
    status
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

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(raw_alloc, brand);
        let snap_rel = LinearGuard::new(
            session_snapshot_rel(ws_hex, session_name, &alloc).map_err(CliError::Usage)?,
            |s| s.free(&alloc),
        );
        let sock_rel = LinearGuard::new(
            session_socket_rel(ws_hex, session_name, &alloc).map_err(CliError::Usage)?,
            |s| s.free(&alloc),
        );

        // 1. Fast warm path: try connecting to an already-running private 0600 Unix socket daemon.
        let req = LinearGuard::new(
            SessionRequest::Eval {
                code: UnmanagedString::from_str_in(&alloc, code),
                reset,
                edition,
                format,
            },
            |r| r.free(&alloc),
        );
        if !cx.is_simulated() && socket_fits_home(home_text, sock_rel.as_str()) {
            match send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, RPC_TIMEOUT, &alloc) {
                Ok(reply) => return finish_session_reply(cx, out, reply, json_mode, &alloc),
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
                    match send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, RPC_TIMEOUT, &alloc) {
                        Ok(reply) => return finish_session_reply(cx, out, reply, json_mode, &alloc),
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
            ReplDriver::new(
                with alloc = raw_alloc {
                    crate::guarded::guard(
                        blaze_own::cap::String::from_str(session_rel.0.as_str()),
                        raw_alloc,
                    )
                },
                raw_alloc,
                heap,
            ),
            |mut r| {
                r.cleanup_scratch(cx, fs, raw_alloc);
                r.free(&alloc);
            },
        );
        let catalog = load_workspace_catalog(cx, &fs.root(), heap, &alloc)?;
        repl.set_workspace_catalog(catalog, &alloc);
        if !reset {
            load_snapshot_into_driver(cx, home_dir, snap_rel.as_str(), &mut repl, &alloc)?;
        }
        let resp = repl.eval_formatted(
            cx, code, reset, edition, format, fs, env, net, host, clock, rng, phases, heap, &alloc,
        );
        let save_res = save_snapshot_from_driver(cx, home_dir, home_text, snap_rel.as_str(), &repl, &alloc);

        let ok = resp.ok;
        let write_res = emit_eval_output(cx, out, &resp, json_mode, &alloc);
        resp.free(&alloc);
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
    })
}

fn finish_session_reply<'id>(
    cx: &Cx,
    out: &Out,
    reply: SessionReply<'id>,
    json_mode: bool,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<Status, CliError> {
    match reply {
        SessionReply::Eval(resp) => {
            let ok = resp.ok;
            let res = emit_eval_output(cx, out, &resp, json_mode, alloc);
            resp.free(alloc);
            res?;
            Ok(if ok { Status::OK } else { Status::FAILED })
        }
        SessionReply::Error(msg) => {
            let err = CliError::UsageText(crate::format_usage_text(&msg.as_str()));
            msg.free(alloc);
            Err(err)
        }
        other => {
            other.free(alloc);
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
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(raw_alloc, brand);
        let snap_rel = LinearGuard::new(
            session_snapshot_rel(&ws_hex, session_name, &alloc).map_err(CliError::Usage)?,
            |s| s.free(&alloc),
        );
        let sock_rel = LinearGuard::new(
            session_socket_rel(&ws_hex, session_name, &alloc).map_err(CliError::Usage)?,
            |s| s.free(&alloc),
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
            ReplDriver::new(
                with alloc = raw_alloc {
                    crate::guarded::guard(
                        blaze_own::cap::String::from_str(session_rel.0.as_str()),
                        raw_alloc,
                    )
                },
                raw_alloc,
                heap,
            ),
            |mut r| {
                r.cleanup_scratch(cx, fs, raw_alloc);
                r.free(&alloc);
            },
        );
        let catalog = load_workspace_catalog(cx, &fs.root(), heap, &alloc)?;
        repl.set_workspace_catalog(catalog, &alloc);
        load_snapshot_into_driver(cx, home_dir, snap_rel.as_str(), &mut repl, &alloc)?;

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
                let reply = match decode_session_request(raw_line.as_slice(), &alloc) {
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
                                    &alloc,
                                );
                                if let Err(err) = save_snapshot_from_driver(
                                    cx, home_dir, home_text, snap_rel.as_str(), &repl, &alloc,
                                ) {
                                    resp.free(&alloc);
                                    let msg = bstd::mem::format_in!(frame, "failed saving session snapshot: {err}");
                                    bstd::error::ignored(err, Ignore::SaidInSessionReply);
                                    SessionReply::Error(UnmanagedString::from_str_in(&alloc, msg.as_str()))
                                } else {
                                    SessionReply::Eval(resp)
                                }
                            }
                            SessionRequest::Reset => {
                                repl.reset_all(cx, fs, &alloc);
                                if let Err(err) = save_snapshot_from_driver(
                                    cx, home_dir, home_text, snap_rel.as_str(), &repl, &alloc,
                                ) {
                                    let msg = bstd::mem::format_in!(frame, "failed saving reset snapshot: {err}");
                                    bstd::error::ignored(err, Ignore::SaidInSessionReply);
                                    SessionReply::Error(UnmanagedString::from_str_in(&alloc, msg.as_str()))
                                } else {
                                    SessionReply::Eval(EvalResponse::ok(
                                        0,
                                        Some(UnmanagedString::from_str_in(&alloc, "session reset")),
                                        UnmanagedString::new(),
                                        UnmanagedString::new(),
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
                                    cx, home_dir, home_text, snap_rel.as_str(), &repl, &alloc,
                                ) {
                                    bstd::error::ignored(err, Ignore::SaveOnClose);
                                }
                                should_close = true;
                                SessionReply::Closed
                            }
                        };
                        req.free(&alloc);
                        out_reply
                    }
                    Err(msg) => SessionReply::Error(msg),
                };
                match encode_session_reply(&reply, &alloc) {
                    Ok(encoded) => {
                        reply.free(&alloc);
                        let _ = conn.send_vectored(&cx.until(clock.after(RPC_TIMEOUT)), &[encoded.as_bytes(), b"\n"]);
                        encoded.free(&alloc);
                    }
                    Err(enc_err) => {
                        reply.free(&alloc);
                        let err_reply = SessionReply::Error(enc_err);
                        match encode_session_reply(&err_reply, &alloc) {
                            Ok(encoded) => {
                                let _ = conn.send_vectored(
                                    &cx.until(clock.after(RPC_TIMEOUT)),
                                    &[encoded.as_bytes(), b"\n"],
                                );
                                encoded.free(&alloc);
                            }
                            Err(err2) => err2.free(&alloc),
                        }
                        err_reply.free(&alloc);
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
    })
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

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(raw_alloc, brand);
        let snap_rel_val = match session_name {
            Some(n) => Some(session_snapshot_rel(ws_hex, n, &alloc).map_err(CliError::Usage)?),
            None => None,
        };
        let snap_rel = LinearGuard::new(snap_rel_val, |opt| opt.drop_with(&alloc));

        let mut repl = LinearGuard::new(
            ReplDriver::new(
                with alloc = raw_alloc {
                    crate::guarded::guard(
                        blaze_own::cap::String::from_str(session_rel.0.as_str()),
                        raw_alloc,
                    )
                },
                raw_alloc,
                heap,
            ),
            |mut r| {
                r.cleanup_scratch(cx, fs, raw_alloc);
                r.free(&alloc);
            },
        );
        let catalog = load_workspace_catalog(cx, &fs.root(), heap, &alloc)?;
        repl.set_workspace_catalog(catalog, &alloc);
        if let (Some(h), Some(sr)) = (&home, snap_rel.as_ref())
            && !reset
        {
            load_snapshot_into_driver(cx, h.dir(), sr.as_str(), &mut repl, &alloc)?;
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
                cx, trimmed, false, None, format, fs, env, net, host, clock, rng, phases, heap, &alloc,
            );
            let save_res = if let (Some(h), Some(sr)) = (&home, snap_rel.as_ref()) {
                save_snapshot_from_driver(cx, h.dir(), home_text, sr.as_str(), &repl, &alloc)
            } else {
                Ok(())
            };
            let write_res = emit_eval_output(cx, out, &resp, json_mode, &alloc);
            resp.free(&alloc);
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
    })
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

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(raw_alloc, brand);
        let mut names: UnmanagedVec<'_, UnmanagedString<'_>> = UnmanagedVec::new();
        if let Ok(Some(entries)) = home_dir.entries(cx, &repl_folder) {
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
                    && !names.iter().any(|n| n.as_str() == sname)
                {
                    names.push(&alloc, UnmanagedString::from_str_in(&alloc, sname));
                }
            }
        }
        fn sort_linear_slice<T, F: FnMut(&T, &T) -> core::cmp::Ordering>(
            #[blaze::consumes] slice: &mut [T],
            compare: F,
        ) {
            slice.sort_unstable_by(compare);
        }
        sort_linear_slice(names.as_mut_slice(), |a, b| a.as_str().cmp(b.as_str()));

        let cols = ["session", "status", "turn", "bindings", "items", "snapshot"];
        let mut columns = UnmanagedVec::with_capacity_in(&alloc, cols.len());
        for c in cols {
            columns.push(&alloc, UnmanagedString::from_str_in(&alloc, c));
        }
        let mut rows = UnmanagedVec::with_capacity_in(&alloc, names.len());
        for name in names.iter() {
            let Ok(snap_rel) = session_snapshot_rel(ws_hex, name.as_str(), &alloc) else { continue };
            let Ok(sock_rel) = session_socket_rel(ws_hex, name.as_str(), &alloc) else {
                snap_rel.free(&alloc);
                continue;
            };
            let has_snap = Path::new(snap_rel.as_str())
                .ok()
                .and_then(|p| home_dir.stat(cx, &p).ok().flatten())
                .is_some();
            let ping = SessionRequest::Ping;
            let ping_res = send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &ping, PING_TIMEOUT, &alloc);
            ping.free(&alloc);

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
                    reply.free(&alloc);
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
            let mut row = UnmanagedVec::with_capacity_in(&alloc, 6);
            row.push(&alloc, CellValue::Text(name.clone_in(&alloc)));
            row.push(&alloc, CellValue::Text(UnmanagedString::from_str_in(&alloc, status)));
            row.push(&alloc, CellValue::Int(turn));
            row.push(&alloc, CellValue::Int(bindings));
            row.push(&alloc, CellValue::Int(items));
            row.push(&alloc, CellValue::Bool(has_snap));
            rows.push(&alloc, row);
            snap_rel.free(&alloc);
            sock_rel.free(&alloc);
        }
        names.free_elements_with(&alloc);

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
            let rendered = tbl.render_in(format, &alloc);
            let res = out.line(cx, rendered.as_str()).map_err(CliError::from);
            rendered.free(&alloc);
            res
        };
        tbl.free(&alloc);
        write_res?;
        Ok(Status::OK)
    })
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
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(raw_alloc, brand);
        let sock_rel = LinearGuard::new(
            session_socket_rel(ws_hex, name, &alloc).map_err(CliError::Usage)?,
            |s| s.free(&alloc),
        );
        let req = SessionRequest::Close;
        let close_res = send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, PING_TIMEOUT, &alloc);
        req.free(&alloc);
        match close_res {
            Ok(reply) => {
                let is_closed = matches!(&reply, SessionReply::Closed);
                reply.free(&alloc);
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
    })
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
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(raw_alloc, brand);
        let snap_rel = LinearGuard::new(
            session_snapshot_rel(ws_hex, name, &alloc).map_err(CliError::Usage)?,
            |s| s.free(&alloc),
        );
        let sock_rel = LinearGuard::new(
            session_socket_rel(ws_hex, name, &alloc).map_err(CliError::Usage)?,
            |s| s.free(&alloc),
        );
        let req = SessionRequest::Reset;
        let reset_res = send_session_rpc(cx, home_dir, clock, sock_rel.as_str(), &req, PING_TIMEOUT, &alloc);
        req.free(&alloc);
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
                reply.free(&alloc);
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
    })
}

fn emit_eval_output<'id>(
    cx: &Cx,
    out: &Out,
    resp: &EvalResponse<'id>,
    json_mode: bool,
    alloc: &BrandedAlloc<'id, Alloc<'static>>,
) -> Result<(), CliError> {
    if json_mode {
        let encoded = encode_eval_response_json(resp, alloc);
        let res = out.line(cx, encoded.as_str());
        encoded.free(alloc);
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
