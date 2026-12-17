//! `blaze prof`: live CBOR profiling RPC client and historical snapshot inspector for Blaze and
//! arbitrary Rust programs running on `bstd` / Blaze JIT.
//!
//! Subcommands:
//! - `blaze prof ls` — lists live attachable processes under `$HOME/.blaze/profiles/live/` and
//!   persisted historical `.cbor` snapshots under `$HOME/.blaze/profiles/`.
//! - `blaze prof status <pid>` — queries live process profiling status over CBOR RPC.
//! - `blaze prof on <pid> [--level totals|spans|detail] [--sampler]` — enables profiling live.
//! - `blaze prof off <pid>` — disables profiling live without restarting.
//! - `blaze prof snapshot <pid> [--reset] [--no-save] [--json|--cbor]` — captures a live snapshot.
//! - `blaze prof show [snapshot|latest] [--json|--cbor]` — displays a persisted snapshot.
//! - `blaze prof advise [snapshot|latest] [--pid <pid>]` — prints ranked optimization advice.
//! - `blaze prof annotate <pid> <tag> [note...]` — injects a timeline marker into a live process.

use core::fmt::Write as _;
use core::time::Duration;

use blaze_launch_rt::jit_telemetry::JitTelemetryReport;
use blaze_own::String;
use bstd::args::Args;
use bstd::cli::ParseOutcome;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, EntryKind, Fs, ReadWrite, Unsynced};
use bstd::local::Local;
use bstd::mem::{Bytes, Frame};
use bstd::net::Conn;
use bstd::out::Out;
use bstd::path::Path;
use bstd::telemetry::{
    Level,
    advise::format_advice_into,
    rpc::{
        RpcError, RpcRequest, RpcResponse, StoredSnapshot,
        decode_frame_prefix, decode_response_in, decode_snapshot_in, encode_frame_in, encode_request_in,
        encode_snapshot_in, format_snapshot_json_into, format_snapshot_text_into,
    },
};

use blaze_tool_rt::home::HomeRoot;
use blaze_tool_rt::entry::check_cancelled;

type CliError = blaze_tool_rt::entry::CliError<ProfError>;

#[derive(Debug)]
pub(crate) enum ProfError {
    Home(bstd::fs::HomeError),
    Net(bstd::net::NetError),
    Rpc(RpcError),
    Trace(bstd::fs::FsError),
}

blaze_own::enum_from!(ProfError {
    Home(bstd::fs::HomeError),
    Net(bstd::net::NetError),
    Rpc(RpcError),
});

impl core::fmt::Display for ProfError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Home(why) => write!(f, "blaze prof: {why}"),
            Self::Net(why) => write!(f, "blaze prof: {why}"),
            Self::Rpc(why) => write!(f, "blaze prof: {why}"),
            Self::Trace(why) => write!(f, "blaze prof --jit: {why}. Select a saved trace with --jit-trace"),
        }
    }
}

#[derive(Clone, Copy)]
struct AfterReply;

impl bstd::error::Why for AfterReply {
    fn id(self) -> &'static str {
        "prof-after-reply: hangup cannot invalidate a complete RPC response or recover a reset snapshot"
    }
}

fn format_error(_: core::fmt::Error) -> CliError {
    prof_err("blaze prof: cannot format output")
}

const RPC_WAIT: Duration = Duration::from_secs(2);
const PROBE_WAIT: Duration = Duration::from_millis(250);
const HANGUP_WAIT: Duration = Duration::from_millis(200);
const RECV_CHUNK: usize = 4096;

/// Parsed options for `blaze prof <action> [args...]`.
pub(crate) struct ProfArgs<'a> {
    pub(crate) action: &'a str,
    pub(crate) rest: &'a [&'a str],
    pub(crate) level: Option<&'a str>,
    pub(crate) sampler: Option<bool>,
    pub(crate) reset: bool,
    pub(crate) no_save: bool,
    pub(crate) json: bool,
    pub(crate) cbor: bool,
    pub(crate) jit: bool,
    pub(crate) jit_trace: Option<&'a str>,
    pub(crate) pid: Option<&'a str>,
}

fn prof_err(msg: &'static str) -> CliError {
    CliError::Text { what: msg }
}

fn prof_error(why: impl Into<ProfError>) -> CliError {
    CliError::Tool(why.into())
}

fn rpc_roundtrip<'f>(
    cx: &Cx,
    clock: &Clock,
    live_dir: &Dir<ReadWrite>,
    pid: &str,
    req: &RpcRequest<&'f Frame>,
    wait: Duration,
    frame: &'f Frame,
) -> Result<RpcResponse<&'f Frame>, CliError> {
    let Ok(expected_pid) = pid.parse::<u32>() else {
        return Err(prof_err("blaze prof: expected a positive numeric PID"));
    };
    if expected_pid == 0 || !pid.bytes().all(|b| b.is_ascii_digit()) {
        return Err(prof_err("blaze prof: expected a positive numeric PID"));
    }
    let mut sock_name = String::new_in(frame);
    write!(sock_name, "{pid}.sock").map_err(format_error)?;
    let sock_path = Path::new(sock_name.as_str())
        .map_err(|_| prof_err("blaze prof: invalid PID socket name"))?;
    let rpc_cx = cx.until(clock.after(wait));
    let conn = Local::beneath(live_dir).connect(&rpc_cx, &sock_path).map_err(prof_error)?;
    let res = exchange_frame(&rpc_cx, &conn, req, frame);
    let closed = conn.finish(&cx.until(clock.after(HANGUP_WAIT)));
    let reply = res?;
    if let Err(why) = closed {
        bstd::error::ignored(why, AfterReply);
    }
    // In particular, never publish a snapshot under a different process's name.
    let actual_pid = match &reply {
        RpcResponse::Status(status) => Some(status.meta.pid),
        RpcResponse::Snapshot(snapshot) => Some(snapshot.meta.pid),
        RpcResponse::ProfilingSet { .. }
        | RpcResponse::Analysis { .. }
        | RpcResponse::Annotated { .. }
        | RpcResponse::Snapshots(_)
        | RpcResponse::Error { .. } => None,
    };
    if actual_pid.is_some_and(|actual| actual != expected_pid) {
        return Err(prof_err("blaze prof: RPC reply PID does not match requested process"));
    }
    Ok(reply)
}

fn exchange_frame<'f>(
    cx: &Cx,
    conn: &Conn,
    req: &RpcRequest<&'f Frame>,
    frame: &'f Frame,
) -> Result<RpcResponse<&'f Frame>, CliError> {
    let payload = encode_request_in(req, frame);
    let framed = encode_frame_in(payload.as_slice(), frame).map_err(prof_error)?;
    conn.send_all(cx, framed.as_slice()).map_err(prof_error)?;

    let mut buf = Bytes::new_in(frame, "blaze prof rpc response");
    loop {
        let ask = match decode_frame_prefix(buf.as_slice()) {
            Ok((payload, _rest)) => return decode_response_in(payload, frame).map_err(prof_error),
            Err(RpcError::TruncatedHeader) => 4usize.checked_sub(buf.len()),
            Err(RpcError::TruncatedPayload { have, need }) => need.checked_sub(have),
            Err(why @ (RpcError::EmptyFrame
                | RpcError::FrameTooLarge { .. }
                | RpcError::Cbor(_)
                | RpcError::UnsupportedVersion { .. }
                | RpcError::InvalidValue { .. })) => return Err(prof_error(why)),
        }
        .filter(|&remaining| remaining > 0)
        .ok_or_else(|| prof_err("blaze prof: inconsistent RPC frame length"))?
        .min(RECV_CHUNK);
        match conn.recv(cx, ask, &mut buf) {
            Ok(0) => return Err(prof_err("blaze prof: peer closed connection mid-frame")),
            Ok(_) => {}
            Err(why) => return Err(prof_error(why)),
        }
    }
}

/// Persists a `StoredSnapshot` atomically to `$HOME/.blaze/profiles/<pid>-<id>.cbor`.
pub(crate) fn save_snapshot_file<'f>(
    cx: &Cx,
    profiles_dir: &Dir<ReadWrite>,
    snap: &StoredSnapshot<&'f Frame>,
    frame: &'f Frame,
) -> Result<String<&'f Frame>, CliError> {
    let bytes = encode_snapshot_in(snap, frame);
    let mut name = String::new_in(frame);
    write!(name, "{}-{:06}.cbor", snap.meta.pid, snap.id).map_err(format_error)?;
    let rel = Path::new(name.as_str()).map_err(|_| prof_err("blaze prof: invalid snapshot filename"))?;
    profiles_dir.publish_unsynced(cx, &rel, Content::bytes(bytes.as_slice()), Unsynced::No)?;
    Ok(name)
}

fn load_snapshot_file<'f>(
    cx: &Cx,
    profiles_dir: &Dir<ReadWrite>,
    selector: &str,
    frame: &'f Frame,
) -> Result<StoredSnapshot<&'f Frame>, CliError> {
    let target_name = if selector.is_empty() || selector == "latest" {
        let no_snapshots = || prof_err("blaze prof: no saved `.cbor` snapshots in the profiles directory");
        let entries = profiles_dir.own_entries_if_there(cx)?.ok_or_else(no_snapshots)?;
        // Names start with the PID. Use the listing's mtime, breaking ties by sorted name.
        let latest = (0..entries.len())
            .filter(|&i| entries.kind(i) == EntryKind::File && entries.name(i).ends_with(".cbor"))
            .max_by_key(|&i| (entries.look(i).modified_ns, entries.name(i)))
            .ok_or_else(no_snapshots)?;
        String::from_str_in(entries.name(latest), frame)
    } else if selector.ends_with(".cbor") {
        String::from_str_in(selector, frame)
    } else {
        let mut s = String::new_in(frame);
        write!(s, "{selector}.cbor").map_err(format_error)?;
        s
    };
    let rel = Path::new(target_name.as_str())
        .map_err(|_| prof_err("blaze prof: invalid snapshot selector path"))?;
    let mut bytes = Bytes::new_in(frame, "blaze prof snapshot read");
    profiles_dir.read_all_confined(cx, &rel, &mut bytes)?;
    decode_snapshot_in(bytes.as_slice(), frame).map_err(prof_error)
}

fn write_snapshot_out(
    cx: &Cx,
    out: &Out,
    snap: &StoredSnapshot<&Frame>,
    json: bool,
    cbor: bool,
    frame: &Frame,
) -> Result<(), CliError> {
    if cbor {
        let raw = encode_snapshot_in(snap, frame);
        out.write_all(cx, raw.as_slice())?;
        return Ok(());
    }
    let mut text = String::new_in(frame);
    if json {
        format_snapshot_json_into(snap, &mut text).map_err(format_error)?;
        text.push('\n');
    } else {
        format_snapshot_text_into(snap, &mut text).map_err(format_error)?;
    }
    out.write_all(cx, text.as_bytes())?;
    Ok(())
}

/// CLI entry point for `blaze prof ...`.
pub(crate) fn command(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    out: &Out,
    err: &Out,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let parsed = match blaze_tool_rt::entry::parse(args, erased.handle())? {
        ParseOutcome::Matched(m) => m,
        ParseOutcome::Help { .. } => return blaze_tool_rt::entry::print_help(cx, Some("prof"), out),
        ParseOutcome::Version { name, version } => {
            out.line(cx, format_args!("{name} {version}"))?;
            return Ok(Status::OK);
        }
    };
    let pos = parsed.pre_passthrough_positionals();
    if parsed.flag("json") && parsed.flag("cbor") {
        return Err(CliError::Usage("blaze prof: choose either --json or --cbor"));
    }
    if parsed.flag("sampler") && parsed.flag("no-sampler") {
        return Err(CliError::Usage("blaze prof: choose either --sampler or --no-sampler"));
    }
    let (action, rest) = match pos.split_first() {
        Some((&action, rest)) => (action, rest),
        None => ("ls", pos),
    };
    let sampler = if parsed.flag("sampler") {
        Some(true)
    } else if parsed.flag("no-sampler") {
        Some(false)
    } else {
        None
    };
    let prof_args = ProfArgs {
        action,
        rest,
        level: parsed.opt("level"),
        sampler,
        reset: parsed.flag("reset"),
        no_save: parsed.flag("no-save"),
        json: parsed.flag("json"),
        cbor: parsed.flag("cbor"),
        jit: parsed.flag("jit"),
        jit_trace: parsed.opt("jit-trace"),
        pid: parsed.opt("pid"),
    };
    // Validate before selecting the JIT branch or issuing a state-changing RPC.
    let jit = prof_args.jit || prof_args.jit_trace.is_some();
    if jit && !pos.is_empty() && action != "show" {
        return Err(CliError::Usage("blaze prof: JIT telemetry cannot be combined with this action"));
    }
    if prof_args.jit_trace.is_some() && !rest.is_empty() {
        return Err(CliError::Usage("blaze prof: specify only one JIT trace"));
    }
    if matches!(action, "ls" | "list") && !rest.is_empty() {
        return Err(CliError::Usage("blaze prof ls takes no arguments"));
    }
    if matches!(action, "show" | "advise") && rest.len() > 1 {
        return Err(CliError::Usage("blaze prof: specify at most one snapshot"));
    }
    if prof_args.pid.is_some() && (matches!(action, "ls" | "list" | "show") || (action == "advise" && !rest.is_empty())) {
        return Err(CliError::Usage("blaze prof: --pid requires a live process action without a saved snapshot"));
    }
    if (prof_args.reset || prof_args.no_save) && action != "snapshot" {
        return Err(CliError::Usage("blaze prof: --reset and --no-save require snapshot"));
    }
    if (prof_args.level.is_some() || sampler.is_some()) && !matches!(action, "on" | "off") {
        return Err(CliError::Usage("blaze prof: --level, --sampler and --no-sampler require on or off"));
    }
    if (prof_args.json || prof_args.cbor) && !jit && !matches!(action, "snapshot" | "show") {
        return Err(CliError::Usage("blaze prof: --json and --cbor require snapshot or show, or use --jit --json"));
    }
    let home = HomeRoot::from_env(env)?
        .ok_or_else(|| prof_err("blaze prof: BLAZE_HOME and HOME are unset"))?;
    run(cx, clock, fs, home, out, err, prof_args, frame)
}

fn analyze_trace(text: &str) -> Result<JitTelemetryReport, CliError> {
    // The shared analyzer skips malformed rows. Count non-comment records independently
    // so a partial report cannot masquerade as a complete one.
    let records = text.lines()
        .map(|line| line.trim_end_matches('\r'))
        .filter(|line| !line.is_empty() && !line.starts_with('@') && !line.starts_with('#'))
        .count();
    let report = JitTelemetryReport::analyze_tab_lines(text);
    if usize::try_from(report.total_functions) != Ok(records) {
        return Err(prof_err("blaze prof --jit: malformed telemetry record"));
    }
    Ok(report)
}

/// Renders JIT tiering, cold-compile waste, `CodeRecord` cache hit rate, and top-10 stack-frame
/// telemetry for `blaze prof --jit`.
fn run_jit_prof(
    cx: &Cx,
    profiles_dir: &Dir<ReadWrite>,
    selector: Option<&str>,
    json: bool,
    cbor: bool,
    out: &Out,
    err: &Out,
    frame: &Frame,
) -> Result<Status, CliError> {
    if cbor {
        return Err(prof_err(
            "blaze prof --jit: `--cbor` is not supported for JIT telemetry (use default `blaze-tab` or `--json`)",
        ));
    }

    // The sibling has no access to the profiled process's in-memory JIT counters.
    let name = selector.filter(|s| !s.is_empty() && *s != "latest").unwrap_or("jit-latest.tab");
    let rel = Path::new(name)
        .map_err(|_| prof_err("blaze prof --jit: invalid JIT trace file path"))?;
    let mut bytes = Bytes::new_in(frame, "blaze prof --jit trace read");
    profiles_dir.read_all_confined(cx, &rel, &mut bytes)
        .map_err(|why| CliError::Tool(ProfError::Trace(why)))?;
    let text = core::str::from_utf8(bytes.as_slice())
        .map_err(|_| prof_err("blaze prof --jit: JIT trace file is not valid UTF-8"))?;
    let report = analyze_trace(text)?;

    if report.total_functions == 0 {
        err.write_all(
            cx,
            b"blaze prof --jit: no JIT telemetry records captured yet (enable with BLAZE_JIT_TRACE=1)\n",
        )?;
    }

    let mut text = String::new_in(frame);
    if json {
        report.render_json(&mut text)
    } else {
        report.render_blaze_tab(&mut text)
    }.map_err(|_| prof_err("blaze prof --jit: cannot format trace"))?;
    out.write_all(cx, text.as_bytes())?;
    Ok(Status::OK)
}

/// Entry point for `blaze prof <ls|status|on|off|snapshot|show|advise|annotate> ...`.
pub(crate) fn run(
    cx: &Cx,
    clock: &Clock,
    fs: &Fs,
    home: HomeRoot<'_>,
    out: &Out,
    err: &Out,
    args: ProfArgs<'_>,
    frame: &Frame,
) -> Result<Status, CliError> {
    let profiles_dir = home.open_subpath(cx, fs, blaze_paths::home::PROFILES, frame).map_err(prof_error)?;
    if args.jit || args.jit_trace.is_some() {
        return run_jit_prof(
            cx,
            &profiles_dir,
            args.jit_trace.or_else(|| args.rest.first().copied()),
            args.json,
            args.cbor,
            out,
            err,
            frame,
        );
    }
    let live_dir = || home.open_subpath(cx, fs, blaze_paths::home::PROFILES_LIVE, frame).map_err(prof_error);
    let target_pid = || match (args.pid, args.rest) {
        (Some(pid), []) => Ok(pid),
        (None, [pid]) => Ok(*pid),
        (None, []) => Err(CliError::Usage("blaze prof: missing PID")),
        (Some(_), [_, ..]) | (None, [_, _, ..]) => Err(CliError::Usage("blaze prof: specify exactly one PID")),
    };
    match args.action {
        "ls" | "list" => {
            let live_dir = live_dir()?;
            let mut buf = String::new_in(frame);
            let live_path = home.format_subpath(blaze_paths::home::PROFILES_LIVE, frame);
            writeln!(buf, "Live processes ({}):", live_path.as_str()).map_err(format_error)?;
            let mut live_count = 0usize;
            if let Some(entries) = live_dir.own_entries_if_there(cx)? {
                for i in 0..entries.len() {
                    check_cancelled()?;
                    let name = entries.name(i);
                    let Some(pid) = name.strip_suffix(".sock") else { continue };
                    match rpc_roundtrip(cx, clock, &live_dir, pid, &RpcRequest::Status, PROBE_WAIT, frame) {
                        Ok(RpcResponse::Status(st)) => {
                            live_count += 1;
                            writeln!(
                                buf,
                                "  pid={:<7} mode={:<4} profiling={:<3} level={:<6} sampler={:<3} snaps={:<2} program={}",
                                st.meta.pid,
                                st.meta.mode.name(),
                                if st.profiling_enabled { "on" } else { "off" },
                                st.level.name(),
                                if st.sampler_enabled { "on" } else { "off" },
                                st.snapshots_kept,
                                st.meta.program.as_str(),
                            ).map_err(format_error)?;
                        }
                        Ok(RpcResponse::Error { message, .. }) => {
                            writeln!(buf, "  pid={pid:<7} ({})", message.as_str()).map_err(format_error)?;
                        }
                        Ok(RpcResponse::ProfilingSet { .. }
                            | RpcResponse::Snapshot(_)
                            | RpcResponse::Analysis { .. }
                            | RpcResponse::Annotated { .. }
                            | RpcResponse::Snapshots(_)) => {
                            return Err(prof_err("blaze prof ls: unexpected RPC reply variant"));
                        }
                        Err(why) => {
                            writeln!(buf, "  pid={pid:<7} (stale or unresponsive socket: {why})").map_err(format_error)?;
                        }
                    }
                }
            }
            if live_count == 0 {
                writeln!(buf, "  (none)").map_err(format_error)?;
            }
            let profiles_path = home.format_subpath(blaze_paths::home::PROFILES, frame);
            writeln!(buf, "\nSaved snapshots ({}):", profiles_path.as_str()).map_err(format_error)?;
            let mut saved_count = 0usize;
            if let Some(entries) = profiles_dir.own_entries_if_there(cx)? {
                for (name, kind) in entries.iter() {
                    if kind == EntryKind::File && name.ends_with(".cbor") {
                        writeln!(buf, "  {name}").map_err(format_error)?;
                        saved_count += 1;
                    }
                }
            }
            if saved_count == 0 {
                writeln!(buf, "  (none)").map_err(format_error)?;
            }
            out.write_all(cx, buf.as_bytes())?;
            Ok(Status::OK)
        }
        "status" => {
            let pid = target_pid()?;
            let reply = rpc_roundtrip(cx, clock, &live_dir()?, pid, &RpcRequest::Status, RPC_WAIT, frame)?;
            match reply {
                RpcResponse::Status(st) => {
                    let mut buf = String::new_in(frame);
                    writeln!(
                        buf,
                        "pid={} program={} mode={} uptime_ms={} profiling={} level={} sampler={} gen={} custom_metrics={} snapshots={}",
                        st.meta.pid,
                        st.meta.program.as_str(),
                        st.meta.mode.name(),
                        st.meta.uptime_ns / 1_000_000,
                        if st.profiling_enabled { "on" } else { "off" },
                        st.level.name(),
                        if st.sampler_enabled { "on" } else { "off" },
                        st.generation,
                        st.custom_metrics,
                        st.snapshots_kept,
                    ).map_err(format_error)?;
                    out.write_all(cx, buf.as_bytes())?;
                    Ok(Status::OK)
                }
                RpcResponse::Error { message, .. } => {
                    err.write_all(cx, message.as_bytes())?;
                    err.write_all(cx, b"\n")?;
                    Ok(Status::FAILED)
                }
                RpcResponse::ProfilingSet { .. }
                | RpcResponse::Snapshot(_)
                | RpcResponse::Analysis { .. }
                | RpcResponse::Annotated { .. }
                | RpcResponse::Snapshots(_) => Err(prof_err("blaze prof status: unexpected RPC reply variant")),
            }
        }
        "on" | "off" => {
            let enabled = args.action == "on";
            let pid = target_pid()?;
            let level = match args.level {
                Some(name) => Some(Level::from_name(name).ok_or_else(|| {
                    prof_err("blaze prof: unknown --level (expected `totals`, `spans`, or `detail`)")
                })?),
                None => None,
            };
            let req = RpcRequest::SetProfiling { enabled, level, sampler: args.sampler };
            let reply = rpc_roundtrip(cx, clock, &live_dir()?, pid, &req, RPC_WAIT, frame)?;
            match reply {
                RpcResponse::ProfilingSet { enabled, level, sampler, generation } => {
                    let mut buf = String::new_in(frame);
                    writeln!(
                        buf,
                        "pid={pid} profiling={} level={} sampler={} gen={generation}",
                        if enabled { "on" } else { "off" },
                        level.name(),
                        if sampler { "on" } else { "off" },
                    ).map_err(format_error)?;
                    out.write_all(cx, buf.as_bytes())?;
                    Ok(Status::OK)
                }
                RpcResponse::Error { message, .. } => {
                    err.write_all(cx, message.as_bytes())?;
                    err.write_all(cx, b"\n")?;
                    Ok(Status::FAILED)
                }
                RpcResponse::Status(_)
                | RpcResponse::Snapshot(_)
                | RpcResponse::Analysis { .. }
                | RpcResponse::Annotated { .. }
                | RpcResponse::Snapshots(_) => Err(prof_err("blaze prof on|off: unexpected RPC reply variant")),
            }
        }
        "snapshot" => {
            let pid = target_pid()?;
            let req = RpcRequest::Snapshot { reset: args.reset, include_advice: true };
            let reply = rpc_roundtrip(cx, clock, &live_dir()?, pid, &req, RPC_WAIT, frame)?;
            match reply {
                RpcResponse::Snapshot(snap) => {
                    if !args.no_save {
                        match save_snapshot_file(cx, &profiles_dir, &snap, frame) {
                            Ok(saved) => {
                                let profiles_path = home.format_subpath(blaze_paths::home::PROFILES, frame);
                                err.line(cx, format_args!("saved {}/{}", profiles_path.as_str(), saved.as_str()))?;
                            }
                            Err(why) => {
                                // A reset may already have consumed the only copy.
                                write_snapshot_out(cx, out, &snap, args.json, args.cbor, frame)?;
                                err.line(cx, format_args!("blaze prof: could not save snapshot: {why}"))?;
                                return Ok(Status::FAILED);
                            }
                        }
                    }
                    write_snapshot_out(cx, out, &snap, args.json, args.cbor, frame)?;
                    Ok(Status::OK)
                }
                RpcResponse::Error { message, .. } => {
                    err.write_all(cx, message.as_bytes())?;
                    err.write_all(cx, b"\n")?;
                    Ok(Status::FAILED)
                }
                RpcResponse::Status(_)
                | RpcResponse::ProfilingSet { .. }
                | RpcResponse::Analysis { .. }
                | RpcResponse::Annotated { .. }
                | RpcResponse::Snapshots(_) => Err(prof_err("blaze prof snapshot: unexpected RPC reply variant")),
            }
        }
        "show" => {
            let selector = args.rest.first().copied().unwrap_or("latest");
            let snap = load_snapshot_file(cx, &profiles_dir, selector, frame)?;
            write_snapshot_out(cx, out, &snap, args.json, args.cbor, frame)?;
            Ok(Status::OK)
        }
        "advise" => {
            if let Some(pid) = args.pid {
                let req = RpcRequest::Analyze { id: None };
                let reply = rpc_roundtrip(cx, clock, &live_dir()?, pid, &req, RPC_WAIT, frame)?;
                match reply {
                    RpcResponse::Analysis { advice, .. } => {
                        let mut buf = String::new_in(frame);
                        format_advice_into(advice.as_slice(), &mut buf).map_err(format_error)?;
                        out.write_all(cx, buf.as_bytes())?;
                        return Ok(Status::OK);
                    }
                    RpcResponse::Error { message, .. } => {
                        err.write_all(cx, message.as_bytes())?;
                        err.write_all(cx, b"\n")?;
                        return Ok(Status::FAILED);
                    }
                    RpcResponse::Status(_)
                    | RpcResponse::ProfilingSet { .. }
                    | RpcResponse::Snapshot(_)
                    | RpcResponse::Annotated { .. }
                    | RpcResponse::Snapshots(_) => return Err(prof_err("blaze prof advise: unexpected RPC reply variant")),
                }
            }
            let selector = args.rest.first().copied().unwrap_or("latest");
            let snap = load_snapshot_file(cx, &profiles_dir, selector, frame)?;
            let mut buf = String::new_in(frame);
            if snap.advice.is_empty() {
                let analyzed = bstd::telemetry::advise::analyze_in(&snap.summary, frame);
                format_advice_into(analyzed.as_slice(), &mut buf).map_err(format_error)?;
            } else {
                format_advice_into(snap.advice.as_slice(), &mut buf).map_err(format_error)?;
            }
            out.write_all(cx, buf.as_bytes())?;
            Ok(Status::OK)
        }
        "annotate" => {
            let (pid, parts) = match args.pid {
                Some(pid) => (pid, args.rest),
                None => {
                    let (pid, parts) = args.rest.split_first()
                        .ok_or_else(|| prof_err("blaze prof annotate: usage `blaze prof annotate <pid> <tag> [note...]`"))?;
                    (*pid, parts)
                }
            };
            let (&tag, note_parts) = parts.split_first()
                .ok_or_else(|| prof_err("blaze prof annotate: missing <tag>"))?;
            let mut note = String::new_in(frame);
            for (i, part) in note_parts.iter().enumerate() {
                if i > 0 {
                    note.push(' ');
                }
                note.push_str(part);
            }
            let req = RpcRequest::Annotate {
                tag: String::from_str_in(tag, frame),
                note,
            };
            let reply = rpc_roundtrip(cx, clock, &live_dir()?, pid, &req, RPC_WAIT, frame)?;
            match reply {
                RpcResponse::Annotated { at_ns } => {
                    let mut buf = String::new_in(frame);
                    writeln!(buf, "annotated pid={pid} tag={tag} at_ms={}", at_ns / 1_000_000).map_err(format_error)?;
                    out.write_all(cx, buf.as_bytes())?;
                    Ok(Status::OK)
                }
                RpcResponse::Error { message, .. } => {
                    err.write_all(cx, message.as_bytes())?;
                    err.write_all(cx, b"\n")?;
                    Ok(Status::FAILED)
                }
                RpcResponse::Status(_)
                | RpcResponse::ProfilingSet { .. }
                | RpcResponse::Snapshot(_)
                | RpcResponse::Analysis { .. }
                | RpcResponse::Snapshots(_) => Err(prof_err("blaze prof annotate: unexpected RPC reply variant")),
            }
        }
        _unknown => Err(prof_err(
            "blaze prof: unknown action (expected `ls`, `status`, `on`, `off`, `snapshot`, `show`, `advise`, or `annotate`)",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bstd::io::{Io, Limits, SimWorld};

    #[test]
    fn fresh_home_lists_empty_profiles_and_conflicting_targets_are_refused() {
        let io = Io::simulated(SimWorld::new(20, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("context");
        let fs = io.need_fs().expect("fs");
        let clock = io.need_clock().expect("clock");
        let out = io.need_out().expect("stdout");
        let err = io.need_err().expect("stderr");
        let alloc = blaze_own::testing::heap().shared();
        let env = Env::from_vars(bstd::env::Vars::from_pairs_in(&[("BLAZE_HOME", "/custom")], alloc));
        let invoke = |words: &[&str]| {
            let args = Args::from_list(bstd::args::ArgList::from_slices_in(words, alloc));
            command(&cx, &args, &fs, Some(&env), &clock, &out, &err)
        };
        assert_eq!(invoke(&["blaze", "prof", "ls"]).expect("list"), Status::OK);
        let bytes = io.script(|host| host.out.clone()).expect("stdout");
        let listing = core::str::from_utf8(&bytes).expect("UTF-8");
        assert!(listing.contains("/custom/profiles/live"));
        assert_eq!(listing.matches("(none)").count(), 2);
        assert!(matches!(
            invoke(&["blaze", "prof", "snapshot", "1", "--pid", "2", "--reset"]),
            Err(CliError::Usage(_))
        ));
    }

    #[test]
    fn malformed_jit_row_cannot_hide_among_valid_records() {
        let valid = "@jit_trace\r\n# comment\nfn\tα\ttier1\t1\t2\t3\t4\t0\tcold\r\n";
        assert_eq!(analyze_trace(valid).unwrap().total_functions, 1);
        assert!(analyze_trace("fn\tx\ttier1\t1\t2\t3\t4\t0\tcold\nfn\tbad").is_err());
        assert!(analyze_trace("fn\tx\ttier1\t18446744073709551616\t2\t3\t4\t0\tcold").is_err());
    }

    #[test]
    fn missing_trace_names_the_requested_file_instead_of_sampling_the_sibling() {
        let io = Io::simulated(SimWorld::new(19, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("context");
        let fs = io.need_fs().expect("fs");
        let profiles = fs.open_dir(&cx, &Path::new("profiles").unwrap()).expect("profiles");
        let out = io.need_out().expect("stdout");
        let err = io.need_err().expect("stderr");
        let long = bstd::mem::format_in!(cx.frame(), "{:0180}.tab", 1);
        for (selector, name) in [
            (None, "jit-latest.tab"),
            (Some("saved.tab"), "saved.tab"),
            (Some(long.as_str()), long.as_str()),
        ] {
            let failure = run_jit_prof(&cx, &profiles, selector, false, false, &out, &err, cx.frame())
                .expect_err("a missing trace must fail");
            let message = bstd::mem::format_in!(cx.frame(), "{failure}");
            assert!(message.as_str().contains(name));
            assert!(message.as_str().contains("--jit-trace"));
        }
    }
}
