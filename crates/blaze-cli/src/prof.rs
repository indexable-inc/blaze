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

use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_own::{String, Vec};
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Fs, ReadWrite, Unsynced};
use bstd::local::Local;
use bstd::mem::{Bytes, Frame};
use bstd::net::Conn;
use bstd::out::Out;
use bstd::path::Path;
use bstd::telemetry::{
    Level,
    advise::format_advice_into,
    rpc::{
        MAX_RPC_FRAME_BYTES, RpcRequest, RpcResponse, StoredSnapshot,
        decode_response_in, decode_snapshot_in, encode_frame_in, encode_request_in,
        encode_snapshot_in, format_snapshot_json_into, format_snapshot_text_into,
    },
};

use crate::CliError;

/// Why prof.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// Probing a socket in `blaze prof ls` failed; the pid is reported as stale/unresponsive.
    StaleSocketProbe,
    /// Saving a live snapshot to disk failed; the snapshot is still printed to stdout.
    SnapshotSaveOptional,
    /// Optional default `$HOME/.blaze/profiles/jit-latest.tab` file is absent; falls back to in-process JIT snapshot.
    JitTraceOptional,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::StaleSocketProbe => "stale-socket-probe: probing a candidate live profiling socket failed during `blaze prof ls`; the socket is printed as stale or unresponsive",
            Ignore::SnapshotSaveOptional => "snapshot-save-optional: persisting a live profiling snapshot file failed; the snapshot is still written to stdout",
            Ignore::JitTraceOptional => "jit-trace-optional: default jit-latest.tab trace file is absent; falling back to in-process JIT telemetry snapshot",
        }
    }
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

fn open_profiles_dirs(
    cx: &Cx,
    fs: &Fs,
    home: crate::store::HomeRoot<'_>,
) -> Result<(Dir<ReadWrite>, Dir<ReadWrite>), CliError> {
    let (profiles_base, profiles_rel, live_rel) = match home {
        crate::store::HomeRoot::BlazeHome(bh) => (
            bh,
            blaze_paths::home::names::PROFILES,
            "profiles/live",
        ),
        crate::store::HomeRoot::UserHome(uh) => (
            uh,
            blaze_paths::home::PROFILES,
            blaze_paths::home::PROFILES_LIVE,
        ),
    };
    let profiles_path = Path::new(profiles_rel)
        .map_err(|_| prof_err("blaze prof: invalid profiles directory path"))?;
    let live_path = Path::new(live_rel)
        .map_err(|_| prof_err("blaze prof: invalid live profiles directory path"))?;
    let profiles = fs
        .home(cx, profiles_base, &profiles_path)
        .map_err(|_| prof_err("blaze prof: could not open profiles directory"))?;
    let live = fs
        .home(cx, profiles_base, &live_path)
        .map_err(|_| prof_err("blaze prof: could not open live profiles directory"))?;
    Ok((profiles, live))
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
    let mut sock_name = String::new_in(frame);
    let _ = write!(sock_name, "{pid}.sock");
    let sock_path = Path::new(sock_name.as_str())
        .map_err(|_| prof_err("blaze prof: invalid PID socket name"))?;
    let rpc_cx = cx.until(clock.after(wait));
    let conn = Local::beneath(live_dir)
        .connect(&rpc_cx, &sock_path)
        .map_err(|_| prof_err("blaze prof: could not connect to live process socket (is it running with profiling RPC enabled?)"))?;
    let res = exchange_frame(&rpc_cx, &conn, req, frame);
    let _ = conn.finish(&cx.until(clock.after(HANGUP_WAIT)));
    res
}

fn exchange_frame<'f>(
    cx: &Cx,
    conn: &Conn,
    req: &RpcRequest<&'f Frame>,
    frame: &'f Frame,
) -> Result<RpcResponse<&'f Frame>, CliError> {
    let payload = encode_request_in(req, frame);
    let framed = encode_frame_in(payload.as_slice(), frame)
        .map_err(|_| prof_err("blaze prof: request frame exceeds protocol limit"))?;
    conn.send_all(cx, framed.as_slice())
        .map_err(|_| prof_err("blaze prof: failed sending CBOR RPC request"))?;

    let mut buf = Bytes::new_in(frame, "blaze prof rpc response");
    let mut want = 4usize;
    let mut header_read = false;
    loop {
        if !header_read && buf.len() >= 4 {
            let hdr = buf.as_slice();
            let len = u32::from_be_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]) as usize;
            if len == 0 || len > MAX_RPC_FRAME_BYTES {
                return Err(prof_err("blaze prof: response frame length out of bounds (1..=16 MiB)"));
            }
            want = 4 + len;
            header_read = true;
        }
        if header_read && buf.len() >= want {
            break;
        }
        let ask = (want - buf.len()).max(RECV_CHUNK);
        match conn.recv(cx, ask, &mut buf) {
            Ok(0) => return Err(prof_err("blaze prof: peer closed connection mid-frame")),
            Ok(_) => {}
            Err(_) => return Err(prof_err("blaze prof: timed out or failed reading RPC response")),
        }
    }
    decode_response_in(&buf.as_slice()[4..want], frame)
        .map_err(|_| prof_err("blaze prof: corrupt CBOR RPC response payload"))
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
    let _ = write!(name, "{}-{:06}.cbor", snap.meta.pid, snap.id);
    let rel = Path::new(name.as_str()).map_err(|_| prof_err("blaze prof: invalid snapshot filename"))?;
    profiles_dir
        .publish_unsynced(cx, &rel, Content::bytes(bytes.as_slice()), Unsynced::No)
        .map_err(|_| prof_err("blaze prof: failed writing snapshot `.cbor` file"))?;
    Ok(name)
}

fn load_snapshot_file<'f>(
    cx: &Cx,
    profiles_dir: &Dir<ReadWrite>,
    selector: &str,
    frame: &'f Frame,
) -> Result<StoredSnapshot<&'f Frame>, CliError> {
    let target_name = if selector.is_empty() || selector == "latest" {
        let mut names: Vec<String<&'f Frame>, &'f Frame> = Vec::new_in(frame);
        let entries = profiles_dir
            .own_entries(cx)
            .map_err(|_| prof_err("blaze prof: could not list `$HOME/.blaze/profiles`"))?;
        for i in 0..entries.len() {
            let n = entries.name(i);
            if n.ends_with(".cbor") {
                names.push(String::from_str_in(n, frame));
            }
        }
        names.sort_by(|a, b| a.as_str().cmp(b.as_str()));
        names
            .pop()
            .ok_or_else(|| prof_err("blaze prof: no saved `.cbor` snapshots found in `$HOME/.blaze/profiles`"))?
    } else if selector.ends_with(".cbor") {
        String::from_str_in(selector, frame)
    } else {
        let mut s = String::new_in(frame);
        let _ = write!(s, "{selector}.cbor");
        s
    };
    let rel = Path::new(target_name.as_str())
        .map_err(|_| prof_err("blaze prof: invalid snapshot selector path"))?;
    let mut bytes = Bytes::new_in(frame, "blaze prof snapshot read");
    profiles_dir
        .read_all(cx, &rel, &mut bytes)
        .map_err(|_| prof_err("blaze prof: snapshot file not found"))?;
    decode_snapshot_in(bytes.as_slice(), frame)
        .map_err(|_| prof_err("blaze prof: corrupt `.cbor` snapshot file"))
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
        let _ = out.write_all(cx, raw.as_slice());
        return Ok(());
    }
    let mut text = String::new_in(frame);
    if json {
        let _ = format_snapshot_json_into(snap, &mut text);
        text.push('\n');
    } else {
        let _ = format_snapshot_text_into(snap, &mut text);
    }
    let _ = out.write_all(cx, text.as_bytes());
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
    let mut argv: Vec<&str, &Frame> = Vec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), frame) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { command, path }) => {
            let mut buf = String::new_in(frame);
            let _ = bstd::cli::format_help_with_path_into(command, path.as_slice(), false, &mut buf);
            let _ = out.write_all(cx, buf.as_bytes());
            return Ok(Status::OK);
        }
        Ok(ParseOutcome::Version { name, version }) => {
            let _ = out.line(cx, format_args!("{name} {version}"));
            return Ok(Status::OK);
        }
        Err(err) => return Err(crate::parse_error_to_cli(err)),
    };
    let pos = parsed.pre_passthrough_positionals();
    let action = pos.first().copied().unwrap_or("ls");
    let rest = if pos.len() > 1 { &pos[1..] } else { &[] };
    let sampler = if parsed.flag("sampler") {
        Some(true)
    } else if parsed.flag("no-sampler") {
        Some(false)
    } else {
        None
    };
    let home = crate::store::HomeRoot::from_env(env)?
        .ok_or_else(|| prof_err("blaze prof: BLAZE_HOME and HOME are unset"))?;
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
    run(cx, clock, fs, home, out, err, prof_args, frame)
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
    use blaze_launch_rt::jit_telemetry::{JitTelemetryReport, analyze_global};

    if cbor {
        return Err(prof_err(
            "blaze prof --jit: `--cbor` is not supported for JIT telemetry (use default `blaze-tab` or `--json`)",
        ));
    }

    let report = match selector {
        Some(name) if !name.is_empty() && name != "latest" => {
            let rel = Path::new(name)
                .map_err(|_| prof_err("blaze prof --jit: invalid JIT trace file path"))?;
            let mut bytes = Bytes::new_in(frame, "blaze prof --jit trace read");
            _ = profiles_dir
                .read_all(cx, &rel, &mut bytes)
                .map_err(|_| prof_err("blaze prof --jit: JIT trace file not found"))?;
            let text = core::str::from_utf8(bytes.as_slice())
                .map_err(|_| prof_err("blaze prof --jit: JIT trace file is not valid UTF-8"))?;
            JitTelemetryReport::analyze_tab_lines(text)
        }
        _ => {
            let mut bytes = Bytes::new_in(frame, "blaze prof --jit default trace read");
            match Path::new("jit-latest.tab") {
                Ok(rel) => match profiles_dir.read_all(cx, &rel, &mut bytes) {
                    Ok(_) => match core::str::from_utf8(bytes.as_slice()) {
                        Ok(text) => JitTelemetryReport::analyze_tab_lines(text),
                        Err(why) => {
                            bstd::error::ignored(why, Ignore::JitTraceOptional);
                            analyze_global()
                        }
                    },
                    Err(why) => {
                        bstd::error::ignored(why, Ignore::JitTraceOptional);
                        analyze_global()
                    }
                },
                Err(why) => {
                    bstd::error::ignored(why, Ignore::JitTraceOptional);
                    analyze_global()
                }
            }
        }
    };

    if report.total_functions == 0 {
        _ = err.write_all(
            cx,
            b"blaze prof --jit: no JIT telemetry records captured yet (enable with BLAZE_JIT_TRACE=1)\n",
        );
    }

    let mut text = String::new_in(frame);
    if json {
        _ = report.render_json(&mut text);
    } else {
        _ = report.render_blaze_tab(&mut text);
    }
    _ = out.write_all(cx, text.as_bytes());
    Ok(Status::OK)
}

/// Entry point for `blaze prof <ls|status|on|off|snapshot|show|advise|annotate> ...`.
pub(crate) fn run(
    cx: &Cx,
    clock: &Clock,
    fs: &Fs,
    home: crate::store::HomeRoot<'_>,
    out: &Out,
    err: &Out,
    args: ProfArgs<'_>,
    frame: &Frame,
) -> Result<Status, CliError> {
    let (profiles_dir, live_dir) = open_profiles_dirs(cx, fs, home)?;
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
    match args.action {
        "ls" | "list" => {
            let mut buf = String::new_in(frame);
            let _ = writeln!(buf, "Live processes ($HOME/{}):", blaze_paths::home::PROFILES_LIVE);
            let mut live_count = 0usize;
            if let Ok(entries) = live_dir.own_entries(cx) {
                for i in 0..entries.len() {
                    crate::check_cancelled()?;
                    let name = entries.name(i);
                    let Some(pid) = name.strip_suffix(".sock") else { continue };
                    match rpc_roundtrip(cx, clock, &live_dir, pid, &RpcRequest::Status, PROBE_WAIT, frame) {
                        Ok(RpcResponse::Status(st)) => {
                            live_count += 1;
                            let _ = writeln!(
                                buf,
                                "  pid={:<7} mode={:<4} profiling={:<3} level={:<6} sampler={:<3} snaps={:<2} program={}",
                                st.meta.pid,
                                st.meta.mode.name(),
                                if st.profiling_enabled { "on" } else { "off" },
                                st.level.name(),
                                if st.sampler_enabled { "on" } else { "off" },
                                st.snapshots_kept,
                                st.meta.program.as_str(),
                            );
                        }
                        Ok(_) => {
                            let _ = writeln!(buf, "  pid={:<7} (stale or unresponsive socket)", pid);
                        }
                        Err(why) => {
                            bstd::error::ignored(why, Ignore::StaleSocketProbe);
                            let _ = writeln!(buf, "  pid={:<7} (stale or unresponsive socket)", pid);
                        }
                    }
                }
            }
            if live_count == 0 {
                let _ = writeln!(buf, "  (none)");
            }
            let _ = writeln!(buf, "\nSaved snapshots ($HOME/{}):", blaze_paths::home::PROFILES);
            let mut files: Vec<String<&Frame>, &Frame> = Vec::new_in(frame);
            if let Ok(entries) = profiles_dir.own_entries(cx) {
                for i in 0..entries.len() {
                    let name = entries.name(i);
                    if name.ends_with(".cbor") {
                        files.push(String::from_str_in(name, frame));
                    }
                }
            }
            files.sort_by(|a, b| a.as_str().cmp(b.as_str()));
            if files.is_empty() {
                let _ = writeln!(buf, "  (none)");
            } else {
                for f in files.iter() {
                    let _ = writeln!(buf, "  {}", f.as_str());
                }
            }
            let _ = out.write_all(cx, buf.as_bytes());
            Ok(Status::OK)
        }
        "status" => {
            let pid = args.rest.first().copied().or(args.pid)
                .ok_or_else(|| prof_err("blaze prof status: missing <pid>"))?;
            let reply = rpc_roundtrip(cx, clock, &live_dir, pid, &RpcRequest::Status, RPC_WAIT, frame)?;
            match reply {
                RpcResponse::Status(st) => {
                    let mut buf = String::new_in(frame);
                    let _ = writeln!(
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
                    );
                    let _ = out.write_all(cx, buf.as_bytes());
                    Ok(Status::OK)
                }
                RpcResponse::Error { message, .. } => {
                    let _ = err.write_all(cx, message.as_bytes());
                    let _ = err.write_all(cx, b"\n");
                    Ok(Status::FAILED)
                }
                _ => Err(prof_err("blaze prof status: unexpected RPC reply variant")),
            }
        }
        "on" | "off" => {
            let enabled = args.action == "on";
            let pid = args.rest.first().copied().or(args.pid)
                .ok_or_else(|| prof_err("blaze prof on|off: missing <pid>"))?;
            let level = match args.level {
                Some(name) => Some(Level::from_name(name).ok_or_else(|| {
                    prof_err("blaze prof: unknown --level (expected `totals`, `spans`, or `detail`)")
                })?),
                None => None,
            };
            let req = RpcRequest::SetProfiling { enabled, level, sampler: args.sampler };
            let reply = rpc_roundtrip(cx, clock, &live_dir, pid, &req, RPC_WAIT, frame)?;
            match reply {
                RpcResponse::ProfilingSet { enabled, level, sampler, generation } => {
                    let mut buf = String::new_in(frame);
                    let _ = writeln!(
                        buf,
                        "pid={pid} profiling={} level={} sampler={} gen={generation}",
                        if enabled { "on" } else { "off" },
                        level.name(),
                        if sampler { "on" } else { "off" },
                    );
                    let _ = out.write_all(cx, buf.as_bytes());
                    Ok(Status::OK)
                }
                RpcResponse::Error { message, .. } => {
                    let _ = err.write_all(cx, message.as_bytes());
                    let _ = err.write_all(cx, b"\n");
                    Ok(Status::FAILED)
                }
                _ => Err(prof_err("blaze prof on|off: unexpected RPC reply variant")),
            }
        }
        "snapshot" => {
            let pid = args.rest.first().copied().or(args.pid)
                .ok_or_else(|| prof_err("blaze prof snapshot: missing <pid>"))?;
            let req = RpcRequest::Snapshot { reset: args.reset, include_advice: true };
            let reply = rpc_roundtrip(cx, clock, &live_dir, pid, &req, RPC_WAIT, frame)?;
            match reply {
                RpcResponse::Snapshot(snap) => {
                    if !args.no_save {
                        match save_snapshot_file(cx, &profiles_dir, &snap, frame) {
                            Ok(saved) => {
                                let mut note = String::new_in(frame);
                                let _ = writeln!(note, "saved $HOME/{}/{}", blaze_paths::home::PROFILES, saved.as_str());
                                let _ = err.write_all(cx, note.as_bytes());
                            }
                            Err(why) => bstd::error::ignored(why, Ignore::SnapshotSaveOptional),
                        }
                    }
                    write_snapshot_out(cx, out, &snap, args.json, args.cbor, frame)?;
                    Ok(Status::OK)
                }
                RpcResponse::Error { message, .. } => {
                    let _ = err.write_all(cx, message.as_bytes());
                    let _ = err.write_all(cx, b"\n");
                    Ok(Status::FAILED)
                }
                _ => Err(prof_err("blaze prof snapshot: unexpected RPC reply variant")),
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
                let reply = rpc_roundtrip(cx, clock, &live_dir, pid, &req, RPC_WAIT, frame)?;
                match reply {
                    RpcResponse::Analysis { advice, .. } => {
                        let mut buf = String::new_in(frame);
                        let _ = format_advice_into(advice.as_slice(), &mut buf);
                        let _ = out.write_all(cx, buf.as_bytes());
                        return Ok(Status::OK);
                    }
                    RpcResponse::Error { message, .. } => {
                        let _ = err.write_all(cx, message.as_bytes());
                        let _ = err.write_all(cx, b"\n");
                        return Ok(Status::FAILED);
                    }
                    _ => return Err(prof_err("blaze prof advise: unexpected RPC reply variant")),
                }
            }
            let selector = args.rest.first().copied().unwrap_or("latest");
            let snap = load_snapshot_file(cx, &profiles_dir, selector, frame)?;
            let mut buf = String::new_in(frame);
            if snap.advice.is_empty() {
                let analyzed = bstd::telemetry::advise::analyze_in(&snap.summary, frame);
                let _ = format_advice_into(analyzed.as_slice(), &mut buf);
            } else {
                let _ = format_advice_into(snap.advice.as_slice(), &mut buf);
            }
            let _ = out.write_all(cx, buf.as_bytes());
            Ok(Status::OK)
        }
        "annotate" => {
            let pid = args.rest.first().copied().or(args.pid)
                .ok_or_else(|| prof_err("blaze prof annotate: usage `blaze prof annotate <pid> <tag> [note...]`"))?;
            let tag = args.rest.get(1).copied()
                .ok_or_else(|| prof_err("blaze prof annotate: missing <tag>"))?;
            let mut note = String::new_in(frame);
            for (i, part) in args.rest.iter().skip(2).enumerate() {
                if i > 0 {
                    note.push(' ');
                }
                note.push_str(part);
            }
            let req = RpcRequest::Annotate {
                tag: String::from_str_in(tag, frame),
                note,
            };
            let reply = rpc_roundtrip(cx, clock, &live_dir, pid, &req, RPC_WAIT, frame)?;
            match reply {
                RpcResponse::Annotated { at_ns } => {
                    let mut buf = String::new_in(frame);
                    let _ = writeln!(buf, "annotated pid={pid} tag={tag} at_ms={}", at_ns / 1_000_000);
                    let _ = out.write_all(cx, buf.as_bytes());
                    Ok(Status::OK)
                }
                RpcResponse::Error { message, .. } => {
                    let _ = err.write_all(cx, message.as_bytes());
                    let _ = err.write_all(cx, b"\n");
                    Ok(Status::FAILED)
                }
                _ => Err(prof_err("blaze prof annotate: unexpected RPC reply variant")),
            }
        }
        _ => Err(prof_err(
            "blaze prof: unknown action (expected `ls`, `status`, `on`, `off`, `snapshot`, `show`, `advise`, or `annotate`)",
        )),
    }
}
