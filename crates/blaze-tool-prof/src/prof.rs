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

use blaze_own::{String, Vec};
use bstd::args::Args;
use bstd::cli::ParseOutcome;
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

use blaze_tool_rt::home::HomeRoot;
use blaze_tool_rt::entry::{CliError, check_cancelled};

/// Why prof.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// Probing a socket in `blaze prof ls` failed; the pid is reported as stale/unresponsive.
    StaleSocketProbe,
    /// Saving a live snapshot to disk failed; the snapshot is still printed to stdout.
    SnapshotSaveOptional,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::StaleSocketProbe => "stale-socket-probe: probing a candidate live profiling socket failed during `blaze prof ls`; the socket is printed as stale or unresponsive",
            Ignore::SnapshotSaveOptional => "snapshot-save-optional: persisting a live profiling snapshot file failed; the snapshot is still written to stdout",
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
    home: HomeRoot<'_>,
) -> Result<(Dir<ReadWrite>, Dir<ReadWrite>), CliError> {
    let profiles = home.open_subpath(cx, fs, blaze_paths::home::PROFILES, cx.frame())
        .map_err(|_| prof_err("blaze prof: could not open profiles directory"))?;
    let live = home.open_subpath(cx, fs, blaze_paths::home::PROFILES_LIVE, cx.frame())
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
        out.write_all(cx, raw.as_slice())?;
        return Ok(());
    }
    let mut text = String::new_in(frame);
    if json {
        let _ = format_snapshot_json_into(snap, &mut text);
        text.push('\n');
    } else {
        let _ = format_snapshot_text_into(snap, &mut text);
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
    let action = pos.first().copied().unwrap_or("ls");
    let rest = if pos.len() > 1 { &pos[1..] } else { &[] };
    let sampler = if parsed.flag("sampler") {
        Some(true)
    } else if parsed.flag("no-sampler") {
        Some(false)
    } else {
        None
    };
    let home = HomeRoot::from_env(env)?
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
    use blaze_launch_rt::jit_telemetry::JitTelemetryReport;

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
    profiles_dir.read_all(cx, &rel, &mut bytes).map_err(|error| {
        CliError::UsageText(blaze_tool_rt::cli_util::format_usage_text(&format_args!(
            "blaze prof --jit: cannot read profiles/{name}. Select a saved trace with --jit-trace. {error}"
        )))
    })?;
    let text = core::str::from_utf8(bytes.as_slice())
        .map_err(|_| prof_err("blaze prof --jit: JIT trace file is not valid UTF-8"))?;
    let report = JitTelemetryReport::analyze_tab_lines(text);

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
                    check_cancelled()?;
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
            out.write_all(cx, buf.as_bytes())?;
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
                                err.write_all(cx, note.as_bytes())?;
                            }
                            Err(why) => bstd::error::ignored(why, Ignore::SnapshotSaveOptional),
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
                let reply = rpc_roundtrip(cx, clock, &live_dir, pid, &req, RPC_WAIT, frame)?;
                match reply {
                    RpcResponse::Analysis { advice, .. } => {
                        let mut buf = String::new_in(frame);
                        let _ = format_advice_into(advice.as_slice(), &mut buf);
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
                let _ = format_advice_into(analyzed.as_slice(), &mut buf);
            } else {
                let _ = format_advice_into(snap.advice.as_slice(), &mut buf);
            }
            out.write_all(cx, buf.as_bytes())?;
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
    fn missing_trace_names_the_requested_file_instead_of_sampling_the_sibling() {
        let io = Io::simulated(SimWorld::new(19, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("context");
        let fs = io.need_fs().expect("fs");
        let profiles = fs.open_dir(&cx, &Path::new("profiles").unwrap()).expect("profiles");
        let out = io.need_out().expect("stdout");
        let err = io.need_err().expect("stderr");
        for (selector, name) in [(None, "jit-latest.tab"), (Some("saved.tab"), "saved.tab")] {
            let failure = run_jit_prof(&cx, &profiles, selector, false, false, &out, &err, cx.frame())
                .expect_err("a missing trace must fail");
            let CliError::UsageText(message) = failure else { panic!("expected a trace diagnostic") };
            assert!(message.as_str().contains(name));
            assert!(message.as_str().contains("--jit-trace"));
        }
    }
}
