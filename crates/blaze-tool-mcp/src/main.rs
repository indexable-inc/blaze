//! `blaze-mcp`: standalone sibling binary for `blaze mcp`, transparently dispatched by lean
//! core `blaze` via `tool_dispatch.rs`.
//!
//! - `blaze_eval` drives [`blaze_tool_repl::repl_driver::ReplDriver`] in an ephemeral
//!   `.blaze/mcp-sessions/s-<id>` directory under `fs.root()`.
//! - `blaze_rpc` encodes the canonical [`blaze_api::Request`] and invokes the sibling core
//!   `blaze rpc` binary over stdin/stdout JSON.
//! - Only single-line compact JSON-RPC 2.0 replies are written to `stdout`.
//! - Input frames are strictly bounded to [`blaze_mcp::MAX_MESSAGE_BYTES`] (4 MiB, Rule 18).

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![deny(unsafe_code)]

use blaze_api::{ARequest, AResponse, Response, ResponseError, decode_response_json, encode_request_json};
use blaze_data::ToValue;
use blaze_mcp::{
    MAX_MESSAGE_BYTES, McpCore, Step, encode_tool_result_in, format_eval_summary_in,
    format_rpc_summary_in,
};
use blaze_own::{
    Alloc, BrandedAlloc, Heap, LinearGuard, String as OwnString, Vec as OwnVec, with_brand,
};
use blaze_tool_repl::host::{CliError, Phases, locate_sibling_blaze, parse_error_to_cli};
use blaze_tool_repl::repl_driver::ReplDriver;
use blaze_tool_rt::guarded;
use blaze_tool_rt::sibling::normalize_tool_argv;
use bstd::args::{ArgList, Args};
use bstd::clock::Clock;
use bstd::entry::{Error, Exit, Os, Status};
use bstd::env::Env;
use bstd::fs::{Fs, RemoveAllOpts, Unsynced, WalkLimits};
use bstd::host::Host;
use bstd::net::Net;
use bstd::out::Out;
use bstd::path::Path;
use bstd::rng::Rng;
use bstd::{Cx, Io};

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

#[derive(Debug, PartialEq, Eq)]
enum Frame {
    Eof,
    Complete,
    UnsupportedHeader,
    Oversized,
    Truncated,
}

/// Retain at most one payload plus CRLF. Drain the entire record even when
/// over limit so its tail can never become a second request.
fn read_bounded_line<R: std::io::BufRead>(
    reader: &mut R,
    out: &mut blaze_own::cap::Vec<u8>,
) -> std::io::Result<Frame> using alloc: Alloc<'_> {
    out.clear();
    let max_keep = MAX_MESSAGE_BYTES + 2;
    let mut oversized = false;
    loop {
        let available = match reader.fill_buf() {
            Ok(b) => b,
            Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(err),
        };
        if available.is_empty() {
            return Ok(if out.is_empty() { Frame::Eof } else { Frame::Truncated });
        }
        let newline = available.iter().position(|&b| b == b'\n');
        let len = newline.map_or(available.len(), |i| i + 1);
        let keep = len.min(max_keep - out.len());
        oversized |= keep < len;
        out.extend_from_slice(&available[..keep]);
        reader.consume(len);
        if newline.is_some() {
            // Reject header framing before size recovery can dispatch its
            // following body as an independent newline-delimited request.
            let prefix = out.as_slice().trim_ascii_start();
            if prefix.get(..b"Content-Length".len())
                .is_some_and(|name| name.eq_ignore_ascii_case(b"Content-Length"))
                && prefix[b"Content-Length".len()..].trim_ascii_start().starts_with(b":")
            {
                return Ok(Frame::UnsupportedHeader);
            }
            let suffix = if out.as_slice().ends_with(b"\r\n") { 2 } else { 1 };
            return Ok(if oversized || out.len() > MAX_MESSAGE_BYTES + suffix {
                Frame::Oversized
            } else {
                Frame::Complete
            });
        }
    }
}

fn rpc_err_response<'a>(code: &str, message: &str, alloc: Alloc<'a>) -> AResponse<'a> {
    Response::Err {
        error: ResponseError {
            code: OwnString::from_str_in(code, alloc),
            message: OwnString::from_str_in(message, alloc),
            path: None,
        },
        diagnostics: OwnVec::new_in(alloc),
    }
}

fn execute_rpc_via_sibling_blaze<'a>(
    request: &ARequest<'a>,
    env: Option<&Env>,
    alloc: Alloc<'a>,
) -> AResponse<'a> {
    let encoded = encode_request_json(request, alloc);
    // Match blaze-cli's MAX_RPC_INPUT_BYTES. Beyond this the sibling can
    // stop reading before write_all finishes.
    if encoded.len() > 1024 * 1024 {
        return rpc_err_response("rpc_input_limit", "blaze rpc input exceeds 1 MiB", alloc);
    }
    let located = with alloc = alloc { locate_sibling_blaze(env) };
    let exe = match located {
        Ok(path) => path,
        Err(msg) => return rpc_err_response("sibling_blaze_unavailable", msg.as_str(), alloc),
    };
    match capture_rpc(exe.as_str(), encoded.as_bytes()) {
        Ok((status, stdout, stderr)) => decode_sibling_reply(status, &stdout, &stderr, alloc),
        Err(err) => {
            let msg = blaze_own::format_in!(alloc, "blaze rpc transport failed: {err}");
            rpc_err_response("rpc_transport", msg.as_str(), alloc)
        }
    }
}

fn read_rpc_pipe(pipe: impl std::io::Read, name: &str) -> std::io::Result<std::string::String> {
    use std::io::{Error, Read};

    let mut text = std::string::String::new();
    let limit = u64::try_from(MAX_MESSAGE_BYTES).map_err(Error::other)?;
    let mut bounded = pipe.take(limit + 1);
    bounded.read_to_string(&mut text)
        .map_err(|e| Error::other(format!("reading {name}: {e}")))?;
    if text.len() > MAX_MESSAGE_BYTES {
        return Err(Error::other(format!("{name} exceeds {MAX_MESSAGE_BYTES} bytes")));
    }
    Ok(text)
}

// Unlike wait_with_output, stop the child on the first failed or overlong
// pipe. All three pipes must progress independently, including during stdin.
fn capture_rpc(
    exe: &str,
    input: &[u8],
) -> std::io::Result<(i32, std::string::String, std::string::String)> {
    use std::io::{Error, Write};
    use std::process::{Command, Stdio};
    use std::thread::Builder;

    enum Pipe {
        Written,
        Stdout(std::string::String),
        Stderr(std::string::String),
    }

    let mut child = Command::new(exe)
        .arg("rpc")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let result = std::thread::scope(|scope| {
        let exchange = (|| {
            let mut stdin = child.stdin.take().ok_or_else(|| Error::other("missing stdin"))?;
            let stdout = child.stdout.take().ok_or_else(|| Error::other("missing stdout"))?;
            let stderr = child.stderr.take().ok_or_else(|| Error::other("missing stderr"))?;
            let (tx, rx) = std::sync::mpsc::channel();
            let out_tx = tx.clone();
            let err_tx = tx.clone();
            let out = Builder::new().spawn_scoped(scope, move || {
                out_tx.send(read_rpc_pipe(stdout, "stdout").map(Pipe::Stdout))
            })?;
            let err = Builder::new().spawn_scoped(scope, move || {
                err_tx.send(read_rpc_pipe(stderr, "stderr").map(Pipe::Stderr))
            })?;
            let writer = Builder::new().spawn_scoped(scope, move || {
                let written = stdin.write_all(input);
                drop(stdin);
                tx.send(written.map(|()| Pipe::Written))
            })?;
            let mut output = None;
            let mut diagnostic = None;
            for _ in 0..3 {
                let result = rx.recv().map_err(Error::other)?;
                match result? {
                    Pipe::Written => {}
                    Pipe::Stdout(s) => output = Some(s),
                    Pipe::Stderr(s) => diagnostic = Some(s),
                }
            }
            for worker in [out, err, writer] {
                worker.join().map_err(|_| Error::other("RPC pipe worker panicked"))?
                    .map_err(|_| Error::other("RPC pipe receiver closed"))?;
            }
            Ok::<_, Error>((
                output.ok_or_else(|| Error::other("missing stdout result"))?,
                diagnostic.ok_or_else(|| Error::other("missing stderr result"))?,
            ))
        })();
        // Kill before scope joins blocked workers, then always reap below.
        match exchange {
            Err(cause) => match child.kill() {
                Ok(()) => Err(cause),
                Err(kill) => Err(Error::other(format!("{cause}; stopping sibling: {kill}"))),
            },
            Ok(pair) => Ok(pair),
        }
    });
    let status = child.wait()?;
    let (stdout, stderr) = result?;
    let code = status.code().ok_or_else(|| Error::other(format!("sibling terminated: {status}")))?;
    Ok((code, stdout, stderr))
}

fn decode_sibling_reply<'a>(
    status: i32,
    stdout: &str,
    stderr: &str,
    alloc: Alloc<'a>,
) -> AResponse<'a> {
    if stdout.trim().is_empty() {
        let msg = blaze_own::format_in!(alloc, "blaze rpc exited {status} without a reply: {}", stderr.trim());
        return rpc_err_response("rpc_empty_reply", msg.as_str(), alloc);
    }
    // Decode the whole output. A valid-looking last line cannot vouch for
    // earlier diagnostics, duplicate replies, or a failed process.
    match decode_response_json(stdout, alloc) {
        Ok(Response::Ok { exit_code, .. }) if status != exit_code => {
            let msg = blaze_own::format_in!(alloc, "blaze rpc exited {status} after reporting exit code {exit_code}");
            rpc_err_response("rpc_exit_error", msg.as_str(), alloc)
        }
        Ok(resp) => resp,
        Err(err) => {
            let msg = blaze_own::format_in!(alloc, "invalid blaze rpc reply (exit {status}): {err}");
            rpc_err_response("rpc_decode_error", msg.as_str(), alloc)
        }
    }
}

// The shared core treats notifications/initialized as silent even when it
// carries an id. Only revisit the silent path to avoid double-parsing tools.
fn dispatch<'a>(core: &mut McpCore, frame: &[u8]) -> Step<'a> using alloc: Alloc<'a> {
    use blaze_data::Value;
    use blaze_mcp::RequestId;

    let initialized = core.is_initialized();
    let step = core.step(frame);
    if !matches!(&step, Step::NoReply) {
        return step;
    }
    step.free();
    let limits = bstd::json::Limits { most_bytes: MAX_MESSAGE_BYTES + 2, ..bstd::json::Limits::SHIPPED };
    let parsed = bstd::json::read_in(frame, limits, alloc);
    let Ok(Value::Map(map)) = &parsed else {
        return Step::Reply(blaze_mcp::encode_null_error_in(
            blaze_mcp::ERR_INTERNAL, "cannot recover notification envelope",
        ));
    };
    if !initialized && core.is_initialized() {
        // Only a well-formed initialized notification can change state
        // silently. In particular, initialize itself requires an id.
        let valid = map.get("id").is_none()
            && map.get("method").and_then(Value::as_str) == Some("notifications/initialized")
            && matches!(map.get("params"), None | Some(Value::Map(_)));
        if !valid {
            *core = McpCore::new();
        }
    }
    let id = match map.get("id") {
        None => return Step::NoReply,
        Some(Value::Int(n)) => RequestId::Int(*n),
        Some(Value::Text(s)) => RequestId::Text(blaze_own::cap::CompactString::from_str(s.as_str())),
        Some(Value::Null) => RequestId::Null,
        Some(Value::Bool(_) | Value::Float(_) | Value::Bytes(_) | Value::List(_) | Value::Map(_)) => {
            return Step::Reply(blaze_mcp::encode_null_error_in(
                blaze_mcp::ERR_INVALID_REQUEST, "invalid request id",
            ));
        }
    };
    let reply = blaze_mcp::encode_error_in(
        &id, blaze_mcp::ERR_METHOD_NOT_FOUND, "notification method cannot be called as a request",
    );
    id.free();
    Step::Reply(reply)
}

#[expect(clippy::too_many_arguments, reason = "testable mcp stdio loop over any BufRead")]
fn run_over_reader<R: std::io::BufRead>(
    cx: &Cx,
    reader: &mut R,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&Net>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let raw_alloc = heap.alloc();
    let session_id = rng.next_u64();
    let session_rel =
        guarded::format_scratch(raw_alloc, format_args!(".blaze/mcp-sessions/s-{session_id}"));

    let mut attempted_eval = false;
    let outcome = with_brand(|brand| with alloc = raw_alloc {
        let brand_alloc = BrandedAlloc::new(raw_alloc, brand);
        let mut core = McpCore::new();
        let session = blaze_own::cap::String::from_str(session_rel.0.as_str());
        let mut repl = LinearGuard::new(
            ReplDriver::new(guarded::guard(session, raw_alloc), raw_alloc),
            |r| r.free(&brand_alloc),
        );
        let mut line_buf = guarded::Scratch::with_capacity(4096);

        loop {
            match read_bounded_line(reader, &mut line_buf) {
                Ok(Frame::Eof) => break Ok(Status::OK),
                Ok(Frame::Complete) => {
                    if line_buf.as_slice().trim_ascii().is_empty() {
                        continue;
                    }
                }
                Ok(Frame::UnsupportedHeader) => {
                    err.line(cx, "blaze mcp: expected newline-delimited JSON, got Content-Length")?;
                    break Ok(Status::FAILED);
                }
                Ok(Frame::Oversized) => {
                    let reply = blaze_mcp::encode_null_error_in(
                        blaze_mcp::ERR_INVALID_REQUEST,
                        "frame exceeds MAX_MESSAGE_BYTES",
                    );
                    let res = out.line(cx, reply.as_str());
                    reply.free();
                    res?;
                    out.flush(cx)?;
                    continue;
                }
                Ok(Frame::Truncated) => {
                    let reply = blaze_mcp::encode_null_error_in(
                        blaze_mcp::ERR_PARSE,
                        "EOF before MCP newline",
                    );
                    let res = out.line(cx, reply.as_str());
                    reply.free();
                    res?;
                    out.flush(cx)?;
                    break Ok(Status::FAILED);
                }
                Err(io_err) => {
                    let msg =
                        bstd::mem::format_in!(cx.frame(), "blaze mcp: stdin read error: {io_err}");
                    err.line(cx, msg.as_str())?;
                    break Ok(Status::FAILED);
                }
            }

            match dispatch(&mut core, line_buf.as_slice()) {
                no @ Step::NoReply => no.free(),
                Step::Reply(reply) => {
                    let res = out.line(cx, reply.as_str());
                    reply.free();
                    res?;
                }
                Step::CallEval { id, code, reset, edition } => {
                    attempted_eval = true;
                    let eval_resp = repl.eval(
                        cx,
                        code.as_str(),
                        reset,
                        edition,
                        fs,
                        env,
                        net,
                        host,
                        clock,
                        rng,
                        phases,
                        heap,
                        &brand_alloc,
                    );
                    let is_error = !eval_resp.ok;
                    let summary = format_eval_summary_in(&eval_resp);
                    let structured = eval_resp.to_value(raw_alloc);
                    let reply = encode_tool_result_in(&id, summary.as_str(), &structured, is_error);
                    let res = out.line(cx, reply.as_str());
                    reply.free();
                    summary.free();
                    eval_resp.free(&brand_alloc);
                    code.free();
                    id.free();
                    res?;
                }
                Step::CallRpc { id, request } => {
                    let rpc_resp = execute_rpc_via_sibling_blaze(&request, env, raw_alloc);
                    let is_error = match &rpc_resp {
                        Response::Err { .. } => true,
                        Response::Ok { exit_code, .. } => *exit_code != 0,
                    };
                    let summary = format_rpc_summary_in(&rpc_resp);
                    let structured = rpc_resp.to_value(raw_alloc);
                    let reply = encode_tool_result_in(&id, summary.as_str(), &structured, is_error);
                    let res = out.line(cx, reply.as_str());
                    reply.free();
                    summary.free();
                    id.free();
                    drop(request);
                    res?;
                }
            }
            // Pipe output is buffered. A client may wait for this reply
            // before sending its next line.
            out.flush(cx)?;
        }
    });

    if attempted_eval {
        // Removing an absent directory is already a success (meta commands
        // may never create it). Real cleanup failures must reach the caller.
        let path = Path::new(session_rel.0.as_str())?;
        if let Err(e) = fs.root().remove_dir_all_unsynced(
            cx,
            &path,
            RemoveAllOpts {
                limits: WalkLimits { folders: 2048, entries: 16384, depth: 32 },
                frame: cx.frame(),
            },
            Unsynced::No,
        ) {
            let msg = bstd::mem::format_in!(cx.frame(), "blaze mcp: session cleanup failed: {e}");
            err.line(cx, msg.as_str())?;
            if let Err(cause) = outcome {
                return Err(cause);
            }
            return Ok(Status::FAILED);
        }
    }
    outcome
}

fn telemetry_level(_args: &Args) -> bstd::telemetry::Level {
    bstd::telemetry::Level::Totals
}

fn run(cx: &Cx, io: Io, heap: bstd::mem::Heap) -> Result<Status, Error> {
    let _command_interrupt = bstd::procs::CommandInterrupt::install().map_err(CliError::Signals)?;
    let heap = heap.root();
    let clock = io.need_clock()?;
    let mut phases = Phases::new(clock.clone());
    let out = io.need_out()?;
    let err = io.need_err()?;
    let args = io.need_args()?;
    let fs = io.need_fs()?;
    let env = io.env();
    let net = io.net();
    let host = io.need_host()?;
    let mut rng = io.need_rng()?;
    drop(io);

    let frame = cx.frame();
    let mut raw: blaze_own::Vec<&str, &bstd::mem::Frame> =
        blaze_own::Vec::with_capacity_in(args.len(), frame);
    raw.extend(args.each());
    let erased = blaze_own::Erased::new(frame);
    let norm = normalize_tool_argv("mcp", &["mcp"], raw.as_slice(), erased.handle());
    let arg_list = ArgList::from_slices_in(norm.as_slice(), heap.shared());
    let norm_args = Args::from_list(arg_list);

    let raw_alloc = heap.alloc();
    let mut argv = OwnVec::with_capacity_in(norm_args.len(), cx.frame());
    argv.extend(norm_args.each());
    match bstd::cli::parse_in(
        &blaze_cli_spec::blaze_app::BLAZE_APP,
        argv.as_slice().get(1..).unwrap_or(&[]),
        raw_alloc,
    ) {
        Ok(bstd::cli::ParseOutcome::Matched(_)) => {}
        Ok(bstd::cli::ParseOutcome::Help { .. } | bstd::cli::ParseOutcome::Version { .. }) => {
            return Ok(Status::OK);
        }
        Err(error) => {
            return Err(Error::from(parse_error_to_cli(error)));
        }
    }

    let stdin = std::io::stdin();
    let mut reader = std::io::BufReader::new(stdin.lock());
    run_over_reader(
        cx,
        &mut reader,
        &fs,
        env.as_ref(),
        net.as_ref(),
        &host,
        &clock,
        &mut rng,
        &out,
        &err,
        &mut phases,
        heap,
    )
    .map_err(Error::from)
}

fn main() -> Exit {
    bstd::entry::run_with_heap_at(Os::process(), telemetry_level, run)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_lines_distinguish_crlf_overflow_and_missing_delimiter() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut bytes = std::vec![b' '; MAX_MESSAGE_BYTES];
        bytes.extend_from_slice(b"\r\n");
        bytes.extend(std::iter::repeat_n(b' ', MAX_MESSAGE_BYTES));
        bytes.extend_from_slice(b"\rX\n{}\n  cOntent-lEngth : 2\r\n{}");
        let mut reader = std::io::BufReader::with_capacity(257, bytes.as_slice());
        with alloc = alloc {
            let mut line = guarded::Scratch::new();
            for expected in [
                Frame::Complete, Frame::Oversized, Frame::Complete, Frame::UnsupportedHeader,
                Frame::Truncated, Frame::Eof,
            ] {
                bstd::test::assert_eq!(read_bounded_line(&mut reader, &mut line).expect("read"), expected);
                assert!(line.len() <= MAX_MESSAGE_BYTES + 2);
            }
        }
    }

    #[test]
    fn rpc_pipe_rejects_invalid_utf8_and_excess_bytes() {
        assert!(read_rpc_pipe(&b"bad\xfe"[..], "stdout").is_err());
        let oversized = std::vec![b' '; MAX_MESSAGE_BYTES + 1];
        assert!(read_rpc_pipe(oversized.as_slice(), "stderr").is_err());
        assert!(read_rpc_pipe(&oversized[..MAX_MESSAGE_BYTES], "stdout").is_ok());
    }

    #[test]
    fn sibling_success_requires_a_single_reply_and_successful_exit() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let json = r#"{"status":"ok","exit_code":0}"#;
        assert!(matches!(decode_sibling_reply(0, json, "", alloc), Response::Ok { .. }));
        assert!(matches!(decode_sibling_reply(1, json, "", alloc), Response::Err { .. }));
        let failed = r#"{"status":"ok","exit_code":1}"#;
        assert!(matches!(decode_sibling_reply(1, failed, "", alloc), Response::Ok { exit_code: 1, .. }));
        assert!(matches!(decode_sibling_reply(0, failed, "", alloc), Response::Err { .. }));
        let polluted = "noise\n{\"status\":\"ok\",\"exit_code\":0}\n";
        assert!(matches!(decode_sibling_reply(0, polluted, "", alloc), Response::Err { .. }));
    }

    #[test]
    fn notification_method_with_id_requires_a_reply() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        with alloc = alloc {
            let mut core = McpCore::new();
            let notification = br#"{"jsonrpc":"2.0","method":"initialize"}"#;
            let silent = dispatch(&mut core, notification);
            assert!(matches!(&silent, Step::NoReply));
            silent.free();
            assert!(!core.is_initialized());
            let frame = br#"{"jsonrpc":"2.0","id":"a\"b","method":"notifications/initialized"}"#;
            let step = dispatch(&mut core, frame);
            assert!(!core.is_initialized());
            assert!(matches!(&step, Step::Reply(s) if s.as_str().contains(r#""id":"a\"b""#)));
            step.free();
        }
    }

    #[test]
    fn mcp_initialize_tools_list_and_eval_meta_step_cleanly() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut cursor = std::io::Cursor::new(
            concat!(
                r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-03-26","capabilities":{},"clientInfo":{"name":"test","version":"0"}}}"#,
                "\n",
                r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#,
                "\n",
                r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#,
                "\n",
                r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"blaze_eval","arguments":{"code":":help"}}}"#,
                "\n",
            )
            .as_bytes(),
        );
        with alloc = alloc {
            let mut line = guarded::Scratch::new();
            let mut replies = guarded::Scratch::new();
            let mut core = McpCore::new();
            while read_bounded_line(&mut cursor, &mut line).expect("read") == Frame::Complete {
                match dispatch(&mut core, line.as_slice()) {
                    no @ Step::NoReply => no.free(),
                    Step::Reply(r) => replies.push(guarded::guard(r, alloc)),
                    Step::CallEval { id, code, .. } => {
                        bstd::test::assert_eq!(code.as_str(), ":help");
                        id.free();
                        code.free();
                    }
                    Step::CallRpc { id, request } => {
                        id.free();
                        drop(request);
                        panic!("unexpected rpc step");
                    }
                }
            }
            bstd::test::assert_eq!(replies.len(), 2);
            assert!(replies[0].0.as_str().contains("\"protocolVersion\":\"2025-03-26\""));
            assert!(replies[1].0.as_str().contains("\"blaze_eval\""));
            assert!(replies[1].0.as_str().contains("\"blaze_rpc\""));
        }
    }
}
