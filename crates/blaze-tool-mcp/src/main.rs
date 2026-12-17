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
#![forbid(unsafe_code)]

use blaze_api::{ARequest, AResponse, Response, ResponseError, decode_response_json, encode_request_json};
use blaze_data::ToValue;
use blaze_mcp::{
    MAX_MESSAGE_BYTES, McpCore, Step, encode_tool_result_in, format_eval_summary_in,
    format_rpc_summary_in,
};
use blaze_own::{Alloc, BrandedAlloc, Heap, LinearGuard, String as OwnString, Vec as OwnVec};
use blaze_tool_repl::host::{CliError, Phases, capture_sibling, locate_sibling_blaze, parse_error_to_cli};
use blaze_tool_repl::repl_driver::ReplDriver;
use blaze_tool_rt::guarded;
use blaze_tool_rt::sibling::normalize_tool_argv;
use bstd::args::Args;
use bstd::clock::Clock;
use bstd::entry::{Error, Exit, Os, Status};
use bstd::env::Env;
use bstd::fs::{Fs, RemoveAllOpts, Unsynced, WalkLimits};
use bstd::host::Host;
use blaze_tool_repl::ToolInput;
use bstd::io::{BufReader, BufReaderOpts};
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

/// Retain at most one payload plus CRLF. Recover only at a newline within
/// two frame lengths. Otherwise end the session without dispatching the tail.
fn read_bounded_line(
    cx: &Cx,
    reader: &mut BufReader<'_, ToolInput<'_>>,
    out: &mut blaze_own::cap::Vec<u8>,
) -> Result<Frame, CliError> using alloc: Alloc<'_> {
    out.clear();
    let max_keep = MAX_MESSAGE_BYTES + 2;
    let mut remaining = 2 * MAX_MESSAGE_BYTES;
    let mut oversized = false;
    let header = b"Content-Length";
    let mut matched = Some(0usize);
    let mut unsupported_header = false;
    loop {
        let available = reader.fill(cx)?;
        if available.is_empty() {
            return Ok(if out.is_empty() { Frame::Eof } else { Frame::Truncated });
        }
        let newline = available.iter().take(remaining).position(|&b| b == b'\n');
        let len = newline.map_or(available.len(), |i| i + 1);
        remaining = remaining.checked_sub(len)
            .filter(|&left| left != 0 || newline.is_some())
            .ok_or(CliError::Text { what: "no MCP newline within 8 MiB" })?;
        // Check even discarded bytes. Padding can push the header or colon
        // beyond max_keep and leave its body looking like a second request.
        for &byte in available.iter().take(len) {
            let Some(n) = matched else { break };
            if (n == 0 || n == header.len()) && byte.is_ascii_whitespace() {
                continue;
            }
            if header.get(n).is_some_and(|next| next.eq_ignore_ascii_case(&byte)) {
                matched = Some(n + 1);
            } else {
                unsupported_header = n == header.len() && byte == b':';
                matched = None;
            }
        }
        let keep = len.min(max_keep.saturating_sub(out.len()));
        oversized |= keep < len;
        let chunk = available.get(..keep)
            .ok_or(CliError::Text { what: "MCP frame chunk exceeds input buffer" })?;
        out.extend_from_slice(chunk);
        reader.consume(len);
        if newline.is_some() {
            if unsupported_header {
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
    host: &Host,
    env: Option<&Env>,
    heap: &'static Heap,
) -> AResponse<'a> {
    let alloc = heap.alloc();
    let encoded = encode_request_json(request, alloc);
    // Match blaze-cli's MAX_RPC_INPUT_BYTES. Beyond this the sibling can
    // stop reading before write_all finishes.
    if encoded.len() > 1024 * 1024 {
        return rpc_err_response("rpc_input_limit", "blaze rpc input exceeds 1 MiB", alloc);
    }
    let located = with alloc = alloc { locate_sibling_blaze(host, env) };
    let exe = match located {
        Ok(path) => path,
        Err(msg) => return rpc_err_response("sibling_blaze_unavailable", msg.as_str(), alloc),
    };
    match capture_sibling(exe.as_str(), &["rpc"], Some(encoded.as_bytes()), MAX_MESSAGE_BYTES, heap.shared()) {
        Ok((status, stdout, stderr)) => decode_sibling_reply(status, &stdout, &stderr, alloc),
        Err(err) => {
            let msg = guarded::format_scratch(alloc, format_args!("blaze rpc transport failed: {err}"));
            rpc_err_response("rpc_transport", msg.as_str(), alloc)
        }
    }
}

fn decode_sibling_reply<'a>(
    status: i32,
    stdout: &str,
    stderr: &str,
    alloc: Alloc<'a>,
) -> AResponse<'a> {
    if stdout.trim().is_empty() {
        let msg = guarded::format_scratch(alloc, format_args!("blaze rpc exited {status} without a reply: {}", stderr.trim()));
        return rpc_err_response("rpc_empty_reply", msg.as_str(), alloc);
    }
    // Decode the whole output. A valid-looking last line cannot vouch for
    // earlier diagnostics, duplicate replies, or a failed process.
    match decode_response_json(stdout, alloc) {
        Ok(Response::Ok { exit_code, .. }) if status != exit_code => {
            let msg = guarded::format_scratch(alloc, format_args!("blaze rpc exited {status} after reporting exit code {exit_code}"));
            rpc_err_response("rpc_exit_error", msg.as_str(), alloc)
        }
        Ok(resp) => resp,
        Err(err) => {
            let msg = guarded::format_scratch(alloc, format_args!("invalid blaze rpc reply (exit {status}): {err}"));
            rpc_err_response("rpc_decode_error", msg.as_str(), alloc)
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "MCP stdio loop with explicit capabilities")]
fn run_over_reader(
    cx: &Cx,
    reader: &mut BufReader<'_, ToolInput<'_>>,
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

    let mut owns_workspace = false;
    let outcome: Result<Status, CliError> = BrandedAlloc::scope(raw_alloc, |brand_alloc| with alloc = raw_alloc {
        let mut core = McpCore::new();
        let session = blaze_own::cap::String::from_str(session_rel.0.as_str());
        let mut repl = LinearGuard::new(
            ReplDriver::new(guarded::guard(session, raw_alloc), raw_alloc),
            |r: ReplDriver<'_, '_>| {
                owns_workspace = r.owns_workspace();
                r.free(brand_alloc);
            },
        );
        let mut line_buf = guarded::Scratch::with_capacity(4096);

        loop {
            match read_bounded_line(cx, reader, &mut line_buf) {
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
                        guarded::format_scratch(raw_alloc, format_args!("blaze mcp: stdin read error: {io_err}"));
                    err.line(cx, msg.as_str())?;
                    break Ok(Status::FAILED);
                }
            }

            match core.step(line_buf.as_slice()) {
                no @ Step::NoReply => no.free(),
                Step::Reply(reply) => {
                    let res = out.line(cx, reply.as_str());
                    reply.free();
                    res?;
                }
                Step::CallEval { id, code, reset, edition } => {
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
                        brand_alloc,
                    );
                    let is_error = !eval_resp.ok;
                    let summary = format_eval_summary_in(&eval_resp);
                    let structured = eval_resp.to_value(raw_alloc);
                    let reply = encode_tool_result_in(&id, summary.as_str(), &structured, is_error);
                    let res = out.line(cx, reply.as_str());
                    reply.free();
                    summary.free();
                    eval_resp.free(brand_alloc);
                    code.free();
                    id.free();
                    res?;
                }
                Step::CallRpc { id, request } => {
                    let rpc_resp = execute_rpc_via_sibling_blaze(&request, host, env, heap);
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

    if owns_workspace {
        // Reject links anywhere in the session path after evaluation.
        let root = fs.root();
        let path = Path::new(session_rel.0.as_str())?;
        if root.entries_confined(cx, &path)?.is_none() {
            return outcome;
        }
        if let Err(e) = root.remove_dir_all_unsynced(
            cx,
            &path,
            RemoveAllOpts {
                limits: WalkLimits { folders: 2048, entries: 16384, depth: 32 },
                frame: cx.frame(),
            },
            Unsynced::No,
        ) {
            let msg = guarded::format_scratch(raw_alloc, format_args!("blaze mcp: session cleanup failed: {e}"));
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
    blaze_tool_rt::entry::validate_args(&args).map_err(CliError::Usage)?;
    let fs = io.need_fs()?;
    let env = io.env();
    let net = io.net();
    let host = io.need_host()?;
    let mut rng = io.need_rng()?;

    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let raw = with alloc = erased.handle() {
        let mut raw = guarded::Scratch::with_capacity(args.len().min(64));
        raw.extend_from_iter(args.each());
        raw
    };
    let norm = normalize_tool_argv("mcp", &["mcp"], raw.as_slice(), erased.handle());
    if blaze_tool_rt::entry::print_version_if_requested(cx, norm.as_slice(), &out)? {
        return Ok(Status::OK);
    }
    let Some(tool_args) = norm.as_slice().get(1..) else {
        err.line(cx, "blaze mcp: missing normalized program name")?;
        return Ok(Status::FAILED);
    };
    let raw_alloc = heap.alloc();
    match bstd::cli::parse_in(
        &blaze_cli_spec::blaze_app::BLAZE_APP,
        tool_args,
        raw_alloc,
    ) {
        Ok(bstd::cli::ParseOutcome::Matched(_)) => {}
        Ok(bstd::cli::ParseOutcome::Help { command, path }) => {
            let help = bstd::cli::format_help_with_path_in(
                command, path.as_slice(), out.is_terminal(), raw_alloc,
            )?;
            out.write_all(cx, help.as_bytes())?;
            return Ok(Status::OK);
        }
        Ok(bstd::cli::ParseOutcome::Version { name, version }) => {
            out.line(cx, format_args!("{name} {version}"))?;
            return Ok(Status::OK);
        }
        Err(error) => {
            return Err(Error::from(parse_error_to_cli(error)));
        }
    }

    let input = io.need_input()?;
    drop(io);
    let mut buf = [0; 8192];
    let mut reader = BufReader::try_new(BufReaderOpts { inner: ToolInput(&input), buf: &mut buf })
        .map_err(|_| CliError::Text { what: "empty MCP input buffer" })?;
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
    use super::{
        BufReader, BufReaderOpts, CliError, Cx, Frame, Io, MAX_MESSAGE_BYTES, McpCore,
        Response, Step, ToolInput, decode_sibling_reply, guarded, read_bounded_line,
    };
    use bstd::input::In;

    fn scripted_input(bytes: &[u8]) -> Result<(Cx, In), &'static str> {
        let io = Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
        io.with_sim(|sim| {
            sim.stdin(bytes);
            sim.stdin_ends();
        }).ok_or("expected simulated input")?;
        let cx = io.cx(bstd::entry::MAIN_BUDGET, bstd::mem::TASK_FRAME)
            .map_err(|_| "could not create input context")?;
        let input = io.need_input().map_err(|_| "missing simulated stdin")?;
        Ok((cx, input))
    }

    #[test]
    fn bounded_lines_distinguish_crlf_overflow_and_missing_delimiter() -> Result<(), &'static str> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let (cx, input) = with alloc = alloc {
            let mut bytes = guarded::Scratch::new();
            bytes.resize(MAX_MESSAGE_BYTES, b' ');
            bytes.extend_from_slice(b"\r\n");
            let padded_len = bytes.len() + MAX_MESSAGE_BYTES;
            bytes.resize(padded_len, b' ');
            bytes.extend_from_slice(b"\rX\n{}\n  cOntent-lEngth : 2\r\n{}");
            scripted_input(bytes.as_slice())
        }?;
        let mut buf = [0; 257];
        let mut reader = BufReader::try_new(BufReaderOpts { inner: ToolInput(&input), buf: &mut buf })
            .map_err(|_| "empty input buffer")?;
        with alloc = alloc {
            let mut line = guarded::Scratch::new();
            for expected in [
                Frame::Complete, Frame::Oversized, Frame::Complete, Frame::UnsupportedHeader,
                Frame::Truncated, Frame::Eof,
            ] {
                let Ok(frame) = read_bounded_line(&cx, &mut reader, &mut line) else {
                    return Err("could not read bounded frame");
                };
                assert_eq!(frame, expected);
                assert!(line.len() <= MAX_MESSAGE_BYTES + 2);
            }
        }
        Ok(())
    }

    #[test]
    fn oversized_header_padding_and_unterminated_records_are_bounded() -> Result<(), &'static str> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let (cx, input) = with alloc = alloc {
            let mut bytes = guarded::Scratch::new();
            bytes.resize(MAX_MESSAGE_BYTES, b' ');
            bytes.extend_from_slice(b"Content-Length: 2\r\n");
            let padded_len = bytes.len() + 2 * MAX_MESSAGE_BYTES;
            bytes.resize(padded_len, b' ');
            bytes.extend_from_slice(b"{}\n");
            scripted_input(bytes.as_slice())
        }?;
        let mut buf = [0; 8192];
        let mut reader = BufReader::try_new(BufReaderOpts { inner: ToolInput(&input), buf: &mut buf })
            .map_err(|_| "empty input buffer")?;
        with alloc = alloc {
            let mut line = guarded::Scratch::new();
            let Ok(frame) = read_bounded_line(&cx, &mut reader, &mut line) else {
                return Err("could not read padded header");
            };
            assert_eq!(frame, Frame::UnsupportedHeader);
            assert!(matches!(
                read_bounded_line(&cx, &mut reader, &mut line),
                Err(CliError::Text { what: "no MCP newline within 8 MiB" })
            ));
            assert!(line.len() <= MAX_MESSAGE_BYTES + 2);
        }
        Ok(())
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
            let silent = core.step(notification);
            assert!(matches!(&silent, Step::NoReply));
            silent.free();
            assert!(!core.is_initialized());
            let frame = br#"{"jsonrpc":"2.0","id":"a\"b","method":"notifications/initialized"}"#;
            let step = core.step(frame);
            assert!(!core.is_initialized());
            assert!(matches!(&step, Step::Reply(s) if s.as_str().contains(r#""id":"a\"b""#)));
            step.free();
        }
    }

    #[test]
    fn mcp_initialize_tools_list_and_eval_meta_step_cleanly() -> Result<(), &'static str> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let (cx, input) = scripted_input(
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
        )?;
        let mut buf = [0; 257];
        let mut cursor = BufReader::try_new(BufReaderOpts { inner: ToolInput(&input), buf: &mut buf })
            .map_err(|_| "empty input buffer")?;
        with alloc = alloc {
            let mut line = guarded::Scratch::new();
            let mut replies = guarded::Scratch::new();
            let mut core = McpCore::new();
            for index in 0..4 {
                let Ok(frame) = read_bounded_line(&cx, &mut cursor, &mut line) else {
                    return Err("could not read request");
                };
                assert_eq!(frame, Frame::Complete);
                match core.step(line.as_slice()) {
                    no @ Step::NoReply => {
                        no.free();
                        assert_eq!(index, 1, "only the initialized notification is silent");
                    }
                    Step::Reply(r) => {
                        replies.push(guarded::guard(r, alloc));
                        assert!(matches!(index, 0 | 2), "unexpected immediate reply");
                    }
                    Step::CallEval { id, code, .. } => {
                        assert_eq!(index, 3);
                        assert_eq!(code.as_str(), ":help");
                        id.free();
                        code.free();
                    }
                    Step::CallRpc { id, request } => {
                        id.free();
                        drop(request);
                        return Err("unexpected rpc step");
                    }
                }
            }
            let Ok(frame) = read_bounded_line(&cx, &mut cursor, &mut line) else {
                return Err("could not read end of stream");
            };
            assert_eq!(frame, Frame::Eof);
            let [initialize, tools] = replies.as_slice() else {
                return Err("expected initialize and tools/list replies");
            };
            assert!(initialize.0.as_str().contains("\"protocolVersion\":\"2025-03-26\""));
            assert!(tools.0.as_str().contains("\"blaze_eval\""));
            assert!(tools.0.as_str().contains("\"blaze_rpc\""));
            Ok(())
        }
    }
}
