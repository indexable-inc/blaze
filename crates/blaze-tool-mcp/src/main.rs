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
use blaze_tool_repl::host::{CliError, Phases, parse_error_to_cli, run_sibling_blaze_capture};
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

#[derive(Clone, Copy)]
enum Ignore {
    CleanupSessionDir,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::CleanupSessionDir => {
                "mcp-cleanup-session-dir: best-effort removal of ephemeral `.blaze/mcp-sessions/s-*` on MCP exit"
            }
        }
    }
}

/// Reads one newline-delimited frame from `reader`, bounded to `MAX_MESSAGE_BYTES + 1`.
/// Returns `Ok(false)` on clean EOF.
fn read_bounded_line<R: std::io::BufRead>(
    reader: &mut R,
    out: &mut blaze_own::cap::Vec<u8>,
) -> std::io::Result<bool> using alloc: Alloc<'_> {
    out.clear();
    let max_keep = MAX_MESSAGE_BYTES + 1;
    let mut saw_any = false;
    loop {
        let available = match reader.fill_buf() {
            Ok(b) => b,
            Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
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
    let output = match run_sibling_blaze_capture(env, &["rpc"], Some(encoded.as_bytes()), alloc) {
        Ok(out) => out,
        Err(msg) => return rpc_err_response("sibling_blaze_unavailable", msg.as_str(), alloc),
    };
    let line = output
        .stdout
        .as_str()
        .lines()
        .rev()
        .find(|l| l.trim_start().starts_with('{'))
        .map(str::trim);
    match line {
        Some(json) => match decode_response_json(json, alloc) {
            Ok(resp) => resp,
            Err(err) => {
                let msg = blaze_own::format_in!(
                    alloc,
                    "failed decoding `blaze rpc` JSON reply: {err}"
                );
                rpc_err_response("rpc_decode_error", msg.as_str(), alloc)
            }
        },
        None => {
            let detail = output.stderr.as_str().trim();
            let msg = if detail.is_empty() {
                "sibling `blaze rpc` returned no JSON response"
            } else {
                detail
            };
            rpc_err_response("rpc_empty_reply", msg, alloc)
        }
    }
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

    let outcome = with_brand(|brand| {
        let alloc = BrandedAlloc::new(raw_alloc, brand);
        let mut core = McpCore::new();
        let mut repl = LinearGuard::new(
            ReplDriver::new(
                with alloc = raw_alloc {
                    guarded::guard(
                        blaze_own::cap::String::from_str(session_rel.0.as_str()),
                        raw_alloc,
                    )
                },
                raw_alloc,
            ),
            |r| r.free(&alloc),
        );
        let mut line_buf = with alloc = raw_alloc { guarded::Scratch::with_capacity(4096) };

        loop {
            let read = with alloc = raw_alloc { read_bounded_line(reader, &mut line_buf) };
            match read {
                Ok(false) => break Ok(Status::OK),
                Ok(true) => {}
                Err(io_err) => {
                    let msg =
                        bstd::mem::format_in!(cx.frame(), "blaze mcp: stdin read error: {io_err}");
                    err.line(cx, msg.as_str())?;
                    break Ok(Status::FAILED);
                }
            }

            if line_buf.iter().all(u8::is_ascii_whitespace) {
                continue;
            }

            match core.step(line_buf.as_slice(), &alloc) {
                no @ Step::NoReply => no.free(&alloc),
                Step::Reply(reply) => {
                    let res = out.line(cx, reply.as_str());
                    reply.free(&alloc);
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
                        &alloc,
                    );
                    let is_error = !eval_resp.ok;
                    let summary = format_eval_summary_in(&eval_resp, &alloc);
                    let structured = eval_resp.to_value(raw_alloc);
                    let reply = encode_tool_result_in(
                        &id,
                        summary.as_str(),
                        &structured,
                        is_error,
                        &alloc,
                    );
                    let res = out.line(cx, reply.as_str());
                    reply.free(&alloc);
                    summary.free(&alloc);
                    eval_resp.free(&alloc);
                    code.free(&alloc);
                    id.free(&alloc);
                    res?;
                }
                Step::CallRpc { id, request } => {
                    let rpc_resp = execute_rpc_via_sibling_blaze(&request, env, raw_alloc);
                    let is_error = match &rpc_resp {
                        Response::Err { .. } => true,
                        Response::Ok { exit_code, .. } => *exit_code != 0,
                    };
                    let summary = format_rpc_summary_in(&rpc_resp, &alloc);
                    let structured = rpc_resp.to_value(raw_alloc);
                    let reply = encode_tool_result_in(
                        &id,
                        summary.as_str(),
                        &structured,
                        is_error,
                        &alloc,
                    );
                    let res = out.line(cx, reply.as_str());
                    reply.free(&alloc);
                    summary.free(&alloc);
                    id.free(&alloc);
                    drop(request);
                    res?;
                }
            }
        }
    });

    match Path::new(session_rel.0.as_str()) {
        Ok(path) => {
            if let Err(e) = fs.root().remove_dir_all_unsynced(
                cx,
                &path,
                RemoveAllOpts {
                    limits: WalkLimits { folders: 2048, entries: 16384, depth: 32 },
                    frame: cx.frame(),
                },
                Unsynced::No,
            ) {
                bstd::error::ignored(e, Ignore::CleanupSessionDir);
            }
        }
        Err(e) => bstd::error::ignored(e, Ignore::CleanupSessionDir),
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
        let (mut line, mut replies) = with alloc = alloc {
            (guarded::Scratch::new(), guarded::Scratch::new())
        };
        with_brand(|brand| {
            let balloc = BrandedAlloc::new(alloc, brand);
            let mut core = McpCore::new();
            loop {
                let read = with alloc = alloc { read_bounded_line(&mut cursor, &mut line) };
                if !read.expect("read") {
                    break;
                }
                match core.step(line.as_slice(), &balloc) {
                    no @ Step::NoReply => no.free(&balloc),
                    Step::Reply(r) => {
                        with alloc = alloc {
                            let text = blaze_own::cap::String::from_str(r.as_str());
                            replies.push(guarded::guard(text, alloc));
                        }
                        r.free(&balloc);
                    }
                    Step::CallEval { id, code, .. } => {
                        bstd::test::assert_eq!(code.as_str(), ":help");
                        id.free(&balloc);
                        code.free(&balloc);
                    }
                    Step::CallRpc { id, request } => {
                        id.free(&balloc);
                        drop(request);
                        panic!("unexpected rpc step");
                    }
                }
            }
        });
        bstd::test::assert_eq!(replies.len(), 2);
        assert!(replies[0].0.as_str().contains("\"protocolVersion\":\"2025-03-26\""));
        assert!(replies[1].0.as_str().contains("\"blaze_eval\""));
        assert!(replies[1].0.as_str().contains("\"blaze_rpc\""));
    }
}
