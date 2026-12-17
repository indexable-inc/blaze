//! `blaze-repl`: standalone sibling binary for `blaze repl` and `blaze eval`, transparently
//! dispatched by lean core `blaze` via `tool_dispatch.rs`.

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

use blaze_tool_repl::{CliError, Phases, repl_command};
use blaze_tool_rt::guarded::Scratch;
use blaze_tool_rt::sibling::normalize_tool_argv;
use bstd::args::{ArgList, Args};
use bstd::entry::{Error, Exit, Os, Status};
use bstd::{Cx, Io};

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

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
    let input = io.input();
    drop(io);

    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let raw = with alloc = erased.handle() {
        let mut raw = Scratch::new();
        raw.extend_from_iter(args.each());
        raw
    };
    let norm = normalize_tool_argv("repl", &["repl", "eval"], raw.as_slice(), erased.handle());
    if blaze_tool_rt::entry::print_version_if_requested(cx, norm.as_slice(), &out)? {
        return Ok(Status::OK);
    }
    let arg_list = ArgList::from_slices_in(norm.as_slice(), heap.shared());
    let norm_args = Args::from_list(arg_list);

    repl_command::run(
        cx,
        &norm_args,
        input.as_ref(),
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
