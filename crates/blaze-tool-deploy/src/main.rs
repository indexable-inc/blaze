//! `blaze-deploy`: standalone sibling binary for `blaze deploy`, transparently dispatched by
//! lean core `blaze` via `tool_dispatch.rs`.

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![deny(unsafe_code)]

mod deploy;

use core::fmt;

use blaze_own::fixed::FixedString;
pub(crate) use blaze_tool_rt::checkout;
use blaze_tool_rt::cli_util::{EnvReadError, format_usage_text};
pub(crate) use blaze_tool_rt::guarded;
use blaze_tool_rt::sibling::normalize_tool_argv;
use bstd::args::{ArgList, Args};
use bstd::entry::{Error, Exit, Os, Status};
use bstd::fs::FsError;
use bstd::io::Missing;
use bstd::out::OutError;
use bstd::path::PathError;
use bstd::{Cx, Io};

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

#[derive(Debug)]
pub(crate) enum CliError {
    UsageText(FixedString<160>),
    Missing(Missing),
    EnvName(bstd::env::VarNameError),
    EnvNotAllowed(bstd::env::NotAllowed),
    Path(PathError),
    Fs(FsError),
    Out(OutError),
    Deploy(blaze_own::Box<deploy::DeployError, blaze_own::Alloc<'static>>),
    Signals(bstd::procs::SignalError),
}

impl fmt::Display for CliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CliError::UsageText(what) => f.write_str(what.as_str()),
            CliError::Missing(err) => write!(f, "{err}"),
            CliError::EnvName(err) => write!(f, "{err}"),
            CliError::EnvNotAllowed(err) => write!(f, "{err}"),
            CliError::Path(err) => write!(f, "{err}"),
            CliError::Fs(err) => write!(f, "{err}"),
            CliError::Out(err) => write!(f, "{err}"),
            CliError::Deploy(err) => write!(f, "{err}"),
            CliError::Signals(err) => write!(f, "command signal handler: {err}"),
        }
    }
}

impl core::error::Error for CliError {}

blaze_own::enum_from!(CliError {
    Missing(Missing),
    Path(PathError),
    Fs(FsError),
    Out(OutError),
});

pub(crate) fn env_var<'e>(env: Option<&'e bstd::env::Env>, name: &str) -> Result<Option<&'e str>, CliError> {
    blaze_tool_rt::cli_util::env_var(env, name).map_err(|err| match err {
        EnvReadError::Name(e) => CliError::EnvName(e),
        EnvReadError::NotAllowed(e) => CliError::EnvNotAllowed(e),
    })
}

pub(crate) fn parse_error_to_cli(error: bstd::cli::CliError<'_>) -> CliError {
    CliError::UsageText(format_usage_text(&error))
}

fn telemetry_level(_args: &Args) -> bstd::telemetry::Level {
    bstd::telemetry::Level::Totals
}

fn run(cx: &Cx, io: Io, heap: bstd::mem::Heap) -> Result<Status, Error> {
    let _command_interrupt = bstd::procs::CommandInterrupt::install().map_err(CliError::Signals)?;
    let heap = heap.root();
    let clock = io.need_clock()?;
    let out = io.need_out()?;
    let args = io.need_args()?;
    let fs = io.need_fs()?;
    let env = io.env();
    let net = io.net();
    drop(io);

    let frame = cx.frame();
    let mut raw: blaze_own::Vec<&str, &bstd::mem::Frame> =
        blaze_own::Vec::with_capacity_in(args.len(), frame);
    raw.extend(args.each());
    let erased = blaze_own::Erased::new(frame);
    let norm = normalize_tool_argv("deploy", &["deploy"], raw.as_slice(), erased.handle());
    let arg_list = ArgList::from_slices_in(norm.as_slice(), heap.shared());
    let norm_args = Args::from_list(arg_list);

    deploy::command(cx, &norm_args, &fs, env.as_ref(), net.as_ref(), &clock, &out, heap)
        .map_err(Error::from)
}

fn main() -> Exit {
    bstd::entry::run_with_heap_at(Os::process(), telemetry_level, run)
}
