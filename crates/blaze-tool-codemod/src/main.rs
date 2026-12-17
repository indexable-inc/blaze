//! `blaze-codemod`: standalone sibling binary for `blaze codemod`, transparently dispatched by
//! lean core `blaze` via `tool_dispatch.rs`.

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

mod codemod_command;

use core::fmt;

use blaze_own::fixed::FixedString;
pub(crate) use blaze_tool_rt::checkout;
pub(crate) use blaze_tool_rt::cli_util::format_usage_text;
use blaze_tool_rt::guarded::Scratch;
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
    Usage(&'static str),
    UsageText(FixedString<160>),
    Missing(Missing),
    Path(PathError),
    Fs(FsError),
    Out(OutError),
    Text { what: &'static str },
    Interrupted(bstd::procs::By),
    Signals(bstd::procs::SignalError),
}

impl fmt::Display for CliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CliError::Usage(what) => write!(f, "{what}"),
            CliError::UsageText(what) => f.write_str(what.as_str()),
            CliError::Missing(err) => write!(f, "{err}"),
            CliError::Path(err) => write!(f, "{err}"),
            CliError::Fs(err) => write!(f, "{err}"),
            CliError::Out(err) => write!(f, "{err}"),
            CliError::Text { what } => f.write_str(what),
            CliError::Interrupted(by) => write!(f, "interrupted by {}", by.name()),
            CliError::Signals(err) => write!(f, "command signal handler: {err}"),
        }
    }
}

impl core::error::Error for CliError {}

impl From<Missing> for CliError {
    #[inline]
    fn from(value: Missing) -> Self {
        Self::Missing(value)
    }
}

impl From<PathError> for CliError {
    #[inline]
    fn from(value: PathError) -> Self {
        Self::Path(value)
    }
}

impl From<FsError> for CliError {
    #[inline]
    fn from(value: FsError) -> Self {
        Self::Fs(value)
    }
}

impl From<OutError> for CliError {
    #[inline]
    fn from(value: OutError) -> Self {
        Self::Out(value)
    }
}

#[inline]
pub(crate) fn check_cancelled() -> Result<(), CliError> {
    match bstd::procs::CancelToken::active().reason() {
        Some(by) => Err(CliError::Interrupted(by)),
        None => Ok(()),
    }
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
    let out = io.need_out()?;
    let args = io.need_args()?;
    blaze_tool_rt::entry::validate_args(&args).map_err(CliError::Usage)?;
    let fs = io.need_fs()?;
    drop(io);

    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let raw = with alloc = erased.handle() {
        let mut raw = Scratch::with_capacity(args.len().min(64));
        raw.extend_from_iter(args.each());
        raw
    };
    let norm = normalize_tool_argv("codemod", &["codemod"], raw.as_slice(), erased.handle());
    if blaze_tool_rt::entry::print_version_if_requested(cx, norm.as_slice(), &out)? {
        return Ok(Status::OK);
    }
    let arg_list = ArgList::from_slices_in(norm.as_slice(), heap.shared());
    let norm_args = Args::from_list(arg_list);

    match codemod_command::command(cx, &norm_args, &fs, &out, heap) {
        Ok(status) => Ok(status),
        Err(CliError::Interrupted(by)) => Ok(Status(128 + by.number())),
        Err(
            err @ (CliError::Usage(_)
            | CliError::UsageText(_)
            | CliError::Missing(_)
            | CliError::Path(_)
            | CliError::Fs(_)
            | CliError::Out(_)
            | CliError::Text { .. }
            | CliError::Signals(_)),
        ) => Err(Error::from(err)),
    }
}

fn main() -> Exit {
    bstd::entry::run_with_heap_at(Os::process(), telemetry_level, run)
}
