//! Host boundary for sibling commands. Only the tool's domain error varies across drivers.

#![blaze::host_glue]

use core::convert::Infallible;
use core::fmt;

use blaze_own::fixed::FixedString;
use blaze_report::frame::{Caps, Choice};
use bstd::args::{ArgList, Args};
use bstd::entry::{Error, Exit, Os, Status};
use bstd::env::Env;
use bstd::fs::FsError;
use bstd::io::Missing;
use bstd::out::{Out, OutError};
use bstd::path::PathError;
use bstd::{Cx, Io};

use crate::cli_util::{EnvReadError, env_var, format_usage_text};
use crate::guarded::Scratch;
use crate::sibling::{SiblingTool, normalize_tool_argv};

#[derive(Debug)]
pub enum CliError<E = Infallible> {
    Usage(&'static str),
    UsageText(FixedString<160>),
    Context(FixedString<160>),
    Text { what: &'static str },
    Missing(Missing),
    Path(PathError),
    Fs(FsError),
    Out(OutError),
    Env(EnvReadError),
    Interrupted(bstd::procs::By),
    Tool(E),
}

impl<E> CliError<E> {
    /// A bounded runtime diagnostic for a cause without a dedicated CLI variant.
    pub fn context(what: &'static str, error: impl fmt::Debug) -> Self {
        Self::Context(format_usage_text(&format_args!("{what}: {error:?}")))
    }
}

impl<E: fmt::Display> fmt::Display for CliError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(what) | Self::Text { what } => f.write_str(what),
            Self::UsageText(what) | Self::Context(what) => f.write_str(what.as_str()),
            Self::Missing(err) => fmt::Display::fmt(err, f),
            Self::Path(err) => fmt::Display::fmt(err, f),
            Self::Fs(err) => fmt::Display::fmt(err, f),
            Self::Out(err) => fmt::Display::fmt(err, f),
            Self::Env(err) => fmt::Display::fmt(err, f),
            Self::Interrupted(by) => f.write_fmt(format_args!("interrupted by {}", by.name())),
            Self::Tool(err) => fmt::Display::fmt(err, f),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> core::error::Error for CliError<E> {}

impl<E> From<Missing> for CliError<E> {
    #[inline]
    fn from(value: Missing) -> Self {
        Self::Missing(value)
    }
}

impl<E> From<PathError> for CliError<E> {
    #[inline]
    fn from(value: PathError) -> Self {
        Self::Path(value)
    }
}

impl<E> From<FsError> for CliError<E> {
    #[inline]
    fn from(value: FsError) -> Self {
        Self::Fs(value)
    }
}

impl<E> From<OutError> for CliError<E> {
    #[inline]
    fn from(value: OutError) -> Self {
        Self::Out(value)
    }
}

impl<E> From<EnvReadError> for CliError<E> {
    #[inline]
    fn from(value: EnvReadError) -> Self {
        Self::Env(value)
    }
}

pub fn parse_error_to_cli<E>(error: bstd::cli::CliError<'_>) -> CliError<E> {
    CliError::UsageText(format_usage_text(&error))
}

const MAX_ARGS: usize = 4096;
const MAX_ARG_BYTES: usize = 128 * 1024;
const MAX_ARGV_BYTES: usize = 2 * 1024 * 1024;

/// Bound borrowed input before collecting pointers or copying text into an owned ArgList.
/// Diagnostics must not echo argument values, which can include credentials.
pub fn validate_args(args: &Args) -> Result<(), &'static str> {
    validate_words(args.each(), MAX_ARGV_BYTES)
}

fn validate_words<'a>(words: impl Iterator<Item = &'a str>, mut remaining: usize) -> Result<(), &'static str> {
    for (index, word) in words.enumerate() {
        if index >= MAX_ARGS {
            return Err("too many command-line arguments");
        }
        if word.len() > MAX_ARG_BYTES {
            return Err("command-line argument exceeds 128 KiB");
        }
        remaining = remaining.checked_sub(word.len()).ok_or("command line exceeds byte limit")?;
        if word.contains('\0') {
            return Err("command-line argument contains NUL");
        }
    }
    Ok(())
}

/// Parse normalized sibling argv with the same command tree used for help and completion.
pub fn parse<'a, 'b, E>(
    args: &'a Args,
    alloc: blaze_own::Alloc<'b>,
) -> Result<bstd::cli::ParseOutcome<'a, blaze_own::Alloc<'b>>, CliError<E>> {
    // Direct invocation replaces the executable with a subcommand after skipping "blaze".
    validate_words(args.each().skip(1), MAX_ARGV_BYTES + 32).map_err(CliError::Usage)?;
    let argv = with alloc = alloc {
        let mut argv = Scratch::with_capacity(args.len().saturating_sub(1));
        argv.extend_from_iter(args.each().skip(1));
        argv
    };
    bstd::cli::parse_in(&blaze_cli_spec::blaze_app::BLAZE_APP, argv.as_slice(), alloc)
        .map_err(parse_error_to_cli)
}

pub fn check_cancelled<E>() -> Result<(), CliError<E>> {
    match bstd::procs::CancelToken::active().reason() {
        Some(by) => Err(CliError::Interrupted(by)),
        None => Ok(()),
    }
}

pub fn render_help<'a>(cx: &'a Cx, sub: Option<&str>, color: bool) -> Result<blaze_own::String<&'a bstd::mem::Frame>, &'static str> {
    let mut buf = blaze_own::String::new_in(cx.frame());
    let res = if let Some(entry) = sub.and_then(blaze_cli_spec::blaze_app::find_subcommand) {
        bstd::cli::format_help_with_path_into(entry.spec, &["blaze", entry.name], color, &mut buf)
    } else {
        bstd::cli::format_help_with_path_into(&blaze_cli_spec::blaze_app::BLAZE_APP, &["blaze"], color, &mut buf)
    };
    res.map_err(|fmt::Error| "cannot render CLI help text")?;
    Ok(buf)
}

pub fn print_help<E>(cx: &Cx, sub: Option<&str>, out: &Out) -> Result<Status, CliError<E>> {
    let buf = render_help(cx, sub, out.is_terminal()).map_err(|what| CliError::Text { what })?;
    out.line(cx, format_args!("{}", buf.as_str().trim_end_matches('\n')))?;
    Ok(Status::OK)
}

pub fn report_caps<E>(env: Option<&Env>, out: &Out, color: Choice) -> Result<Caps, CliError<E>> {
    detect_caps(env, out, color, env_var).map_err(CliError::Env)
}

pub fn detect_caps<'e, E>(
    env: Option<&'e Env>,
    out: &Out,
    color: Choice,
    read: impl Fn(Option<&'e Env>, &str) -> Result<Option<&'e str>, E>,
) -> Result<Caps, E> {
    const NAMES: [&str; 15] = [
        "TERM", "TERM_PROGRAM", "CLICOLOR_FORCE", "CI", "TF_BUILD", "NO_COLOR", "COLORTERM", "TMUX",
        "STY", "KITTY_WINDOW_ID", "LC_ALL", "LC_CTYPE", "LANG", "WT_SESSION", "COLORFGBG",
    ];
    let mut values = [None; NAMES.len()];
    for (value, name) in values.iter_mut().zip(NAMES) {
        *value = read(env, name)?;
    }
    let var = |name: &str| NAMES.iter().zip(values.iter())
        .find_map(|(&n, &value)| if n == name { value } else { None });
    Ok(blaze_report::frame::detect(&var, out.is_terminal(), out.size().map(|size| size.cols), color))
}

fn telemetry_level(_args: &Args) -> bstd::telemetry::Level {
    bstd::telemetry::Level::Totals
}

/// Only the root command declares a version. Handle a standalone request after
/// normalization so option values and passthrough arguments stay with the parser.
pub fn print_version_if_requested(cx: &Cx, argv: &[&str], out: &Out) -> Result<bool, OutError> {
    if let ["blaze", _, "--version" | "-V"] = argv {
        out.line(cx, format_args!("blaze {}", crate::BLAZE_VERSION.trim()))?;
        return Ok(true);
    }
    Ok(false)
}

fn requests_help(args: &Args, alloc: blaze_own::Alloc<'_>) -> bool {
    // Only the parser knows whether "--help" is an option value, a flag,
    // or part of a passthrough. Completion receives an opaque command line.
    if args.each().nth(1) == Some("__complete")
        || !args.each().skip(2).take_while(|a| *a != "--").any(|a| a == "-h" || a == "--help")
    {
        return false;
    }
    // Leave errors to the tool's own diagnostics, including credential redaction.
    if let Ok(bstd::cli::ParseOutcome::Help { .. }) = parse::<Infallible>(args, alloc) {
        true
    } else {
        false
    }
}

/// Normalize both direct and dispatched invocations before granting control to the tool.
fn run<E: fmt::Debug + fmt::Display>(
    tool: SiblingTool,
    cx: &Cx,
    io: Io,
    heap: bstd::mem::Heap,
    command: impl FnOnce(&Cx, &Args, Io, &'static blaze_own::Heap) -> Result<Status, CliError<E>>,
) -> Result<Status, Error> {
    let _interrupt = bstd::procs::CommandInterrupt::install()?;
    let heap = heap.root();
    let args = io.need_args()?;
    validate_args(&args).map_err(CliError::<E>::Usage)?;
    let erased = blaze_own::Erased::new(cx.frame());
    let raw = with alloc = erased.handle() {
        let mut raw = Scratch::with_capacity(args.len());
        raw.extend_from_iter(args.each());
        raw
    };
    let name = tool.subcommand();
    let argv = normalize_tool_argv(name, &[name], raw.as_slice(), erased.handle());
    if print_version_if_requested(cx, argv.as_slice(), &io.need_out()?)? {
        return Ok(Status::OK);
    }
    let args = Args::from_list(ArgList::from_slices_in(argv.as_slice(), heap.shared()));
    if requests_help(&args, erased.handle()) {
        return print_help::<E>(cx, Some(name), &io.need_out()?).map_err(Error::from);
    }
    match command(cx, &args, io, heap) {
        Err(CliError::Interrupted(by)) => Ok(Status(128 + by.number())),
        result => result.map_err(Error::from),
    }
}

#[cfg(test)]
mod tests {
    use super::{ArgList, Args, MAX_ARGS, MAX_ARGV_BYTES, MAX_ARG_BYTES, requests_help, validate_args, validate_words};

    #[test]
    fn argument_limits_count_empty_words_and_utf8_bytes() {
        static LONG: [u8; MAX_ARG_BYTES + 1] = [b'x'; MAX_ARG_BYTES + 1];
        let Ok(word) = core::str::from_utf8(&LONG) else { panic!("ASCII argument") };
        assert!(validate_words(core::iter::once(word), MAX_ARGV_BYTES).is_err());
        let Some(at_limit) = word.strip_suffix('x') else { panic!("ASCII suffix") };
        assert!(validate_words(core::iter::once(at_limit), MAX_ARGV_BYTES).is_ok());
        let words = || core::iter::repeat("").take(MAX_ARGS);
        assert!(validate_words(words(), 0).is_ok());
        assert!(validate_words(words().chain([""]), 0).is_err());
        assert!(validate_words(["a", "é"].into_iter(), 3).is_ok());
        assert!(validate_words(["a", "é"].into_iter(), 2).is_err());
        let heap = blaze_own::testing::heap();
        let args = Args::from_list(ArgList::from_slices_in(&["tool", "--", "a\0b"], heap.shared()));
        assert!(validate_args(&args).is_err());
    }

    #[test]
    fn help_respects_values_and_completion() {
        let heap = blaze_own::testing::heap();
        let help = |argv: &[&str]| {
            let args = Args::from_list(ArgList::from_slices_in(argv, heap.shared()));
            requests_help(&args, heap.alloc())
        };
        assert!(help(&["blaze", "query", "--help"]));
        assert!(!help(&["blaze", "query", "--file", "--help"]));
        assert!(!help(&["blaze", "query", "--", "--help"]));
        assert!(!help(&["blaze", "__complete", "query", "--help"]));
    }
}

pub fn main<E: fmt::Debug + fmt::Display>(
    tool: SiblingTool,
    command: impl FnOnce(&Cx, &Args, Io, &'static blaze_own::Heap) -> Result<Status, CliError<E>>,
) -> Exit {
    bstd::entry::run_with_heap_at(Os::process(), telemetry_level, |cx, io, heap| {
        run(tool, cx, io, heap, command)
    })
}
