//! Declarative, pure `#![no_std]` CLI argument parser, ANSI-styled `--help` formatter,
//! roff man-page generator ([`man`]), multi-shell completion generator & dynamic completion
//! planner ([`complete`]), and sans-IO completion cache codec ([`cache`]).
//!
//! Sans-IO by construction: every entry point operates on an explicit `&[&str]` slice and an
//! explicit allocator with zero ambient `env::args` access.
//!
//! - Const-constructible declarative specs ([`CommandSpec`], [`FlagSpec`], [`OptSpec`],
//!   [`PositionalSpec`], [`SubcommandSpec`], [`PossibleValue`], [`ValueCompleter`],
//!   [`RenamedSpec`]) require zero heap allocation to define.
//! - POSIX and GNU parsing conventions: `--flag`, `--opt=val`, `--opt val`, `-f`, `-fff`
//!   occurrence counting, `-abc` combined short flags, `-oVAL` and `-o VAL`, `--` option
//!   terminator / passthrough separation, `rest_until_flag` multi-token collectors,
//!   `possible_values` validation, iterative arbitrarily nested subcommand dispatch, built-in
//!   `--help` / `-h`, `help [subcommand...]`, and `--version` / `-V`.
//! - Zero-allocation Damerau-Levenshtein + unambiguous-prefix typo suggestions for unknown
//!   `--long` flags/options, unknown `-short` flags, and unknown subcommands
//!   ([`damerau_levenshtein`], [`suggest_subcommand`], [`suggest_long_option`],
//!   [`suggest_short_option`]), with full command-line preservation
//!   ([`suggest_command_line_into`]) and TTY-aware `╭─ fix ──╮` error rendering
//!   ([`format_error_into`], [`format_error_in`], [`write_error`]).
//! - Zero-allocation `--help` renderer ([`format_help_into`], [`format_help_in`]) with optional
//!   ANSI styling via [`crate::ansi::Style`].

pub mod cache;
pub mod complete;
pub mod error;
pub mod man;

pub use error::{
    ErrorRenderOpts, MAX_SUGGEST_TOKEN_LEN, damerau_levenshtein, format_error_in,
    format_error_into, suggest_command_line_into, suggest_long_option, suggest_short_option,
    suggest_subcommand, write_error,
};

use core::alloc::Allocator;
use core::fmt::{self, Write as _};
use core::str::FromStr;

use blaze_own::{AllocFailure, String, Vec};

use crate::ansi::{Color, Style};
use crate::set::BTreeSet;

/// Maximum nested subcommand depth walked during parsing, man-page generation, and completions.
pub const MAX_SUBCOMMAND_DEPTH: usize = 16;

/// Semantic hint describing what kind of value an option or positional expects.
///
/// Consumed by shell completion generators ([`complete::render_completions_into`]) and the
/// dynamic completion planner ([`complete::plan_completions_in`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum ValueHint {
    /// Any arbitrary string value.
    #[default]
    Any,
    /// Path to an existing or target file.
    FilePath,
    /// Path to a directory.
    DirPath,
    /// Path to a file or directory.
    AnyPath,
    /// Path to an executable file.
    ExecutablePath,
    /// Name of a command on `PATH`.
    CommandName,
    /// Uniform Resource Locator.
    Url,
    /// Email address.
    Email,
    /// Hostname or IP address.
    Host,
    /// OS or service username.
    Username,
}

/// One static allowed value for an [`OptSpec`] or [`PositionalSpec`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PossibleValue<'a> {
    /// Canonical value accepted on the command line.
    pub name: &'a str,
    /// Optional short description shown in `--help`, man pages, and shell completions.
    pub help: &'a str = "",
    /// Hide this value from `--help`, man pages, and shell completions while still accepting it.
    pub hidden: bool = false,
}

/// Dynamic value completion trigger attached to an [`OptSpec`] or [`PositionalSpec`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ValueCompleter<'a> {
    /// Always delegate value completion to `<bin> __complete` with `kind`
    /// (for example `"workspace-package"`, `"workspace-bin"`, `"grant-shorthand"`, `"explain-code"`).
    Dynamic { kind: &'a str },
    /// Delegate to `<bin> __complete` whenever the current word starts with `prefix`
    /// (for example `prefix: "github:"`, `kind: "github-repo"`), otherwise fall back to static
    /// `value_hint` and `possible_values`.
    Prefixed { prefix: &'a str, kind: &'a str },
}

/// A removed or renamed subcommand refused with a clear replacement message.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RenamedSpec<'a> {
    /// Old subcommand token that was removed or renamed.
    pub old: &'a str,
    /// Replacement command token or invocation.
    pub new_cmd: &'a str,
    /// Human-readable migration message shown in [`CliError::RenamedCommand`].
    pub message: &'a str,
}

/// Specification of a boolean/counting flag (for example `-v` / `--verbose`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FlagSpec<'a> {
    /// Canonical long name without leading `--`.
    pub long: &'a str,
    /// Optional single-character short alias (for example `Some('v')`).
    pub short: Option<char> = None,
    /// One-line description shown in `--help`.
    pub help: &'a str = "",
    /// Hide this flag from `--help` and typo suggestions while still accepting it.
    pub hidden: bool = false,
}

/// Specification of a value-taking option (for example `-o <FILE>` / `--output <FILE>`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OptSpec<'a> {
    /// Canonical long name without leading `--`.
    pub long: &'a str,
    /// Optional single-character short alias.
    pub short: Option<char> = None,
    /// Placeholder value name shown in `--help` (for example `"FILE"`).
    pub value_name: &'a str = "VALUE",
    /// Whether the option must be supplied when `default` is `None`.
    pub required: bool = false,
    /// Whether the option may be repeated (`--opt a --opt b`).
    pub multiple: bool = false,
    /// Split each ordinary option occurrence at this delimiter, trimming whitespace and
    /// validating each value separately. Empty values are rejected.
    pub value_delimiter: Option<char> = None,
    /// Fallback value returned by [`Matches::opt`] when not passed on the command line.
    pub default: Option<&'a str> = None,
    /// Value recorded when the option is passed bare without an attached value (`--opt` or `-o`),
    /// matching `clap`'s `default_missing_value` without stealing the following positional token
    /// (explicit values are still passed via `--opt=VAL` or `-oVAL`).
    pub default_missing_value: Option<&'a str> = None,
    /// One-line description shown in `--help`.
    pub help: &'a str = "",
    /// Hide this option from `--help` and typo suggestions while still accepting it.
    pub hidden: bool = false,
    /// Static set of allowed values; validated during [`parse_in`] when non-empty.
    pub possible_values: &'a [PossibleValue<'a>] = &[],
    /// Semantic hint used by shell completion generators.
    pub value_hint: ValueHint = ValueHint::Any,
    /// Dynamic completion triggers evaluated when completing this option's value.
    pub completers: &'a [ValueCompleter<'a>] = &[],
    /// Optional environment variable name documented in `--help` and man pages.
    pub env: Option<&'a str> = None,
    /// Consume zero or more following tokens while `!tok.starts_with("--")` (for example
    /// `blaze check --fix [selector...]`), recording both the values and their `(start, end)`
    /// index span in [`Matches::opt_span`].
    pub rest_until_flag: bool = false,
}

/// Specification of a positional argument.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PositionalSpec<'a> {
    /// Display name shown in `Usage:` and `Arguments:`.
    pub name: &'a str,
    /// Whether this positional argument is required.
    pub required: bool = false,
    /// Whether this positional accepts arbitrarily many trailing values.
    pub multiple: bool = false,
    /// One-line description shown in `--help`.
    pub help: &'a str = "",
    /// Static set of allowed values; validated during [`parse_in`] when non-empty.
    pub possible_values: &'a [PossibleValue<'a>] = &[],
    /// Semantic hint used by shell completion generators.
    pub value_hint: ValueHint = ValueHint::Any,
    /// Dynamic completion triggers evaluated when completing this positional argument.
    pub completers: &'a [ValueCompleter<'a>] = &[],
}

/// Specification of a nested subcommand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SubcommandSpec<'a> {
    /// Canonical token matched on the command line to dispatch into `spec`.
    pub name: &'a str,
    /// Alternative short names that resolve to this subcommand (e.g. `&["st"]` for `status`).
    pub aliases: &'a [&'a str] = &[],
    /// Short description shown in the parent command's `Commands:` table.
    pub about: &'a str = "",
    /// Command specification active once this subcommand is selected.
    pub spec: &'a CommandSpec<'a>,
    /// Hide this subcommand from `--help` and typo suggestions while still dispatching it.
    pub hidden: bool = false,
}

/// Declarative specification of a command or subcommand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CommandSpec<'a> {
    /// Command name (shown in `Usage:` and recorded in [`Matches::command_path`]).
    pub name: &'a str,
    /// Short summary shown at the top of `--help`.
    pub about: &'a str = "",
    /// Optional version string enabling `--version` / `-V`.
    pub version: Option<&'a str> = None,
    /// Boolean and countable flags accepted by this command.
    pub flags: &'a [FlagSpec<'a>] = &[],
    /// Value-taking options accepted by this command.
    pub opts: &'a [OptSpec<'a>] = &[],
    /// Positional arguments accepted by this command.
    pub positionals: &'a [PositionalSpec<'a>] = &[],
    /// Nested subcommands dispatched from this command.
    pub subcommands: &'a [SubcommandSpec<'a>] = &[],
    /// Optional extended description shown in `--help` and man page `DESCRIPTION`.
    pub long_about: &'a str = "",
    /// Optional footer text printed at the end of `--help` and man pages.
    pub after_help: &'a str = "",
    /// Optional override for the arguments portion of the `Usage:` / `SYNOPSIS` line.
    pub usage_args: &'a str = "",
    /// Optional usage examples rendered in `--help` and man page `EXAMPLES`.
    pub examples: &'a [&'a str] = &[],
    /// Removed or renamed subcommands refused with [`CliError::RenamedCommand`].
    pub renamed: &'a [RenamedSpec<'a>] = &[],
    /// Whether `--` passthrough / option-termination is permitted (default: `true`).
    /// When `false`, passing `--` returns [`CliError::PassthroughNotAllowed`].
    pub accepts_passthrough: bool = true,
}

impl<'a> CommandSpec<'a> {
    /// Parse `args` (arguments after `argv[0]`) against this command specification.
    pub fn parse_in<A: Allocator + Copy>(
        &'a self,
        args: &[&'a str],
        alloc: A,
    ) -> Result<ParseOutcome<'a, A>, CliError<'a>> {
        parse_in(self, args, alloc)
    }
}

/// Typed failure returned while parsing arguments or converting an option value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CliError<'a> {
    /// An unrecognized `--<flag>` option was supplied.
    UnknownFlag { flag: &'a str, suggestion: Option<&'a str> },
    /// An unrecognized `-<c>` short flag was supplied.
    UnknownShort { flag: char, suggestion: Option<&'a str> },
    /// An unrecognized subcommand was supplied.
    UnknownSubcommand { name: &'a str, suggestion: Option<&'a str> },
    /// A removed or renamed subcommand was supplied.
    RenamedCommand { old: &'a str, instead: &'a str },
    /// `--` was supplied on a command whose [`CommandSpec::accepts_passthrough`] is `false`.
    PassthroughNotAllowed { command: &'a str },
    /// A value-taking option was not followed by a value.
    MissingValue { opt: &'a str },
    /// A required option with no default was not supplied.
    MissingRequiredOpt { opt: &'a str },
    /// A required positional argument was not supplied.
    MissingRequiredPositional { name: &'a str },
    /// A single-value option (`multiple == false`) was passed more than once.
    DuplicateOpt { opt: &'a str },
    /// A boolean/counting flag was given an inline `=value`.
    UnexpectedValue { flag: &'a str },
    /// More positional arguments were passed than the specification accepts.
    UnexpectedPositional { value: &'a str },
    /// [`Matches::opt_parse`] failed to parse an option's string value into `T`.
    InvalidValue { opt: &'a str, value: &'a str },
    /// An option or positional value was not in its declared `possible_values`.
    InvalidPossibleValue { opt: &'a str, value: &'a str, allowed: &'a [PossibleValue<'a>] },
    /// The caller's allocator refused an allocation.
    Alloc(AllocFailure),
}

impl fmt::Display for CliError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CliError::UnknownFlag { flag, suggestion: Some(suggest) } => {
                write!(f, "unknown option `--{flag}`; did you mean `--{suggest}`?")
            }
            CliError::UnknownFlag { flag, suggestion: None } => {
                write!(f, "unknown option `--{flag}`")
            }
            CliError::UnknownShort { flag, suggestion: Some(suggest) } => {
                write!(f, "unknown short flag `-{flag}`; did you mean `--{suggest}`?")
            }
            CliError::UnknownShort { flag, suggestion: None } => {
                write!(f, "unknown short flag `-{flag}`")
            }
            CliError::UnknownSubcommand { name, suggestion: Some(suggest) } => {
                write!(f, "unknown command '{name}'; did you mean '{suggest}'?")
            }
            CliError::UnknownSubcommand { name, suggestion: None } => {
                write!(f, "unknown command '{name}'")
            }
            CliError::RenamedCommand { old, instead } => {
                write!(f, "no `{old}` command: {instead}")
            }
            CliError::PassthroughNotAllowed { command } => {
                write!(f, "`{command}` does not accept `--` passthrough arguments")
            }
            CliError::MissingValue { opt } => {
                write!(f, "option `--{opt}` requires a value")
            }
            CliError::MissingRequiredOpt { opt } => {
                write!(f, "missing required option `--{opt}`")
            }
            CliError::MissingRequiredPositional { name } => {
                write!(f, "missing required argument `<{name}>`")
            }
            CliError::DuplicateOpt { opt } => {
                write!(f, "option `--{opt}` may only be passed once")
            }
            CliError::UnexpectedValue { flag } => {
                write!(f, "flag `--{flag}` does not take a value")
            }
            CliError::UnexpectedPositional { value } => {
                write!(f, "unexpected argument '{value}'")
            }
            CliError::InvalidValue { opt, value } => {
                write!(f, "invalid value '{value}' for option `--{opt}`")
            }
            CliError::InvalidPossibleValue { opt, value, allowed } => {
                write!(f, "invalid value '{value}' for `{opt}` (possible values: ")?;
                let mut first = true;
                for pv in allowed {
                    if pv.hidden {
                        continue;
                    }
                    if !first {
                        f.write_str(", ")?;
                    }
                    first = false;
                    f.write_str(pv.name)?;
                }
                f.write_char(')')
            }
            CliError::Alloc(err) => write!(f, "allocation failed ({err})"),
        }
    }
}

impl core::error::Error for CliError<'_> {}

/// Outcome of [`parse_in`].
pub enum ParseOutcome<'a, A: Allocator> {
    /// Arguments parsed cleanly into [`Matches`].
    Matched(Matches<'a, A>),
    /// The caller asked for `--help` / `-h` (or `help [subcommand...]`) on `command`.
    Help { command: &'a CommandSpec<'a>, path: Vec<&'a str, A> },
    /// The caller asked for `--version` / `-V`.
    Version { name: &'a str, version: &'a str },
}

impl<A: Allocator> fmt::Debug for ParseOutcome<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParseOutcome::Matched(m) => f.debug_tuple("Matched").field(m).finish(),
            ParseOutcome::Help { command, path } => f
                .debug_struct("Help")
                .field("command", command)
                .field("path", &path.as_slice())
                .finish(),
            ParseOutcome::Version { name, version } => f
                .debug_struct("Version")
                .field("name", name)
                .field("version", version)
                .finish(),
        }
    }
}

impl<A: Allocator> PartialEq for ParseOutcome<'_, A> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (ParseOutcome::Matched(a), ParseOutcome::Matched(b)) => a == b,
            (
                ParseOutcome::Help { command: a, path: pa },
                ParseOutcome::Help { command: b, path: pb },
            ) => a == b && pa.as_slice() == pb.as_slice(),
            (
                ParseOutcome::Version { name: na, version: va },
                ParseOutcome::Version { name: nb, version: vb },
            ) => na == nb && va == vb,
            (
                ParseOutcome::Matched(_),
                ParseOutcome::Help { .. } | ParseOutcome::Version { .. },
            )
            | (
                ParseOutcome::Help { .. },
                ParseOutcome::Matched(_) | ParseOutcome::Version { .. },
            )
            | (
                ParseOutcome::Version { .. },
                ParseOutcome::Matched(_) | ParseOutcome::Help { .. },
            ) => false,
        }
    }
}

impl<A: Allocator> Eq for ParseOutcome<'_, A> {}

/// Parsed flags, options, positionals, passthrough arguments, and subcommand path returned by
/// [`parse_in`].
pub struct Matches<'a, A: Allocator> {
    command_path: Vec<&'a str, A>,
    flags: Vec<(&'a str, usize), A>,
    opts: Vec<(&'a str, &'a str), A>,
    opt_spans: Vec<(&'a str, (usize, usize)), A>,
    positionals: Vec<&'a str, A>,
    passthrough_start: usize,
    saw_double_dash: bool,
    active_spec: &'a CommandSpec<'a>,
}

impl<A: Allocator> fmt::Debug for Matches<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Matches")
            .field("command_path", &self.command_path.as_slice())
            .field("flags", &self.flags.as_slice())
            .field("opts", &self.opts.as_slice())
            .field("opt_spans", &self.opt_spans.as_slice())
            .field("positionals", &self.positionals.as_slice())
            .field("passthrough_start", &self.passthrough_start)
            .field("saw_double_dash", &self.saw_double_dash)
            .field("active_spec", &self.active_spec.name)
            .finish()
    }
}

impl<A: Allocator> PartialEq for Matches<'_, A> {
    fn eq(&self, other: &Self) -> bool {
        self.command_path.as_slice() == other.command_path.as_slice()
            && self.flags.as_slice() == other.flags.as_slice()
            && self.opts.as_slice() == other.opts.as_slice()
            && self.opt_spans.as_slice() == other.opt_spans.as_slice()
            && self.positionals.as_slice() == other.positionals.as_slice()
            && self.passthrough_start == other.passthrough_start
            && self.saw_double_dash == other.saw_double_dash
            && self.active_spec == other.active_spec
    }
}

impl<A: Allocator> Eq for Matches<'_, A> {}

impl<'a, A: Allocator> Matches<'a, A> {
    /// Full resolved command path starting from the root command (for example `["blaze", "cache", "gc"]`).
    #[inline]
    #[must_use]
    pub fn command_path(&self) -> &[&'a str] {
        self.command_path.as_slice()
    }

    /// Return `true` if flag `long` was passed at least once.
    #[inline]
    #[must_use]
    pub fn flag(&self, long: &str) -> bool {
        self.flag_count(long) > 0
    }

    /// Number of times flag `long` was passed (supports repeated flags like `-vvv`).
    #[must_use]
    pub fn flag_count(&self, long: &str) -> usize {
        for &(name, count) in self.flags.as_slice() {
            if name == long {
                return count;
            }
        }
        0
    }

    /// Return `true` if option `long` was explicitly passed on the command line (including
    /// `rest_until_flag` options passed with zero trailing tokens).
    #[must_use]
    pub fn opt_present(&self, long: &str) -> bool {
        self.opts.as_slice().iter().any(|&(name, _)| name == long)
            || self.opt_spans.as_slice().iter().any(|&(name, _)| name == long)
    }

    /// Return the `(start, end)` token index span recorded for a `rest_until_flag` option, if
    /// it was passed on the command line.
    #[must_use]
    pub fn opt_span(&self, long: &str) -> Option<(usize, usize)> {
        for &(name, span) in self.opt_spans.as_slice().iter().rev() {
            if name == long {
                return Some(span);
            }
        }
        None
    }

    /// Last matched value for option `long`, or its specification's `default` when not passed.
    #[must_use]
    pub fn opt(&self, long: &str) -> Option<&'a str> {
        self.opt_with_key(long).map(|(_, val)| val)
    }

    /// Collect all matched values for option `long` in encounter order (or `[default]` when none
    /// were supplied and the active command defines a default).
    pub fn opt_all<B: Allocator>(
        &self,
        long: &str,
        alloc: B,
    ) -> Result<Vec<&'a str, B>, AllocFailure> {
        let mut out = Vec::new_in(alloc);
        for &(name, val) in self.opts.as_slice() {
            if name == long {
                out.try_push(val).map_err(|r| r.why)?;
            }
        }
        if out.is_empty() {
            if let Some(default) = self.default_for_opt(long) {
                out.try_push(default).map_err(|r| r.why)?;
            }
        }
        Ok(out)
    }

    /// Parse the last matched (or defaulted) value for option `long` using [`FromStr`].
    pub fn opt_parse<T: FromStr>(&self, long: &str) -> Result<Option<T>, CliError<'a>> {
        let Some((key, value)) = self.opt_with_key(long) else {
            return Ok(None);
        };
        match value.parse::<T>() {
            Ok(parsed) => Ok(Some(parsed)),
            Err(_) => Err(CliError::InvalidValue { opt: key, value }),
        }
    }

    /// Return the 0-based positional argument at `index`, if present.
    #[inline]
    #[must_use]
    pub fn positional(&self, index: usize) -> Option<&'a str> {
        self.positionals.as_slice().get(index).copied()
    }

    /// All positional arguments in encounter order (including any tokens after `--` for
    /// backward compatibility with POSIX option termination).
    #[inline]
    #[must_use]
    pub fn positionals(&self) -> &[&'a str] {
        self.positionals.as_slice()
    }

    /// Positional arguments that appeared before `--` (or all positionals if `--` was not passed).
    #[inline]
    #[must_use]
    pub fn pre_passthrough_positionals(&self) -> &[&'a str] {
        self.positionals.as_slice().get(..self.passthrough_start).unwrap_or(&[])
    }

    /// Arguments that appeared after `--` (empty if `--` was not passed or nothing followed it).
    #[inline]
    #[must_use]
    pub fn passthrough(&self) -> &[&'a str] {
        self.positionals.as_slice().get(self.passthrough_start..).unwrap_or(&[])
    }

    /// Return `true` if a bare `--` separator was encountered.
    #[inline]
    #[must_use]
    pub fn saw_passthrough(&self) -> bool {
        self.saw_double_dash
    }

    /// Active leaf subcommand name, or `None` when the root command itself ran.
    #[inline]
    #[must_use]
    pub fn subcommand(&self) -> Option<&'a str> {
        if self.command_path.len() > 1 {
            self.command_path.as_slice().last().copied()
        } else {
            None
        }
    }

    /// Active [`CommandSpec`] after subcommand dispatch.
    #[inline]
    #[must_use]
    pub fn active_command(&self) -> &'a CommandSpec<'a> {
        self.active_spec
    }

    fn opt_with_key(&self, long: &str) -> Option<(&'a str, &'a str)> {
        for &(name, val) in self.opts.as_slice().iter().rev() {
            if name == long {
                return Some((name, val));
            }
        }
        for spec in self.active_spec.opts {
            if spec.long == long {
                return spec.default.map(|d| (spec.long, d));
            }
        }
        None
    }

    fn default_for_opt(&self, long: &str) -> Option<&'a str> {
        for spec in self.active_spec.opts {
            if spec.long == long {
                return spec.default;
            }
        }
        None
    }
}

/// Parse `args` (arguments after `argv[0]`) against `spec`, allocating results in `alloc`.
pub fn parse_in<'a, A: Allocator + Copy>(
    spec: &'a CommandSpec<'a>,
    args: &[&'a str],
    alloc: A,
) -> Result<ParseOutcome<'a, A>, CliError<'a>> {
    parse_in_planted(spec, args, alloc, false)
}

fn parse_in_planted<'a, A: Allocator + Copy>(
    spec: &'a CommandSpec<'a>,
    args: &[&'a str],
    alloc: A,
    plant_ignore_double_dash: bool,
) -> Result<ParseOutcome<'a, A>, CliError<'a>> {
    let mut active = spec;
    let mut command_path = Vec::new_in(alloc);
    command_path.try_push(spec.name).map_err(|r| CliError::Alloc(r.why))?;
    let mut flags: Vec<(&'a str, usize), A> = Vec::new_in(alloc);
    let mut opts: Vec<(&'a str, &'a str), A> = Vec::new_in(alloc);
    // A rest option can consume zero values. Track its occurrence separately
    // so a subcommand reusing the name still observes the same duplicate rules.
    let mut rest_seen = BTreeSet::new_in(alloc);
    let mut values_seen = BTreeSet::new_in(alloc);
    let mut opt_spans: Vec<(&'a str, (usize, usize)), A> = Vec::new_in(alloc);
    let mut positionals: Vec<&'a str, A> = Vec::new_in(alloc);

    let mut after_double_dash = false;
    let mut passthrough_start: Option<usize> = None;
    let mut idx = 0usize;

    'args: while let Some(&arg) = args.get(idx) {
        if after_double_dash {
            positionals.try_push(arg).map_err(|r| CliError::Alloc(r.why))?;
            idx += 1;
            continue;
        }

        if arg == "--" {
            if !active.accepts_passthrough {
                return Err(CliError::PassthroughNotAllowed { command: active.name });
            }
            if !plant_ignore_double_dash {
                after_double_dash = true;
                passthrough_start = Some(positionals.len());
            }
            idx += 1;
            continue;
        }

        if arg == "--help" && !has_long(active, "help") {
            return Ok(ParseOutcome::Help { command: active, path: command_path });
        }

        if arg == "--version" && !has_long(active, "version") {
            if let Some(version) = active.version {
                return Ok(ParseOutcome::Version { name: active.name, version });
            }
        }

        if let Some(rest) = arg.strip_prefix("--") {
            let (name, inline_val) = match rest.split_once('=') {
                Some((n, v)) => (n, Some(v)),
                None => (rest, None),
            };
            if let Some(flag_spec) = find_long_flag(active, name) {
                if inline_val.is_some() {
                    return Err(CliError::UnexpectedValue { flag: flag_spec.long });
                }
                bump_flag(&mut flags, flag_spec.long)?;
                idx += 1;
                continue;
            }
            if let Some(opt_spec) = find_long_opt(active, name) {
                if opt_spec.rest_until_flag {
                    let before = opts.len();
                    let first = rest_seen.try_insert(opt_spec.long).map_err(|r| CliError::Alloc(r.why))?;
                    if !opt_spec.multiple && !first {
                        return Err(CliError::DuplicateOpt { opt: opt_spec.long });
                    }
                    if let Some(v) = inline_val {
                        validate_possible_value(opt_spec.long, v, opt_spec.possible_values)?;
                        opts.try_push((opt_spec.long, v)).map_err(|r| CliError::Alloc(r.why))?;
                        opt_spans
                            .try_push((opt_spec.long, (idx, idx + 1)))
                            .map_err(|r| CliError::Alloc(r.why))?;
                        idx += 1;
                    } else {
                        let start = idx + 1;
                        let mut end = start;
                        while let Some(&tok) = args.get(end) {
                            if tok.starts_with("--") {
                                break;
                            }
                            validate_possible_value(
                                opt_spec.long,
                                tok,
                                opt_spec.possible_values,
                            )?;
                            opts.try_push((opt_spec.long, tok))
                                .map_err(|r| CliError::Alloc(r.why))?;
                            end += 1;
                        }
                        opt_spans
                            .try_push((opt_spec.long, (start, end)))
                            .map_err(|r| CliError::Alloc(r.why))?;
                        idx = end;
                    }
                    if before != opts.len() {
                        values_seen.try_insert(opt_spec.long).map_err(|r| CliError::Alloc(r.why))?;
                    }
                    continue;
                }
                let value = match inline_val {
                    Some(v) => v,
                    None => match opt_spec.default_missing_value {
                        Some(dmv) => dmv,
                        None => {
                            idx += 1;
                            match args.get(idx) {
                                Some(&v) => v,
                                None => return Err(CliError::MissingValue { opt: opt_spec.long }),
                            }
                        }
                    },
                };
                record_opt(&mut opts, &mut values_seen, opt_spec, value)?;
                idx += 1;
                continue;
            }
            let suggestion = suggest_long_option(active, name);
            return Err(CliError::UnknownFlag { flag: name, suggestion });
        }

        if let Some(rest) = arg.strip_prefix('-').filter(|s| !s.is_empty()) {
            for (byte_pos, ch) in rest.char_indices() {
                if ch == 'h' && !has_short(active, 'h') {
                    return Ok(ParseOutcome::Help { command: active, path: command_path });
                }
                if ch == 'V' && !has_short(active, 'V') {
                    if let Some(version) = active.version {
                        return Ok(ParseOutcome::Version { name: active.name, version });
                    }
                }
                if let Some(flag_spec) = find_short_flag(active, ch) {
                    bump_flag(&mut flags, flag_spec.long)?;
                    continue;
                }
                if let Some(opt_spec) = find_short_opt(active, ch) {
                    let val_start = byte_pos + ch.len_utf8();
                    let tail = rest.get(val_start..).unwrap_or("");
                    if opt_spec.rest_until_flag {
                        let before = opts.len();
                        let first = rest_seen.try_insert(opt_spec.long).map_err(|r| CliError::Alloc(r.why))?;
                        if !opt_spec.multiple && !first {
                            return Err(CliError::DuplicateOpt { opt: opt_spec.long });
                        }
                        if !tail.is_empty() {
                            validate_possible_value(
                                opt_spec.long,
                                tail,
                                opt_spec.possible_values,
                            )?;
                            opts.try_push((opt_spec.long, tail))
                                .map_err(|r| CliError::Alloc(r.why))?;
                            opt_spans
                                .try_push((opt_spec.long, (idx, idx + 1)))
                                .map_err(|r| CliError::Alloc(r.why))?;
                            idx += 1;
                        } else {
                            let start = idx + 1;
                            let mut end = start;
                            while let Some(&tok) = args.get(end) {
                                if tok.starts_with("--") {
                                    break;
                                }
                                validate_possible_value(
                                    opt_spec.long,
                                    tok,
                                    opt_spec.possible_values,
                                )?;
                                opts.try_push((opt_spec.long, tok))
                                    .map_err(|r| CliError::Alloc(r.why))?;
                                end += 1;
                            }
                            opt_spans
                                .try_push((opt_spec.long, (start, end)))
                                .map_err(|r| CliError::Alloc(r.why))?;
                            idx = end;
                        }
                        if before != opts.len() {
                            values_seen.try_insert(opt_spec.long).map_err(|r| CliError::Alloc(r.why))?;
                        }
                        continue 'args;
                    }
                    let value = if !tail.is_empty() {
                        tail
                    } else if let Some(dmv) = opt_spec.default_missing_value {
                        dmv
                    } else {
                        idx += 1;
                        match args.get(idx) {
                            Some(&v) => v,
                            None => return Err(CliError::MissingValue { opt: opt_spec.long }),
                        }
                    };
                    record_opt(&mut opts, &mut values_seen, opt_spec, value)?;
                    break;
                }
                let suggestion = suggest_short_option(active, ch);
                return Err(CliError::UnknownShort { flag: ch, suggestion });
            }
            idx += 1;
            continue;
        }

        if positionals.is_empty() {
            if !active.subcommands.is_empty() && command_path.len() <= MAX_SUBCOMMAND_DEPTH {
                if let Some(sub) = find_subcommand(active, arg) {
                    active = sub.spec;
                    command_path.try_push(sub.name).map_err(|r| CliError::Alloc(r.why))?;
                    idx += 1;
                    continue;
                }
                if let Some(ren) = find_renamed(active, arg) {
                    let instead = if !ren.message.is_empty() { ren.message } else { ren.new_cmd };
                    return Err(CliError::RenamedCommand { old: ren.old, instead });
                }
                if arg == "help" {
                    let mut target = active;
                    let mut look = idx + 1;
                    while let Some(&tok) = args.get(look) {
                        if tok.starts_with('-') || command_path.len() > MAX_SUBCOMMAND_DEPTH {
                            break;
                        }
                        if let Some(sub) = find_subcommand(target, tok) {
                            target = sub.spec;
                            command_path.try_push(sub.name).map_err(|r| CliError::Alloc(r.why))?;
                            look += 1;
                        } else if let Some(ren) = find_renamed(target, tok) {
                            let instead =
                                if !ren.message.is_empty() { ren.message } else { ren.new_cmd };
                            return Err(CliError::RenamedCommand { old: ren.old, instead });
                        } else {
                            let suggestion = suggest_subcommand(target, tok);
                            return Err(CliError::UnknownSubcommand { name: tok, suggestion });
                        }
                    }
                    return Ok(ParseOutcome::Help { command: target, path: command_path });
                }
                if active.positionals.is_empty() {
                    let suggestion = suggest_subcommand(active, arg);
                    return Err(CliError::UnknownSubcommand { name: arg, suggestion });
                }
            } else if let Some(ren) = find_renamed(active, arg) {
                let instead = if !ren.message.is_empty() { ren.message } else { ren.new_cmd };
                return Err(CliError::RenamedCommand { old: ren.old, instead });
            }
        }

        positionals.try_push(arg).map_err(|r| CliError::Alloc(r.why))?;
        idx += 1;
    }

    let final_passthrough_start = passthrough_start.unwrap_or(positionals.len());
    validate_positionals(active, positionals.as_slice(), final_passthrough_start)?;
    validate_required_opts(active, &values_seen, &rest_seen)?;

    Ok(ParseOutcome::Matched(Matches {
        command_path,
        flags,
        opts,
        opt_spans,
        positionals,
        passthrough_start: final_passthrough_start,
        saw_double_dash: after_double_dash,
        active_spec: active,
    }))
}

pub(crate) fn has_long(spec: &CommandSpec<'_>, long: &str) -> bool {
    find_long_flag(spec, long).is_some() || find_long_opt(spec, long).is_some()
}

pub(crate) fn has_short(spec: &CommandSpec<'_>, ch: char) -> bool {
    find_short_flag(spec, ch).is_some() || find_short_opt(spec, ch).is_some()
}

pub(crate) fn find_long_flag<'a>(spec: &'a CommandSpec<'a>, long: &str) -> Option<&'a FlagSpec<'a>> {
    for f in spec.flags {
        if f.long == long {
            return Some(f);
        }
    }
    None
}

pub(crate) fn find_short_flag<'a>(spec: &'a CommandSpec<'a>, ch: char) -> Option<&'a FlagSpec<'a>> {
    for f in spec.flags {
        if f.short == Some(ch) {
            return Some(f);
        }
    }
    None
}

pub(crate) fn find_long_opt<'a>(spec: &'a CommandSpec<'a>, long: &str) -> Option<&'a OptSpec<'a>> {
    for o in spec.opts {
        if o.long == long {
            return Some(o);
        }
    }
    None
}

pub(crate) fn find_short_opt<'a>(spec: &'a CommandSpec<'a>, ch: char) -> Option<&'a OptSpec<'a>> {
    for o in spec.opts {
        if o.short == Some(ch) {
            return Some(o);
        }
    }
    None
}

pub(crate) fn find_subcommand<'a>(
    spec: &'a CommandSpec<'a>,
    name: &str,
) -> Option<&'a SubcommandSpec<'a>> {
    for sub in spec.subcommands {
        if sub.name == name || sub.aliases.iter().any(|&a| a == name) {
            return Some(sub);
        }
    }
    None
}

pub(crate) fn find_renamed<'a>(spec: &'a CommandSpec<'a>, name: &str) -> Option<&'a RenamedSpec<'a>> {
    for ren in spec.renamed {
        if ren.old == name {
            return Some(ren);
        }
    }
    None
}

fn validate_possible_value<'a>(
    opt: &'a str,
    value: &'a str,
    allowed: &'a [PossibleValue<'a>],
) -> Result<(), CliError<'a>> {
    if allowed.is_empty() {
        return Ok(());
    }
    if allowed.iter().any(|pv| pv.name == value) {
        return Ok(());
    }
    Err(CliError::InvalidPossibleValue { opt, value, allowed })
}

fn bump_flag<'a, A: Allocator>(
    flags: &mut Vec<(&'a str, usize), A>,
    long: &'a str,
) -> Result<(), CliError<'a>> {
    for entry in flags.as_mut_slice() {
        if entry.0 == long {
            entry.1 = entry.1.saturating_add(1);
            return Ok(());
        }
    }
    flags.try_push((long, 1)).map_err(|r| CliError::Alloc(r.why))
}

fn record_opt<'a, A: Allocator>(
    opts: &mut Vec<(&'a str, &'a str), A>,
    values_seen: &mut BTreeSet<&'a str, A>,
    spec: &'a OptSpec<'a>,
    value: &'a str,
) -> Result<(), CliError<'a>> {
    if spec.value_delimiter.is_none() {
        validate_possible_value(spec.long, value, spec.possible_values)?;
    }
    let first = values_seen.try_insert(spec.long).map_err(|r| CliError::Alloc(r.why))?;
    if !spec.multiple && !first {
        return Err(CliError::DuplicateOpt { opt: spec.long });
    }
    if let Some(delimiter) = spec.value_delimiter {
        for part in value.split(delimiter).map(str::trim) {
            if part.is_empty() {
                return Err(CliError::InvalidValue { opt: spec.long, value: part });
            }
            validate_possible_value(spec.long, part, spec.possible_values)?;
            opts.try_push((spec.long, part)).map_err(|r| CliError::Alloc(r.why))?;
        }
    } else {
        opts.try_push((spec.long, value)).map_err(|r| CliError::Alloc(r.why))?;
    }
    Ok(())
}

fn validate_positionals<'a>(
    spec: &'a CommandSpec<'a>,
    positionals: &[&'a str],
    passthrough_start: usize,
) -> Result<(), CliError<'a>> {
    let pre = positionals.get(..passthrough_start).unwrap_or(positionals);
    let accepts_multiple = spec.positionals.iter().any(|p| p.multiple);
    if !accepts_multiple {
        if let Some(&extra) = pre.get(spec.positionals.len()) {
            return Err(CliError::UnexpectedPositional { value: extra });
        }
    }
    for (idx, pos_spec) in spec.positionals.iter().enumerate() {
        if pos_spec.required && positionals.get(idx).is_none() {
            return Err(CliError::MissingRequiredPositional { name: pos_spec.name });
        }
    }
    for (idx, &val) in pre.iter().enumerate() {
        let pos_spec = match spec.positionals.get(idx) {
            Some(p) => Some(p),
            None => spec.positionals.last().filter(|p| p.multiple),
        };
        if let Some(p) = pos_spec {
            validate_possible_value(p.name, val, p.possible_values)?;
        }
    }
    Ok(())
}

fn validate_required_opts<'a, A: Allocator>(
    spec: &'a CommandSpec<'a>,
    values_seen: &BTreeSet<&'a str, A>,
    rest_seen: &BTreeSet<&'a str, A>,
) -> Result<(), CliError<'a>> {
    for opt_spec in spec.opts {
        if opt_spec.required && opt_spec.default.is_none() {
            if !values_seen.contains(opt_spec.long) && !rest_seen.contains(opt_spec.long) {
                return Err(CliError::MissingRequiredOpt { opt: opt_spec.long });
            }
        }
    }
    Ok(())
}

/// Format a `--help` page for `spec` into `out`, with optional ANSI coloring.
pub fn format_help_into<W: fmt::Write>(
    spec: &CommandSpec<'_>,
    color: bool,
    out: &mut W,
) -> fmt::Result {
    format_help_with_path_into(spec, &[spec.name], color, out)
}

/// Format a `--help` page for `spec` using the full invoked command `path` (e.g. `&["bgit", "worktree", "add"]`).
pub fn format_help_with_path_into<W: fmt::Write>(
    spec: &CommandSpec<'_>,
    path: &[&str],
    color: bool,
    out: &mut W,
) -> fmt::Result {
    let palette = HelpPalette::new(color);

    let summary = if !spec.long_about.is_empty() { spec.long_about } else { spec.about };
    if !summary.is_empty() {
        writeln!(out, "{summary}")?;
        out.write_char('\n')?;
    }

    // Usage line.
    write!(out, "{}", palette.heading.paint("Usage:"))?;
    if path.is_empty() {
        write!(out, " {}", palette.literal.paint(spec.name))?;
    } else {
        for seg in path {
            write!(out, " {}", palette.literal.paint(*seg))?;
        }
    }
    let has_visible_subcommands = spec.subcommands.iter().any(|s| !s.hidden);
    if !spec.usage_args.is_empty() {
        write!(out, " {}", palette.placeholder.paint(spec.usage_args))?;
    } else {
        write!(out, " {}", palette.placeholder.paint("[OPTIONS]"))?;
        for pos in spec.positionals {
            out.write_char(' ')?;
            let (left, right) = if pos.required { ("<", ">") } else { ("[", "]") };
            write!(
                out,
                "{}",
                palette.placeholder.paint(Bracketed { left, mid: pos.name, right })
            )?;
            if pos.multiple {
                write!(out, "{}", palette.placeholder.paint("..."))?;
            }
        }
        if has_visible_subcommands {
            write!(out, " {}", palette.placeholder.paint("<COMMAND>"))?;
        }
    }
    out.write_char('\n')?;

    // Subcommands table.
    if has_visible_subcommands {
        out.write_char('\n')?;
        writeln!(out, "{}", palette.heading.paint("Commands:"))?;
        let mut max_w = 0usize;
        for sub in spec.subcommands {
            if !sub.hidden {
                max_w = max_w.max(sub.name.len());
            }
        }
        for sub in spec.subcommands {
            if sub.hidden {
                continue;
            }
            write!(out, "  {}", palette.literal.paint(sub.name))?;
            if !sub.about.is_empty() || !sub.aliases.is_empty() {
                write_spaces(out, max_w.saturating_sub(sub.name.len()) + 2)?;
                if !sub.about.is_empty() {
                    out.write_str(sub.about)?;
                }
                if !sub.aliases.is_empty() {
                    if !sub.about.is_empty() {
                        out.write_char(' ')?;
                    }
                    write!(out, "{}", palette.dim.paint("[aliases: "))?;
                    for (i, alias) in sub.aliases.iter().enumerate() {
                        if i > 0 {
                            write!(out, "{}", palette.dim.paint(", "))?;
                        }
                        write!(out, "{}", palette.dim.paint(*alias))?;
                    }
                    write!(out, "{}", palette.dim.paint("]"))?;
                }
            }
            out.write_char('\n')?;
        }
    }

    // Positionals table.
    if !spec.positionals.is_empty() {
        out.write_char('\n')?;
        writeln!(out, "{}", palette.heading.paint("Arguments:"))?;
        let mut max_w = 0usize;
        for pos in spec.positionals {
            max_w = max_w.max(positional_label_len(pos));
        }
        for pos in spec.positionals {
            out.write_str("  ")?;
            let (left, right) = if pos.required { ("<", ">") } else { ("[", "]") };
            write!(
                out,
                "{}",
                palette.placeholder.paint(Bracketed { left, mid: pos.name, right })
            )?;
            if pos.multiple {
                write!(out, "{}", palette.placeholder.paint("..."))?;
            }
            let has_pv = has_visible_possible_values(pos.possible_values);
            if !pos.help.is_empty() || has_pv {
                let w = positional_label_len(pos);
                write_spaces(out, max_w.saturating_sub(w) + 2)?;
                if !pos.help.is_empty() {
                    out.write_str(pos.help)?;
                }
                if has_pv {
                    if !pos.help.is_empty() {
                        out.write_char(' ')?;
                    }
                    write_possible_values_tag(out, pos.possible_values, palette.dim)?;
                }
            }
            out.write_char('\n')?;
        }
    }

    // Options table.
    let show_builtin_help = !has_long(spec, "help");
    let show_builtin_version = spec.version.is_some() && !has_long(spec, "version");
    let help_short = if has_short(spec, 'h') { None } else { Some('h') };
    let version_short = if has_short(spec, 'V') { None } else { Some('V') };

    let mut max_opt_w = 0usize;
    for f in spec.flags {
        if !f.hidden {
            max_opt_w = max_opt_w.max(option_col_len(f.long, None));
        }
    }
    for o in spec.opts {
        if !o.hidden {
            max_opt_w = max_opt_w.max(option_col_len(o.long, Some(o.value_name)));
        }
    }
    if show_builtin_help {
        max_opt_w = max_opt_w.max(option_col_len("help", None));
    }
    if show_builtin_version {
        max_opt_w = max_opt_w.max(option_col_len("version", None));
    }

    out.write_char('\n')?;
    writeln!(out, "{}", palette.heading.paint("Options:"))?;
    for f in spec.flags {
        if f.hidden {
            continue;
        }
        write_option_row(
            out,
            OptionRow {
                short: f.short,
                long: f.long,
                value_name: None,
                help: f.help,
                default: None,
                env: None,
                possible_values: &[],
                required: false,
            },
            max_opt_w,
            palette,
        )?;
    }
    for o in spec.opts {
        if o.hidden {
            continue;
        }
        write_option_row(
            out,
            OptionRow {
                short: o.short,
                long: o.long,
                value_name: Some(o.value_name),
                help: o.help,
                default: o.default,
                env: o.env,
                possible_values: o.possible_values,
                required: o.required && o.default.is_none(),
            },
            max_opt_w,
            palette,
        )?;
    }
    if show_builtin_help {
        write_option_row(
            out,
            OptionRow {
                short: help_short,
                long: "help",
                value_name: None,
                help: "Print help",
                default: None,
                env: None,
                possible_values: &[],
                required: false,
            },
            max_opt_w,
            palette,
        )?;
    }
    if show_builtin_version {
        write_option_row(
            out,
            OptionRow {
                short: version_short,
                long: "version",
                value_name: None,
                help: "Print version",
                default: None,
                env: None,
                possible_values: &[],
                required: false,
            },
            max_opt_w,
            palette,
        )?;
    }

    if !spec.examples.is_empty() {
        out.write_char('\n')?;
        writeln!(out, "{}", palette.heading.paint("Examples:"))?;
        for ex in spec.examples {
            writeln!(out, "  {ex}")?;
        }
    }

    if !spec.after_help.is_empty() {
        out.write_char('\n')?;
        out.write_str(spec.after_help)?;
        if !spec.after_help.ends_with('\n') {
            out.write_char('\n')?;
        }
    }

    Ok(())
}

/// Format a `--help` page for `spec` into a freshly allocated [`String`] in `alloc`.
pub fn format_help_in<A: Allocator + Copy>(
    spec: &CommandSpec<'_>,
    color: bool,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    format_help_with_path_in(spec, &[spec.name], color, alloc)
}

/// Format a `--help` page for `spec` with full command `path` into a freshly allocated [`String`] in `alloc`.
pub fn format_help_with_path_in<A: Allocator + Copy>(
    spec: &CommandSpec<'_>,
    path: &[&str],
    color: bool,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut buf = String::new_in(alloc);
    let mut writer = TryStringWriter { buf: &mut buf, err: None };
    if format_help_with_path_into(spec, path, color, &mut writer).is_err() {
        let len = writer.buf.len();
        return Err(writer.err.unwrap_or(AllocFailure::CapacityOverflow {
            what: "bstd::cli::format_help_in",
            len,
            additional: 1,
        }));
    }
    Ok(buf)
}

#[derive(Clone, Copy)]
struct HelpPalette {
    heading: Style,
    literal: Style,
    placeholder: Style,
    dim: Style,
}

impl HelpPalette {
    const fn new(color: bool) -> Self {
        if color {
            Self {
                heading: Style::new().bold().fg(Color::Green),
                literal: Style::new().bold().fg(Color::Cyan),
                placeholder: Style::new().fg(Color::Cyan),
                dim: Style::new().dim(),
            }
        } else {
            Self {
                heading: Style::PLAIN,
                literal: Style::PLAIN,
                placeholder: Style::PLAIN,
                dim: Style::PLAIN,
            }
        }
    }
}

#[derive(Clone, Copy)]
struct OptionRow<'a> {
    short: Option<char>,
    long: &'a str,
    value_name: Option<&'a str>,
    help: &'a str,
    default: Option<&'a str>,
    env: Option<&'a str>,
    possible_values: &'a [PossibleValue<'a>],
    required: bool,
}

struct Bracketed<'a> {
    left: &'a str,
    mid: &'a str,
    right: &'a str,
}

impl fmt::Display for Bracketed<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.left)?;
        f.write_str(self.mid)?;
        f.write_str(self.right)
    }
}

struct ShortFlag(char);

impl fmt::Display for ShortFlag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_char('-')?;
        f.write_char(self.0)
    }
}

pub(crate) fn has_visible_possible_values(values: &[PossibleValue<'_>]) -> bool {
    values.iter().any(|pv| !pv.hidden)
}

fn write_possible_values_tag<W: fmt::Write>(
    out: &mut W,
    values: &[PossibleValue<'_>],
    dim: Style,
) -> fmt::Result {
    write!(out, "{}", dim.paint("[possible values: "))?;
    let mut first = true;
    for pv in values {
        if pv.hidden {
            continue;
        }
        if !first {
            write!(out, "{}", dim.paint(", "))?;
        }
        first = false;
        write!(out, "{}", dim.paint(pv.name))?;
    }
    write!(out, "{}", dim.paint("]"))
}

const fn positional_label_len(pos: &PositionalSpec<'_>) -> usize {
    let base = pos.name.len() + 2;
    if pos.multiple { base + 3 } else { base }
}

/// Display width of the option column (excluding the 2-space left margin):
/// `"-c, "` or `"    "` (4) + `"--"` (2) + `long.len()` + optional `" <VALUE>"`.
const fn option_col_len(long: &str, value_name: Option<&str>) -> usize {
    let base = 4 + 2 + long.len();
    match value_name {
        Some(v) => (base + 3).saturating_add(v.len()),
        None => base,
    }
}

fn write_spaces<W: fmt::Write>(out: &mut W, count: usize) -> fmt::Result {
    for _ in 0..count {
        out.write_char(' ')?;
    }
    Ok(())
}

fn write_option_row<W: fmt::Write>(
    out: &mut W,
    row: OptionRow<'_>,
    max_col_w: usize,
    palette: HelpPalette,
) -> fmt::Result {
    out.write_str("  ")?;
    match row.short {
        Some(ch) => write!(out, "{}, ", palette.literal.paint(ShortFlag(ch)))?,
        None => out.write_str("    ")?,
    }
    write!(
        out,
        "{}",
        palette.literal.paint(Bracketed { left: "--", mid: row.long, right: "" })
    )?;
    if let Some(val) = row.value_name {
        write!(
            out,
            " {}",
            palette.placeholder.paint(Bracketed { left: "<", mid: val, right: ">" })
        )?;
    }
    let col_w = option_col_len(row.long, row.value_name);
    let has_pv = has_visible_possible_values(row.possible_values);
    let has_right =
        !row.help.is_empty() || row.default.is_some() || row.env.is_some() || has_pv || row.required;
    if has_right {
        write_spaces(out, max_col_w.saturating_sub(col_w).saturating_add(2))?;
        let mut wrote_any = false;
        if !row.help.is_empty() {
            out.write_str(row.help)?;
            wrote_any = true;
        }
        if has_pv {
            if wrote_any {
                out.write_char(' ')?;
            }
            write_possible_values_tag(out, row.possible_values, palette.dim)?;
            wrote_any = true;
        }
        if let Some(def) = row.default {
            if wrote_any {
                out.write_char(' ')?;
            }
            write!(
                out,
                "{}",
                palette.dim.paint(Bracketed { left: "[default: ", mid: def, right: "]" })
            )?;
            wrote_any = true;
        }
        if let Some(env_var) = row.env {
            if wrote_any {
                out.write_char(' ')?;
            }
            write!(
                out,
                "{}",
                palette.dim.paint(Bracketed { left: "[env: ", mid: env_var, right: "]" })
            )?;
            wrote_any = true;
        }
        if row.required {
            if wrote_any {
                out.write_char(' ')?;
            }
            write!(out, "{}", palette.dim.paint("[required]"))?;
        }
    }
    out.write_char('\n')
}

pub(crate) struct TryStringWriter<'a, A: Allocator> {
    pub(crate) buf: &'a mut String<A>,
    pub(crate) err: Option<AllocFailure>,
}

impl<A: Allocator> fmt::Write for TryStringWriter<'_, A> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.err.is_some() {
            return Err(fmt::Error);
        }
        if let Err(err) = self.buf.try_push_str(s) {
            self.err = Some(err);
            return Err(fmt::Error);
        }
        Ok(())
    }

    fn write_char(&mut self, ch: char) -> fmt::Result {
        if self.err.is_some() {
            return Err(fmt::Error);
        }
        if let Err(err) = self.buf.try_push(ch) {
            self.err = Some(err);
            return Err(fmt::Error);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use core::alloc::Allocator;

    use blaze_own::{Vec as OwnVec, format_in, testing::heap};
    use blaze_sim::{Broke, Config, Tape, check, control};

    use super::{
        CliError, CommandSpec, FlagSpec, OptSpec, ParseOutcome, PositionalSpec, PossibleValue,
        RenamedSpec, SubcommandSpec, format_help_in, format_help_with_path_in, parse_in,
        parse_in_planted,
    };

    const GC_SPEC: CommandSpec<'static> = CommandSpec {
        name: "gc",
        about: "Reclaim unreferenced cache records",
        flags: &[
            FlagSpec { long: "dry-run", short: Some('n'), help: "Show what would be deleted", .. },
            FlagSpec { long: "force", short: Some('f'), help: "Skip safety confirmation", .. },
        ],
        opts: &[OptSpec {
            long: "older-than",
            short: Some('t'),
            value_name: "DAYS",
            default: Some("14"),
            help: "Only collect records older than DAYS",
            ..
        }],
        ..
    };

    const CACHE_SPEC: CommandSpec<'static> = CommandSpec {
        name: "cache",
        about: "Manage the local record store",
        flags: &[FlagSpec { long: "quiet", short: Some('q'), help: "Suppress progress output", .. }],
        subcommands: &[SubcommandSpec {
            name: "gc",
            about: "Reclaim unreferenced records",
            spec: &GC_SPEC,
            ..
        }],
        ..
    };

    const ROOT_SPEC: CommandSpec<'static> = CommandSpec {
        name: "blaze",
        about: "Fast incremental Rust compiler",
        version: Some("0.2.0"),
        flags: &[
            FlagSpec { long: "verbose", short: Some('v'), help: "Increase verbosity (-vvv)", .. },
            FlagSpec { long: "all", short: Some('a'), help: "Include all targets", .. },
            FlagSpec { long: "color", short: Some('c'), help: "Enable ANSI colors", .. },
        ],
        opts: &[
            OptSpec {
                long: "output",
                short: Some('o'),
                value_name: "PATH",
                default: Some("out.bin"),
                help: "Output artifact path",
                ..
            },
            OptSpec {
                long: "jobs",
                short: Some('j'),
                value_name: "N",
                help: "Worker thread count",
                ..
            },
            OptSpec {
                long: "include",
                short: Some('I'),
                value_name: "DIR",
                multiple: true,
                help: "Additional include directory",
                ..
            },
        ],
        positionals: &[PositionalSpec {
            name: "FILES",
            multiple: true,
            help: "Input source files",
            ..
        }],
        subcommands: &[SubcommandSpec {
            name: "cache",
            about: "Inspect or prune local cache",
            spec: &CACHE_SPEC,
            ..
        }],
        ..
    };

    const STRICT_SPEC: CommandSpec<'static> = CommandSpec {
        name: "deploy",
        about: "Deploy a single artifact",
        version: Some("1.0.0"),
        flags: &[FlagSpec { long: "verbose", short: Some('v'), help: "Verbose logs", .. }],
        opts: &[OptSpec {
            long: "target",
            short: Some('t'),
            value_name: "ENV",
            required: true,
            help: "Target environment",
            ..
        }],
        positionals: &[PositionalSpec {
            name: "ARTIFACT",
            required: true,
            help: "Artifact path",
            ..
        }],
        ..
    };

    #[test]
    fn flags_short_bundles_and_counts() {
        let h = heap();
        let outcome =
            parse_in(&ROOT_SPEC, &["-vvv", "-ac", "--verbose", "main.rs"], h.alloc())
                .expect("parse");
        let ParseOutcome::Matched(m) = outcome else {
            panic!("expected Matched");
        };
        assert_eq!(m.command_path(), &["blaze"]);
        assert_eq!(m.subcommand(), None);
        assert!(m.flag("verbose"));
        assert_eq!(m.flag_count("verbose"), 4);
        assert!(m.flag("all"));
        assert!(m.flag("color"));
        assert_eq!(m.flag_count("nonexistent"), 0);
        assert_eq!(m.positional(0), Some("main.rs"));
        assert_eq!(m.positionals(), &["main.rs"]);
    }

    #[test]
    fn options_long_short_multiple_default_and_parse() {
        let h = heap();
        let outcome = parse_in(
            &ROOT_SPEC,
            &["--jobs=16", "-Isrc", "-I", "vendor", "-obuild.bin"],
            h.alloc(),
        )
        .expect("parse");
        let ParseOutcome::Matched(m) = outcome else {
            panic!("expected Matched");
        };
        assert_eq!(m.opt("output"), Some("build.bin"));
        assert_eq!(m.opt("jobs"), Some("16"));
        assert_eq!(m.opt_parse::<u32>("jobs"), Ok(Some(16)));
        assert_eq!(m.opt_parse::<u32>("missing"), Ok(None));
        let incs = m.opt_all("include", h.alloc()).expect("opt_all");
        assert_eq!(incs.as_slice(), &["src", "vendor"]);

        // Default option when omitted.
        let def = parse_in(&ROOT_SPEC, &[], h.alloc()).expect("default parse");
        let ParseOutcome::Matched(dm) = def else {
            panic!("expected Matched");
        };
        assert_eq!(dm.opt("output"), Some("out.bin"));
        assert_eq!(dm.opt("jobs"), None);

        // Invalid parse error preserves option name and value.
        let bad = parse_in(&ROOT_SPEC, &["--jobs", "abc"], h.alloc()).expect("parse");
        let ParseOutcome::Matched(bm) = bad else {
            panic!("expected Matched");
        };
        assert_eq!(
            bm.opt_parse::<usize>("jobs"),
            Err(CliError::InvalidValue { opt: "jobs", value: "abc" })
        );
    }

    #[test]
    fn double_dash_terminator_and_nested_subcommands() {
        let h = heap();
        let outcome =
            parse_in(&ROOT_SPEC, &["-v", "--", "--help", "-V", "--unknown", "cache"], h.alloc())
                .expect("parse");
        let ParseOutcome::Matched(m) = outcome else {
            panic!("expected Matched");
        };
        assert_eq!(m.flag_count("verbose"), 1);
        assert_eq!(m.subcommand(), None);
        assert_eq!(m.positionals(), &["--help", "-V", "--unknown", "cache"]);
        assert_eq!(m.pre_passthrough_positionals(), &[] as &[&str]);
        assert_eq!(m.passthrough(), &["--help", "-V", "--unknown", "cache"]);
        assert!(m.saw_passthrough());

        // Deep subcommand dispatch (iterative).
        let sub = parse_in(
            &ROOT_SPEC,
            &["-v", "cache", "-q", "gc", "-nf", "--older-than", "30"],
            h.alloc(),
        )
        .expect("subcommand parse");
        let ParseOutcome::Matched(sm) = sub else {
            panic!("expected Matched");
        };
        assert_eq!(sm.command_path(), &["blaze", "cache", "gc"]);
        assert_eq!(sm.subcommand(), Some("gc"));
        assert!(sm.flag("verbose"));
        assert!(sm.flag("quiet"));
        assert!(sm.flag("dry-run"));
        assert!(sm.flag("force"));
        assert_eq!(sm.opt_parse::<u32>("older-than"), Ok(Some(30)));

        // Help on nested subcommand returns that subcommand's spec and full path.
        let help = parse_in(&ROOT_SPEC, &["cache", "gc", "--help"], h.alloc()).expect("help");
        let ParseOutcome::Help { command, path } = help else {
            panic!("expected Help");
        };
        assert_eq!(command, &GC_SPEC);
        assert_eq!(path.as_slice(), &["blaze", "cache", "gc"]);
        let rendered = format_help_with_path_in(command, path.as_slice(), false, h.alloc()).expect("help");
        assert!(rendered.as_str().contains("Usage: blaze cache gc [OPTIONS]"));

        // Built-in `help` subcommand lookup.
        let help_sub = parse_in(&ROOT_SPEC, &["help", "cache", "gc"], h.alloc()).expect("help sub");
        let ParseOutcome::Help { command: hc, path: hp } = help_sub else {
            panic!("expected Help");
        };
        assert_eq!(hc, &GC_SPEC);
        assert_eq!(hp.as_slice(), &["blaze", "cache", "gc"]);

        // Version at root.
        let ver = parse_in(&ROOT_SPEC, &["-V"], h.alloc()).expect("version");
        assert_eq!(ver, ParseOutcome::Version { name: "blaze", version: "0.2.0" });
    }

    #[test]
    fn aliases_hidden_items_and_default_missing_value() {
        const STATUS_SPEC: CommandSpec<'static> = CommandSpec {
            name: "status",
            about: "Show working tree status",
            flags: &[
                FlagSpec { long: "short", short: Some('s'), help: "Short format", .. },
                FlagSpec { long: "from-hook", hidden: true, .. },
            ],
            opts: &[
                OptSpec {
                    long: "untracked-files",
                    short: Some('u'),
                    value_name: "MODE",
                    default_missing_value: Some("all"),
                    help: "Untracked mode",
                    ..
                },
                OptSpec {
                    long: "porcelain",
                    value_name: "VER",
                    default_missing_value: Some("v1"),
                    help: "Machine-readable output",
                    ..
                },
            ],
            positionals: &[PositionalSpec { name: "DIR", .. }],
            ..
        };
        const INTERNAL_SPEC: CommandSpec<'static> = CommandSpec { name: "__internal", .. };
        const APP: CommandSpec<'static> = CommandSpec {
            name: "bgit",
            about: "Fast VCS",
            subcommands: &[
                SubcommandSpec {
                    name: "status",
                    aliases: &["st"],
                    about: "Show status",
                    spec: &STATUS_SPEC,
                    ..
                },
                SubcommandSpec { name: "__internal", spec: &INTERNAL_SPEC, hidden: true, .. },
            ],
            ..
        };

        let h = heap();
        let ParseOutcome::Matched(m) =
            parse_in(&APP, &["st", "--porcelain", "-u", "repo", "--from-hook"], h.alloc()).expect("ok")
        else {
            panic!("expected Matched");
        };
        assert_eq!(m.command_path(), &["bgit", "status"]);
        assert_eq!(m.opt("porcelain"), Some("v1"));
        assert_eq!(m.opt("untracked-files"), Some("all"));
        assert_eq!(m.positional(0), Some("repo"));
        assert!(m.flag("from-hook"));

        let ParseOutcome::Matched(m2) =
            parse_in(&APP, &["status", "-s", "-uno", "--porcelain=v1"], h.alloc()).expect("ok")
        else {
            panic!("expected Matched");
        };
        assert!(m2.flag("short"));
        assert_eq!(m2.opt("untracked-files"), Some("no"));
        assert_eq!(m2.opt("porcelain"), Some("v1"));

        let ParseOutcome::Matched(mh) = parse_in(&APP, &["__internal"], h.alloc()).expect("hidden") else {
            panic!("expected Matched");
        };
        assert_eq!(mh.subcommand(), Some("__internal"));

        let root_help = format_help_in(&APP, false, h.alloc()).expect("help");
        assert!(root_help.as_str().contains("[aliases: st]"));
        assert!(!root_help.as_str().contains("__internal"));
        let status_help = format_help_in(&STATUS_SPEC, false, h.alloc()).expect("help");
        assert!(!status_help.as_str().contains("--from-hook"));
    }

    #[test]
    fn required_unexpected_duplicate_and_typo_suggestions() {
        let h = heap();
        assert_eq!(
            parse_in(&STRICT_SPEC, &["pkg.tar"], h.alloc()),
            Err(CliError::MissingRequiredOpt { opt: "target" })
        );
        assert_eq!(
            parse_in(&STRICT_SPEC, &["--target", "prod"], h.alloc()),
            Err(CliError::MissingRequiredPositional { name: "ARTIFACT" })
        );
        assert_eq!(
            parse_in(&STRICT_SPEC, &["--target", "prod", "a.tar", "b.tar"], h.alloc()),
            Err(CliError::UnexpectedPositional { value: "b.tar" })
        );
        assert_eq!(
            parse_in(&STRICT_SPEC, &["--target", "prod", "--target", "dev", "a.tar"], h.alloc()),
            Err(CliError::DuplicateOpt { opt: "target" })
        );
        assert_eq!(
            parse_in(&STRICT_SPEC, &["--verbose=1"], h.alloc()),
            Err(CliError::UnexpectedValue { flag: "verbose" })
        );
        assert_eq!(
            parse_in(&STRICT_SPEC, &["--target"], h.alloc()),
            Err(CliError::MissingValue { opt: "target" })
        );

        let typo = parse_in(&ROOT_SPEC, &["--verbos"], h.alloc());
        assert_eq!(
            typo,
            Err(CliError::UnknownFlag { flag: "verbos", suggestion: Some("verbose") })
        );
        let msg = format_in!(h.alloc(), "{}", typo.expect_err("err"));
        assert!(msg.as_str().contains("did you mean `--verbose`?"));

        let sub_typo = parse_in(&CACHE_SPEC, &["g"], h.alloc());
        assert_eq!(
            sub_typo,
            Err(CliError::UnknownSubcommand { name: "g", suggestion: Some("gc") })
        );
        let sub_msg = format_in!(h.alloc(), "{}", sub_typo.expect_err("err"));
        assert!(sub_msg.as_str().contains("did you mean 'gc'?"));
    }

    #[test]
    fn possible_values_rest_until_flag_renamed_and_passthrough_rules() {
        const COLORS: &[PossibleValue<'static>] = &[
            PossibleValue { name: "auto", help: "Detect TTY", .. },
            PossibleValue { name: "always", help: "Force ANSI", .. },
            PossibleValue { name: "never", help: "Disable ANSI", .. },
        ];
        const CHECK_SPEC: CommandSpec<'static> = CommandSpec {
            name: "check",
            about: "Type-check and lint",
            long_about: "Type-check and lint the workspace.",
            after_help: "Run `blaze explain <CODE>` for lint details.",
            usage_args: "[OPTIONS] [TARGET]",
            examples: &["blaze check --fix std::*", "blaze check --color always"],
            accepts_passthrough: false,
            flags: &[FlagSpec { long: "stats", help: "Print timing stats", .. }],
            opts: &[
                OptSpec {
                    long: "color",
                    value_name: "WHEN",
                    possible_values: COLORS,
                    env: Some("BLAZE_COLOR"),
                    help: "Color policy",
                    ..
                },
                OptSpec {
                    long: "fix",
                    value_name: "SELECTOR",
                    rest_until_flag: true,
                    help: "Apply lint fixes",
                    ..
                },
            ],
            positionals: &[PositionalSpec { name: "TARGET", .. }],
            ..
        };
        const APP: CommandSpec<'static> = CommandSpec {
            name: "blaze",
            about: "Blaze CLI",
            subcommands: &[SubcommandSpec { name: "check", spec: &CHECK_SPEC, .. }],
            renamed: &[RenamedSpec {
                old: "lint",
                new_cmd: "check",
                message: "use `blaze check` instead",
            }],
            ..
        };

        let h = heap();
        // Renamed subcommand error.
        assert_eq!(
            parse_in(&APP, &["lint"], h.alloc()),
            Err(CliError::RenamedCommand { old: "lint", instead: "use `blaze check` instead" })
        );

        // Passthrough refused when accepts_passthrough == false.
        assert_eq!(
            parse_in(&APP, &["check", "--", "extra"], h.alloc()),
            Err(CliError::PassthroughNotAllowed { command: "check" })
        );

        // Possible values validation.
        assert_eq!(
            parse_in(&APP, &["check", "--color", "neon"], h.alloc()),
            Err(CliError::InvalidPossibleValue { opt: "color", value: "neon", allowed: COLORS })
        );

        // rest_until_flag consumes until next `--` flag and records span.
        let ParseOutcome::Matched(m) = parse_in(
            &APP,
            &["check", "--color=always", "--fix", "lint::a", "lint::b", "--stats", "pkg"],
            h.alloc(),
        )
        .expect("parse")
        else {
            panic!("expected Matched");
        };
        assert_eq!(m.opt("color"), Some("always"));
        assert!(m.opt_present("fix"));
        assert_eq!(m.opt_span("fix"), Some((3, 5)));
        let fixes = m.opt_all("fix", h.alloc()).expect("opt_all");
        assert_eq!(fixes.as_slice(), &["lint::a", "lint::b"]);
        assert!(m.flag("stats"));
        assert_eq!(m.pre_passthrough_positionals(), &["pkg"]);

        // Bare rest_until_flag with zero values is still recorded as present with empty span.
        let ParseOutcome::Matched(m_empty) =
            parse_in(&APP, &["check", "--fix", "--stats"], h.alloc()).expect("bare fix")
        else {
            panic!("expected Matched");
        };
        assert!(m_empty.opt_present("fix"));
        assert_eq!(m_empty.opt_span("fix"), Some((2, 2)));

        // Extended help fields render cleanly.
        let help = format_help_with_path_in(&CHECK_SPEC, &["blaze", "check"], false, h.alloc())
            .expect("help");
        assert!(help.as_str().contains("Type-check and lint the workspace."));
        assert!(help.as_str().contains("Usage: blaze check [OPTIONS] [TARGET]"));
        assert!(help.as_str().contains("[possible values: auto, always, never]"));
        assert!(help.as_str().contains("[env: BLAZE_COLOR]"));
        assert!(help.as_str().contains("Examples:"));
        assert!(help.as_str().contains("blaze check --fix std::*"));
        assert!(help.as_str().contains("Run `blaze explain <CODE>` for lint details."));
    }

    #[test]
    fn help_formatting_plain_and_colored() {
        let h = heap();
        let plain = format_help_in(&ROOT_SPEC, false, h.alloc()).expect("plain help");
        assert!(!crate::ansi::has_ansi(plain.as_str()));
        assert!(plain.as_str().contains("Fast incremental Rust compiler"));
        assert!(plain.as_str().contains("Usage: blaze [OPTIONS] [FILES]... <COMMAND>"));
        assert!(plain.as_str().contains("Commands:"));
        assert!(plain.as_str().contains("cache"));
        assert!(plain.as_str().contains("Arguments:"));
        assert!(plain.as_str().contains("Options:"));
        assert!(plain.as_str().contains("-v, --verbose"));
        assert!(plain.as_str().contains("-o, --output <PATH>"));
        assert!(plain.as_str().contains("[default: out.bin]"));
        assert!(plain.as_str().contains("-h, --help"));
        assert!(plain.as_str().contains("-V, --version"));

        let colored = format_help_in(&ROOT_SPEC, true, h.alloc()).expect("colored help");
        assert!(crate::ansi::has_ansi(colored.as_str()));
        let stripped = crate::ansi::strip_in(colored.as_str(), h.alloc()).expect("strip");
        assert_eq!(stripped.as_str(), plain.as_str());
    }

    fn draw_argv<A: Allocator>(tape: &Tape, alloc: A) -> OwnVec<&'static str, A> {
        const POOL: &[&str] = &[
            "-v",
            "-vvv",
            "-ac",
            "--verbose",
            "--verbose=bad",
            "--verbos",
            "--output",
            "--output=foo.o",
            "-o",
            "-ofile.o",
            "-I",
            "-Iinc",
            "--jobs=4",
            "--unknown-flag",
            "-z",
            "-",
            "--",
            "--help",
            "-h",
            "--version",
            "-V",
            "cache",
            "gc",
            "pos1",
            "pos2",
        ];
        let count = tape.int_in(0usize..=10, "argc");
        let mut argv = OwnVec::new_in(alloc);
        for _ in 0..count {
            let pick = tape.index(POOL.len(), "arg");
            argv.push(POOL[pick]);
        }
        argv
    }

    /// The invariant: random argv never panics and every token after `--` is preserved verbatim as a positional argument.
    #[test]
    fn property_random_argv_never_panics_and_double_dash_preserves_tail() {
        let h = heap();
        check(Config::cases(256), |tape| {
            let argv = draw_argv(tape, h.alloc());
            // Arbitrary argv must never panic.
            drop(parse_in(&ROOT_SPEC, argv.as_slice(), h.alloc()));

            // Any tail after `--` on ROOT_SPEC (with no prior error/help/version) becomes positional.
            let tail_len = tape.int_in(0usize..=6, "tail_len");
            const TAIL_POOL: &[&str] =
                &["--help", "-V", "-v", "--output=x", "--unknown", "cache", "-z", "--", "file.rs"];
            let mut full = OwnVec::new_in(h.alloc());
            let mut expected = OwnVec::new_in(h.alloc());
            if tape.coin("prefix_verbose") {
                full.push("-v");
            }
            full.push("--");
            for _ in 0..tail_len {
                let item = TAIL_POOL[tape.index(TAIL_POOL.len(), "tail")];
                full.push(item);
                expected.push(item);
            }
            let outcome = parse_in(&ROOT_SPEC, full.as_slice(), h.alloc()).expect("after --");
            let ParseOutcome::Matched(m) = outcome else {
                panic!("-- must prevent help/version dispatch");
            };
            assert_eq!(m.positionals(), expected.as_slice());
            assert_eq!(m.passthrough(), expected.as_slice());
        });
    }

    #[test]
    fn the_oracle_catches_broken_double_dash_separator() {
        let h = heap();
        const TAIL_POOL: &[&str] = &["--help", "-v", "--unknown", "cache", "plain"];
        control(Config::cases(128), false, true, "", |tape, plant| {
            let tail_len = tape.int_in(1usize..=5, "tail_len");
            let mut full = OwnVec::new_in(h.alloc());
            let mut expected = OwnVec::new_in(h.alloc());
            full.push("--");
            for _ in 0..tail_len {
                let item = TAIL_POOL[tape.index(TAIL_POOL.len(), "tail")];
                full.push(item);
                expected.push(item);
            }
            let parsed = parse_in_planted(&ROOT_SPEC, full.as_slice(), h.alloc(), plant)
                .map_err(|e| Broke::Oracle(format_in!(h.alloc(), "unexpected err: {e}").as_str().into()))?;
            let ParseOutcome::Matched(m) = parsed else {
                return Err(Broke::Oracle(
                    format_in!(h.alloc(), "expected Matched after --, got {parsed:?}")
                        .as_str()
                        .into(),
                ));
            };
            if m.positionals() != expected.as_slice() {
                return Err(Broke::Oracle(
                    format_in!(
                        h.alloc(),
                        "positionals mismatch after --: expected {:?}, got {:?}",
                        expected.as_slice(),
                        m.positionals()
                    )
                    .as_str()
                    .into(),
                ));
            }
            Ok(())
        });
    }

    const UX_CHECK_SPEC: CommandSpec<'static> = CommandSpec {
        name: "check",
        about: "Check workspace",
        flags: &[
            FlagSpec { long: "verbose", help: "Verbose diagnostics", .. },
            FlagSpec { long: "allow-unsafe", help: "Allow unsafe code", .. },
        ],
        opts: &[OptSpec {
            long: "allow-extra-path",
            value_name: "PATH",
            multiple: true,
            help: "Allow an extra path",
            ..
        }],
        positionals: &[PositionalSpec { name: "DIR", .. }],
        ..
    };

    const UX_RUN_SPEC: CommandSpec<'static> = CommandSpec {
        name: "run",
        about: "Run a binary",
        flags: &[FlagSpec { long: "verbose", short: Some('v'), help: "Verbose logs", .. }],
        positionals: &[PositionalSpec { name: "DIR", .. }],
        ..
    };

    const UX_CLEAN_SPEC: CommandSpec<'static> = CommandSpec {
        name: "clean",
        about: "Clean build state",
        ..
    };

    const UX_COMPLETIONS_SPEC: CommandSpec<'static> = CommandSpec {
        name: "completions",
        about: "Generate shell completions",
        ..
    };

    const UX_APP: CommandSpec<'static> = CommandSpec {
        name: "blaze",
        about: "Fast incremental Rust compiler",
        version: Some("0.1.0"),
        subcommands: &[
            SubcommandSpec { name: "check", about: "Check workspace", spec: &UX_CHECK_SPEC, .. },
            SubcommandSpec { name: "run", about: "Run a binary", spec: &UX_RUN_SPEC, .. },
            SubcommandSpec { name: "clean", about: "Clean build state", spec: &UX_CLEAN_SPEC, .. },
            SubcommandSpec {
                name: "completions",
                about: "Generate shell completions",
                spec: &UX_COMPLETIONS_SPEC,
                ..
            },
        ],
        ..
    };

    #[test]
    fn damerau_levenshtein_matches_typos_transpositions_and_bounds() {
        use super::{MAX_SUGGEST_TOKEN_LEN, damerau_levenshtein};

        assert_eq!(damerau_levenshtein("tun", "run"), Some(1));
        assert_eq!(damerau_levenshtein("chek", "check"), Some(1));
        assert_eq!(damerau_levenshtein("clena", "clean"), Some(1));
        assert_eq!(damerau_levenshtein("biuld", "build"), Some(1));
        assert_eq!(damerau_levenshtein("RUN", "run"), Some(0));
        assert_eq!(damerau_levenshtein("cehk", "check"), Some(2));
        assert_eq!(damerau_levenshtein("alow-unsafe", "allow-unsafe"), Some(1));
        assert_eq!(damerau_levenshtein("alow-extra-path", "allow-extra-path"), Some(1));
        assert_eq!(damerau_levenshtein("verbos", "verbose"), Some(1));
        assert_eq!(damerau_levenshtein("zzzzzz", "run"), None);
        assert_eq!(damerau_levenshtein("", "run"), None);

        // Strings exceeding MAX_SUGGEST_TOKEN_LEN (63) are bounded with zero heap allocation.
        let over = "a".repeat(MAX_SUGGEST_TOKEN_LEN + 1);
        assert_eq!(damerau_levenshtein(&over, &over), None);
    }

    #[test]
    fn fuzzy_suggestions_cover_subcommands_flags_prefixes_and_gibberish() {
        let h = heap();

        // Unknown subcommands: substitution, insertion, transposition, unambiguous prefix.
        assert_eq!(
            parse_in(&UX_APP, &["tun", "--", "seize"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "tun", suggestion: Some("run") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["chek"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "chek", suggestion: Some("check") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["clena"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "clena", suggestion: Some("clean") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["comp"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "comp", suggestion: Some("completions") })
        );
        // Ambiguous prefix (`c` matches check, clean, completions) and gibberish omit suggestion.
        assert_eq!(
            parse_in(&UX_APP, &["c"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "c", suggestion: None })
        );
        assert_eq!(
            parse_in(&UX_APP, &["zzzzzz"], h.alloc()),
            Err(CliError::UnknownSubcommand { name: "zzzzzz", suggestion: None })
        );

        // Unknown flags: edit distance, unambiguous prefix, short `-v` -> `--verbose`, `--v` -> `--verbose`.
        assert_eq!(
            parse_in(&UX_APP, &["check", "--alow-unsafe"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "alow-unsafe", suggestion: Some("allow-unsafe") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["check", "--alow-extra-path=cc"], h.alloc()),
            Err(CliError::UnknownFlag {
                flag: "alow-extra-path",
                suggestion: Some("allow-extra-path"),
            })
        );
        assert_eq!(
            parse_in(&UX_APP, &["check", "--verbos"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "verbos", suggestion: Some("verbose") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["check", "--verb"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "verb", suggestion: Some("verbose") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["check", "-v"], h.alloc()),
            Err(CliError::UnknownShort { flag: 'v', suggestion: Some("verbose") })
        );
        assert_eq!(
            parse_in(&UX_APP, &["run", "--v"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "v", suggestion: Some("verbose") })
        );
        // Ambiguous `--allow` matches both `allow-unsafe` and `allow-extra-path` -> None.
        assert_eq!(
            parse_in(&UX_APP, &["check", "--allow"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "allow", suggestion: None })
        );
        assert_eq!(
            parse_in(&UX_APP, &["check", "--zzzzzz"], h.alloc()),
            Err(CliError::UnknownFlag { flag: "zzzzzz", suggestion: None })
        );
    }

    #[test]
    fn error_rendering_tty_fix_box_vs_plain_non_tty_and_no_match() {
        use super::{ErrorRenderOpts, format_error_in, suggest_command_line_into};
        use blaze_own::String as OwnString;

        let h = heap();

        // 1. `blaze tun -- seize` preserves full command line in both TTY and plain modes.
        let args = &["tun", "--", "seize"];
        let err = parse_in(&UX_APP, args, h.alloc()).expect_err("unknown subcommand");

        let mut cmd = OwnString::new_in(h.alloc());
        assert!(suggest_command_line_into(&UX_APP, args, &err, &mut cmd).expect("cmd"));
        assert_eq!(cmd.as_str(), "blaze run -- seize");
        // Test-parse the rendered suggestion right back into `parse_in` (`design-ux` rule).
        let reparsed = parse_in(&UX_APP, &["run", "--", "seize"], h.alloc());
        assert!(matches!(reparsed, Ok(ParseOutcome::Matched(_))), "{reparsed:?}");

        // Colored TTY mode: rounded emerald/teal `╭─ fix ──╮` box, no raw `bstd::cli:`, no raw backticks.
        let rich = format_error_in(&UX_APP, args, &err, ErrorRenderOpts::RICH, h.alloc()).expect("rich");
        let r = rich.as_str();
        assert!(crate::ansi::has_ansi(r), "TTY mode must emit ANSI styling:\n{r}");
        let r_plain = crate::ansi::strip_in(r, h.alloc()).expect("strip");
        let rp = r_plain.as_str();
        assert!(!rp.contains("bstd::cli:"), "must not leak internal prefix:\n{rp}");
        assert!(!rp.contains('`'), "colored TTY output must have zero literal backticks:\n{rp}");
        assert!(rp.contains("error  unknown command tun"), "\n{rp}");
        assert!(rp.contains("╭─ fix ─"), "\n{rp}");
        assert!(rp.contains("Did you mean   blaze run -- seize"), "\n{rp}");
        assert!(rp.contains("╰─"), "\n{rp}");
        assert!(rp.contains("commands: check, run, clean, completions"), "\n{rp}");
        assert!(rp.contains("run blaze --help for full usage"), "\n{rp}");
        // Every box row has identical visible width when the command fits.
        let box_lines: OwnVec<&str, _> = {
            let mut v = OwnVec::new_in(h.alloc());
            for line in rp.lines() {
                let t = line.trim_start();
                if t.starts_with('╭') || t.starts_with('│') || t.starts_with('╰') {
                    v.push(line);
                }
            }
            v
        };
        assert_eq!(box_lines.len(), 3, "expected 3 box lines:\n{rp}");
        let w0 = crate::ansi::visible_width(box_lines[0]);
        for line in box_lines.as_slice() {
            assert_eq!(crate::ansi::visible_width(line), w0, "box widths must align:\n{rp}");
        }

        // Plain non-TTY / NO_COLOR mode: zero ANSI escapes, zero box-drawing chars.
        let plain =
            format_error_in(&UX_APP, args, &err, ErrorRenderOpts::PLAIN, h.alloc()).expect("plain");
        let p = plain.as_str();
        assert!(!crate::ansi::has_ansi(p), "plain mode must emit zero ANSI:\n{p}");
        assert!(
            !p.contains('╭') && !p.contains('│') && !p.contains('╰') && !p.contains("+-"),
            "plain mode must emit zero box chrome:\n{p}"
        );
        assert!(!p.contains("bstd::cli:"), "plain mode must not leak internal prefix:\n{p}");
        assert!(p.contains("error: unknown command `tun`"), "\n{p}");
        assert!(p.contains("fix: Did you mean `blaze run -- seize`"), "\n{p}");
        assert!(p.contains("commands: check, run, clean, completions"), "\n{p}");
        assert!(p.contains("run `blaze --help` for full usage"), "\n{p}");

        // 2. Flag typo with inline value preserves `=cc` and surrounding args.
        let flag_args = &["check", "--alow-extra-path=cc", "src"];
        let flag_err = parse_in(&UX_APP, flag_args, h.alloc()).expect_err("unknown flag");
        let flag_rich =
            format_error_in(&UX_APP, flag_args, &flag_err, ErrorRenderOpts::RICH, h.alloc())
                .expect("flag rich");
        let frp = crate::ansi::strip_in(flag_rich.as_str(), h.alloc()).expect("strip");
        assert!(
            frp.as_str().contains("Did you mean   blaze check --allow-extra-path=cc src"),
            "\n{}",
            frp.as_str()
        );
        assert!(frp.as_str().contains("run blaze check --help for full usage"), "\n{}", frp.as_str());
        assert!(!frp.as_str().contains('`'), "\n{}", frp.as_str());

        // 3. Gibberish (`zzzzzz`) omits `Did you mean` and `╭─ fix` in BOTH TTY and plain modes.
        let gib_args = &["zzzzzz"];
        let gib_err = parse_in(&UX_APP, gib_args, h.alloc()).expect_err("gibberish");
        let gib_rich =
            format_error_in(&UX_APP, gib_args, &gib_err, ErrorRenderOpts::RICH, h.alloc())
                .expect("gib rich");
        let grp = crate::ansi::strip_in(gib_rich.as_str(), h.alloc()).expect("strip");
        assert!(!grp.as_str().contains("Did you mean"), "\n{}", grp.as_str());
        assert!(!grp.as_str().contains("╭─ fix"), "\n{}", grp.as_str());
        assert!(grp.as_str().contains("commands: check, run, clean, completions"), "\n{}", grp.as_str());

        let gib_plain =
            format_error_in(&UX_APP, gib_args, &gib_err, ErrorRenderOpts::PLAIN, h.alloc())
                .expect("gib plain");
        assert!(!gib_plain.as_str().contains("Did you mean"), "\n{}", gib_plain.as_str());
        assert!(!gib_plain.as_str().contains("fix:"), "\n{}", gib_plain.as_str());

        // 4. `ErrorRenderOpts::detect_with` honors pipe, NO_COLOR, CI, and TTY.
        let no_env = |_: &str| None;
        assert_eq!(ErrorRenderOpts::detect_with(&no_env, false, Some(100)), ErrorRenderOpts::PLAIN);
        let no_color = |k: &str| (k == "NO_COLOR").then_some("1");
        assert_eq!(ErrorRenderOpts::detect_with(&no_color, true, Some(100)), ErrorRenderOpts::PLAIN);
        let ci_env = |k: &str| (k == "CI").then_some("1");
        assert_eq!(ErrorRenderOpts::detect_with(&ci_env, true, Some(100)), ErrorRenderOpts::PLAIN);
        let rich_env = |k: &str| match k {
            "COLORTERM" => Some("truecolor"),
            "LANG" => Some("en_US.UTF-8"),
            _ => None,
        };
        let detected = ErrorRenderOpts::detect_with(&rich_env, true, Some(100));
        assert!(detected.color && detected.truecolor && detected.unicode && detected.box_chrome);
        assert_eq!(detected.width, 100);
    }
}
