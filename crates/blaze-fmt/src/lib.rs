//! blaze's formatter: rustfmt's `src/lib.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0),
//! with the rustc crates it loads from the sysroot replaced by [`ast`] and [`span`], which
//! rust-analyzer's parser fills with the spans rustc would give each node.
// blaze-toml and blaze-data take the allocator by name: the entries (`cli::main`,
// `cargo_fmt::main`, `command::main`) are handed one and pass it down.
#![feature(allocator_api)]
#![deny(rust_2018_idioms)]
#![warn(unreachable_pub)]
#![recursion_limit = "256"]
#![allow(clippy::match_like_matches_macro)]
// rustfmt writes its emitters' output and its messages straight to stdout and stderr.
#![allow(clippy::print_stdout, clippy::print_stderr)]
// rustfmt's code is kept as upstream writes it, so that each file reads side by side with its
// upstream; these are the lints upstream does not follow. std's `HashMap` and `HashSet` stay:
// rustfmt iterates some, and their order is part of what it prints.
#![allow(
    clippy::style,
    clippy::complexity,
    clippy::disallowed_types,
    clippy::str_to_string,
    clippy::rc_buffer
)]

use core::cell::RefCell;
use core::cmp::min;
use std::collections::HashMap;
use core::fmt;
use std::io::{self, Write};
use core::mem;
use std::panic;
use std::path::PathBuf;
use std::rc::Rc;

use blaze_own::Alloc;

use crate::span::symbol;

use crate::comment::LineClasses;
use crate::emitter::Emitter;
use crate::formatting::{FormatErrorMap, FormattingError, ReportedErrors};
use crate::modules::ModuleResolutionErrors;
use crate::parse::parser::DirectoryOwnership;
use crate::shape::Indent;
use crate::utils::indent_next_line;

pub use crate::config::{
    CliOptions, Color, Config, Edition, EmitMode, FileLines, FileName, NewlineStyle, Range,
    StyleEdition, Verbosity, Version, load_config,
};

pub use crate::format_report_formatter::{FormatReportFormatter, FormatReportFormatterBuilder};

pub use crate::rustfmt_diff::{ModifiedChunk, ModifiedLines};

#[macro_use]
mod utils;

pub mod ast;
mod ast_pretty;
mod attr;
pub mod cargo_fmt;
mod chains;
pub mod cli;
mod closures;
pub mod command;
mod comment;
pub(crate) mod config;
mod coverage;
mod emitter;
mod expand_module;
mod expr;
mod feature;
mod format_report_formatter;
pub(crate) mod formatting;
mod getopts;
pub(crate) mod header;
mod ignore_path;
mod imports;
mod iter;
mod items;
mod lists;
mod macros;
mod matches;
mod missed_spans;
pub(crate) mod modules;
mod overflow;
mod pairs;
mod parse;
mod patterns;
mod range;
mod release_channel;
mod reorder;
mod rewrite;
pub(crate) mod rustfmt_diff;
mod shape;
mod skip;
mod sort;
pub(crate) mod source_file;
pub(crate) mod source_map;
pub mod span;
mod spanned;
mod stmt;
mod string;
mod term;
mod types;
mod vertical;
pub(crate) mod visitor;
pub mod workspace;

/// The rustfmt this crate follows; a rustfmt.toml's `required_version` is checked against it.
pub(crate) const RUSTFMT_VERSION: &str = "1.11.0";

/// The various errors that can occur during formatting. Note that not all of
/// these can currently be propagated to clients.
#[derive(Debug)]
pub enum ErrorKind {
    /// Line has exceeded character limit (found, maximum).
    LineOverflow(usize, usize),
    /// Line ends in whitespace.
    TrailingWhitespace,
    /// Used deprecated skip attribute.
    DeprecatedAttr,
    /// Used a rustfmt:: attribute other than skip or skip::macros.
    BadAttr,
    /// An io error during reading or writing.
    IoError(io::Error),
    /// Error during module resolution.
    ModuleResolutionError(ModuleResolutionErrors),
    /// Parse error occurred when parsing the input.
    ParseError,
    /// The user mandated a version and the current version of Rustfmt does not
    /// satisfy that requirement.
    VersionMismatch,
    /// If we had formatted the given node, then we would have lost a comment.
    LostComment,
    /// Invalid glob pattern in `ignore` configuration option.
    InvalidGlobPattern(ignore_path::IgnoreUnsupported),
}

impl fmt::Display for ErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ErrorKind::LineOverflow(found, maximum) => write!(
                f,
                "line formatted, but exceeded maximum width \
                 (maximum: {maximum} (see `max_width` option), found: {found})"
            ),
            ErrorKind::TrailingWhitespace => f.write_str("left behind trailing whitespace"),
            ErrorKind::DeprecatedAttr => {
                f.write_str("`rustfmt_skip` is deprecated; use `rustfmt::skip`")
            }
            ErrorKind::BadAttr => f.write_str("invalid attribute"),
            ErrorKind::IoError(e) => write!(f, "io error: {e}"),
            ErrorKind::ModuleResolutionError(e) => write!(f, "{e}"),
            ErrorKind::ParseError => f.write_str("parse error"),
            ErrorKind::VersionMismatch => f.write_str("version mismatch"),
            ErrorKind::LostComment => f.write_str("not formatted because a comment would be lost"),
            ErrorKind::InvalidGlobPattern(e) => {
                write!(f, "Invalid glob pattern found in ignore list: {e}")
            }
        }
    }
}

impl core::error::Error for ErrorKind {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            ErrorKind::ModuleResolutionError(e) => Some(e),
            ErrorKind::IoError(e) => Some(e),
            ErrorKind::LineOverflow(..)
            | ErrorKind::TrailingWhitespace
            | ErrorKind::DeprecatedAttr
            | ErrorKind::BadAttr
            | ErrorKind::ParseError
            | ErrorKind::VersionMismatch
            | ErrorKind::LostComment
            | ErrorKind::InvalidGlobPattern(_) => None,
        }
    }
}

/// What `blaze fmt` over named files stops on before any is formatted: the workspace it reads
/// for each file's edition could not be read. (Over a workspace's targets, `cargo_fmt` reports
/// the [`workspace::WorkspaceError`] itself.)
#[derive(Debug)]
pub enum FmtError {
    /// The workspace of `manifest` could not be read for the edition of the files in it.
    Workspace {
        manifest: PathBuf,
        error: workspace::WorkspaceError,
    },
}

impl fmt::Display for FmtError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FmtError::Workspace { manifest, error } => write!(
                f,
                "reading the workspace of {} for the edition of the files in it: {error}",
                manifest.display()
            ),
        }
    }
}

impl core::error::Error for FmtError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            FmtError::Workspace { error, .. } => Some(error),
        }
    }
}

// `cargo_fmt` hands a `WorkspaceError` to `io::Error::other`, which takes only `Send + Sync`
// errors: this fails to compile, naming the type, if it stops being so.
const _: fn() = || {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<workspace::WorkspaceError>();
};

blaze_own::enum_from!(ErrorKind {
    ModuleResolutionError(ModuleResolutionErrors),
    IoError(io::Error),
});

impl ErrorKind {
    fn is_comment(&self) -> bool {
        matches!(self, ErrorKind::LostComment)
    }
}

/// Result of formatting a snippet of code along with ranges of lines that didn't get formatted,
/// i.e., that got returned as they were originally.
#[derive(Debug)]
struct FormattedSnippet {
    snippet: String,
    non_formatted_ranges: Vec<(usize, usize)>,
}

impl FormattedSnippet {
    /// In case the snippet needed to be wrapped in a function, this shifts down the ranges of
    /// non-formatted code.
    fn unwrap_code_block(&mut self) {
        self.non_formatted_ranges
            .iter_mut()
            .for_each(|(low, high)| {
                *low -= 1;
                *high -= 1;
            });
    }

    /// Returns `true` if the line n did not get formatted.
    fn is_line_non_formatted(&self, n: usize) -> bool {
        self.non_formatted_ranges
            .iter()
            .any(|(low, high)| *low <= n && n <= *high)
    }
}

/// Reports on any issues that occurred during a run of Rustfmt.
///
/// Can be reported to the user using the `Display` impl on [`FormatReportFormatter`].
#[derive(Clone)]
pub struct FormatReport {
    // Maps stringified file paths to their associated formatting errors.
    internal: Rc<RefCell<(FormatErrorMap, ReportedErrors)>>,
    non_formatted_ranges: Vec<(usize, usize)>,
}

impl blaze_own::Share for FormatReport {}
impl blaze_own::LocalShare for FormatReport {}

impl FormatReport {
    fn new() -> FormatReport {
        FormatReport {
            internal: Rc::new(RefCell::new((HashMap::new(), ReportedErrors::default()))),
            non_formatted_ranges: Vec::new(),
        }
    }

    fn add_non_formatted_ranges(&mut self, mut ranges: Vec<(usize, usize)>) {
        self.non_formatted_ranges.append(&mut ranges);
    }

    fn append(&self, f: FileName, mut v: Vec<FormattingError>) {
        self.track_errors(&v);
        self.internal
            .borrow_mut()
            .0
            .entry(f)
            .and_modify(|fe| fe.append(&mut v))
            .or_insert(v);
    }

    fn track_errors(&self, new_errors: &[FormattingError]) {
        let errs = &mut self.internal.borrow_mut().1;
        if !new_errors.is_empty() {
            errs.has_formatting_errors = true;
        }
        if errs.has_operational_errors && errs.has_check_errors && errs.has_unformatted_code_errors
        {
            return;
        }
        for err in new_errors {
            match err.kind {
                ErrorKind::LineOverflow(..) => {
                    errs.has_operational_errors = true;
                }
                ErrorKind::TrailingWhitespace => {
                    errs.has_operational_errors = true;
                    errs.has_unformatted_code_errors = true;
                }
                ErrorKind::LostComment => {
                    errs.has_unformatted_code_errors = true;
                }
                ErrorKind::DeprecatedAttr | ErrorKind::BadAttr | ErrorKind::VersionMismatch => {
                    errs.has_check_errors = true;
                }
                ErrorKind::IoError(_)
                | ErrorKind::ModuleResolutionError(_)
                | ErrorKind::ParseError
                | ErrorKind::InvalidGlobPattern(_) => {}
            }
        }
    }

    fn add_diff(&mut self) {
        self.internal.borrow_mut().1.has_diff = true;
    }

    fn add_macro_format_failure(&mut self) {
        self.internal.borrow_mut().1.has_macro_format_failure = true;
    }

    fn add_parsing_error(&mut self) {
        self.internal.borrow_mut().1.has_parsing_errors = true;
    }

    fn warning_count(&self) -> usize {
        self.internal
            .borrow()
            .0
            .values()
            .map(|errors| errors.len())
            .sum()
    }

    /// Whether any warnings or errors are present in the report.
    pub fn has_warnings(&self) -> bool {
        self.internal.borrow().1.has_formatting_errors
    }
}

/// Deprecated - Use FormatReportFormatter instead
// https://github.com/rust-lang/rust/issues/78625
// https://github.com/rust-lang/rust/issues/39935
impl fmt::Display for FormatReport {
    // Prints all the formatting errors.
    fn fmt(&self, fmt: &mut fmt::Formatter<'_>) -> Result<(), fmt::Error> {
        write!(fmt, "{}", FormatReportFormatterBuilder::new(self).build())?;
        Ok(())
    }
}

/// Format the given snippet. The snippet is expected to be *complete* code.
/// When we cannot parse the given snippet, this function returns `None`.
fn format_snippet(snippet: &str, config: &Config, is_macro_def: bool) -> Option<FormattedSnippet> {
    let mut config = config.clone();
    panic::catch_unwind(|| {
        let mut out: Vec<u8> = Vec::with_capacity(snippet.len() * 2);
        config.set().emit_mode(config::EmitMode::Stdout);
        config.set().verbose(Verbosity::Quiet);
        config.set().show_parse_errors(false);
        if is_macro_def {
            config.set().error_on_unformatted(true);
        }

        let (formatting_error, result) = {
            let input = Input::Text(snippet.into());
            let mut session = Session::for_snippet(config, Some(&mut out));
            let result = session.format_input_inner(input, is_macro_def);
            (
                session.errors.has_macro_format_failure
                    || session.out.as_ref().unwrap().is_empty() && !snippet.is_empty()
                    || result.is_err()
                    || (is_macro_def && session.has_unformatted_code_errors()),
                result,
            )
        };
        if formatting_error {
            None
        } else {
            String::from_utf8(out).ok().map(|snippet| FormattedSnippet {
                snippet,
                non_formatted_ranges: result.unwrap().non_formatted_ranges,
            })
        }
    })
    // Discard panics encountered while formatting the snippet
    // The ? operator is needed to remove the extra Option
    .ok()?
}

/// Format the given code block. Mainly targeted for code block in comment.
/// The code block may be incomplete (i.e., parser may be unable to parse it).
/// To avoid panic in parser, we wrap the code block with a dummy function.
/// The returned code block does **not** end with newline.
fn format_code_block(
    code_snippet: &str,
    config: &Config,
    is_macro_def: bool,
) -> Option<FormattedSnippet> {
    const FN_MAIN_PREFIX: &str = "fn main() {\n";

    fn enclose_in_main_block(s: &str, config: &Config) -> String {
        let indent = Indent::from_width(config, config.tab_spaces());
        let mut result = String::with_capacity(s.len() * 2);
        result.push_str(FN_MAIN_PREFIX);
        let mut need_indent = true;
        for (kind, line) in LineClasses::new(s) {
            if need_indent {
                result.push_str(&indent.to_string(config));
            }
            result.push_str(&line);
            result.push('\n');
            need_indent = indent_next_line(kind, &line, config);
        }
        result.push('}');
        result
    }

    // Wrap the given code block with `fn main()` if it does not have one.
    let snippet = enclose_in_main_block(code_snippet, config);
    let mut result = String::with_capacity(snippet.len());
    let mut is_first = true;

    // While formatting the code, ignore the config's newline style setting and always use "\n"
    // instead of "\r\n" for the newline characters. This is ok because the output here is
    // not directly outputted by rustfmt command, but used by the comment formatter's input.
    // We have output-file-wide "\n" ==> "\r\n" conversion process after here if it's necessary.
    let mut config_with_unix_newline = config.clone();
    config_with_unix_newline
        .set()
        .newline_style(NewlineStyle::Unix);
    let mut formatted = format_snippet(&snippet, &config_with_unix_newline, is_macro_def)?;
    // Remove wrapping main block
    formatted.unwrap_code_block();

    // Trim "fn main() {" on the first line and "}" on the last line,
    // then unindent the whole code block.
    let block_len = formatted
        .snippet
        .rfind('}')
        // trim whitespace when using `fn_single_line=true`
        // ```
        //                        | `block_len` starts at the index of `}`
        // fn main { some_func(); }
        //                      | remove whitespace to move it to the index of `;`
        // ```
        // aka, strip off any whitespace between the end of the code and the `}`
        .map(|i| {
            formatted.snippet[..i]
                .strip_suffix(char::is_whitespace)
                .map_or(i, str::len)
        })
        .unwrap_or_else(|| formatted.snippet.len());

    // It's possible that `block_len < FN_MAIN_PREFIX.len()`. This can happen if the code block was
    // formatted into the empty string, leading to the enclosing `fn main() {\n}` being formatted
    // into `fn main() {}`. In this case no unindentation is done.
    let block_start = min(FN_MAIN_PREFIX.len(), block_len);

    let mut is_indented = true;
    let indent_str = Indent::from_width(config, config.tab_spaces()).to_string(config);
    for (kind, ref line) in LineClasses::new(&formatted.snippet[block_start..block_len]) {
        if !is_first {
            result.push('\n');
        } else {
            is_first = false;
        }
        let trimmed_line = if !is_indented {
            line
        } else if line.len() > config.max_width() {
            // If there are lines that are larger than max width, we cannot tell
            // whether we have succeeded but have some comments or strings that
            // are too long, or we have failed to format code block. We will be
            // conservative and just return `None` in this case.
            return None;
        } else if line.len() > indent_str.len() {
            // Make sure that the line has leading whitespaces.
            if line.starts_with(indent_str.as_ref()) {
                let offset = if config.hard_tabs() {
                    1
                } else {
                    config.tab_spaces()
                };
                &line[offset..]
            } else {
                line
            }
        } else {
            line
        };
        result.push_str(trimmed_line);
        is_indented = indent_next_line(kind, line, config);
    }
    Some(FormattedSnippet {
        snippet: result,
        non_formatted_ranges: formatted.non_formatted_ranges,
    })
}

/// A session is a run of rustfmt across a single or multiple inputs.
pub struct Session<'b, T: Write> {
    pub config: Config,
    pub out: Option<&'b mut T>,
    pub(crate) errors: ReportedErrors,
    minimal_config_target: Option<PathBuf>,
    emitter: Emitter<'b>,
    header_error: Option<io::Error>,
}

impl<'b, T: Write + 'b> Session<'b, T> {
    /// A session over `config`'s emit mode; the JSON emitter writes its footer in `alloc`.
    pub fn new(config: Config, out: Option<&'b mut T>, alloc: Alloc<'b>) -> Session<'b, T> {
        let emitter = Emitter::new(&config, alloc);
        Session::with_emitter(config, out, emitter)
    }

    /// The session `format_snippet` formats a snippet in: its config's emit mode is `Stdout`
    /// (which `Emitter::new` maps to the stdout emitter), so it needs no allocator.
    fn for_snippet(config: Config, out: Option<&'b mut T>) -> Session<'b, T> {
        let emitter = Emitter::Stdout(config.verbose());
        Session::with_emitter(config, out, emitter)
    }

    fn with_emitter(
        config: Config,
        mut out: Option<&'b mut T>,
        emitter: Emitter<'b>,
    ) -> Session<'b, T> {
        // Keep the public constructor infallible. Every format reports a failed
        // header before any body, and finish returns the original error.
        let header_error = out.as_mut().and_then(|out| emitter.emit_header(out).err());
        if header_error.is_some() {
            out = None;
        }

        Session {
            config,
            out,
            emitter,
            header_error,
            errors: ReportedErrors::default(),
            minimal_config_target: None,
        }
    }

    /// The main entry point for Rustfmt. Formats the given input according to the
    /// session's config, after checking its `required_version` (read in `alloc`).
    pub fn format(&mut self, input: Input, alloc: Alloc<'_>) -> Result<FormatReport, ErrorKind> {
        if let Some(error) = &self.header_error {
            self.errors.has_operational_errors = true;
            return Err(io::Error::new(error.kind(), error.to_string()).into());
        }
        if !self.config.version_meets_requirement(alloc) {
            return Err(ErrorKind::VersionMismatch);
        }
        self.format_input_inner(input, false)
    }

    /// Complete framed output, including JSON serialization, before reporting success.
    pub fn finish(mut self) -> io::Result<()> {
        self.finish_output()
    }

    fn finish_output(&mut self) -> io::Result<()> {
        if let Some(error) = self.header_error.take() {
            return Err(error);
        }
        if let Some(out) = self.out.take() {
            self.emitter.emit_footer(out)?;
        }
        Ok(())
    }

    pub fn override_config<F, U>(&mut self, mut config: Config, f: F) -> U
    where
        F: FnOnce(&mut Session<'b, T>) -> U,
    {
        mem::swap(&mut config, &mut self.config);
        let result = f(self);
        mem::swap(&mut config, &mut self.config);
        result
    }

    pub fn add_operational_error(&mut self) {
        self.errors.has_operational_errors = true;
    }

    pub fn has_operational_errors(&self) -> bool {
        self.errors.has_operational_errors
    }

    pub fn has_parsing_errors(&self) -> bool {
        self.errors.has_parsing_errors
    }

    pub fn has_formatting_errors(&self) -> bool {
        self.errors.has_formatting_errors
    }

    pub fn has_check_errors(&self) -> bool {
        self.errors.has_check_errors
    }

    pub fn has_diff(&self) -> bool {
        self.errors.has_diff
    }

    pub fn has_unformatted_code_errors(&self) -> bool {
        self.errors.has_unformatted_code_errors
    }

    pub fn has_no_errors(&self) -> bool {
        !(self.has_operational_errors()
            || self.has_parsing_errors()
            || self.has_formatting_errors()
            || self.has_check_errors()
            || self.has_diff()
            || self.has_unformatted_code_errors()
            || self.errors.has_macro_format_failure)
    }
}

impl<'b, T: Write + 'b> Drop for Session<'b, T> {
    fn drop(&mut self) {
        // Legacy callers may rely on automatic finalization. Never retry a
        // partially written footer after an explicit finish.
        if self.header_error.is_some() && self.has_operational_errors() {
            return; // format already reported the header failure
        }
        if let Err(error) = self.finish_output() {
            let _ = writeln!(io::stderr(), "Error finishing formatter output: {error}");
        }
    }
}

#[derive(Debug)]
pub enum Input {
    File(PathBuf),
    Text(String),
}

impl Input {
    fn file_name(&self) -> FileName {
        match *self {
            Input::File(ref file) => FileName::Real(file.clone()),
            Input::Text(..) => FileName::Stdin,
        }
    }

    fn to_directory_ownership(&self) -> Option<DirectoryOwnership> {
        match self {
            Input::File(file) => {
                // If there exists a directory with the same name as an input,
                // then the input should be parsed as a sub module.
                let file_stem = file.file_stem()?;
                if file.parent()?.to_path_buf().join(file_stem).is_dir() {
                    Some(DirectoryOwnership::Owned {
                        relative: file_stem.to_str().map(symbol::Ident::from_str),
                    })
                } else {
                    None
                }
            }
            Input::Text(_) => None,
        }
    }
}
