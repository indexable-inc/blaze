//! Typed errors carrying source spans and optional help notes (rule 19).

use core::fmt;

use blaze_own::Alloc;
use blaze_own::cap::String;

use crate::Scoped;
use crate::span::{Span, line_col};

// Diagnostics can quote entire input tokens, including a rejected script.
const MAX_DIAGNOSTIC_BYTES: usize = 4096;

// Error text, source excerpts and help can all contain terminal commands.
// Count the same escaped characters when placing the underline.
struct Escaped<'s>(&'s str);

impl Escaped<'_> {
    fn width(&self) -> usize {
        self.0.chars().map(|ch| if ch.is_control() { ch.escape_debug().count() } else { 1 }).sum()
    }
}

impl fmt::Display for Escaped<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use core::fmt::Write as _;
        for ch in self.0.chars() {
            if ch.is_control() {
                write!(f, "{}", ch.escape_debug())?;
            } else {
                f.write_char(ch)?;
            }
        }
        Ok(())
    }
}

struct Diagnostic<'s, 'a>(&'s mut Scoped<'a, String>);

impl fmt::Write for Diagnostic<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if text.len() > MAX_DIAGNOSTIC_BYTES.saturating_sub(self.0.as_str().len()) {
            return Err(fmt::Error);
        }
        fmt::Write::write_str(self.0, text)
    }
}

/// Category of a shell error, used for structured rendering and `try { } catch {|e| }`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ErrorKind {
    Lex,
    Parse,
    Type,
    Undefined,
    Immutable,
    Arity,
    DivisionByZero,
    Overflow,
    IndexOutOfBounds,
    MissingColumn,
    Format,
    Io,
    External,
    RustCell,
    Budget,
    User,
}

impl ErrorKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            ErrorKind::Lex => "lex",
            ErrorKind::Parse => "parse",
            ErrorKind::Type => "type",
            ErrorKind::Undefined => "undefined",
            ErrorKind::Immutable => "immutable",
            ErrorKind::Arity => "arity",
            ErrorKind::DivisionByZero => "division_by_zero",
            ErrorKind::Overflow => "overflow",
            ErrorKind::IndexOutOfBounds => "index_out_of_bounds",
            ErrorKind::MissingColumn => "missing_column",
            ErrorKind::Format => "format",
            ErrorKind::Io => "io",
            ErrorKind::External => "external",
            ErrorKind::RustCell => "rust_cell",
            ErrorKind::Budget => "budget",
            ErrorKind::User => "user",
        }
    }
}

/// A rich diagnostic error produced by lexing, parsing, or evaluating a shell command.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShellError<'a> {
    pub kind: ErrorKind,
    pub message: Scoped<'a, String>,
    pub span: Span,
    pub help: Option<Scoped<'a, String>>,
}

impl<'a> ShellError<'a> {
    pub fn new(kind: ErrorKind, span: Span, message: &str, alloc: Alloc<'a>) -> ShellError<'a> {
        let message = if message.len() > MAX_DIAGNOSTIC_BYTES {
            "shell diagnostic exceeds display limit"
        } else {
            message
        };
        ShellError {
            kind,
            message: Scoped::new(with alloc = alloc { String::from_str(message) }, alloc),
            span,
            help: None,
        }
    }

    pub(crate) fn formatted(
        kind: ErrorKind,
        span: Span,
        args: fmt::Arguments<'_>,
        alloc: Alloc<'a>,
    ) -> Self {
        let mut message = Scoped::new(String::new(), alloc);
        if fmt::write(&mut Diagnostic(&mut message), args).is_err() {
            return Self::new(kind, span, "shell diagnostic could not be displayed within its limit", alloc);
        }
        Self { kind, message, span, help: None }
    }

    pub fn with_help(mut self, help: &str, alloc: Alloc<'a>) -> ShellError<'a> {
        let help = if help.len() > MAX_DIAGNOSTIC_BYTES { "help exceeds display limit" } else { help };
        self.help = Some(Scoped::new(with alloc = alloc { String::from_str(help) }, alloc));
        self
    }

    /// Format a single-line summary plus source underline into `out` for plain-text consumers.
    pub fn format_with_source(&self, src: &str, out: &mut impl fmt::Write) -> fmt::Result {
        writeln!(out, "{self}")?;
        if src.len() > crate::MAX_BYTES {
            writeln!(out, "  --> byte {} (source too large to display)", self.span.start)?;
        } else if !src.is_empty() {
            let lc = line_col(src, self.span.start);
            // Keep the location in the original source, but underline only the visible window.
            let mut at = usize::try_from(self.span.start).unwrap_or(src.len()).min(src.len());
            while !src.is_char_boundary(at) {
                at -= 1;
            }
            let mut start = at.saturating_sub(128).max(lc.line_start);
            while !src.is_char_boundary(start) {
                start += 1;
            }
            let mut end = at.saturating_add(256).min(lc.line_end);
            while !src.is_char_boundary(end) {
                end -= 1;
            }
            let prefix = if start > lc.line_start { "..." } else { "" };
            let suffix = if end < lc.line_end { "..." } else { "" };
            let line_text = Escaped(src.get(start..end).ok_or(fmt::Error)?);
            writeln!(out, "  --> line {}:{}", lc.line, lc.col)?;
            writeln!(out, "   |")?;
            writeln!(out, "{:>2} | {prefix}{line_text}{suffix}", lc.line)?;
            write!(out, "   | ")?;
            let col0 = prefix.len() + Escaped(src.get(start..at).ok_or(fmt::Error)?).width();
            for _ in 0..col0 {
                out.write_char(' ')?;
            }
            let caret_len = Escaped(self.span.slice(src.get(..end).ok_or(fmt::Error)?)).width().max(1);
            for _ in 0..caret_len {
                out.write_char('^')?;
            }
            writeln!(out)?;
        }
        if let Some(help) = &self.help {
            writeln!(out, "   = help: {}", Escaped(help.as_str()))?;
        }
        Ok(())
    }
}

impl fmt::Display for ShellError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "error[{}]: {}", self.kind.as_str(), Escaped(self.message.as_str()))
    }
}
