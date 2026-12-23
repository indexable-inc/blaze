//! Positional formatting. `{}` selects Display, `{:?}` selects Debug, and
//! `{{` and `}}` quote literal braces. Runtime templates are checked in full
//! before writing. A const [`FmtSpec`] carries that check across calls.
//!
//! ```
//! use blaze_runtime::fmt::{FmtError, FmtSpec, dbg, format_to};
//!
//! const SPEC: FmtSpec<2> = FmtSpec::new("{} = {:?}");
//! fn report(out: &mut dyn core::fmt::Write) -> Result<(), FmtError> {
//!     format_to(out, SPEC, ("sample", dbg([1, 2])))
//! }
//! ```

use core::fmt::{self, Debug, Display, Write};

use blaze_own::{AllocFailure, LinearGuard};

use blaze_own::cap;
use crate::{cx::Cx, mem::Alloc, out::{Out, OutError}};

/// Syntax errors point to the first offending brace in UTF-8 bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FmtSpecError {
    UnmatchedOpenBrace { byte_offset: usize },
    UnmatchedCloseBrace { byte_offset: usize },
    UnsupportedSpecifier { byte_offset: usize },
    /// The arguments require `expected` slots and the template contains `found`.
    ArityMismatch { expected: usize, found: usize },
}

impl Display for FmtSpecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (message, offset) = match self {
            Self::UnmatchedOpenBrace { byte_offset } => ("unmatched opening brace", byte_offset),
            Self::UnmatchedCloseBrace { byte_offset } => ("unmatched closing brace", byte_offset),
            Self::UnsupportedSpecifier { byte_offset } => ("unsupported format specifier", byte_offset),
            Self::ArityMismatch { expected, found } => {
                f.write_str("expected ")?;
                Display::fmt(expected, f)?;
                f.write_str(" placeholders, found ")?;
                return Display::fmt(found, f);
            }
        };
        f.write_str(message)?;
        f.write_str(" at byte ")?;
        Display::fmt(offset, f)
    }
}

impl core::error::Error for FmtSpecError {}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PlaceholderKind {
    Display,
    Debug,
}

enum Token {
    Text(usize, usize),
    Arg(PlaceholderKind),
    End,
}

struct Scanner<'a> {
    rest: &'a [u8],
    len: usize,
}

impl<'a> Scanner<'a> {
    const fn new(template: &'a str) -> Self {
        Self { rest: template.as_bytes(), len: template.len() }
    }

    // Each text run ends at an ASCII brace or EOF, hence on a UTF-8 boundary.
    // Escapes consume two ASCII bytes and emit just the first.
    const fn next(&mut self) -> Result<Token, FmtSpecError> {
        let byte_offset = self.len - self.rest.len();
        match self.rest {
            [] => Ok(Token::End),
            [b'{', b'{', tail @ ..] | [b'}', b'}', tail @ ..] => {
                self.rest = tail;
                Ok(Token::Text(byte_offset, byte_offset + 1))
            }
            [b'{', b'}', tail @ ..] => {
                self.rest = tail;
                Ok(Token::Arg(PlaceholderKind::Display))
            }
            [b'{', b':', b'?', b'}', tail @ ..] => {
                self.rest = tail;
                Ok(Token::Arg(PlaceholderKind::Debug))
            }
            [b'{', tail @ ..] => {
                let mut check = tail;
                while let [byte, more @ ..] = check {
                    if *byte == b'}' {
                        return Err(FmtSpecError::UnsupportedSpecifier { byte_offset });
                    }
                    check = more;
                }
                Err(FmtSpecError::UnmatchedOpenBrace { byte_offset })
            }
            [b'}', ..] => Err(FmtSpecError::UnmatchedCloseBrace { byte_offset }),
            [_, tail @ ..] => {
                self.rest = tail;
                while let [byte, more @ ..] = self.rest {
                    if *byte == b'{' || *byte == b'}' {
                        break;
                    }
                    self.rest = more;
                }
                Ok(Token::Text(byte_offset, self.len - self.rest.len()))
            }
        }
    }
}

/// Check syntax before comparing the number of placeholders to `arity`.
#[blaze::pure]
pub const fn validate_fmt(fmt: &str, arity: usize) -> Result<(), FmtSpecError> {
    let mut scanner = Scanner::new(fmt);
    let mut found = 0;
    loop {
        match scanner.next() {
            Ok(Token::Text(..)) => {}
            Ok(Token::Arg(_)) => found += 1,
            Ok(Token::End) => break,
            Err(error) => return Err(error),
        }
    }
    if found == arity {
        Ok(())
    } else {
        Err(FmtSpecError::ArityMismatch { expected: arity, found })
    }
}

/// A checked template with exactly `ARITY` positional placeholders.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FmtSpec<const ARITY: usize> {
    template: &'static str,
}

impl<const ARITY: usize> FmtSpec<ARITY> {
    pub const fn try_new(template: &'static str) -> Result<Self, FmtSpecError> {
        match validate_fmt(template, ARITY) {
            Ok(()) => Ok(Self { template }),
            Err(error) => Err(error),
        }
    }

    /// For const declarations. Panics on invalid syntax or arity.
    #[track_caller]
    pub const fn new(template: &'static str) -> Self {
        match Self::try_new(template) {
            Ok(spec) => spec,
            Err(_) => panic!("invalid FmtSpec syntax or placeholder count"),
        }
    }

    pub const fn as_str(self) -> &'static str {
        self.template
    }

    pub const fn arity(self) -> usize {
        ARITY
    }
}

/// Format a single positional argument into the caller's sink.
pub trait FmtArg {
    fn fmt_placeholder(&self, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result;
}

impl<T: Display + Debug + ?Sized> FmtArg for T {
    fn fmt_placeholder(&self, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result {
        match kind {
            PlaceholderKind::Display => fmt::write(out, format_args!("{self}")),
            PlaceholderKind::Debug => fmt::write(out, format_args!("{self:?}")),
        }
    }
}

/// Use the wrapped value's Debug implementation for both placeholder kinds.
pub struct DebugVal<T>(pub T);

impl<T: Debug> Display for DebugVal<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Debug::fmt(&self.0, f)
    }
}

impl<T: Debug> Debug for DebugVal<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Debug::fmt(&self.0, f)
    }
}

pub fn dbg<T: Debug>(value: T) -> DebugVal<T> {
    DebugVal(value)
}

/// Arguments in placeholder order. An out-of-range index must return `fmt::Error`.
pub trait FmtArgs {
    const ARITY: usize;
    fn fmt_arg(&self, index: usize, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result;
}

/// Static witness that [`FmtArgs::ARITY`] equals `ARITY`.
/// With tuple reflection, `blaze_comptime`'s `inline for f in fields_of::<Args>()`
/// replaces the per-arity dispatch below.
pub trait FmtArity<const ARITY: usize>: FmtArgs {}

impl FmtArgs for () {
    const ARITY: usize = 0;

    fn fmt_arg(&self, _: usize, _: PlaceholderKind, _: &mut dyn Write) -> fmt::Result {
        Err(fmt::Error)
    }
}

impl FmtArity<0> for () {}

impl<A: FmtArg> FmtArgs for (A,) {
    const ARITY: usize = 1;

    fn fmt_arg(&self, index: usize, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result {
        match index {
            0 => self.0.fmt_placeholder(kind, out),
            _ => Err(fmt::Error),
        }
    }
}

impl<A: FmtArg> FmtArity<1> for (A,) {}

impl<A: FmtArg, B: FmtArg> FmtArgs for (A, B) {
    const ARITY: usize = 2;

    fn fmt_arg(&self, index: usize, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result {
        match index {
            0 => self.0.fmt_placeholder(kind, out),
            1 => self.1.fmt_placeholder(kind, out),
            _ => Err(fmt::Error),
        }
    }
}

impl<A: FmtArg, B: FmtArg> FmtArity<2> for (A, B) {}

impl<A: FmtArg, B: FmtArg, C: FmtArg> FmtArgs for (A, B, C) {
    const ARITY: usize = 3;

    fn fmt_arg(&self, index: usize, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result {
        match index {
            0 => self.0.fmt_placeholder(kind, out),
            1 => self.1.fmt_placeholder(kind, out),
            2 => self.2.fmt_placeholder(kind, out),
            _ => Err(fmt::Error),
        }
    }
}

impl<A: FmtArg, B: FmtArg, C: FmtArg> FmtArity<3> for (A, B, C) {}

impl<A: FmtArg, B: FmtArg, C: FmtArg, D: FmtArg> FmtArgs for (A, B, C, D) {
    const ARITY: usize = 4;

    fn fmt_arg(&self, index: usize, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result {
        match index {
            0 => self.0.fmt_placeholder(kind, out),
            1 => self.1.fmt_placeholder(kind, out),
            2 => self.2.fmt_placeholder(kind, out),
            3 => self.3.fmt_placeholder(kind, out),
            _ => Err(fmt::Error),
        }
    }
}

impl<A: FmtArg, B: FmtArg, C: FmtArg, D: FmtArg> FmtArity<4> for (A, B, C, D) {}

impl<A: FmtArg, B: FmtArg, C: FmtArg, D: FmtArg, E: FmtArg> FmtArgs for (A, B, C, D, E) {
    const ARITY: usize = 5;

    fn fmt_arg(&self, index: usize, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result {
        match index {
            0 => self.0.fmt_placeholder(kind, out),
            1 => self.1.fmt_placeholder(kind, out),
            2 => self.2.fmt_placeholder(kind, out),
            3 => self.3.fmt_placeholder(kind, out),
            4 => self.4.fmt_placeholder(kind, out),
            _ => Err(fmt::Error),
        }
    }
}

impl<A: FmtArg, B: FmtArg, C: FmtArg, D: FmtArg, E: FmtArg> FmtArity<5> for (A, B, C, D, E) {}

impl<A: FmtArg, B: FmtArg, C: FmtArg, D: FmtArg, E: FmtArg, F: FmtArg> FmtArgs for (A, B, C, D, E, F) {
    const ARITY: usize = 6;

    fn fmt_arg(&self, index: usize, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result {
        match index {
            0 => self.0.fmt_placeholder(kind, out),
            1 => self.1.fmt_placeholder(kind, out),
            2 => self.2.fmt_placeholder(kind, out),
            3 => self.3.fmt_placeholder(kind, out),
            4 => self.4.fmt_placeholder(kind, out),
            5 => self.5.fmt_placeholder(kind, out),
            _ => Err(fmt::Error),
        }
    }
}

impl<A: FmtArg, B: FmtArg, C: FmtArg, D: FmtArg, E: FmtArg, F: FmtArg> FmtArity<6> for (A, B, C, D, E, F) {}

impl<A: FmtArg, B: FmtArg, C: FmtArg, D: FmtArg, E: FmtArg, F: FmtArg, G: FmtArg> FmtArgs for (A, B, C, D, E, F, G) {
    const ARITY: usize = 7;

    fn fmt_arg(&self, index: usize, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result {
        match index {
            0 => self.0.fmt_placeholder(kind, out),
            1 => self.1.fmt_placeholder(kind, out),
            2 => self.2.fmt_placeholder(kind, out),
            3 => self.3.fmt_placeholder(kind, out),
            4 => self.4.fmt_placeholder(kind, out),
            5 => self.5.fmt_placeholder(kind, out),
            6 => self.6.fmt_placeholder(kind, out),
            _ => Err(fmt::Error),
        }
    }
}

impl<A: FmtArg, B: FmtArg, C: FmtArg, D: FmtArg, E: FmtArg, F: FmtArg, G: FmtArg> FmtArity<7> for (A, B, C, D, E, F, G) {}

impl<A: FmtArg, B: FmtArg, C: FmtArg, D: FmtArg, E: FmtArg, F: FmtArg, G: FmtArg, H: FmtArg> FmtArgs for (A, B, C, D, E, F, G, H) {
    const ARITY: usize = 8;

    fn fmt_arg(&self, index: usize, kind: PlaceholderKind, out: &mut dyn Write) -> fmt::Result {
        match index {
            0 => self.0.fmt_placeholder(kind, out),
            1 => self.1.fmt_placeholder(kind, out),
            2 => self.2.fmt_placeholder(kind, out),
            3 => self.3.fmt_placeholder(kind, out),
            4 => self.4.fmt_placeholder(kind, out),
            5 => self.5.fmt_placeholder(kind, out),
            6 => self.6.fmt_placeholder(kind, out),
            7 => self.7.fmt_placeholder(kind, out),
            _ => Err(fmt::Error),
        }
    }
}

impl<A: FmtArg, B: FmtArg, C: FmtArg, D: FmtArg, E: FmtArg, F: FmtArg, G: FmtArg, H: FmtArg> FmtArity<8> for (A, B, C, D, E, F, G, H) {}

/// Return a template whose syntax and placeholder count match the arguments.
pub trait FmtInput<A: FmtArgs> {
    fn validate_for_args(&self) -> Result<&str, FmtSpecError>;
}

impl<const N: usize, A: FmtArity<N>> FmtInput<A> for FmtSpec<N> {
    fn validate_for_args(&self) -> Result<&str, FmtSpecError> {
        Ok(self.template)
    }
}

impl<const N: usize, A: FmtArity<N>> FmtInput<A> for &FmtSpec<N> {
    fn validate_for_args(&self) -> Result<&str, FmtSpecError> {
        Ok(self.template)
    }
}

impl<A: FmtArgs> FmtInput<A> for &str {
    fn validate_for_args(&self) -> Result<&str, FmtSpecError> {
        validate_fmt(self, A::ARITY)?;
        Ok(*self)
    }
}

/// Stream a template already validated by [`FmtInput`].
pub(crate) fn render<A: FmtArgs>(out: &mut dyn Write, template: &str, args: &A) -> fmt::Result {
    let mut scanner = Scanner::new(template);
    let mut index = 0;
    loop {
        match scanner.next() {
            Ok(Token::Text(start, end)) => out.write_str(template.get(start..end).ok_or(fmt::Error)?)?,
            Ok(Token::Arg(kind)) => {
                args.fmt_arg(index, kind, out)?;
                index += 1;
            }
            Ok(Token::End) => return Ok(()),
            Err(_) => return Err(fmt::Error),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FmtError {
    Spec(FmtSpecError),
    Write,
    Alloc(AllocFailure),
}

impl From<FmtSpecError> for FmtError {
    fn from(error: FmtSpecError) -> Self {
        Self::Spec(error)
    }
}

impl From<AllocFailure> for FmtError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

impl Display for FmtError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Spec(error) => Display::fmt(error, f),
            Self::Write => f.write_str("formatting failed while writing output"),
            Self::Alloc(error) => Display::fmt(error, f),
        }
    }
}

impl core::error::Error for FmtError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Spec(error) => Some(error),
            Self::Write => None,
            Self::Alloc(error) => Some(error),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PrintError {
    Spec(FmtSpecError),
    Out(OutError),
    Write,
}

impl From<FmtSpecError> for PrintError {
    fn from(error: FmtSpecError) -> Self {
        Self::Spec(error)
    }
}

impl From<OutError> for PrintError {
    fn from(error: OutError) -> Self {
        Self::Out(error)
    }
}

impl Display for PrintError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Spec(error) => Display::fmt(error, f),
            Self::Out(error) => Display::fmt(error, f),
            Self::Write => f.write_str("formatting failed while printing"),
        }
    }
}

impl core::error::Error for PrintError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Spec(error) => Some(error),
            Self::Out(error) => Some(error),
            Self::Write => None,
        }
    }
}

/// A sink for complete UTF-8 chunks.
pub trait ByteSink {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), fmt::Error>;
}

impl ByteSink for blaze_own::ScratchBuf<'_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> fmt::Result {
        self.try_extend_from_slice(bytes).map_err(|_| fmt::Error)
    }
}

/// Adapt a [`blaze_text::Put`] sink. Check any deferred failure on the sink itself.
pub struct PutSink<'a, P: blaze_text::Put + ?Sized>(pub &'a mut P);

impl<P: blaze_text::Put + ?Sized> ByteSink for PutSink<'_, P> {
    fn write_bytes(&mut self, bytes: &[u8]) -> fmt::Result {
        self.0.put_str(core::str::from_utf8(bytes).map_err(|_| fmt::Error)?);
        Ok(())
    }
}

struct ByteWriter<'a, W: ByteSink + ?Sized>(&'a mut W);

impl<W: ByteSink + ?Sized> Write for ByteWriter<'_, W> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.write_bytes(text.as_bytes())
    }
}

/// Write directly to a text sink without allocating an intermediate buffer.
pub fn format_to<W: Write + ?Sized, A: FmtArgs, F: FmtInput<A>>(
    mut sink: &mut W,
    fmt: F,
    args: A,
) -> Result<(), FmtError> {
    let template = fmt.validate_for_args()?;
    render(&mut sink, template, &args).map_err(|_| FmtError::Write)
}

/// Write directly to a byte sink without allocating an intermediate buffer.
pub fn format_to_bytes<W: ByteSink + ?Sized, A: FmtArgs, F: FmtInput<A>>(
    sink: &mut W,
    fmt: F,
    args: A,
) -> Result<(), FmtError> {
    format_to(&mut ByteWriter(sink), fmt, args)
}

struct CapStringWriter<'a, 'alloc> {
    buf: &'a mut cap::String,
    alloc: Alloc<'alloc>,
    failure: Option<AllocFailure>,
}

impl Write for CapStringWriter<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if self.failure.is_some() {
            return Err(fmt::Error);
        }
        let result = with alloc = self.alloc { self.buf.try_push_str(text) };
        result.map_err(|error| {
            self.failure = Some(error);
            fmt::Error
        })
    }
}

/// Append to an existing string. Invalid templates leave it unchanged. A write or
/// allocation failure leaves any successfully appended prefix in the string.
///
/// As with [`blaze_own::cap::String::try_push_str`], if appending grows `out`,
/// `alloc` must be the same allocator that backs `out`. For allocator-bound or
/// fixed-capacity [`core::fmt::Write`] sinks, use [`format_to`].
pub fn format_into<A: FmtArgs, F: FmtInput<A>>(
    out: &mut cap::String,
    fmt: F,
    args: A,
) -> Result<(), FmtError>
using alloc: Alloc<'_> {
    let mut writer = CapStringWriter { buf: out, alloc, failure: None };
    let result = format_to(&mut writer, fmt, args);
    match writer.failure {
        Some(error) => Err(FmtError::Alloc(error)),
        None => result,
    }
}

/// Allocate the result through the caller's capability. Free any partial result on error.
pub fn format<A: FmtArgs, F: FmtInput<A>>(fmt: F, args: A) -> Result<cap::String, FmtError>
using alloc: Alloc<'_> {
    let mut buf = LinearGuard::new(cap::String::new(), |s| {
        with alloc = alloc { s.free() }
    });
    format_into(&mut buf, fmt, args)?;
    Ok(LinearGuard::dismiss(buf))
}

/// Print to the supplied output capability.
pub fn print<A: FmtArgs, F: FmtInput<A>>(fmt: F, args: A) -> Result<(), PrintError>
using out: &Out, cx: &Cx {
    out.print(cx, fmt, args)
}

/// Print to the supplied output capability and append a line feed.
pub fn println<A: FmtArgs, F: FmtInput<A>>(fmt: F, args: A) -> Result<(), PrintError>
using out: &Out, cx: &Cx {
    out.println(cx, fmt, args)
}

#[cfg(test)]
mod tests {
    use super::{
        FmtError, FmtSpec, FmtSpecError, PrintError, PutSink, dbg, format, format_into, format_to,
        format_to_bytes, print, println, validate_fmt,
    };
    use crate::cx::Cx;
    use crate::io::Io;
    use crate::mem::TASK_FRAME;
    use crate::out::{Out, OutError, OutSink, OutWhy, Stream};
    use crate::term::Tty;
    use blaze_own::testing::{Counting, FailAt, TestHeap, heap};
    use blaze_own::{Alloc, AllocFailure, Erased, FixedString, Inline, ScratchBuf};
    use core::time::Duration;

    const SPEC_0: FmtSpec<0> = FmtSpec::new("λ={{}}");
    const SPEC_2: FmtSpec<2> = FmtSpec::new("x={}, y={:?}");
    const ESCAPED: FmtSpec<1> = FmtSpec::new("{{ {} }}");

    #[track_caller]
    fn success<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("unexpected error: {error:?}"),
        }
    }

    #[test]
    fn validation_counts_fields_and_reports_utf8_byte_offsets() {
        use FmtSpecError::{
            ArityMismatch, UnmatchedCloseBrace, UnmatchedOpenBrace, UnsupportedSpecifier,
        };
        const OPEN: Result<(), FmtSpecError> = validate_fmt("λ{x", 0);
        const CLOSE: Result<(), FmtSpecError> = validate_fmt("λ}}}", 0);
        const NAMED: Result<(), FmtSpecError> = validate_fmt("λ{x}", 1);
        const TOO_FEW: Result<(), FmtSpecError> = validate_fmt("{{}}", 1);
        assert_eq!(OPEN, Err(UnmatchedOpenBrace { byte_offset: 2 }));
        assert_eq!(validate_fmt("λ{", 0), OPEN);
        assert_eq!(CLOSE, Err(UnmatchedCloseBrace { byte_offset: 4 }));
        for result in [NAMED, validate_fmt("λ{:x}", 1), validate_fmt("λ{:#?}", 1)] {
            assert_eq!(result, Err(UnsupportedSpecifier { byte_offset: 2 }));
        }
        assert_eq!(validate_fmt("{{{}}}{:?}", 2), Ok(()));
        assert_eq!(TOO_FEW, Err(ArityMismatch { expected: 1, found: 0 }));
        assert_eq!(validate_fmt("{}{:?}", 1), Err(ArityMismatch { expected: 1, found: 2 }));
    }

    #[derive(Debug)]
    struct OnlyDebug;

    #[test]
    fn stack_sinks_append_display_debug_and_escaped_braces() {
        let mut text = FixedString::<64>::new();
        success(format_to(&mut text, SPEC_0, ()));
        success(format_to(&mut text, &SPEC_2, (-7, "é")));
        success(format_to_bytes(&mut PutSink(&mut text), ESCAPED, ("中",)));
        success(format_to(&mut text, "「{:?}」", (dbg(OnlyDebug),)));
        assert_eq!(text.as_str(), "λ={}x=-7, y=\"é\"{ 中 }「OnlyDebug」");

        let mut storage = [0; 6];
        let mut bytes = ScratchBuf::new(&mut storage);
        success(format_to_bytes(&mut bytes, ESCAPED, ("λ",)));
        assert_eq!(bytes.as_slice(), "{ λ }".as_bytes());
        assert_eq!(format_to_bytes(&mut bytes, "!", ()), Err(FmtError::Write));
        let mut tiny = FixedString::<1>::new();
        assert_eq!(format_to(&mut tiny, "{}", ("λ",)), Err(FmtError::Write));
    }

    #[test]
    fn every_longer_tuple_preserves_argument_order() {
        let mut text = FixedString::<40>::new();
        success(format_to(&mut text, "{}{}{}", (1, 2, 3)));
        success(format_to(&mut text, "/{}{}{}{}", (1, 2, 3, 4)));
        success(format_to(&mut text, "/{}{}{}{}{}", (1, 2, 3, 4, 5)));
        success(format_to(&mut text, "/{}{}{}{}{}{}", (1, 2, 3, 4, 5, 6)));
        success(format_to(&mut text, "/{}{}{}{}{}{}{}", (1, 2, 3, 4, 5, 6, 7)));
        success(format_to(&mut text, "/{}{}{}{}{}{}{}{}", (1, 2, 3, 4, 5, 6, 7, 8)));
        assert_eq!(text.as_str(), "123/1234/12345/123456/1234567/12345678");
    }

    fn check_owned(used: impl Fn() -> usize) using alloc: Alloc<'_> {
        let before = used();
        let mut text: blaze_own::cap::String = success(format(SPEC_2, (9, "λ")));
        assert_eq!(text.as_str(), "x=9, y=\"λ\"");
        success(format_into(&mut text, ESCAPED, ("中",)));
        assert!(matches!(format_into(&mut text, "prefix {", ()), Err(FmtError::Spec(
            FmtSpecError::UnmatchedOpenBrace { byte_offset: 7 }
        ))));
        assert_eq!(text.as_str(), "x=9, y=\"λ\"{ 中 }");
        assert!(used() > before);
        text.free();
    }

    #[test]
    fn owned_string_uses_the_supplied_storage_without_storing_an_allocator() {
        use core::mem::size_of;
        assert_eq!(size_of::<blaze_own::cap::String>(), 3 * size_of::<usize>());
        let inline = Inline::<256>::new();
        let erased = Erased::new(&inline);
        with alloc = erased.handle() { check_owned(|| inline.used()) }

        let io = Io::sim(7);
        let cx = success(io.cx(Duration::from_secs(1), TASK_FRAME));
        let frame = cx.frame();
        let erased = Erased::new(frame);
        with alloc = erased.handle() { check_owned(|| frame.used()) }

        let Some(mem) = io.mem() else { panic!("simulation requires memory") };
        let arena = success(mem.arena("fmt", 256));
        let erased = Erased::new(arena.alloc());
        with alloc = erased.handle() { check_owned(|| arena.used()) }
    }

    #[derive(Debug)]
    struct Broken;

    impl core::fmt::Display for Broken {
        fn fmt(&self, _: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            Err(core::fmt::Error)
        }
    }

    #[test]
    fn allocation_refusal_and_formatter_failure_keep_their_causes_and_free_storage() {
        let counting = Counting::new(TestHeap);
        let failing = FailAt::at(&counting, 1);
        let erased = Erased::new(&failing);
        let long = success(core::str::from_utf8(&[b'x'; 256]));
        with alloc = erased.handle() {
            let invalid = format("prefix {", ()).map(|s| s.free());
            assert!(matches!(invalid, Err(FmtError::Spec(
                FmtSpecError::UnmatchedOpenBrace { byte_offset: 7 }
            ))));
            assert_eq!(failing.seen(), 0);
            let refused = format("prefix {}", (long,)).map(|s| s.free());
            assert!(matches!(refused, Err(FmtError::Alloc(AllocFailure::Refused { .. }))));
        }
        assert_eq!(failing.seen(), 2);
        counting.assert_empty();
        let before = counting.allocations();
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let broken = format("prefix {}", (Broken,)).map(|s| s.free());
            assert_eq!(broken, Err(FmtError::Write));
        }
        assert!(counting.allocations() > before);
        counting.assert_empty();
    }

    struct Forward(Out);

    impl OutSink for Forward {
        fn write_chunk(&self, cx: &Cx, bytes: &[u8]) -> Result<(), &'static str> {
            self.0.write_all(cx, bytes).map_err(|_| "simulation refused write")
        }
    }

    #[test]
    fn explicit_and_scoped_output_validate_before_writing_even_a_prefix() {
        let io = Io::sim(11);
        let cx = success(io.cx(Duration::from_secs(1), TASK_FRAME));
        let Some(stream) = io.out() else { panic!("simulation requires output") };
        success(stream.print(&cx, SPEC_0, ()));
        success(stream.println(&cx, &SPEC_2, (3, "a")));
        let out = Out::with_sink_in(Stream::Out, Tty::NotTerminal, Forward(stream), heap().shared());
        with out = &out {
            with cx = &cx {
                success(print(ESCAPED, ("λ",)));
                success(println("{}", (true,)));
                assert!(matches!(println("prefix {} }", (0,)), Err(PrintError::Spec(
                    FmtSpecError::UnmatchedCloseBrace { byte_offset: 10 }
                ))));
            }
        }
        assert!(matches!(out.print(&cx, "prefix {}", ()), Err(PrintError::Spec(
            FmtSpecError::ArityMismatch { expected: 0, found: 1 }
        ))));
        let Some(actual) = io.script(|host| host.out.clone()) else {
            panic!("expected a simulated world")
        };
        assert_eq!(actual.as_slice(), "λ={}x=3, y=\"a\"\n{ λ }true\n".as_bytes());
    }

    struct Closed;

    impl OutSink for Closed {
        fn write_chunk(&self, _: &Cx, _: &[u8]) -> Result<(), &'static str> {
            Err("closed")
        }
    }

    #[test]
    fn output_errors_retain_stream_and_stop_or_sink_reason() {
        let io = Io::sim(13);
        let stopped = success(io.cx(Duration::ZERO, TASK_FRAME));
        let Some(stream) = io.out() else { panic!("simulation requires output") };
        assert!(matches!(
            stream.println(&stopped, "{}", (1,)),
            Err(PrintError::Out(OutError { stream: Stream::Out, why: OutWhy::Stopped(_) }))
        ));
        assert_eq!(io.script(|host| host.out.is_empty()), Some(true));
        let cx = success(io.cx(Duration::from_secs(1), TASK_FRAME));
        let out = Out::with_sink_in(Stream::Err, Tty::NotTerminal, Closed, heap().shared());
        // No bytes reach the sink when the first formatter fails, even for println.
        assert_eq!(out.println(&cx, "{}", (Broken,)), Err(PrintError::Write));
        // A buffered prefix can still fail in end(), independently of the formatter.
        assert_eq!(
            out.println(&cx, "prefix {}", (Broken,)),
            Err(PrintError::Out(OutError { stream: Stream::Err, why: OutWhy::Sink("closed") }))
        );
        let long = success(core::str::from_utf8(&[b'x'; crate::out::HELD + 1]));
        for chunk in ["short", long] {
            assert_eq!(
                out.print(&cx, "{}", (chunk,)),
                Err(PrintError::Out(OutError { stream: Stream::Err, why: OutWhy::Sink("closed") }))
            );
        }
    }
}
