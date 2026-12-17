//! Compile-time Information-Flow Control (IFC) taint tracking and typed validation gates.
//!
//! Every value crossing an untrusted boundary (HTTP, TCP, FFI, SFI compartment, external file/env)
//! arrives wrapped in [`Untrusted<T>`]. [`Untrusted<T>`] deliberately omits `Deref`, `AsRef`,
//! `Display`, `Into<T>`, and `Index`, so tainted inputs cannot flow into SQL queries, filesystem
//! paths, HTML output, shell arguments, or slice lengths without passing an explicit validation
//! gate that produces a sink-specific [`Sanitized<T, Sink>`] proof token.
//!
//! Each sink marker (`SqlSink`, `PathJailSink`, `HtmlSink`, `ShellArgSink`, `BoundedLenSink`,
//! `RangeSink`) is sealed and invariant in [`Sanitized<T, Sink>`]: a value validated for HTML
//! cannot be passed to a SQL or path sink, and no user code can forge a [`Sanitized`] token
//! without running its gate.

use core::fmt;
use core::marker::PhantomData;

/// Maximum byte length accepted by [`Untrusted::validate_sql_param`].
pub const MAX_SQL_PARAM_LEN: usize = 4096;

/// Maximum byte length accepted by [`Untrusted::validate_rel_path`].
pub const MAX_REL_PATH_LEN: usize = 1024;

/// Maximum byte length accepted by [`Untrusted::validate_html_escaped`].
pub const MAX_HTML_LEN: usize = 16384;

/// Maximum byte length accepted by [`Untrusted::validate_shell_arg`].
pub const MAX_SHELL_ARG_LEN: usize = 512;

/// Origin of an [`Untrusted<T>`] value for audit and diagnostic reporting.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TaintSource {
    /// Incoming HTTP request headers, query params, path segments, or body.
    Http,
    /// Raw TCP or QUIC socket payload.
    Tcp,
    /// C/FFI foreign boundary.
    Ffi,
    /// Value returned out of a Lean-4-verified AArch64 SFI compartment (`x26` slice).
    SfiCompartment,
    /// Untrusted file contents or filename.
    FileInput,
    /// Process environment or external IPC input.
    External,
}

impl TaintSource {
    /// Canonical lowercase label for error reporting.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            TaintSource::Http => "http",
            TaintSource::Tcp => "tcp",
            TaintSource::Ffi => "ffi",
            TaintSource::SfiCompartment => "sfi-compartment",
            TaintSource::FileInput => "file-input",
            TaintSource::External => "external",
        }
    }
}

/// Typed validation error naming the taint source, exact failure class, and byte offset or bound.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TaintError {
    /// Input was empty where a non-empty value is required.
    EmptyInput { source: TaintSource, sink: &'static str },
    /// Input exceeded the configured byte length ceiling.
    ExceedsMaxLen { source: TaintSource, sink: &'static str, got: usize, max: usize },
    /// Embedded NUL (`\0`) byte rejected at `byte_offset`.
    NullByte { source: TaintSource, sink: &'static str, byte_offset: usize },
    /// Disallowed ASCII control byte (`< 0x20` or `0x7F`) rejected at `byte_offset`.
    ControlByte { source: TaintSource, sink: &'static str, byte: u8, byte_offset: usize },
    /// Relative path attempted an absolute-path escape (leading `/`, `\`, or drive prefix).
    AbsolutePathEscape { source: TaintSource },
    /// Relative path contained a Windows/mixed backslash separator (`\`).
    BackslashSeparator { source: TaintSource, byte_offset: usize },
    /// Relative path contained a traversal segment or reserved device alias.
    PathTraversalSegment { source: TaintSource, byte_offset: usize },
    /// Relative path contained an empty segment (`//` or trailing `/`).
    EmptyPathSegment { source: TaintSource, byte_offset: usize },
    /// HTML input contained an unescaped markup or attribute metacharacter.
    UnescapedHtmlChar { source: TaintSource, ch: char, byte_offset: usize },
    /// Shell argument contained a disallowed metacharacter, whitespace, or leading `-` flag.
    UnsafeShellChar { source: TaintSource, byte: u8, byte_offset: usize },
    /// SQL parameter contained a disallowed raw statement terminator or comment sequence.
    UnsafeSqlSequence { source: TaintSource, kind: &'static str, byte_offset: usize },
    /// Untrusted length exceeded the allowed upper bound.
    LengthOutOfBounds { source: TaintSource, got: usize, max: usize },
    /// Untrusted numeric value fell outside the required closed interval `[min, max]`.
    ValueOutOfRange { source: TaintSource, got: u64, min: u64, max: u64 },
    /// Fixed-capacity stack sink buffer did not have enough space remaining.
    SinkBufferOverflow { sink: &'static str, needed: usize, remaining: usize },
}

impl fmt::Display for TaintError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            TaintError::EmptyInput { source, sink } => {
                write!(f, "blaze-ifc::taint({}): empty input rejected by {sink}", source.as_str())
            }
            TaintError::ExceedsMaxLen { source, sink, got, max } => write!(
                f,
                "blaze-ifc::taint({}): input length {got} exceeds {sink} limit {max}",
                source.as_str()
            ),
            TaintError::NullByte { source, sink, byte_offset } => write!(
                f,
                "blaze-ifc::taint({}): NUL byte at offset {byte_offset} rejected by {sink}",
                source.as_str()
            ),
            TaintError::ControlByte { source, sink, byte, byte_offset } => write!(
                f,
                "blaze-ifc::taint({}): control byte 0x{byte:02x} at offset {byte_offset} rejected by {sink}",
                source.as_str()
            ),
            TaintError::AbsolutePathEscape { source } => write!(
                f,
                "blaze-ifc::taint({}): absolute path escape rejected by PathJailSink",
                source.as_str()
            ),
            TaintError::BackslashSeparator { source, byte_offset } => write!(
                f,
                "blaze-ifc::taint({}): backslash separator at offset {byte_offset} rejected by PathJailSink",
                source.as_str()
            ),
            TaintError::PathTraversalSegment { source, byte_offset } => write!(
                f,
                "blaze-ifc::taint({}): unsafe path segment at offset {byte_offset} rejected by PathJailSink",
                source.as_str()
            ),
            TaintError::EmptyPathSegment { source, byte_offset } => write!(
                f,
                "blaze-ifc::taint({}): empty path segment at offset {byte_offset} rejected by PathJailSink",
                source.as_str()
            ),
            TaintError::UnescapedHtmlChar { source, ch, byte_offset } => write!(
                f,
                "blaze-ifc::taint({}): unescaped HTML character `{ch}` at offset {byte_offset} rejected by HtmlSink",
                source.as_str()
            ),
            TaintError::UnsafeShellChar { source, byte, byte_offset } => write!(
                f,
                "blaze-ifc::taint({}): unsafe shell byte 0x{byte:02x} at offset {byte_offset} rejected by ShellArgSink",
                source.as_str()
            ),
            TaintError::UnsafeSqlSequence { source, kind, byte_offset } => write!(
                f,
                "blaze-ifc::taint({}): unsafe SQL sequence ({kind}) at offset {byte_offset} rejected by SqlSink",
                source.as_str()
            ),
            TaintError::LengthOutOfBounds { source, got, max } => write!(
                f,
                "blaze-ifc::taint({}): untrusted length {got} exceeds bound {max}",
                source.as_str()
            ),
            TaintError::ValueOutOfRange { source, got, min, max } => write!(
                f,
                "blaze-ifc::taint({}): untrusted value {got} outside [{min}, {max}]",
                source.as_str()
            ),
            TaintError::SinkBufferOverflow { sink, needed, remaining } => write!(
                f,
                "blaze-ifc::taint: {sink} buffer overflow (needed {needed} bytes, {remaining} remaining)"
            ),
        }
    }
}

impl core::error::Error for TaintError {}

mod sealed {
    pub trait Sealed {}
}

/// Sealed marker trait identifying a concrete host sink kind.
pub trait SinkKind: sealed::Sealed {
    /// Human-readable sink name for diagnostics.
    const NAME: &'static str;
}

/// Sink marker for parameterized SQL values accepted by [`SqlQueryBuilder`].
pub struct SqlSink;
impl sealed::Sealed for SqlSink {}
impl SinkKind for SqlSink {
    const NAME: &'static str = "SqlSink";
}

/// Sink marker for validated relative paths jailed under a fixed root ([`PathJailSink`]).
pub struct PathJailSink;
impl sealed::Sealed for PathJailSink {}
impl SinkKind for PathJailSink {
    const NAME: &'static str = "PathJailSink";
}

/// Sink marker for HTML-safe text accepted by [`HtmlSink`].
pub struct HtmlSink;
impl sealed::Sealed for HtmlSink {}
impl SinkKind for HtmlSink {
    const NAME: &'static str = "HtmlSink";
}

/// Sink marker for strict POSIX-safe shell arguments accepted by [`ShellArgSink`].
pub struct ShellArgSink;
impl sealed::Sealed for ShellArgSink {}
impl SinkKind for ShellArgSink {
    const NAME: &'static str = "ShellArgSink";
}

/// Sink marker for bounds-checked slice lengths accepted by [`slice_with_bounded_len`].
pub struct BoundedLenSink;
impl sealed::Sealed for BoundedLenSink {}
impl SinkKind for BoundedLenSink {
    const NAME: &'static str = "BoundedLenSink";
}

/// Sink marker for range-validated scalar integers.
pub struct RangeSink;
impl sealed::Sealed for RangeSink {}
impl SinkKind for RangeSink {
    const NAME: &'static str = "RangeSink";
}

/// Opaque tainted value arriving from an untrusted boundary.
///
/// Deliberately omits `Deref`, `AsRef`, `Display`, `Into<T>`, and `Index`. Tainted values cannot
/// be passed to host sinks or used as slice lengths without passing through a typed validation
/// gate returning [`Sanitized<T, Sink>`].
/// Arbitrary callbacks cannot inspect the payload before validation.
///
/// ```compile_fail
/// use blaze_ifc::taint::Untrusted;
/// let mut observed = false;
/// let _ = Untrusted::new(1u32).map_tainted(|raw| observed = raw != 0);
/// ```
#[must_use = "Untrusted<T> must pass through a typed validation gate before reaching any sink"]
pub struct Untrusted<T> {
    value: T,
    source: TaintSource,
}

impl<T> Untrusted<T> {
    /// Wrap an incoming boundary value with an explicit [`TaintSource`].
    #[inline]
    pub const fn from_boundary(value: T, source: TaintSource) -> Self {
        Self { value, source }
    }

    /// Wrap an incoming external value (`TaintSource::External`).
    #[inline]
    pub const fn new(value: T) -> Self {
        Self { value, source: TaintSource::External }
    }

    /// Where this tainted value originated.
    #[inline]
    #[must_use]
    pub const fn source(&self) -> TaintSource {
        self.source
    }
}

impl<T> fmt::Debug for Untrusted<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Untrusted([TAINTED:{}])", self.source.as_str())
    }
}

/// Proof-carrying value validated specifically for sink `S`.
///
/// The sink type parameter `S` is invariant (`PhantomData<fn(S) -> S>`), preventing cross-sink
/// substitution (e.g. passing HTML-validated text to [`SqlQueryBuilder`]).
#[must_use = "Sanitized<T, S> carries a sink-specific validation proof"]
pub struct Sanitized<T, S: SinkKind> {
    value: T,
    _sink: PhantomData<fn(S) -> S>,
}

impl<T, S: SinkKind> Sanitized<T, S> {
    #[inline]
    const fn mint(value: T) -> Self {
        Self { value, _sink: PhantomData }
    }

    /// Borrow the validated value for consumption by sink `S`.
    #[inline]
    #[must_use]
    pub const fn as_inner(&self) -> &T {
        &self.value
    }

    /// Consume the proof wrapper and extract the validated value.
    #[inline]
    #[must_use]
    pub fn into_inner(self) -> T {
        self.value
    }
}

impl<T: Copy, S: SinkKind> Copy for Sanitized<T, S> {}
impl<T: Clone, S: SinkKind> Clone for Sanitized<T, S> {
    fn clone(&self) -> Self {
        Self { value: self.value.clone(), _sink: PhantomData }
    }
}

impl<T: PartialEq, S: SinkKind> PartialEq for Sanitized<T, S> {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl<T: Eq, S: SinkKind> Eq for Sanitized<T, S> {}

impl<T: fmt::Debug, S: SinkKind> fmt::Debug for Sanitized<T, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Sanitized<{}>({:?})", S::NAME, self.value)
    }
}

// ---------------------------------------------------------------------------
// Validation gates on Untrusted<&'a str>
// ---------------------------------------------------------------------------

impl<'a> Untrusted<&'a str> {
    /// Validate a tainted string as a safe parameterized SQL value for [`SqlSink`].
    ///
    /// Rejects NUL bytes, ASCII control bytes (except `\t`, `\n`, `\r`), inputs exceeding
    /// [`MAX_SQL_PARAM_LEN`], and raw SQL comment/statement injection sequences (`--`, `/*`, `*/`,
    /// `;`).
    pub fn validate_sql_param(self) -> Result<Sanitized<&'a str, SqlSink>, TaintError> {
        let s = self.value;
        let bytes = s.as_bytes();
        if bytes.len() > MAX_SQL_PARAM_LEN {
            return Err(TaintError::ExceedsMaxLen {
                source: self.source,
                sink: SqlSink::NAME,
                got: bytes.len(),
                max: MAX_SQL_PARAM_LEN,
            });
        }
        for (idx, &b) in bytes.iter().enumerate() {
            if b == 0 {
                return Err(TaintError::NullByte {
                    source: self.source,
                    sink: SqlSink::NAME,
                    byte_offset: idx,
                });
            }
            if (b < 0x20 && b != b'\t' && b != b'\n' && b != b'\r') || b == 0x7f {
                return Err(TaintError::ControlByte {
                    source: self.source,
                    sink: SqlSink::NAME,
                    byte: b,
                    byte_offset: idx,
                });
            }
            if b == b';' {
                return Err(TaintError::UnsafeSqlSequence {
                    source: self.source,
                    kind: "statement-terminator `;`",
                    byte_offset: idx,
                });
            }
            if b == b'\\' {
                return Err(TaintError::UnsafeSqlSequence {
                    source: self.source,
                    kind: "backslash-escape `\\`",
                    byte_offset: idx,
                });
            }
            if let Some(&next) = bytes.get(idx.saturating_add(1)) {
                if b == b'-' && next == b'-' {
                    return Err(TaintError::UnsafeSqlSequence {
                        source: self.source,
                        kind: "line-comment `--`",
                        byte_offset: idx,
                    });
                }
                if b == b'/' && next == b'*' {
                    return Err(TaintError::UnsafeSqlSequence {
                        source: self.source,
                        kind: "block-comment-open `/*`",
                        byte_offset: idx,
                    });
                }
                if b == b'*' && next == b'/' {
                    return Err(TaintError::UnsafeSqlSequence {
                        source: self.source,
                        kind: "block-comment-close `*/`",
                        byte_offset: idx,
                    });
                }
            }
        }
        Ok(Sanitized::mint(s))
    }

    /// Validate a tainted string as a strictly relative, non-escaping path for [`PathJailSink`].
    ///
    /// Rejects:
    /// - empty paths or paths longer than [`MAX_REL_PATH_LEN`],
    /// - NUL bytes or ASCII control characters,
    /// - leading `/` or `\` or Windows drive prefixes (`C:...`),
    /// - any `\` separator,
    /// - any `.` or `..` traversal segment (`../../etc/passwd`, `a/../b`, `./x`),
    /// - any empty segment (`//` or trailing `/`),
    /// - Windows device aliases, streams, and components subject to trailing dot/space trimming.
    pub fn validate_rel_path(self) -> Result<Sanitized<&'a str, PathJailSink>, TaintError> {
        let s = self.value;
        let bytes = s.as_bytes();
        if bytes.is_empty() {
            return Err(TaintError::EmptyInput {
                source: self.source,
                sink: PathJailSink::NAME,
            });
        }
        if bytes.len() > MAX_REL_PATH_LEN {
            return Err(TaintError::ExceedsMaxLen {
                source: self.source,
                sink: PathJailSink::NAME,
                got: bytes.len(),
                max: MAX_REL_PATH_LEN,
            });
        }
        if matches!(bytes.first(), Some(b'/' | b'\\')) {
            return Err(TaintError::AbsolutePathEscape { source: self.source });
        }
        for (idx, &b) in bytes.iter().enumerate() {
            if b == 0 {
                return Err(TaintError::NullByte {
                    source: self.source,
                    sink: PathJailSink::NAME,
                    byte_offset: idx,
                });
            }
            if b < 0x20 || b == 0x7f {
                return Err(TaintError::ControlByte {
                    source: self.source,
                    sink: PathJailSink::NAME,
                    byte: b,
                    byte_offset: idx,
                });
            }
            if b == b'\\' {
                return Err(TaintError::BackslashSeparator {
                    source: self.source,
                    byte_offset: idx,
                });
            }
        }

        let mut seg_start = 0usize;
        for segment in s.split('/') {
            if segment.is_empty() {
                return Err(TaintError::EmptyPathSegment {
                    source: self.source,
                    byte_offset: seg_start,
                });
            }
            if segment.contains(':') {
                return Err(TaintError::AbsolutePathEscape { source: self.source });
            }
            // Win32 recognizes devices even with an extension or a space before the dot.
            let stem = match segment.split_once('.') {
                Some((name, _)) => name.trim_end_matches(' '),
                None => segment,
            };
            let device = ["CON", "PRN", "AUX", "NUL", "CONIN$", "CONOUT$"]
                .iter()
                .any(|name| stem.eq_ignore_ascii_case(name));
            let port = match (stem.get(..3), stem.get(3..)) {
                (Some(prefix), Some(number)) => {
                    (prefix.eq_ignore_ascii_case("COM") || prefix.eq_ignore_ascii_case("LPT"))
                        && (matches!(number.as_bytes(), [b'0'..=b'9'])
                            || matches!(number, "¹" | "²" | "³"))
                }
                (None, _) | (_, None) => false,
            };
            if device || port || segment.ends_with('.') || segment.ends_with(' ') {
                return Err(TaintError::PathTraversalSegment {
                    source: self.source,
                    byte_offset: seg_start,
                });
            }
            seg_start += segment.len() + 1;
        }

        Ok(Sanitized::mint(s))
    }

    /// Validate that a tainted string contains zero unescaped HTML metacharacters (`<`, `>`, `&`,
    /// `"`, `'`), zero NUL/control bytes, and fits within [`MAX_HTML_LEN`].
    pub fn validate_html_escaped(self) -> Result<Sanitized<&'a str, HtmlSink>, TaintError> {
        let s = self.value;
        let bytes = s.as_bytes();
        if bytes.len() > MAX_HTML_LEN {
            return Err(TaintError::ExceedsMaxLen {
                source: self.source,
                sink: HtmlSink::NAME,
                got: bytes.len(),
                max: MAX_HTML_LEN,
            });
        }
        for (idx, ch) in s.char_indices() {
            if let Ok(b) = u8::try_from(u32::from(ch)) {
                if b == 0 {
                    return Err(TaintError::NullByte {
                        source: self.source,
                        sink: HtmlSink::NAME,
                        byte_offset: idx,
                    });
                }
                if (b < 0x20 && b != b'\t' && b != b'\n' && b != b'\r') || b == 0x7f {
                    return Err(TaintError::ControlByte {
                        source: self.source,
                        sink: HtmlSink::NAME,
                        byte: b,
                        byte_offset: idx,
                    });
                }
            }
            if matches!(ch, '<' | '>' | '&' | '"' | '\'') {
                return Err(TaintError::UnescapedHtmlChar {
                    source: self.source,
                    ch,
                    byte_offset: idx,
                });
            }
        }
        Ok(Sanitized::mint(s))
    }

    /// Escape arbitrary tainted text into a fixed stack [`BoundedBuf<N>`] (converting `&`, `<`,
    /// `>`, `"`, `'` to HTML character references) and return a [`Sanitized`] proof for
    /// [`HtmlSink`].
    pub fn escape_html_into<const N: usize>(
        self,
    ) -> Result<Sanitized<BoundedBuf<N>, HtmlSink>, TaintError> {
        let mut out = BoundedBuf::<N>::new();
        for (idx, ch) in self.value.char_indices() {
            if let Ok(b) = u8::try_from(u32::from(ch)) {
                if b == 0 {
                    return Err(TaintError::NullByte {
                        source: self.source,
                        sink: HtmlSink::NAME,
                        byte_offset: idx,
                    });
                }
                if (b < 0x20 && b != b'\t' && b != b'\n' && b != b'\r') || b == 0x7f {
                    return Err(TaintError::ControlByte {
                        source: self.source,
                        sink: HtmlSink::NAME,
                        byte: b,
                        byte_offset: idx,
                    });
                }
            }
            let mut utf8 = [0u8; 4];
            let escaped: &str = match ch {
                '&' => "&amp;",
                '<' => "&lt;",
                '>' => "&gt;",
                '"' => "&quot;",
                '\'' => "&#x27;",
                _ => ch.encode_utf8(&mut utf8),
            };
            let got = out.len() + escaped.len();
            if got > MAX_HTML_LEN {
                return Err(TaintError::ExceedsMaxLen {
                    source: self.source,
                    sink: HtmlSink::NAME,
                    got,
                    max: MAX_HTML_LEN,
                });
            }
            out.push_str(escaped, HtmlSink::NAME)?;
        }
        Ok(Sanitized::mint(out))
    }

    /// Validate a tainted string as a strict POSIX-safe shell argument for [`ShellArgSink`].
    ///
    /// Rejects empty strings, leading `-` option injection, NUL/control bytes, whitespace, and
    /// every shell metacharacter; permits only `[A-Za-z0-9._/:@+=-]` (with non-`-` first byte).
    pub fn validate_shell_arg(self) -> Result<Sanitized<&'a str, ShellArgSink>, TaintError> {
        let s = self.value;
        let bytes = s.as_bytes();
        if bytes.is_empty() {
            return Err(TaintError::EmptyInput {
                source: self.source,
                sink: ShellArgSink::NAME,
            });
        }
        if bytes.len() > MAX_SHELL_ARG_LEN {
            return Err(TaintError::ExceedsMaxLen {
                source: self.source,
                sink: ShellArgSink::NAME,
                got: bytes.len(),
                max: MAX_SHELL_ARG_LEN,
            });
        }
        if matches!(bytes.first(), Some(b'-')) {
            return Err(TaintError::UnsafeShellChar {
                source: self.source,
                byte: b'-',
                byte_offset: 0,
            });
        }
        for (idx, &b) in bytes.iter().enumerate() {
            if b == 0 {
                return Err(TaintError::NullByte {
                    source: self.source,
                    sink: ShellArgSink::NAME,
                    byte_offset: idx,
                });
            }
            let allowed = b.is_ascii_alphanumeric()
                || matches!(b, b'.' | b'_' | b'/' | b':' | b'@' | b'+' | b'=' | b'-');
            if !allowed {
                return Err(TaintError::UnsafeShellChar {
                    source: self.source,
                    byte: b,
                    byte_offset: idx,
                });
            }
        }
        Ok(Sanitized::mint(s))
    }
}

// ---------------------------------------------------------------------------
// Validation gates on numeric Untrusted values
// ---------------------------------------------------------------------------

impl Untrusted<usize> {
    /// Validate that an untrusted length does not exceed `max_len`.
    pub fn validate_bounded_len(
        self,
        max_len: usize,
    ) -> Result<Sanitized<usize, BoundedLenSink>, TaintError> {
        if self.value > max_len {
            return Err(TaintError::LengthOutOfBounds {
                source: self.source,
                got: self.value,
                max: max_len,
            });
        }
        Ok(Sanitized::mint(self.value))
    }
}

impl Untrusted<u32> {
    /// Validate that an untrusted 32-bit length fits in `usize` and does not exceed `max_len`.
    pub fn validate_bounded_len(
        self,
        max_len: usize,
    ) -> Result<Sanitized<usize, BoundedLenSink>, TaintError> {
        let Ok(len) = usize::try_from(self.value) else {
            return Err(TaintError::LengthOutOfBounds {
                source: self.source,
                got: usize::MAX,
                max: max_len,
            });
        };
        if len > max_len {
            return Err(TaintError::LengthOutOfBounds {
                source: self.source,
                got: len,
                max: max_len,
            });
        }
        Ok(Sanitized::mint(len))
    }

    /// Validate that an untrusted `u32` lies within the inclusive interval `[min, max]`.
    pub fn validate_range(
        self,
        min: u32,
        max: u32,
    ) -> Result<Sanitized<u32, RangeSink>, TaintError> {
        if self.value < min || self.value > max {
            return Err(TaintError::ValueOutOfRange {
                source: self.source,
                got: u64::from(self.value),
                min: u64::from(min),
                max: u64::from(max),
            });
        }
        Ok(Sanitized::mint(self.value))
    }
}

impl Untrusted<u64> {
    /// Validate that an untrusted `u64` lies within the inclusive interval `[min, max]`.
    pub fn validate_range(
        self,
        min: u64,
        max: u64,
    ) -> Result<Sanitized<u64, RangeSink>, TaintError> {
        if self.value < min || self.value > max {
            return Err(TaintError::ValueOutOfRange {
                source: self.source,
                got: self.value,
                min,
                max,
            });
        }
        Ok(Sanitized::mint(self.value))
    }
}

/// Slice `buf` strictly using a [`Sanitized<usize, BoundedLenSink>`] length proof.
///
/// Raw `Untrusted<usize>` cannot be passed here at compile time.
pub fn slice_with_bounded_len<'a, T>(
    buf: &'a [T],
    len: Sanitized<usize, BoundedLenSink>,
) -> Result<&'a [T], TaintError> {
    let n = len.into_inner();
    buf.get(..n).ok_or(TaintError::LengthOutOfBounds {
        source: TaintSource::External,
        got: n,
        max: buf.len(),
    })
}

// ---------------------------------------------------------------------------
// Zero-alloc fixed UTF-8 buffer & typed host sinks
// ---------------------------------------------------------------------------

/// Fixed-capacity `#![no_std]` UTF-8 text buffer used by typed host sinks.
#[derive(Clone, PartialEq, Eq)]
pub struct BoundedBuf<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> BoundedBuf<N> {
    /// Create an empty fixed-capacity text buffer.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { bytes: [0u8; N], len: 0 }
    }

    /// Borrow the valid UTF-8 prefix written so far.
    #[inline]
    #[must_use]
    pub fn as_str(&self) -> &str {
        let slice = self.bytes.get(..self.len).unwrap_or(&[]);
        core::str::from_utf8(slice).unwrap_or("")
    }

    /// Number of bytes currently written.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether no bytes have been written.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn end_after(&self, needed: usize, sink: &'static str) -> Result<usize, TaintError> {
        let remaining = N.saturating_sub(self.len);
        if needed > remaining {
            return Err(TaintError::SinkBufferOverflow { sink, needed, remaining });
        }
        Ok(self.len.saturating_add(needed))
    }

    /// Append a UTF-8 string slice, failing loudly on capacity overflow.
    pub fn push_str(&mut self, s: &str, sink_name: &'static str) -> Result<(), TaintError> {
        let src = s.as_bytes();
        let end = self.end_after(src.len(), sink_name)?;
        if let Some(dst) = self.bytes.get_mut(self.len..end) {
            dst.copy_from_slice(src);
            self.len = end;
            Ok(())
        } else {
            Err(TaintError::SinkBufferOverflow {
                sink: sink_name,
                needed: src.len(),
                remaining: N.saturating_sub(self.len),
            })
        }
    }
}

impl<const N: usize> Default for BoundedBuf<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> fmt::Debug for BoundedBuf<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BoundedBuf({:?})", self.as_str())
    }
}

/// SQL literal renderer. Static clauses must be trusted SQL, with each binding
/// at a complete string-literal position. A static lifetime alone does not
/// establish provenance. Use standard SQL single-quote escaping and UTF-8.
pub struct SqlQueryBuilder<const CAP: usize> {
    query: BoundedBuf<CAP>,
    param_count: u32,
}

impl<const CAP: usize> SqlQueryBuilder<CAP> {
    /// Start a new typed SQL query from a static SQL template prefix.
    pub fn new(static_prefix: &'static str) -> Result<Self, TaintError> {
        let mut builder = Self { query: BoundedBuf::new(), param_count: 0 };
        builder.push_static(static_prefix)?;
        Ok(builder)
    }

    /// Append an unquoted clause. Only bind_param may introduce a literal.
    pub fn push_static(&mut self, fragment: &'static str) -> Result<(), TaintError> {
        // Keep every bind point outside quoted identifiers, strings and comments,
        // including a comment opener split over two consecutive fragments.
        let mut previous = self.query.as_str().as_bytes().last().copied();
        for (byte_offset, byte) in fragment.bytes().enumerate() {
            if matches!(byte, 0 | b'\'' | b'"' | b'`' | b'\\' | b'$' | b'#' | b'[')
                || (previous == Some(b'-') && byte == b'-')
                || (previous == Some(b'/') && byte == b'*')
            {
                return Err(TaintError::UnsafeSqlSequence {
                    source: TaintSource::External,
                    kind: "unsupported SQL clause delimiter",
                    byte_offset,
                });
            }
            previous = Some(byte);
        }
        self.query.push_str(fragment, SqlSink::NAME)
    }

    /// Bind a [`Sanitized<&str, SqlSink>`] parameter, escaping single quotes safely.
    ///
    /// Passing [`Untrusted<&str>`] or [`Sanitized<&str, HtmlSink>`] fails at compile time.
    pub fn bind_param(&mut self, param: &Sanitized<&str, SqlSink>) -> Result<(), TaintError> {
        let value = *param.as_inner();
        let quotes = value.bytes().filter(|&byte| byte == b'\'').count();
        // Both summands are bounded by MAX_SQL_PARAM_LEN. Check the counter
        // before mutating the query so every failure leaves the builder intact.
        let needed = value.len() + quotes + 2;
        let next_count = self.param_count.checked_add(1).ok_or(TaintError::SinkBufferOverflow {
            sink: SqlSink::NAME,
            needed: 1,
            remaining: 0,
        })?;
        self.query.end_after(needed, SqlSink::NAME)?;
        self.query.push_str("'", SqlSink::NAME)?;
        for ch in value.chars() {
            if ch == '\'' {
                self.query.push_str("''", SqlSink::NAME)?;
            } else {
                let mut utf8 = [0u8; 4];
                self.query.push_str(ch.encode_utf8(&mut utf8), SqlSink::NAME)?;
            }
        }
        self.query.push_str("'", SqlSink::NAME)?;
        self.param_count = next_count;
        Ok(())
    }

    /// Rendered SQL text with safely bound parameters.
    #[inline]
    #[must_use]
    pub fn as_sql(&self) -> &str {
        self.query.as_str()
    }

    /// Count of bound parameters written to this query.
    #[inline]
    #[must_use]
    pub const fn param_count(&self) -> u32 {
        self.param_count
    }
}

impl PathJailSink {
    /// This is a lexical join. The filesystem opener must enforce confinement across symlinks.
    /// Join a static jail root directory with a [`Sanitized<&str, PathJailSink>`] relative path.
    ///
    /// Passing [`Untrusted<&str>`] fails at compile time.
    pub fn join_jailed<const CAP: usize>(
        jail_root: &'static str,
        rel_path: &Sanitized<&str, PathJailSink>,
    ) -> Result<BoundedBuf<CAP>, TaintError> {
        if jail_root.is_empty() {
            return Err(TaintError::EmptyInput {
                source: TaintSource::External,
                sink: PathJailSink::NAME,
            });
        }
        let mut out = BoundedBuf::new();
        for (byte_offset, byte) in jail_root.bytes().enumerate() {
            if byte == 0 {
                return Err(TaintError::NullByte {
                    source: TaintSource::External,
                    sink: PathJailSink::NAME,
                    byte_offset,
                });
            }
        }
        let trimmed_root = jail_root.trim_end_matches('/');
        out.push_str(trimmed_root, PathJailSink::NAME)?;
        out.push_str("/", PathJailSink::NAME)?;
        out.push_str(rel_path.as_inner(), PathJailSink::NAME)?;
        Ok(out)
    }
}

impl HtmlSink {
    /// Render a static HTML tag wrapping a [`Sanitized<&str, HtmlSink>`] text node.
    pub fn render_element<const CAP: usize>(
        tag: &'static str,
        body: &Sanitized<&str, HtmlSink>,
    ) -> Result<BoundedBuf<CAP>, TaintError> {
        Self::render_text(tag, body.as_inner())
    }

    /// Render a static HTML tag wrapping an escaped [`Sanitized<BoundedBuf<M>, HtmlSink>`] node.
    pub fn render_escaped_buf<const CAP: usize, const M: usize>(
        tag: &'static str,
        body: &Sanitized<BoundedBuf<M>, HtmlSink>,
    ) -> Result<BoundedBuf<CAP>, TaintError> {
        Self::render_text(tag, body.as_inner().as_str())
    }

    fn render_text<const CAP: usize>(
        tag: &str,
        text: &str,
    ) -> Result<BoundedBuf<CAP>, TaintError> {
        let Some(first) = tag.chars().next() else {
            return Err(TaintError::EmptyInput {
                source: TaintSource::External,
                sink: HtmlSink::NAME,
            });
        };
        // HTML text escaping cannot establish safety in a script or stylesheet.
        if !first.is_ascii_alphabetic()
            || tag.eq_ignore_ascii_case("script")
            || tag.eq_ignore_ascii_case("style")
        {
            return Err(TaintError::UnescapedHtmlChar {
                source: TaintSource::External,
                ch: first,
                byte_offset: 0,
            });
        }
        for (byte_offset, ch) in tag.char_indices() {
            if !ch.is_ascii_alphanumeric() && ch != '-' {
                return Err(TaintError::UnescapedHtmlChar {
                    source: TaintSource::External,
                    ch,
                    byte_offset,
                });
            }
        }
        let mut out = BoundedBuf::new();
        out.push_str("<", HtmlSink::NAME)?;
        out.push_str(tag, HtmlSink::NAME)?;
        out.push_str(">", HtmlSink::NAME)?;
        out.push_str(text, HtmlSink::NAME)?;
        out.push_str("</", HtmlSink::NAME)?;
        out.push_str(tag, HtmlSink::NAME)?;
        out.push_str(">", HtmlSink::NAME)?;
        Ok(out)
    }
}

impl ShellArgSink {
    /// Append a [`Sanitized<&str, ShellArgSink>`] argument onto an argument buffer.
    pub fn push_arg<const CAP: usize>(
        cmdline: &mut BoundedBuf<CAP>,
        arg: &Sanitized<&str, ShellArgSink>,
    ) -> Result<(), TaintError> {
        if !cmdline.is_empty() {
            cmdline.end_after(arg.as_inner().len().saturating_add(1), ShellArgSink::NAME)?;
            cmdline.push_str(" ", ShellArgSink::NAME)?;
        }
        cmdline.push_str(arg.as_inner(), ShellArgSink::NAME)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalid_range_preserves_origin_and_never_mints_a_proof() {
        for source in [TaintSource::Http, TaintSource::SfiCompartment] {
            let input = Untrusted::from_boundary(7u32, source);
            assert_eq!(
                input.validate_range(8, 6),
                Err(TaintError::ValueOutOfRange { source, got: 7, min: 8, max: 6 })
            );
        }
    }

    #[test]
    fn path_traversal_and_escapes_rejected_loudly() {
        let bad_paths: [&str; 10] = [
            "../../etc/passwd",
            "a/../../etc/shadow",
            "/etc/shadow",
            "C:/Windows/System32",
            "\\windows\\system32",
            "foo\\bar",
            "safe/path\0.txt",
            "a/./b",
            "a//b",
            "",
        ];
        for raw in bad_paths {
            let tainted = Untrusted::from_boundary(raw, TaintSource::Http);
            let res = tainted.validate_rel_path();
            assert!(res.is_err(), "adversarial path must be rejected: {raw:?}");
        }

        assert!(matches!(
            Untrusted::from_boundary("../../etc/passwd", TaintSource::Http).validate_rel_path(),
            Err(TaintError::PathTraversalSegment { source: TaintSource::Http, byte_offset: 0 })
        ));
        assert!(matches!(
            Untrusted::from_boundary("/etc/shadow", TaintSource::Http).validate_rel_path(),
            Err(TaintError::AbsolutePathEscape { source: TaintSource::Http })
        ));
        assert!(matches!(
            Untrusted::from_boundary("ok\0evil", TaintSource::Http).validate_rel_path(),
            Err(TaintError::NullByte { source: TaintSource::Http, byte_offset: 2, .. })
        ));
    }

    #[test]
    fn valid_rel_path_joins_inside_jail() {
        let clean = Untrusted::from_boundary("tenants/42/report.txt", TaintSource::Http)
            .validate_rel_path()
            .expect("clean relative path must pass");
        let full: BoundedBuf<128> =
            PathJailSink::join_jailed("/var/lib/blaze-jail", &clean).expect("join succeeds");
        assert_eq!(full.as_str(), "/var/lib/blaze-jail/tenants/42/report.txt");
    }

    #[test]
    fn sql_capacity_error_preserves_query_and_count() {
        let mut query = SqlQueryBuilder::<13>::new("SELECT ").expect("prefix fits");
        let long = Untrusted::new("alice").validate_sql_param().expect("valid name");
        assert!(matches!(
            query.bind_param(&long),
            Err(TaintError::SinkBufferOverflow { needed: 7, remaining: 6, .. })
        ));
        assert_eq!(query.as_sql(), "SELECT ");
        assert_eq!(query.param_count(), 0);
        let short = Untrusted::new("dave").validate_sql_param().expect("valid name");
        query.bind_param(&short).expect("exact fit");
        assert_eq!(query.as_sql(), "SELECT 'dave'");
        assert_eq!(query.param_count(), 1);
    }

    #[test]
    fn shell_capacity_error_preserves_command() {
        let mut cmd = BoundedBuf::<8>::new();
        let first = Untrusted::new("echo").validate_shell_arg().expect("valid command");
        ShellArgSink::push_arg(&mut cmd, &first).expect("command fits");
        let long = Untrusted::new("blue").validate_shell_arg().expect("valid word");
        assert!(matches!(
            ShellArgSink::push_arg(&mut cmd, &long),
            Err(TaintError::SinkBufferOverflow { needed: 5, remaining: 4, .. })
        ));
        assert_eq!(cmd.as_str(), "echo");
        let short = Untrusted::new("red").validate_shell_arg().expect("valid word");
        ShellArgSink::push_arg(&mut cmd, &short).expect("exact fit");
        assert_eq!(cmd.as_str(), "echo red");
    }

    #[test]
    fn sql_and_html_sinks_enforce_validation_gates() {
        assert!(matches!(
            Untrusted::from_boundary("alice'; DROP TABLE users; --", TaintSource::Http)
                .validate_sql_param(),
            Err(TaintError::UnsafeSqlSequence { .. })
        ));
        assert!(matches!(
            Untrusted::from_boundary("alice /* comment */", TaintSource::Http).validate_sql_param(),
            Err(TaintError::UnsafeSqlSequence { .. })
        ));

        let safe_user = Untrusted::from_boundary("o'connor", TaintSource::Http)
            .validate_sql_param()
            .expect("safe parameter passes");
        let mut q: SqlQueryBuilder<128> =
            SqlQueryBuilder::new("SELECT id FROM users WHERE name = ").expect("init sql");
        q.bind_param(&safe_user).expect("bind param");
        assert_eq!(q.as_sql(), "SELECT id FROM users WHERE name = 'o''connor'");
        assert_eq!(q.param_count(), 1);

        assert!(matches!(
            Untrusted::from_boundary("<script>alert(1)</script>", TaintSource::Http)
                .validate_html_escaped(),
            Err(TaintError::UnescapedHtmlChar { ch: '<', byte_offset: 0, .. })
        ));

        let safe_text = Untrusted::from_boundary("hello blaze 2040", TaintSource::Http)
            .validate_html_escaped()
            .expect("clean html text");
        let safe_node: BoundedBuf<64> =
            HtmlSink::render_element("span", &safe_text).expect("render element");
        assert_eq!(safe_node.as_str(), "<span>hello blaze 2040</span>");

        let escaped = Untrusted::from_boundary("<b>hi & 'bye'</b>", TaintSource::Http)
            .escape_html_into::<128>()
            .expect("escape html");
        let rendered: BoundedBuf<160> =
            HtmlSink::render_escaped_buf("p", &escaped).expect("render");
        assert_eq!(rendered.as_str(), "<p>&lt;b&gt;hi &amp; &#x27;bye&#x27;&lt;/b&gt;</p>");
    }

    #[test]
    fn shell_arg_and_bounded_len_gates_block_abuse() {
        assert!(Untrusted::new("--exec=rm").validate_shell_arg().is_err());
        assert!(Untrusted::new("foo;id").validate_shell_arg().is_err());
        assert!(Untrusted::new("$(whoami)").validate_shell_arg().is_err());

        let ok_arg = Untrusted::new("build/output.bin").validate_shell_arg().expect("valid arg");
        let mut cmd: BoundedBuf<64> = BoundedBuf::new();
        ShellArgSink::push_arg(&mut cmd, &ok_arg).expect("push arg");
        assert_eq!(cmd.as_str(), "build/output.bin");

        let data = [10u8, 20, 30, 40];
        let bad_len = Untrusted::from_boundary(99usize, TaintSource::SfiCompartment);
        assert!(matches!(
            bad_len.validate_bounded_len(data.len()),
            Err(TaintError::LengthOutOfBounds {
                source: TaintSource::SfiCompartment,
                got: 99,
                max: 4,
            })
        ));
        let good_len = Untrusted::from_boundary(3usize, TaintSource::SfiCompartment)
            .validate_bounded_len(data.len())
            .expect("within bounds");
        let sub = slice_with_bounded_len(&data, good_len).expect("slice");
        assert_eq!(sub, &[10, 20, 30]);
    }

    #[test]
    fn sql_backslash_html_control_and_empty_jail_root_are_rejected() {
        assert!(matches!(
            Untrusted::from_boundary("o\\' OR 1=1", TaintSource::Http).validate_sql_param(),
            Err(TaintError::UnsafeSqlSequence { byte_offset: 1, .. })
        ));
        assert!(matches!(
            Untrusted::from_boundary("hello\x07world", TaintSource::Http).validate_html_escaped(),
            Err(TaintError::ControlByte { byte: 0x07, byte_offset: 5, .. })
        ));
        assert!(matches!(
            Untrusted::from_boundary("hello\x1bworld", TaintSource::Http)
                .escape_html_into::<64>(),
            Err(TaintError::ControlByte { byte: 0x1b, byte_offset: 5, .. })
        ));
        assert!(Untrusted::from_boundary("line1\n\tline2\r\n", TaintSource::Http)
            .validate_html_escaped()
            .is_ok());

        let clean = Untrusted::from_boundary("file.txt", TaintSource::Http)
            .validate_rel_path()
            .expect("valid relative path");
        assert!(matches!(
            PathJailSink::join_jailed::<64>("", &clean),
            Err(TaintError::EmptyInput { .. })
        ));
    }
}
