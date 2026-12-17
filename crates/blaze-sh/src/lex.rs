//! Lexer, live syntax highlighter, and multiline completeness checker for `blaze-sh`.
//!
//! Pure, sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`. Every allocation goes into the
//! caller's [`Alloc`], and every recursive descent or scan loop is explicitly bounded.

use blaze_own::cap::{String, Vec};
use blaze_own::{ARc, Alloc, Rc};

use crate::{MAX_BYTES, Scoped};
use crate::error::{ErrorKind, ShellError};
use crate::span::Span;

/// Maximum nesting depth for interpolated strings (`"a ("b ($c)")"`).
pub const MAX_LEX_DEPTH: usize = 64;

/// Maximum number of `#` delimiters on raw hash strings (`r###'...'###`).
const MAX_RAW_HASHES: usize = 64;

/// Maximum number of tokens emitted from a single source submission.
pub const MAX_TOKENS: usize = 262_144;

/// Token category for live syntax highlighting in the GUI editor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HighlightKind {
    Keyword,
    Command,
    Flag,
    String,
    Number,
    Unit,
    Var,
    Operator,
    Pipe,
    Punct,
    Comment,
    RustCode,
    Error,
}

/// One highlighted byte range returned by [`highlight`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HighlightSpan {
    pub kind: HighlightKind,
    pub span: Span,
}

/// Keywords of `blaze-sh`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Keyword {
    Let,
    Mut,
    Def,
    Alias,
    If,
    Else,
    Match,
    For,
    In,
    While,
    Loop,
    Break,
    Continue,
    Return,
    Try,
    Catch,
    True,
    False,
    Null,
    And,
    Or,
    Xor,
    Not,
    NotIn,
    StartsWith,
    EndsWith,
    Mod,
    Rust,
}

impl Keyword {
    pub fn from_name(s: &str) -> Option<Keyword> {
        match s {
            "let" => Some(Keyword::Let),
            "mut" => Some(Keyword::Mut),
            "def" => Some(Keyword::Def),
            "alias" => Some(Keyword::Alias),
            "if" => Some(Keyword::If),
            "else" => Some(Keyword::Else),
            "match" => Some(Keyword::Match),
            "for" => Some(Keyword::For),
            "in" => Some(Keyword::In),
            "while" => Some(Keyword::While),
            "loop" => Some(Keyword::Loop),
            "break" => Some(Keyword::Break),
            "continue" => Some(Keyword::Continue),
            "return" => Some(Keyword::Return),
            "try" => Some(Keyword::Try),
            "catch" => Some(Keyword::Catch),
            "true" => Some(Keyword::True),
            "false" => Some(Keyword::False),
            "null" => Some(Keyword::Null),
            "and" => Some(Keyword::And),
            "or" => Some(Keyword::Or),
            "xor" => Some(Keyword::Xor),
            "not" => Some(Keyword::Not),
            "not-in" => Some(Keyword::NotIn),
            "starts-with" => Some(Keyword::StartsWith),
            "ends-with" => Some(Keyword::EndsWith),
            "mod" => Some(Keyword::Mod),
            "rust" => Some(Keyword::Rust),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Keyword::Let => "let",
            Keyword::Mut => "mut",
            Keyword::Def => "def",
            Keyword::Alias => "alias",
            Keyword::If => "if",
            Keyword::Else => "else",
            Keyword::Match => "match",
            Keyword::For => "for",
            Keyword::In => "in",
            Keyword::While => "while",
            Keyword::Loop => "loop",
            Keyword::Break => "break",
            Keyword::Continue => "continue",
            Keyword::Return => "return",
            Keyword::Try => "try",
            Keyword::Catch => "catch",
            Keyword::True => "true",
            Keyword::False => "false",
            Keyword::Null => "null",
            Keyword::And => "and",
            Keyword::Or => "or",
            Keyword::Xor => "xor",
            Keyword::Not => "not",
            Keyword::NotIn => "not-in",
            Keyword::StartsWith => "starts-with",
            Keyword::EndsWith => "ends-with",
            Keyword::Mod => "mod",
            Keyword::Rust => "rust",
        }
    }
}

/// One piece inside an interpolated double-quoted string (`"hello ($name)!"`).
#[derive(Clone, Debug)]
pub enum LexInterpPart<'a> {
    Literal(ARc<'a, str>, Span),
    Tokens(Scoped<'a, Vec<Token<'a>>>, Span),
}

/// Lexer token payload.
#[derive(Clone, Debug)]
pub enum TokKind<'a> {
    Kw(Keyword),
    Ident(ARc<'a, str>),
    /// Variable reference without the leading `$` (`$x` -> `"x"`).
    Var(ARc<'a, str>),
    /// Bare `$` (for `$.a.b` bare cell-path literals).
    Dollar,
    Int(i64),
    Float(f64),
    Size(i64),
    Duration(i64),
    Str(ARc<'a, str>),
    Interp(Scoped<'a, Vec<LexInterpPart<'a>>>),
    /// Captured Rust source from `rust { ... }` or `:rs ...`.
    RustCell(Scoped<'a, String>),

    // Multi-char punctuation & operators
    DotDotDot,
    DotDotLt,
    DotDot,
    PlusPlusEq,
    PlusPlus,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    StarStar,
    SlashSlash,
    EqEq,
    BangEq,
    LtEq,
    GtEq,
    EqTilde,
    BangTilde,
    FatArrow,
    QuestionDot,

    // Single-char punctuation & operators
    Pipe,
    Semi,
    Newline,
    Comma,
    Colon,
    Dot,
    Question,
    Eq,
    Plus,
    Minus,
    Star,
    Slash,
    Lt,
    Gt,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Caret,
    Tilde,
    At,
    Bang,
    /// Any other single ASCII/Unicode symbol that can appear inside unquoted command paths/args.
    Other(char),

    Eof,
}

/// A single lexical token with its source byte span.
#[derive(Clone, Debug)]
pub struct Token<'a> {
    pub kind: TokKind<'a>,
    pub span: Span,
}

/// Unit multiplier kind for numeric literals (`10mb`, `5sec`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum UnitKind {
    Size(i64),
    Duration(i64),
}

fn lookup_unit(raw: &str) -> Option<UnitKind> {
    if raw.len() > 4 || !raw.is_ascii() {
        return None;
    }
    let mut lower = [0u8; 4];
    for (slot, b) in lower.iter_mut().zip(raw.bytes()) {
        *slot = b.to_ascii_lowercase();
    }
    match lower.get(..raw.len())? {
        // Sizes (decimal SI and binary IEC, case-insensitive)
        b"b" => Some(UnitKind::Size(1)),
        b"kb" => Some(UnitKind::Size(1_000)),
        b"mb" => Some(UnitKind::Size(1_000_000)),
        b"gb" => Some(UnitKind::Size(1_000_000_000)),
        b"tb" => Some(UnitKind::Size(1_000_000_000_000)),
        b"pb" => Some(UnitKind::Size(1_000_000_000_000_000)),
        b"kib" => Some(UnitKind::Size(1_024)),
        b"mib" => Some(UnitKind::Size(1_024 * 1_024)),
        b"gib" => Some(UnitKind::Size(1_024 * 1_024 * 1_024)),
        b"tib" => Some(UnitKind::Size(1_024 * 1_024 * 1_024 * 1_024)),
        b"pib" => Some(UnitKind::Size(1_024 * 1_024 * 1_024 * 1_024 * 1_024)),

        // Durations (nanoseconds, Nushell-compatible units)
        b"ns" => Some(UnitKind::Duration(1)),
        b"us" => Some(UnitKind::Duration(1_000)),
        b"ms" => Some(UnitKind::Duration(1_000_000)),
        b"s" | b"sec" | b"secs" => Some(UnitKind::Duration(1_000_000_000)),
        b"m" | b"min" | b"mins" => Some(UnitKind::Duration(60 * 1_000_000_000)),
        b"h" | b"hr" | b"hrs" => Some(UnitKind::Duration(3_600 * 1_000_000_000)),
        b"d" | b"day" | b"days" => Some(UnitKind::Duration(86_400 * 1_000_000_000)),
        b"wk" | b"wks" => Some(UnitKind::Duration(7 * 86_400 * 1_000_000_000)),
        _ => None,
    }
}

#[inline]
fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[inline]
fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Tokenize `src` into a vector of tokens terminated by [`TokKind::Eof`].
pub fn tokenize<'a>(src: &str, alloc: Alloc<'a>) -> Result<Scoped<'a, Vec<Token<'a>>>, ShellError<'a>> {
    tokenize_with_limit(src, MAX_TOKENS, alloc)
}

pub(crate) fn tokenize_with_limit<'a>(
    src: &str,
    limit: usize,
    alloc: Alloc<'a>,
) -> Result<Scoped<'a, Vec<Token<'a>>>, ShellError<'a>> {
    // A single literal or Rust cell can consume the entire submission in one token.
    if src.len() > MAX_BYTES {
        return Err(ShellError::new(
            ErrorKind::Budget,
            Span::ZERO,
            "shell source exceeds byte limit",
            alloc,
        ));
    }
    let mut lex = Lexer::new(src, limit.min(MAX_TOKENS));
    with alloc = alloc {
        let mut out = lex.lex_until(false)?;
        let end = Span::from_usize(src.len(), src.len());
        out.inner_mut().push(Token { kind: TokKind::Eof, span: end });
        Ok(out)
    }
}

struct Lexer<'s> {
    src: &'s str,
    bytes: &'s [u8],
    pos: usize,
    depth: usize,
    remaining: usize,
    /// True when at the start of a statement (start of input, or immediately after `\n`, `;`, `{`).
    at_stmt_start: bool,
}

impl<'s> Lexer<'s> {
    fn new(src: &'s str, remaining: usize) -> Self {
        Lexer {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            depth: 0,
            remaining,
            at_stmt_start: true,
        }
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    fn peek_at(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos.checked_add(offset)?).copied()
    }

    fn text<'a>(&self, start: usize, end: usize, alloc: Alloc<'a>) -> Result<&'s str, ShellError<'a>> {
        self.src.get(start..end).ok_or_else(|| {
            ShellError::new(ErrorKind::Lex, Span::from_usize(start, end), "invalid token boundary", alloc)
        })
    }

    #[inline]
    fn skip_hws(&mut self) {
        while let Some(b) = self.peek() {
            if b == b' ' || b == b'\t' {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn charge<'a>(&mut self, alloc: Alloc<'a>) -> Result<(), ShellError<'a>> {
        self.remaining = self.remaining.checked_sub(1).ok_or_else(|| {
            ShellError::new(
                ErrorKind::Budget,
                Span::from_usize(self.pos, self.pos),
                "token count limit exceeded",
                alloc,
            )
        })?;
        Ok(())
    }

    fn lex_until<'a>(&mut self, stop_rparen: bool) -> Result<Scoped<'a, Vec<Token<'a>>>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        let mut tokens = Scoped::new(Vec::new(), alloc);
        let mut paren_depth: usize = 0;

        while self.pos < self.bytes.len() {
            self.skip_hws();
            let Some(b) = self.peek() else {
                break;
            };

            // Line continuation: `\` followed by optional horizontal whitespace and newline.
            if b == b'\\' {
                let mut probe = self.pos + 1;
                while matches!(self.bytes.get(probe), Some(b' ' | b'\t'))
                {
                    probe += 1;
                }
                if probe < self.bytes.len() && self.bytes.get(probe) == Some(&b'\r') {
                    probe += 1;
                }
                if probe < self.bytes.len() && self.bytes.get(probe) == Some(&b'\n') {
                    self.pos = probe + 1;
                    continue;
                }
            }

            // Comment `# ...` to end of line (does not consume `\n`).
            if b == b'#' {
                while let Some(c) = self.peek() {
                    if c == b'\n' {
                        break;
                    }
                    self.pos += 1;
                }
                continue;
            }

            // The closing delimiter belongs to the enclosing interpolation.
            if stop_rparen && b == b')' && paren_depth == 0 {
                break;
            }
            self.charge(alloc)?;

            if b == b'\n' || b == b'\r' {
                let start = self.pos;
                if b == b'\r' {
                    self.pos += 1;
                    if self.peek() == Some(b'\n') {
                        self.pos += 1;
                    }
                } else {
                    self.pos += 1;
                }
                tokens.inner_mut().push(Token {
                    kind: TokKind::Newline,
                    span: Span::from_usize(start, self.pos),
                });
                self.at_stmt_start = true;
                continue;
            }

            // `:rs ` or `:rs\t` REPL shorthand at statement start.
            if self.at_stmt_start && rs_shorthand(self.src, self.pos) {
                let start = self.pos;
                self.pos += 3; // consume `:rs`
                self.skip_hws();
                let code_start = self.pos;
                self.pos = match scan_rust_cell(self.src, RustStart::Line(code_start)) {
                    RustBlockScan::Closed { body_end, .. } => body_end,
                    RustBlockScan::Unclosed => return Err(ShellError::new(
                        ErrorKind::Lex, Span::from_usize(start, self.bytes.len()),
                        "incomplete `:rs` cell", alloc,
                    )),
                    RustBlockScan::Mismatch(at) => return Err(ShellError::new(
                        ErrorKind::Lex, Span::from_usize(at, at + 1),
                        "mismatched closing delimiter in Rust cell", alloc,
                    )),
                    RustBlockScan::DepthExceeded(span) => return Err(ShellError::new(
                        ErrorKind::Budget, span,
                        "maximum nesting depth exceeded inside `:rs` cell", alloc,
                    )),
                };
                let code_slice = self.text(code_start, self.pos, alloc)?.trim();
                let code = Scoped::new(String::from_str(code_slice), alloc);
                tokens.inner_mut().push(Token {
                    kind: TokKind::RustCell(code),
                    span: Span::from_usize(start, self.pos),
                });
                self.at_stmt_start = false;
                continue;
            }

            let tok = self.lex_one()?;
            if matches!(tok.kind, TokKind::LParen) {
                paren_depth = paren_depth.saturating_add(1);
            } else if matches!(tok.kind, TokKind::RParen) {
                paren_depth = paren_depth.saturating_sub(1);
            }
            self.at_stmt_start = matches!(tok.kind, TokKind::Semi | TokKind::LBrace);
            tokens.inner_mut().push(tok);
        }

        Ok(tokens)
    }

    fn lex_one<'a>(&mut self) -> Result<Token<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.pos;
        let Some(b) = self.peek() else {
            return Err(ShellError::new(ErrorKind::Lex, Span::from_usize(start, start), "expected token", alloc));
        };

        // Double-quoted string `"..."`
        if b == b'"' {
            return self.lex_double_string(start);
        }

        // Single-quoted raw string `'...'`
        if b == b'\'' {
            return self.lex_single_string(start);
        }

        // `$`: `$"..."` string, `$var`, or bare `$` (for `$.a.b`)
        if b == b'$' {
            if self.peek_at(1) == Some(b'"') {
                self.pos += 1; // skip `$`, lex_double_string expects `"` at self.pos
                return self.lex_double_string(start);
            }
            self.pos += 1;
            if self.peek().is_some_and(is_ident_start) {
                let name_start = self.pos;
                while let Some(c) = self.peek() {
                    if is_ident_continue(c) {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let name = Rc::from_str_in(self.text(name_start, self.pos, alloc)?, alloc);
                return Ok(Token {
                    kind: TokKind::Var(name),
                    span: Span::from_usize(start, self.pos),
                });
            }
            return Ok(Token {
                kind: TokKind::Dollar,
                span: Span::from_usize(start, self.pos),
            });
        }

        // Raw hash string `r#'...'#`
        if b == b'r' && self.peek_at(1) == Some(b'#') {
            if let Some(tok) = self.try_lex_raw_hash_string(start)? {
                return Ok(tok);
            }
        }

        // Numbers (int, hex, bin, oct, float, size, duration)
        if b.is_ascii_digit() {
            return self.lex_number(start);
        }

        // Identifiers, keywords, and `rust { ... }`
        if is_ident_start(b) {
            return self.lex_ident_or_kw(start);
        }

        // Multi-character operators and punctuation
        let rem = self.bytes.get(start..).unwrap_or_default();
        if rem.starts_with(b"...") {
            self.pos += 3;
            return Ok(Token { kind: TokKind::DotDotDot, span: Span::from_usize(start, self.pos) });
        }
        if rem.starts_with(b"..<") {
            self.pos += 3;
            return Ok(Token { kind: TokKind::DotDotLt, span: Span::from_usize(start, self.pos) });
        }
        if rem.starts_with(b"..=") {
            self.pos += 3;
            return Ok(Token { kind: TokKind::DotDot, span: Span::from_usize(start, self.pos) });
        }
        if rem.starts_with(b"++=") {
            self.pos += 3;
            return Ok(Token { kind: TokKind::PlusPlusEq, span: Span::from_usize(start, self.pos) });
        }
        if let &[first, second, ..] = rem {
            let two = match (first, second) {
                (b'.', b'.') => Some(TokKind::DotDot),
                (b'+', b'+') => Some(TokKind::PlusPlus),
                (b'+', b'=') => Some(TokKind::PlusEq),
                (b'-', b'=') => Some(TokKind::MinusEq),
                (b'*', b'=') => Some(TokKind::StarEq),
                (b'/', b'=') => Some(TokKind::SlashEq),
                (b'*', b'*') => Some(TokKind::StarStar),
                (b'/', b'/') => Some(TokKind::SlashSlash),
                (b'=', b'=') => Some(TokKind::EqEq),
                (b'!', b'=') => Some(TokKind::BangEq),
                (b'<', b'=') => Some(TokKind::LtEq),
                (b'>', b'=') => Some(TokKind::GtEq),
                (b'=', b'~') => Some(TokKind::EqTilde),
                (b'!', b'~') => Some(TokKind::BangTilde),
                (b'=', b'>') => Some(TokKind::FatArrow),
                (b'?', b'.') => Some(TokKind::QuestionDot),
                _ => None,
            };
            if let Some(kind) = two {
                self.pos += 2;
                return Ok(Token { kind, span: Span::from_usize(start, self.pos) });
            }
        }

        // Single-character punctuation & operators
        let single = match b {
            b'|' => Some(TokKind::Pipe),
            b';' => Some(TokKind::Semi),
            b',' => Some(TokKind::Comma),
            b':' => Some(TokKind::Colon),
            b'.' => Some(TokKind::Dot),
            b'?' => Some(TokKind::Question),
            b'=' => Some(TokKind::Eq),
            b'+' => Some(TokKind::Plus),
            b'-' => Some(TokKind::Minus),
            b'*' => Some(TokKind::Star),
            b'/' => Some(TokKind::Slash),
            b'<' => Some(TokKind::Lt),
            b'>' => Some(TokKind::Gt),
            b'(' => Some(TokKind::LParen),
            b')' => Some(TokKind::RParen),
            b'[' => Some(TokKind::LBracket),
            b']' => Some(TokKind::RBracket),
            b'{' => Some(TokKind::LBrace),
            b'}' => Some(TokKind::RBrace),
            b'^' => Some(TokKind::Caret),
            b'~' => Some(TokKind::Tilde),
            b'@' => Some(TokKind::At),
            b'!' => Some(TokKind::Bang),
            _ => None,
        };
        if let Some(kind) = single {
            self.pos += 1;
            return Ok(Token { kind, span: Span::from_usize(start, self.pos) });
        }

        // Any other UTF-8 char (can appear in unquoted command arguments or paths)
        let ch = self.text(self.pos, self.src.len(), alloc)?.chars().next().unwrap_or('\0');
        self.pos += ch.len_utf8();
        if ch.is_control() {
            return Err(ShellError::new(
                ErrorKind::Lex,
                Span::from_usize(start, self.pos),
                "unexpected control character outside a quoted string",
                alloc,
            ));
        }
        Ok(Token { kind: TokKind::Other(ch), span: Span::from_usize(start, self.pos) })
    }

    fn lex_single_string<'a>(&mut self, start: usize) -> Result<Token<'a>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        self.pos += 1; // opening `'`
        let content_start = self.pos;
        while self.pos < self.bytes.len() {
            if self.bytes.get(self.pos) == Some(&b'\'') {
                let content = Rc::from_str_in(self.text(content_start, self.pos, alloc)?, alloc);
                self.pos += 1; // closing `'`
                return Ok(Token {
                    kind: TokKind::Str(content),
                    span: Span::from_usize(start, self.pos),
                });
            }
            self.pos += 1;
        }
        Err(ShellError::new(
            ErrorKind::Lex,
            Span::from_usize(start, self.pos),
            "unterminated single-quoted string",
            alloc,
        ))
    }

    fn try_lex_raw_hash_string<'a>(&mut self, start: usize) -> Result<Option<Token<'a>>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        let mut hashes = 0usize;
        let mut p = self.pos + 1;
        while p < self.bytes.len() && self.bytes.get(p) == Some(&b'#') {
            hashes += 1;
            p += 1;
            if hashes > MAX_RAW_HASHES {
                return Err(ShellError::new(
                    ErrorKind::Budget,
                    Span::from_usize(start, p),
                    "raw string delimiter exceeds maximum `#` count",
                    alloc,
                ));
            }
        }
        if hashes == 0 || p >= self.bytes.len() || self.bytes.get(p) != Some(&b'\'') {
            return Ok(None);
        }
        p += 1; // opening `'`
        let content_start = p;
        while p < self.bytes.len() {
            if self.bytes.get(p) == Some(&b'\'') {
                let mut matched = 0usize;
                while matched < hashes
                    && p + 1 + matched < self.bytes.len()
                    && self.bytes.get(p + 1 + matched) == Some(&b'#')
                {
                    matched += 1;
                }
                if matched == hashes {
                    let content = Rc::from_str_in(self.text(content_start, p, alloc)?, alloc);
                    self.pos = p + 1 + hashes;
                    return Ok(Some(Token {
                        kind: TokKind::Str(content),
                        span: Span::from_usize(start, self.pos),
                    }));
                }
            }
            p += 1;
        }
        Err(ShellError::new(
            ErrorKind::Lex,
            Span::from_usize(start, self.bytes.len()),
            "unterminated raw string",
            alloc,
        ))
    }

    fn lex_double_string<'a>(&mut self, start: usize) -> Result<Token<'a>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        if self.depth >= MAX_LEX_DEPTH {
            return Err(ShellError::new(
                ErrorKind::Budget,
                Span::from_usize(start, self.pos),
                "string interpolation nesting depth exceeded",
                alloc,
            ));
        }
        self.pos += 1; // opening `"`
        let mut parts = Scoped::new(Vec::new(), alloc);
        let mut buf = Scoped::new(String::new(), alloc);
        let mut lit_start = self.pos;
        let mut has_interp = false;

        while let Some(b) = self.peek() {
            if b == b'"' {
                let lit_end = self.pos;
                self.pos += 1; // closing `"`
                if !has_interp {
                    let text = Rc::from_str_in(buf.as_str(), alloc);
                    return Ok(Token {
                        kind: TokKind::Str(text),
                        span: Span::from_usize(start, self.pos),
                    });
                }
                if !buf.as_str().is_empty() {
                    parts.inner_mut().push(LexInterpPart::Literal(
                        Rc::from_str_in(buf.as_str(), alloc),
                        Span::from_usize(lit_start, lit_end),
                    ));
                }
                return Ok(Token {
                    kind: TokKind::Interp(parts),
                    span: Span::from_usize(start, self.pos),
                });
            }

            if b == b'\\' {
                let esc_start = self.pos;
                self.pos += 1;
                let Some(next) = self.peek() else {
                    return Err(ShellError::new(
                        ErrorKind::Lex,
                        Span::from_usize(esc_start, self.pos),
                        "unterminated escape sequence in string",
                        alloc,
                    ));
                };
                self.pos += 1;
                match next {
                    b'"' => buf.inner_mut().push('"'),
                    b'\\' => buf.inner_mut().push('\\'),
                    b'n' => buf.inner_mut().push('\n'),
                    b't' => buf.inner_mut().push('\t'),
                    b'r' => buf.inner_mut().push('\r'),
                    b'(' => buf.inner_mut().push('('),
                    b'\'' => buf.inner_mut().push('\''),
                    b'0' => buf.inner_mut().push('\0'),
                    b'/' => buf.inner_mut().push('/'),
                    _ => {
                        while !self.src.is_char_boundary(self.pos) {
                            self.pos += 1;
                        }
                        return Err(ShellError::new(
                            ErrorKind::Lex,
                            Span::from_usize(esc_start, self.pos),
                            "unknown escape sequence in double-quoted string",
                            alloc,
                        )
                        .with_help("use single quotes `'...'` for raw strings without escapes", alloc));
                    }
                }
                continue;
            }

            if b == b'(' {
                has_interp = true;
                if !buf.as_str().is_empty() {
                    parts.inner_mut().push(LexInterpPart::Literal(
                        Rc::from_str_in(buf.as_str(), alloc),
                        Span::from_usize(lit_start, self.pos),
                    ));
                    buf.inner_mut().clear();
                }
                let interp_start = self.pos;
                self.pos += 1; // consume `(`
                // Even an empty interpolation allocates a part. Charge it and
                // its contents to the same submission as the enclosing string.
                self.charge(alloc)?;
                self.depth += 1;
                self.at_stmt_start = false;
                let inner_tokens = self.lex_until(true)?;
                self.depth -= 1;
                if self.peek() != Some(b')') {
                    return Err(ShellError::new(
                        ErrorKind::Lex,
                        Span::from_usize(interp_start, self.pos),
                        "unterminated `(...)` interpolation inside double-quoted string",
                        alloc,
                    )
                    .with_help("escape a literal parenthesis as `\\(`", alloc));
                }
                self.pos += 1; // consume `)`
                parts.inner_mut().push(LexInterpPart::Tokens(
                    inner_tokens,
                    Span::from_usize(interp_start, self.pos),
                ));
                lit_start = self.pos;
                continue;
            }

            // Copy one full UTF-8 character.
            let ch = self.text(self.pos, self.src.len(), alloc)?.chars().next().unwrap_or('\0');
            buf.inner_mut().push(ch);
            self.pos += ch.len_utf8();
        }

        Err(ShellError::new(
            ErrorKind::Lex,
            Span::from_usize(start, self.pos),
            "unterminated double-quoted string",
            alloc,
        ))
    }

    fn lex_number<'a>(&mut self, start: usize) -> Result<Token<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        // Radix prefixes: 0x, 0b (only if followed by binary digits so `0b` = 0 bytes), 0o
        if let (Some(b'0'), Some(prefix)) = (self.peek(), self.peek_at(1)) {
            let radix = match prefix {
                b'x' | b'X' => Some(16u32),
                b'b' | b'B'
                    if self.peek_at(2).is_some_and(|c| c == b'0' || c == b'1' || c == b'_') =>
                {
                    Some(2u32)
                }
                b'o' | b'O' => Some(8u32),
                _ => None,
            };
            if let Some(radix) = radix {
                self.pos += 2;
                let digits_start = self.pos;
                while let Some(c) = self.peek() {
                    let ok = match radix {
                        16 => c.is_ascii_hexdigit() || c == b'_',
                        2 => c == b'0' || c == b'1' || c == b'_',
                        8 => (b'0'..=b'7').contains(&c) || c == b'_',
                        _ => false,
                    };
                    if ok {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let digits = self.text(digits_start, self.pos, alloc)?;
                let val = parse_i64_radix(digits, radix).ok_or_else(
                    || {
                        ShellError::new(
                            ErrorKind::Lex,
                            Span::from_usize(start, self.pos),
                            "invalid integer literal",
                            alloc,
                        )
                    },
                )?;
                return Ok(Token {
                    kind: TokKind::Int(val),
                    span: Span::from_usize(start, self.pos),
                });
            }
        }

        // Decimal integer part
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() || c == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }

        let mut is_float = false;

        // Fractional part: `.` followed immediately by an ASCII digit (so `1..10` stays Int + DotDot).
        if self.peek() == Some(b'.')
            && self.peek_at(1).is_some_and(|c| c.is_ascii_digit())
        {
            is_float = true;
            self.pos += 1; // consume `.`
            while let Some(c) = self.peek() {
                if c.is_ascii_digit() || c == b'_' {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }

        // Exponent part: `e`/`E` (+ optional `+`/`-`) followed by at least one ASCII digit.
        if matches!(self.peek(), Some(b'e' | b'E')) {
            let mut probe = self.pos + 1;
            if matches!(self.bytes.get(probe), Some(b'+' | b'-')) {
                probe += 1;
            }
            if self.bytes.get(probe).is_some_and(|c| c.is_ascii_digit()) {
                is_float = true;
                self.pos = probe;
                while let Some(c) = self.peek() {
                    if c.is_ascii_digit() || c == b'_' {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
            }
        }

        let num_end = self.pos;
        let number = self.text(start, num_end, alloc)?;

        // Optional unit suffix (`kb`, `MiB`, `ms`, `sec`, etc.).
        if self.peek().is_some_and(|c| c.is_ascii_alphabetic()) {
            let unit_start = self.pos;
            let mut probe = self.pos;
            while self.bytes.get(probe).is_some_and(u8::is_ascii_alphabetic) {
                probe += 1;
            }
            let unit_str = self.text(unit_start, probe, alloc)?;
            if let Some(unit) = lookup_unit(unit_str) {
                self.pos = probe;
                let span = Span::from_usize(start, self.pos);
                let scaled = if is_float {
                    let f = parse_f64_clean(number).ok_or_else(|| {
                        ShellError::new(ErrorKind::Lex, span, "invalid float literal", alloc)
                    })?;
                    let mult = match unit {
                        UnitKind::Size(m) | UnitKind::Duration(m) => crate::int_float(m),
                    };
                    crate::builtins::checked_integer(f * mult).ok_or_else(|| {
                        ShellError::new(
                            ErrorKind::Overflow,
                            span,
                            "unit literal overflows 64-bit signed integer",
                            alloc,
                        )
                    })?
                } else {
                    let n = parse_i64_radix(number, 10).ok_or_else(|| {
                        ShellError::new(ErrorKind::Lex, span, "invalid integer literal", alloc)
                    })?;
                    let mult = match unit {
                        UnitKind::Size(m) | UnitKind::Duration(m) => m,
                    };
                    n.checked_mul(mult).ok_or_else(|| {
                        ShellError::new(
                            ErrorKind::Overflow,
                            span,
                            "unit literal overflows 64-bit signed integer",
                            alloc,
                        )
                    })?
                };
                let kind = match unit {
                    UnitKind::Size(_) => TokKind::Size(scaled),
                    UnitKind::Duration(_) => TokKind::Duration(scaled),
                };
                return Ok(Token { kind, span });
            }
        }

        let span = Span::from_usize(start, num_end);
        if is_float {
            let f = parse_f64_clean(number).ok_or_else(|| {
                ShellError::new(ErrorKind::Lex, span, "invalid float literal", alloc)
            })?;
            Ok(Token { kind: TokKind::Float(f), span })
        } else {
            let n = parse_i64_radix(number, 10).ok_or_else(|| {
                ShellError::new(ErrorKind::Lex, span, "invalid integer literal", alloc)
            })?;
            Ok(Token { kind: TokKind::Int(n), span })
        }
    }

    fn lex_ident_or_kw<'a>(&mut self, start: usize) -> Result<Token<'a>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        self.pos += 1;
        while let Some(c) = self.peek() {
            if is_ident_continue(c) {
                self.pos += 1;
            } else if c == b'-' && self.peek_at(1).is_some_and(is_ident_continue) {
                // Allow hyphenated identifiers like `sort-by`, `not-in`, `starts-with`.
                self.pos += 1;
            } else {
                break;
            }
        }
        let text = self.text(start, self.pos, alloc)?;
        if let Some(kw) = Keyword::from_name(text) {
            if kw == Keyword::Rust {
                // Check if `rust` is followed by optional horizontal whitespace and `{`.
                let mut probe = self.pos;
                while matches!(self.bytes.get(probe), Some(b' ' | b'\t'))
                {
                    probe += 1;
                }
                if self.bytes.get(probe) == Some(&b'{') {
                    let brace_open = probe;
                    match scan_rust_cell(self.src, RustStart::Brace(brace_open)) {
                        RustBlockScan::Closed { body_start, body_end, close_end } => {
                            self.pos = close_end;
                            let code = Scoped::new(
                                String::from_str(self.text(body_start, body_end, alloc)?.trim()),
                                alloc,
                            );
                            return Ok(Token {
                                kind: TokKind::RustCell(code),
                                span: Span::from_usize(start, close_end),
                            });
                        }
                        RustBlockScan::Unclosed => {
                            return Err(ShellError::new(
                                ErrorKind::Lex,
                                Span::from_usize(start, self.bytes.len()),
                                "unterminated `rust { ... }` block",
                                alloc,
                            ));
                        }
                        RustBlockScan::Mismatch(at) => {
                            return Err(ShellError::new(
                                ErrorKind::Lex, Span::from_usize(at, at + 1),
                                "mismatched closing delimiter in Rust cell", alloc,
                            ));
                        }
                        RustBlockScan::DepthExceeded(span) => {
                            return Err(ShellError::new(
                                ErrorKind::Budget,
                                span,
                                "maximum nesting depth exceeded inside `rust { ... }` block",
                                alloc,
                            ));
                        }
                    }
                }
            }
            return Ok(Token {
                kind: TokKind::Kw(kw),
                span: Span::from_usize(start, self.pos),
            });
        }
        Ok(Token {
            kind: TokKind::Ident(Rc::from_str_in(text, alloc)),
            span: Span::from_usize(start, self.pos),
        })
    }
}

fn clean_number<'a>(s: &str, buf: &'a mut [u8]) -> Option<&'a str> {
    let mut len = 0usize;
    for b in s.bytes() {
        if b == b'_' {
            continue;
        }
        *buf.get_mut(len)? = b;
        len += 1;
    }
    if len == 0 {
        return None;
    }
    core::str::from_utf8(buf.get(..len)?).ok()
}

fn parse_i64_radix(s: &str, radix: u32) -> Option<i64> {
    let mut buf = [0u8; 128];
    let clean = clean_number(s, &mut buf)?;
    i64::from_str_radix(clean, radix).ok()
}

fn parse_f64_clean(s: &str) -> Option<f64> {
    let mut buf = [0u8; 128];
    let clean = clean_number(s, &mut buf)?;
    let val = clean.parse::<f64>().ok()?;
    if val.is_finite() { Some(val) } else { None }
}

fn rs_shorthand(src: &str, pos: usize) -> bool {
    src.get(pos..).is_some_and(|s| s.starts_with(":rs ") || s.starts_with(":rs\t"))
}

fn starts_rust_keyword(src: &str, keyword: &str) -> bool {
    src.strip_prefix(keyword).is_some_and(|tail| {
        !tail.chars().next().is_some_and(|c| c == '_' || c.is_alphanumeric())
    })
}

enum RustStart {
    Brace(usize),
    Line(usize),
}

/// Result of scanning a raw Rust cell.
enum RustBlockScan {
    Closed {
        body_start: usize,
        body_end: usize,
        close_end: usize,
    },
    Unclosed,
    Mismatch(usize),
    DepthExceeded(Span),
}

const MAX_RUST_BRACE_DEPTH: usize = 256;

/// Scan a braced cell or a logical `:rs` line,
/// respecting Rust comments (`//`, nested `/* ... */`), normal/byte/raw strings,
/// char literals (`'{'`, `'\''`, `'\u{7b}'`), and lifetimes (`'a`, `'static`).
fn scan_rust_cell(src: &str, start: RustStart) -> RustBlockScan {
    let bytes = src.as_bytes();
    let (body_start, line) = match start {
        RustStart::Brace(open) => (open + 1, false),
        RustStart::Line(pos) => (pos, true),
    };
    let mut i = body_start;
    let mut depth = usize::from(!line);
    // A closing bracket must never discharge an open brace (or vice versa).
    let mut expected = [b'}'; MAX_RUST_BRACE_DEPTH];
    let mut needs_rhs = false;
    let mut after_dot = false;
    let mut after_comptime = false;
    let mut modifier_break = None;
    let mut needs_body = false;

    'cell: while let Some(&b) = bytes.get(i) {
        if line && b.is_ascii_whitespace() {
            if matches!(b, b'\n' | b'\r') && depth == 0 && !needs_rhs && !needs_body && modifier_break.is_none() {
                // Comments may separate the modifier from fn across lines. Remember
                // the command boundary until the next significant token confirms it.
                if after_comptime && src.get(i..).is_some_and(|tail| {
                    let next = tail.trim_start();
                    next.starts_with("//") || next.starts_with("/*")
                }) {
                    modifier_break = Some(i);
                    i += 1;
                    continue;
                }
                if let Some(next) = src.get(i..).map(str::trim_start).filter(|s| {
                    // A shell field path such as `.match.name` is a separate command.
                    (after_comptime && starts_rust_keyword(s, "fn"))
                        || s.starts_with("|>") || s.strip_prefix(".match").is_some_and(|rest| {
                        let rest = rest.trim_start();
                        rest.is_empty() || rest.starts_with('{')
                            || rest.starts_with("//") || rest.starts_with("/*")
                    })
                }) {
                    i = src.len() - next.len();
                    continue;
                }
                return RustBlockScan::Closed { body_start, body_end: i, close_end: i };
            }
            i += 1;
            continue;
        }

        // Line comment `// ...`
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i += 2;
            while i < bytes.len() && !matches!(bytes.get(i), Some(b'\n' | b'\r')) {
                i += 1;
            }
            continue;
        }

        // Nested block comment `/* ... */`
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            let mut cdepth: usize = 1;
            while i < bytes.len() && cdepth > 0 {
                if bytes.get(i) == Some(&b'/') && bytes.get(i + 1) == Some(&b'*') {
                    if cdepth >= MAX_RUST_BRACE_DEPTH {
                        if modifier_break.is_some() {
                            break 'cell;
                        }
                        return RustBlockScan::DepthExceeded(Span::from_usize(i, i + 2));
                    }
                    cdepth += 1;
                    i += 2;
                } else if bytes.get(i) == Some(&b'*') && bytes.get(i + 1) == Some(&b'/') {
                    cdepth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if cdepth > 0 {
                if modifier_break.is_some() {
                    break;
                }
                return RustBlockScan::Unclosed;
            }
            continue;
        }

        // Only significant Rust tokens decide whether a shorthand line continues.
        if line {
            // A balanced parameter list or return type does not end a function.
            // Only a top-level body (or terminating semicolon) ends its header.
            if depth == 0 {
                if after_comptime && src.get(i..).is_some_and(|s| starts_rust_keyword(s, "fn")) {
                    modifier_break = None;
                    needs_body = true;
                } else if modifier_break.is_some() {
                    break;
                } else if matches!(b, b'{' | b';') {
                    needs_body = false;
                }
                after_comptime = b == b'c' && !after_dot
                    && !src.get(..i).and_then(|s| s.chars().next_back())
                        .is_some_and(|c| c == '_' || c == '#' || c.is_alphanumeric())
                    && src.get(i..).is_some_and(|s| starts_rust_keyword(s, "comptime"));
                if after_comptime {
                    needs_rhs = false;
                    i += "comptime".len();
                    continue;
                }
            }
            if b == b'|' && bytes.get(i + 1) == Some(&b'>') {
                needs_rhs = true;
                after_dot = false;
                i += 2;
                continue;
            }
            // A pipe can also supply the scrutinee directly: `x |> match { ... }`.
            if (after_dot || needs_rhs) && src.get(i..).is_some_and(|s| starts_rust_keyword(s, "match")) {
                needs_rhs = true;
                after_dot = false;
                i += 5;
                continue;
            }
            needs_rhs = false;
            after_dot = b == b'.';
        }

        // Raw Rust string: `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`
        if (b == b'r' || ((b == b'b' || b == b'c') && bytes.get(i + 1) == Some(&b'r')))
            && (i == 0 || !bytes.get(i - 1).copied().is_some_and(is_ident_continue))
        {
            let r_pos = if b == b'r' { i } else { i + 1 };
            let mut p = r_pos + 1;
            let mut hashes = 0usize;
            // Rust permits longer delimiters than shell raw strings. Stopping
            // early would expose braces inside the literal to the shell.
            while p < bytes.len() && bytes.get(p) == Some(&b'#') {
                hashes += 1;
                p += 1;
            }
            if bytes.get(p) == Some(&b'"') {
                p += 1;
                let mut closed = false;
                while p < bytes.len() {
                    if bytes.get(p) == Some(&b'"') {
                        let mut m = 0usize;
                        while m < hashes && bytes.get(p + 1 + m) == Some(&b'#') {
                            m += 1;
                        }
                        if m == hashes {
                            i = p + 1 + hashes;
                            closed = true;
                            break;
                        }
                    }
                    p += 1;
                }
                if !closed {
                    return RustBlockScan::Unclosed;
                }
                continue;
            }
        }

        // Normal or byte/c string literal `"..."`
        if b == b'"' {
            i += 1;
            let mut closed = false;
            while i < bytes.len() {
                if bytes.get(i) == Some(&b'\\') {
                    i = (i + 2).min(bytes.len());
                } else if bytes.get(i) == Some(&b'"') {
                    i += 1;
                    closed = true;
                    break;
                } else {
                    i += 1;
                }
            }
            if !closed {
                return RustBlockScan::Unclosed;
            }
            continue;
        }

        // Char literal vs lifetime: `'x'`, `'\''`, `'\u{7b}'` vs `'a`, `'static`
        if b == b'\'' {
            if bytes.get(i + 1) == Some(&b'\\') {
                // Escaped char literal: scan until closing `'` (bounded to 16 bytes for `\u{10FFFF}`).
                // Skip the escaped byte, including an escaped backslash or apostrophe.
                let mut p = i + 3;
                let limit = (i + 20).min(bytes.len());
                let mut found = false;
                while p < limit {
                    if bytes.get(p) == Some(&b'\\') {
                        p += 2;
                    } else if bytes.get(p) == Some(&b'\'') {
                        i = p + 1;
                        found = true;
                        break;
                    } else if bytes.get(p) == Some(&b'\n') {
                        break;
                    } else {
                        p += 1;
                    }
                }
                if found {
                    continue;
                }
            } else if i + 1 < bytes.len()
                && bytes.get(i + 1) != Some(&b'\'')
                && bytes.get(i + 1) != Some(&b'\n')
            {
                if let Some(ch) = src.get(i + 1..).and_then(|s| s.chars().next()) {
                    if bytes.get(i + 1 + ch.len_utf8()) == Some(&b'\'') {
                        i += ch.len_utf8() + 2;
                        continue;
                    }
                }
            }
            // Otherwise it is a lifetime (`'a`, `'static`, `'_`); just advance past `'`.
            i += 1;
            continue;
        }

        if matches!(b, b'{' | b'(' | b'[') {
            let Some(slot) = expected.get_mut(depth) else {
                return RustBlockScan::DepthExceeded(Span::from_usize(i, i + 1));
            };
            *slot = match b {
                b'(' => b')',
                b'[' => b']',
                _ => b'}',
            };
            depth += 1;
            i += 1;
            continue;
        }

        if matches!(b, b'}' | b')' | b']') {
            if depth == 0 || expected.get(depth - 1) != Some(&b) {
                return RustBlockScan::Mismatch(i);
            }
            depth -= 1;
            if depth == 0 && !line {
                return RustBlockScan::Closed {
                    body_start,
                    body_end: i,
                    close_end: i + 1,
                };
            }
            i += 1;
            continue;
        }

        i += 1;
    }

    if let Some(end) = modifier_break {
        RustBlockScan::Closed { body_start, body_end: end, close_end: end }
    } else if line && depth == 0 && !needs_rhs && !needs_body {
        RustBlockScan::Closed { body_start, body_end: i, close_end: i }
    } else {
        RustBlockScan::Unclosed
    }
}

/// Returns `true` if `src` is syntactically incomplete and should continue onto a new line
/// in the interactive shell editor:
/// - unclosed `{`, `[`, or `(`,
/// - unclosed `"..."`, `'...'`, `r#'...'#`, or `rust { ... }`,
/// - unfinished `:rs` delimiters, `comptime fn` headers, `|>` or postfix `.match`,
/// - or ends with a trailing `|` or `\` (ignoring trailing spaces/tabs/comments).
pub fn is_incomplete(src: &str) -> bool {
    // Once full, the editor must submit the input so the lexer can diagnose it.
    src.len() < MAX_BYTES
        && matches!(is_incomplete_inner(src, 0, 0), IncompleteScan::NeedMore)
}

enum IncompleteScan {
    Complete(usize),
    NeedMore,
    // More input cannot fix a mismatched delimiter or depth violation.
    Invalid,
}

fn is_incomplete_inner(src: &str, start: usize, depth: usize) -> IncompleteScan {
    let limit = src.len();
    let bytes = src.as_bytes();
    let mut i = start;
    let mut brace_depth: usize = 0;
    let mut bracket_depth: usize = 0;
    let mut paren_depth: usize = 0;
    let mut at_stmt_start = depth == 0;
    let mut trailing_pipe = false;
    let mut trailing_backslash = false;

    while let Some(&b) = bytes.get(i) {

        // Horizontal whitespace does not clear trailing pipe/backslash state.
        if b == b' ' || b == b'\t' {
            i += 1;
            continue;
        }

        // Comment `# ...` to end of line: does not clear trailing `|` before comment.
        if b == b'#' {
            while i < limit && bytes.get(i) != Some(&b'\n') {
                i += 1;
            }
            continue;
        }

        // Newline clears trailing backslash (it continued the line!) and resets statement start.
        if b == b'\n' || b == b'\r' {
            trailing_backslash = false;
            at_stmt_start = true;
            i += 1;
            continue;
        }

        // Inside nested string interpolation, `)` at depth 0 closes the interpolation.
        if depth > 0 && b == b')' && paren_depth == 0 && brace_depth == 0 && bracket_depth == 0 {
            return IncompleteScan::Complete(i);
        }

        // Trailing backslash check (line continuation if followed by newline, incomplete if at EOF).
        if b == b'\\' {
            let mut probe = i + 1;
            while matches!(bytes.get(probe), Some(b' ' | b'\t')) {
                probe += 1;
            }
            if probe >= limit {
                trailing_backslash = true;
                i = probe;
                break;
            }
            if bytes.get(probe) == Some(&b'\r') {
                probe += 1;
            }
            if probe < limit && bytes.get(probe) == Some(&b'\n') {
                i = probe + 1;
                trailing_backslash = false;
                continue;
            }
            trailing_pipe = false;
            trailing_backslash = false;
            at_stmt_start = false;
            i += 1;
            continue;
        }

        if at_stmt_start && rs_shorthand(src, i) {
            i = match scan_rust_cell(src, RustStart::Line(i + 3)) {
                RustBlockScan::Closed { close_end, .. } => close_end,
                RustBlockScan::Unclosed => return IncompleteScan::NeedMore,
                RustBlockScan::Mismatch(_) | RustBlockScan::DepthExceeded(_) => return IncompleteScan::Invalid,
            };
            trailing_pipe = false;
            trailing_backslash = false;
            at_stmt_start = false;
            continue;
        }

        // Single-quoted string
        if b == b'\'' {
            trailing_pipe = false;
            trailing_backslash = false;
            at_stmt_start = false;
            i += 1;
            let mut closed = false;
            while i < limit {
                if bytes.get(i) == Some(&b'\'') {
                    i += 1;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return IncompleteScan::NeedMore;
            }
            continue;
        }

        // Double-quoted string (`"..."` or `$"..."`)
        if b == b'"' || (b == b'$' && bytes.get(i + 1) == Some(&b'"')) {
            if depth >= MAX_LEX_DEPTH {
                return IncompleteScan::Invalid;
            }
            trailing_pipe = false;
            trailing_backslash = false;
            at_stmt_start = false;
            if b == b'$' {
                i += 1;
            }
            i += 1; // opening `"`
            let mut closed = false;
            while i < limit {
                if bytes.get(i) == Some(&b'\\') {
                    if i + 1 >= limit {
                        return IncompleteScan::NeedMore;
                    }
                    i += 2;
                } else if bytes.get(i) == Some(&b'(') {
                    match is_incomplete_inner(src, i + 1, depth + 1) {
                        IncompleteScan::Complete(end) => i = end + 1,
                        IncompleteScan::NeedMore => return IncompleteScan::NeedMore,
                        IncompleteScan::Invalid => return IncompleteScan::Invalid,
                    }
                } else if bytes.get(i) == Some(&b'"') {
                    i += 1;
                    closed = true;
                    break;
                } else {
                    i += 1;
                }
            }
            if !closed {
                return IncompleteScan::NeedMore;
            }
            continue;
        }

        // Raw hash string `r#'...'#`
        if b == b'r' && bytes.get(i + 1) == Some(&b'#') {
            let mut p = i + 1;
            let mut hashes = 0usize;
            while p < limit && bytes.get(p) == Some(&b'#') && hashes <= MAX_RAW_HASHES {
                hashes += 1;
                p += 1;
            }
            if hashes > MAX_RAW_HASHES {
                return IncompleteScan::Invalid;
            }
            if hashes > 0 && p < limit && bytes.get(p) == Some(&b'\'') {
                trailing_pipe = false;
                trailing_backslash = false;
                at_stmt_start = false;
                p += 1;
                let mut closed = false;
                while p < limit {
                    if bytes.get(p) == Some(&b'\'') {
                        let mut m = 0usize;
                        while m < hashes && p + 1 + m < limit && bytes.get(p + 1 + m) == Some(&b'#') {
                            m += 1;
                        }
                        if m == hashes {
                            i = p + 1 + hashes;
                            closed = true;
                            break;
                        }
                    }
                    p += 1;
                }
                if !closed {
                    return IncompleteScan::NeedMore;
                }
                continue;
            }
        }

        // Identifier / keyword (specifically `rust { ... }`)
        if is_ident_start(b) {
            let id_start = i;
            i += 1;
            while i < limit {
                if bytes.get(i).copied().is_some_and(is_ident_continue) {
                    i += 1;
                } else if bytes.get(i) == Some(&b'-') && bytes.get(i + 1).is_some_and(|&c| is_ident_continue(c))
                {
                    i += 1;
                } else {
                    break;
                }
            }
            trailing_pipe = false;
            trailing_backslash = false;
            at_stmt_start = false;
            if src.get(id_start..i) == Some("rust") {
                let mut probe = i;
                while matches!(bytes.get(probe), Some(b' ' | b'\t')) {
                    probe += 1;
                }
                if probe < limit && bytes.get(probe) == Some(&b'{') {
                    match scan_rust_cell(src, RustStart::Brace(probe)) {
                        RustBlockScan::Closed { close_end, .. } => {
                            i = close_end;
                        }
                        RustBlockScan::Unclosed => {
                            return IncompleteScan::NeedMore;
                        }
                        RustBlockScan::Mismatch(_) | RustBlockScan::DepthExceeded(_) => return IncompleteScan::Invalid,
                    }
                }
            }
            continue;
        }

        match b {
            b'{' => {
                brace_depth = brace_depth.saturating_add(1);
                trailing_pipe = false;
                trailing_backslash = false;
                at_stmt_start = true;
            }
            b'}' => {
                brace_depth = brace_depth.saturating_sub(1);
                trailing_pipe = false;
                trailing_backslash = false;
                at_stmt_start = false;
            }
            b'[' => {
                bracket_depth = bracket_depth.saturating_add(1);
                trailing_pipe = false;
                trailing_backslash = false;
                at_stmt_start = false;
            }
            b']' => {
                bracket_depth = bracket_depth.saturating_sub(1);
                trailing_pipe = false;
                trailing_backslash = false;
                at_stmt_start = false;
            }
            b'(' => {
                paren_depth = paren_depth.saturating_add(1);
                trailing_pipe = false;
                trailing_backslash = false;
                at_stmt_start = false;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                trailing_pipe = false;
                trailing_backslash = false;
                at_stmt_start = false;
            }
            b'|' => {
                trailing_pipe = true;
                trailing_backslash = false;
                at_stmt_start = false;
            }
            b';' => {
                trailing_pipe = false;
                trailing_backslash = false;
                at_stmt_start = true;
            }
            _ => {
                trailing_pipe = false;
                trailing_backslash = false;
                at_stmt_start = false;
            }
        }
        i += 1;
    }

    // At EOF any nested scan still needs its closing interpolation delimiter.
    let incomplete = depth > 0
        || brace_depth > 0
        || bracket_depth > 0
        || paren_depth > 0
        || trailing_pipe
        || trailing_backslash;
    if incomplete { IncompleteScan::NeedMore } else { IncompleteScan::Complete(i) }
}

impl RustBlockScan {
    // Both cell syntaxes retain the valid prefix and mark the offending delimiter.
    fn highlight(self, start: usize, limit: usize, out: &mut Vec<HighlightSpan>) -> usize
    using alloc: Alloc<'_>
    {
        let (span, next, kind) = match self {
            Self::Closed { body_end, close_end, .. } => {
                (Span::from_usize(body_end, close_end), close_end, HighlightKind::Punct)
            }
            Self::Mismatch(at) => (Span::from_usize(at, at + 1), at + 1, HighlightKind::Error),
            Self::DepthExceeded(span) => (span, limit, HighlightKind::Error),
            Self::Unclosed => (Span::from_usize(limit, limit), limit, HighlightKind::RustCode),
        };
        let body = Span::new(u32::try_from(start).unwrap_or(u32::MAX), span.start);
        if !body.is_empty() {
            out.push(HighlightSpan { kind: HighlightKind::RustCode, span: body });
        }
        if !span.is_empty() {
            out.push(HighlightSpan { kind, span });
        }
        next
    }
}

/// Infallible live syntax highlighter for the GUI shell editor.
///
/// Never fails even on partial or malformed input; malformed runs emit [`HighlightKind::Error`].
pub fn highlight<'a>(src: &str, alloc: Alloc<'a>) -> Scoped<'a, Vec<HighlightSpan>> {
    let mut out = Scoped::new(Vec::new(), alloc);
    if src.len() > MAX_BYTES {
        // Mark just the first scalar that crosses the budget. Both offsets
        // fit in a Span even when the full source length does not.
        let mut start = MAX_BYTES;
        while !src.is_char_boundary(start) {
            start -= 1;
        }
        let mut end = MAX_BYTES + 1;
        while !src.is_char_boundary(end) {
            end += 1;
        }
        with alloc = alloc {
            out.inner_mut().push(HighlightSpan {
                kind: HighlightKind::Error,
                span: Span::from_usize(start, end),
            });
        }
        return out;
    }
    with alloc = alloc { highlight_range(src, 0, 0, out.inner_mut()); }
    // The last segment can emit multiple spans in one iteration.
    out.inner_mut().truncate(MAX_TOKENS);
    out
}

fn highlight_range(
    src: &str,
    start: usize,
    depth: usize,
    out: &mut Vec<HighlightSpan>,
) -> usize using alloc: Alloc<'_> {
    let limit = src.len();
    let bytes = src.as_bytes();
    let mut i = start;
    let mut expect_cmd = true;
    let mut at_stmt_start = depth == 0;
    let mut in_cmd_args = false;
    let mut paren_depth: usize = 0;

    while out.len() < MAX_TOKENS {
        let Some(&b) = bytes.get(i) else { break };

        // Horizontal whitespace
        if b == b' ' || b == b'\t' {
            i += 1;
            continue;
        }

        // Newline
        if b == b'\n' || b == b'\r' {
            i += 1;
            expect_cmd = true;
            at_stmt_start = true;
            in_cmd_args = false;
            continue;
        }

        // Inside string interpolation, `)` at paren_depth 0 ends the interpolation.
        if depth > 0 && b == b')' && paren_depth == 0 {
            return i;
        }

        // Comment `# ...`
        if b == b'#' {
            let cstart = i;
            while i < limit && bytes.get(i) != Some(&b'\n') {
                i += 1;
            }
            out.push(HighlightSpan {
                kind: HighlightKind::Comment,
                span: Span::from_usize(cstart, i),
            });
            continue;
        }

        if at_stmt_start && rs_shorthand(src, i) {
            out.push(HighlightSpan {
                kind: HighlightKind::Keyword,
                span: Span::from_usize(i, i + 3),
            });
            i += 3;
            while matches!(bytes.get(i), Some(b' ' | b'\t')) {
                i += 1;
            }
            i = scan_rust_cell(src, RustStart::Line(i)).highlight(i, limit, out);
            expect_cmd = false;
            at_stmt_start = false;
            in_cmd_args = false;
            continue;
        }

        // Forced external `^cmd`
        if b == b'^' && expect_cmd {
            let cmd_start = i;
            i += 1;
            while let Some(&c) = bytes.get(i) {
                if is_ident_continue(c) || c == b'-' || c == b'/' || c == b'.' || c == b'~' {
                    i += 1;
                } else {
                    break;
                }
            }
            out.push(HighlightSpan {
                kind: HighlightKind::Command,
                span: Span::from_usize(cmd_start, i),
            });
            expect_cmd = false;
            at_stmt_start = false;
            in_cmd_args = true;
            continue;
        }

        // Single-quoted raw string
        if b == b'\'' {
            let sstart = i;
            i += 1;
            let mut closed = false;
            while i < limit {
                if bytes.get(i) == Some(&b'\'') {
                    i += 1;
                    closed = true;
                    break;
                }
                i += 1;
            }
            out.push(HighlightSpan {
                kind: if closed { HighlightKind::String } else { HighlightKind::Error },
                span: Span::from_usize(sstart, i),
            });
            expect_cmd = false;
            at_stmt_start = false;
            continue;
        }

        // Double-quoted string (`"..."` or `$"..."`) with interpolation highlighting
        if b == b'"' || (b == b'$' && bytes.get(i + 1) == Some(&b'"')) {
            if depth >= MAX_LEX_DEPTH {
                out.push(HighlightSpan {
                    kind: HighlightKind::Error,
                    span: Span::from_usize(i, limit),
                });
                return limit;
            }
            i = highlight_double_string(src, i, depth, out);
            expect_cmd = false;
            at_stmt_start = false;
            continue;
        }

        // Variables `$name` or bare `$`
        if b == b'$' {
            let vstart = i;
            i += 1;
            while i < limit && bytes.get(i).copied().is_some_and(is_ident_continue) {
                i += 1;
            }
            out.push(HighlightSpan {
                kind: HighlightKind::Var,
                span: Span::from_usize(vstart, i),
            });
            expect_cmd = false;
            at_stmt_start = false;
            continue;
        }

        // Raw hash string `r#'...'#`
        if b == b'r' && bytes.get(i + 1) == Some(&b'#') {
            let sstart = i;
            let mut p = i + 1;
            let mut hashes = 0usize;
            while p < limit && bytes.get(p) == Some(&b'#') && hashes <= MAX_RAW_HASHES {
                hashes += 1;
                p += 1;
            }
            if hashes > MAX_RAW_HASHES {
                out.push(HighlightSpan {
                    kind: HighlightKind::Error,
                    span: Span::from_usize(sstart, p),
                });
                return limit;
            }
            if hashes > 0 && p < limit && bytes.get(p) == Some(&b'\'') {
                p += 1;
                let mut closed = false;
                while p < limit {
                    if bytes.get(p) == Some(&b'\'') {
                        let mut m = 0usize;
                        while m < hashes && p + 1 + m < limit && bytes.get(p + 1 + m) == Some(&b'#') {
                            m += 1;
                        }
                        if m == hashes {
                            p = p + 1 + hashes;
                            closed = true;
                            break;
                        }
                    }
                    p += 1;
                }
                out.push(HighlightSpan {
                    kind: if closed { HighlightKind::String } else { HighlightKind::Error },
                    span: Span::from_usize(sstart, p),
                });
                i = p;
                expect_cmd = false;
                at_stmt_start = false;
                continue;
            }
        }

        // Numbers (+ optional unit suffix highlighted as `HighlightKind::Unit`)
        if b.is_ascii_digit() {
            let nstart = i;
            let is_radix = b == b'0'
                && match bytes.get(i + 1) {
                    Some(b'x' | b'X' | b'o' | b'O') => true,
                    Some(b'b' | b'B') => {
                        bytes.get(i + 2).is_some_and(|&c| c == b'0' || c == b'1' || c == b'_')
                    }
                    None | Some(_) => false,
                };
            if is_radix {
                let Some(&prefix) = bytes.get(i + 1) else { break };
                i += 2;
                let dstart = i;
                while let Some(&c) = bytes.get(i) {
                    let ok = match prefix {
                        b'x' | b'X' => c.is_ascii_hexdigit() || c == b'_',
                        b'b' | b'B' => c == b'0' || c == b'1' || c == b'_',
                        _ => (b'0'..=b'7').contains(&c) || c == b'_',
                    };
                    if ok {
                        i += 1;
                    } else {
                        break;
                    }
                }
                let kind = if i == dstart { HighlightKind::Error } else { HighlightKind::Number };
                out.push(HighlightSpan { kind, span: Span::from_usize(nstart, i) });
            } else {
                while bytes.get(i).is_some_and(|&c| c.is_ascii_digit() || c == b'_') {
                    i += 1;
                }
                if i < limit
                    && bytes.get(i) == Some(&b'.')
                    && bytes.get(i + 1).is_some_and(|c| c.is_ascii_digit())
                {
                    i += 1;
                    while bytes.get(i).is_some_and(|&c| c.is_ascii_digit() || c == b'_') {
                        i += 1;
                    }
                }
                if matches!(bytes.get(i), Some(b'e' | b'E')) {
                    let mut p = i + 1;
                    if matches!(bytes.get(p), Some(b'+' | b'-')) {
                        p += 1;
                    }
                    if bytes.get(p).is_some_and(|c| c.is_ascii_digit()) {
                        i = p;
                        while bytes.get(i).is_some_and(|&c| c.is_ascii_digit() || c == b'_') {
                            i += 1;
                        }
                    }
                }
                let num_end = i;
                out.push(HighlightSpan {
                    kind: HighlightKind::Number,
                    span: Span::from_usize(nstart, num_end),
                });
                if i < limit && bytes.get(i).is_some_and(u8::is_ascii_alphabetic) {
                    let ustart = i;
                    let mut p = i;
                    while p < limit && bytes.get(p).is_some_and(u8::is_ascii_alphabetic) {
                        p += 1;
                    }
                    if src.get(ustart..p).and_then(lookup_unit).is_some() {
                        out.push(HighlightSpan {
                            kind: HighlightKind::Unit,
                            span: Span::from_usize(ustart, p),
                        });
                        i = p;
                    }
                }
            }
            expect_cmd = false;
            at_stmt_start = false;
            continue;
        }

        // Flags (`--long` anywhere, `-short` in command args)
        if b == b'-' {
            let fstart = i;
            if bytes.get(i + 1) == Some(&b'-')
                && bytes.get(i + 2).is_some_and(|&c| is_ident_start(c))
            {
                i += 2;
                while bytes.get(i).is_some_and(|&c| is_ident_continue(c) || c == b'-') {
                    i += 1;
                }
                out.push(HighlightSpan {
                    kind: HighlightKind::Flag,
                    span: Span::from_usize(fstart, i),
                });
                continue;
            }
            if in_cmd_args && bytes.get(i + 1).is_some_and(|&c| is_ident_start(c)) {
                i += 1;
                while bytes.get(i).is_some_and(|&c| is_ident_continue(c) || c == b'-') {
                    i += 1;
                }
                out.push(HighlightSpan {
                    kind: HighlightKind::Flag,
                    span: Span::from_usize(fstart, i),
                });
                continue;
            }
        }

        // Identifiers, keywords, commands, `rust { ... }`
        if is_ident_start(b) {
            let id_start = i;
            i += 1;
            while i < limit {
                if bytes.get(i).copied().is_some_and(is_ident_continue) {
                    i += 1;
                } else if bytes.get(i) == Some(&b'-') && bytes.get(i + 1).is_some_and(|&c| is_ident_continue(c))
                {
                    i += 1;
                } else {
                    break;
                }
            }
            let Some(word) = src.get(id_start..i) else { break };
            if let Some(kw) = Keyword::from_name(word) {
                out.push(HighlightSpan {
                    kind: HighlightKind::Keyword,
                    span: Span::from_usize(id_start, i),
                });
                if kw == Keyword::Rust {
                    let mut probe = i;
                    while matches!(bytes.get(probe), Some(b' ' | b'\t')) {
                        probe += 1;
                    }
                    if probe < limit && bytes.get(probe) == Some(&b'{') {
                        out.push(HighlightSpan {
                            kind: HighlightKind::Punct,
                            span: Span::from_usize(probe, probe + 1),
                        });
                        i = scan_rust_cell(src, RustStart::Brace(probe)).highlight(probe + 1, limit, out);
                    }
                }
                expect_cmd = matches!(kw, Keyword::Else | Keyword::Return);
                at_stmt_start = false;
                in_cmd_args = false;
            } else if expect_cmd {
                // Bare structured data file at stage start (`Cargo.lock`, `blaze.lock`,
                // `Cargo.toml.package.version`, `data.json[n > 1]`): highlight the filename
                // as a data-file path (`String`), NEVER as an unknown red command, and highlight
                // any immediately chained `.field.0` steps cleanly!
                if let Some(file_end) = scan_structured_data_file_end(src, id_start, i) {
                    out.push(HighlightSpan {
                        kind: HighlightKind::String,
                        span: Span::from_usize(id_start, file_end),
                    });
                    i = file_end;
                    while i < limit && out.len() < MAX_TOKENS
                        && (bytes.get(i) == Some(&b'.')
                            || (bytes.get(i) == Some(&b'?') && bytes.get(i + 1) == Some(&b'.')))
                    {
                        let sep_len = if bytes.get(i) == Some(&b'?') { 2 } else { 1 };
                        out.push(HighlightSpan {
                            kind: HighlightKind::Punct,
                            span: Span::from_usize(i, i + sep_len),
                        });
                        i += sep_len;
                        let seg_start = i;
                        if i < limit && bytes.get(i).is_some_and(u8::is_ascii_digit) {
                            while i < limit && bytes.get(i).is_some_and(u8::is_ascii_digit) {
                                i += 1;
                            }
                            out.push(HighlightSpan {
                                kind: HighlightKind::Number,
                                span: Span::from_usize(seg_start, i),
                            });
                        } else if i < limit && bytes.get(i).copied().is_some_and(is_ident_start) {
                            while bytes.get(i).is_some_and(|&c| is_ident_continue(c) || c == b'-') {
                                i += 1;
                            }
                            out.push(HighlightSpan {
                                kind: HighlightKind::Var,
                                span: Span::from_usize(seg_start, i),
                            });
                        } else {
                            break;
                        }
                        if i < limit && bytes.get(i) == Some(&b'?') && bytes.get(i + 1) != Some(&b'.') {
                            out.push(HighlightSpan {
                                kind: HighlightKind::Punct,
                                span: Span::from_usize(i, i + 1),
                            });
                            i += 1;
                        }
                    }
                    expect_cmd = false;
                    at_stmt_start = false;
                    in_cmd_args = false;
                } else {
                    out.push(HighlightSpan {
                        kind: HighlightKind::Command,
                        span: Span::from_usize(id_start, i),
                    });
                    expect_cmd = false;
                    at_stmt_start = false;
                    in_cmd_args = true;
                }
            } else {
                // Non-keyword bare word (field, subcommand, argument)
                out.push(HighlightSpan {
                    kind: HighlightKind::String,
                    span: Span::from_usize(id_start, i),
                });
                at_stmt_start = false;
            }
            continue;
        }

        // Pipe
        if b == b'|' {
            out.push(HighlightSpan {
                kind: HighlightKind::Pipe,
                span: Span::from_usize(i, i + 1),
            });
            i += 1;
            expect_cmd = true;
            at_stmt_start = false;
            in_cmd_args = false;
            continue;
        }

        // Multi-char operators & punct
        let Some(rem) = bytes.get(i..) else { break };
        if rem.starts_with(b"...") {
            out.push(HighlightSpan {
                kind: HighlightKind::Punct,
                span: Span::from_usize(i, i + 3),
            });
            i += 3;
            expect_cmd = false;
            at_stmt_start = false;
            continue;
        }
        if rem.starts_with(b"..<") || rem.starts_with(b"++=") {
            out.push(HighlightSpan {
                kind: HighlightKind::Operator,
                span: Span::from_usize(i, i + 3),
            });
            i += 3;
            expect_cmd = false;
            at_stmt_start = false;
            continue;
        }
        if let &[first, second, ..] = rem {
            let two_kind = match (first, second) {
                (b'=', b'>') | (b'?', b'.') => Some(HighlightKind::Punct),
                (b'.', b'.')
                | (b'+', b'+')
                | (b'+', b'=')
                | (b'-', b'=')
                | (b'*', b'=')
                | (b'/', b'=')
                | (b'*', b'*')
                | (b'/', b'/')
                | (b'=', b'=')
                | (b'!', b'=')
                | (b'<', b'=')
                | (b'>', b'=')
                | (b'=', b'~')
                | (b'!', b'~') => Some(HighlightKind::Operator),
                _ => None,
            };
            if let Some(kind) = two_kind {
                out.push(HighlightSpan { kind, span: Span::from_usize(i, i + 2) });
                i += 2;
                expect_cmd = false;
                at_stmt_start = false;
                continue;
            }
        }

        // Single-char punct & operators
        match b {
            b'(' => {
                paren_depth = paren_depth.saturating_add(1);
                out.push(HighlightSpan {
                    kind: HighlightKind::Punct,
                    span: Span::from_usize(i, i + 1),
                });
                i += 1;
                expect_cmd = true;
                at_stmt_start = false;
                in_cmd_args = false;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                out.push(HighlightSpan {
                    kind: HighlightKind::Punct,
                    span: Span::from_usize(i, i + 1),
                });
                i += 1;
                expect_cmd = false;
                at_stmt_start = false;
            }
            b'{' | b';' => {
                out.push(HighlightSpan {
                    kind: HighlightKind::Punct,
                    span: Span::from_usize(i, i + 1),
                });
                i += 1;
                expect_cmd = true;
                at_stmt_start = true;
                in_cmd_args = false;
            }
            b'.' if expect_cmd && bytes.get(i + 1) != Some(&b'/') => {
                // Leading `.` / `.package.version` implicit-subject cell path!
                while i < limit && out.len() < MAX_TOKENS
                    && (bytes.get(i) == Some(&b'.') || (bytes.get(i) == Some(&b'?') && bytes.get(i + 1) == Some(&b'.')))
                {
                    let sep_len = if bytes.get(i) == Some(&b'?') { 2 } else { 1 };
                    out.push(HighlightSpan {
                        kind: HighlightKind::Punct,
                        span: Span::from_usize(i, i + sep_len),
                    });
                    i += sep_len;
                    let seg_start = i;
                    if i < limit && bytes.get(i).is_some_and(u8::is_ascii_digit) {
                        while i < limit && bytes.get(i).is_some_and(u8::is_ascii_digit) {
                            i += 1;
                        }
                        out.push(HighlightSpan {
                            kind: HighlightKind::Number,
                            span: Span::from_usize(seg_start, i),
                        });
                    } else if i < limit && bytes.get(i).copied().is_some_and(is_ident_start) {
                        while bytes.get(i).is_some_and(|&c| is_ident_continue(c) || c == b'-') {
                            i += 1;
                        }
                        out.push(HighlightSpan {
                            kind: HighlightKind::Var,
                            span: Span::from_usize(seg_start, i),
                        });
                    } else {
                        break;
                    }
                    if i < limit && bytes.get(i) == Some(&b'?') && bytes.get(i + 1) != Some(&b'.') {
                        out.push(HighlightSpan {
                            kind: HighlightKind::Punct,
                            span: Span::from_usize(i, i + 1),
                        });
                        i += 1;
                    }
                }
                expect_cmd = false;
                at_stmt_start = false;
                in_cmd_args = false;
            }
            b'}' | b'[' | b']' | b',' | b':' | b'.' | b'?' => {
                out.push(HighlightSpan {
                    kind: HighlightKind::Punct,
                    span: Span::from_usize(i, i + 1),
                });
                i += 1;
                expect_cmd = false;
                at_stmt_start = false;
            }
            b'=' | b'+' | b'-' | b'*' | b'/' | b'<' | b'>' | b'!' | b'^' | b'~' => {
                out.push(HighlightSpan {
                    kind: HighlightKind::Operator,
                    span: Span::from_usize(i, i + 1),
                });
                i += 1;
                expect_cmd = false;
                at_stmt_start = false;
            }
            b'\\' => {
                out.push(HighlightSpan {
                    kind: HighlightKind::Punct,
                    span: Span::from_usize(i, i + 1),
                });
                i += 1;
            }
            _ => {
                let ch = src.get(i..).and_then(|s| s.chars().next()).unwrap_or('\0');
                let next = i + ch.len_utf8();
                out.push(HighlightSpan {
                    kind: if in_cmd_args && !ch.is_control() {
                        HighlightKind::String
                    } else {
                        HighlightKind::Error
                    },
                    span: Span::from_usize(i, next),
                });
                i = next;
                expect_cmd = false;
                at_stmt_start = false;
            }
        }
    }

    i
}

fn highlight_double_string(
    src: &str,
    start: usize,
    depth: usize,
    out: &mut Vec<HighlightSpan>,
) -> usize using alloc: Alloc<'_> {
    let limit = src.len();
    let bytes = src.as_bytes();
    let mut i = start;
    if bytes.get(i) == Some(&b'$') {
        i += 1;
    }
    i += 1; // opening `"`
    let mut seg_start = start;

    while out.len() < MAX_TOKENS {
        let Some(&b) = bytes.get(i) else { break };
        if b == b'"' {
            i += 1;
            out.push(HighlightSpan {
                kind: HighlightKind::String,
                span: Span::from_usize(seg_start, i),
            });
            return i;
        }
        if b == b'\\' {
            if i + 1 >= limit {
                if seg_start < i {
                    out.push(HighlightSpan {
                        kind: HighlightKind::String,
                        span: Span::from_usize(seg_start, i),
                    });
                }
                out.push(HighlightSpan {
                    kind: HighlightKind::Error,
                    span: Span::from_usize(i, limit),
                });
                return limit;
            }
            let valid = matches!(
                bytes.get(i + 1),
                Some(b'"' | b'\\' | b'n' | b't' | b'r' | b'(' | b'\'' | b'0' | b'/')
            );
            if !valid {
                if seg_start < i {
                    out.push(HighlightSpan {
                        kind: HighlightKind::String,
                        span: Span::from_usize(seg_start, i),
                    });
                }
                let escape_start = i;
                i += 2;
                while !src.is_char_boundary(i) {
                    i += 1;
                }
                out.push(HighlightSpan {
                    kind: HighlightKind::Error,
                    span: Span::from_usize(escape_start, i),
                });
                seg_start = i;
                continue;
            }
            i += 2;
            continue;
        }
        if b == b'(' {
            if seg_start < i {
                out.push(HighlightSpan {
                    kind: HighlightKind::String,
                    span: Span::from_usize(seg_start, i),
                });
            }
            out.push(HighlightSpan {
                kind: HighlightKind::Punct,
                span: Span::from_usize(i, i + 1),
            });
            let after = highlight_range(src, i + 1, depth + 1, out);
            if after < limit && bytes.get(after) == Some(&b')') {
                out.push(HighlightSpan {
                    kind: HighlightKind::Punct,
                    span: Span::from_usize(after, after + 1),
                });
                i = after + 1;
                seg_start = i;
            } else {
                return after;
            }
            continue;
        }
        let ch = src.get(i..).and_then(|s| s.chars().next()).unwrap_or('\0');
        i += ch.len_utf8();
    }

    // Unterminated string
    out.push(HighlightSpan {
        kind: HighlightKind::Error,
        span: Span::from_usize(seg_start, limit),
    });
    limit
}

/// Starting at an identifier `src[start..first_ident_end]` in command position, scan forward
/// across touching path/dot segments (`Cargo.lock`, `crates/foo/Cargo.toml`, `data.json`) and
/// return the byte end of the structured data file (stopping right before postfix `.field` or `[`).
fn scan_structured_data_file_end(src: &str, start: usize, first_ident_end: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    let mut p = first_ident_end;
    while let Some(&c) = bytes.get(p) {
        if c == b'.' {
            let dot_pos = p;
            p += 1;
            let ext_start = p;
            while p < bytes.len() && bytes.get(p).copied().is_some_and(is_ident_continue) {
                p += 1;
            }
            if ext_start < p {
                let ext = src.get(ext_start..p)?;
                let is_data_ext = matches!(
                    ext,
                    "toml" | "lock" | "json" | "jsonl" | "ndjson" | "csv" | "tsv"
                        | "TOML" | "LOCK" | "JSON" | "JSONL" | "NDJSON" | "CSV" | "TSV"
                );
                if is_data_ext {
                    // Valid end if EOF, whitespace, postfix `.`/`?.`/`[`, or delimiter (`|`, `;`, `)`, etc.).
                    let ok = match bytes.get(p) {
                        None => true,
                        Some(b' ' | b'\t' | b'\n' | b'\r' | b'.' | b'?' | b'[' | b'|' | b';' | b')' | b']' | b'}' | b',') => true,
                        Some(_) => false,
                    };
                    if ok && start < dot_pos {
                        return Some(p);
                    }
                }
            }
        } else if c == b'/' || c == b'-' || is_ident_continue(c) {
            p += 1;
        } else {
            break;
        }
    }
    None
}
