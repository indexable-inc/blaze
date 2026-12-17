//! Zero-copy C11/C23/GNU lexer with cleanly gated C++ token support (`Lang::Cxx`).
//!
//! Operates directly over a Phase 1–2 spliced byte slice (`&'src [u8]`) with **zero allocations**
//! and **zero stored allocators**. Preprocessing tokens keep identifiers as [`TokenKind::Ident`]
//! (matching C11/C23 Translation Phases 3–4, where keywords may still be `#define`d as macros),
//! while [`Keyword::from_bytes`] classifies C11/C23/GNU (and gated C++) keywords for Phase 7.

#![blaze::sans_io]

use crate::{CDialect, IntKind, at};

/// Source language mode: C (default) or C++ (enables `::`, `->*`, `.*`, `<=>`, and C++ keywords).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Lang {
    C,
    Cxx,
}

/// Bitflags attached to every lexed or preprocessed token (`1 B`).
#[derive(Default)]
pub struct TokenFlags(pub u8);

impl TokenFlags {
    pub const NONE: TokenFlags = TokenFlags(0);
    /// Preceded by horizontal whitespace or a comment.
    pub const LEADING_SPACE: TokenFlags = TokenFlags(1 << 0);
    /// First non-whitespace token on its logical line (required for `#` directives).
    pub const START_OF_LINE: TokenFlags = TokenFlags(1 << 1);
    /// Produced by macro expansion.
    pub const EXPANDED: TokenFlags = TokenFlags(1 << 2);
    /// Blue-painted token: must not trigger further macro expansion of its identifier.
    pub const DISABLE_EXPAND: TokenFlags = TokenFlags(1 << 3);
    /// Identifier or literal contains a universal character name (`\uXXXX` / `\UXXXXXXXX`).
    pub const HAS_UCN: TokenFlags = TokenFlags(1 << 4);
    /// Numeric literal contains C23 digit separators (`'`).
    pub const HAS_DIGIT_SEP: TokenFlags = TokenFlags(1 << 5);
    /// An unterminated comment or literal, even in a discarded macro argument.
    pub(super) const INCOMPLETE: TokenFlags = TokenFlags(1 << 6);

    #[inline]
    pub const fn contains(self, flag: TokenFlags) -> bool {
        (self.0 & flag.0) == flag.0
    }

    #[inline]
    pub const fn with(self, flag: TokenFlags) -> TokenFlags {
        TokenFlags(self.0 | flag.0)
    }

    #[inline]
    pub const fn without(self, flag: TokenFlags) -> TokenFlags {
        TokenFlags(self.0 & !flag.0)
    }
}

/// Encoding prefix for character and string literals.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum LiteralPrefix {
    None = 0,
    Utf8 = 1,
    Utf16 = 2,
    Utf32 = 3,
    Wide = 4,
}

/// Preprocessing / lexical token kind (`1 B`, `#[repr(u8)]`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum TokenKind {
    Eof = 0,
    Newline = 1,

    // Identifiers and literals
    Ident = 2,
    /// Preprocessing number (integer or floating-point, including `0b`, `0x`, digit separators `'`).
    Number = 3,
    StrLit = 4,
    U8StrLit = 5,
    U16StrLit = 6,
    U32StrLit = 7,
    WideStrLit = 8,
    CharLit = 9,
    U8CharLit = 10,
    U16CharLit = 11,
    U32CharLit = 12,
    WideCharLit = 13,
    /// `<header.h>` lexed in `#include` / `#include_next` / `__has_include` context.
    HeaderNameAngle = 14,
    /// `"header.h"` lexed in `#include` / `#include_next` / `__has_include` context.
    HeaderNameQuote = 15,

    // Delimiters
    LParen = 20,
    RParen = 21,
    LBracket = 22,
    RBracket = 23,
    LBrace = 24,
    RBrace = 25,

    // Punctuators (C11/C23)
    Dot = 30,
    Ellipsis = 31,
    Arrow = 32,
    Comma = 33,
    Semi = 34,
    Colon = 35,
    Question = 36,
    Tilde = 37,
    Bang = 38,
    BangEq = 39,
    Plus = 40,
    PlusPlus = 41,
    PlusEq = 42,
    Minus = 43,
    MinusMinus = 44,
    MinusEq = 45,
    Star = 46,
    StarEq = 47,
    Slash = 48,
    SlashEq = 49,
    Percent = 50,
    PercentEq = 51,
    Amp = 52,
    AmpAmp = 53,
    AmpEq = 54,
    Pipe = 55,
    PipePipe = 56,
    PipeEq = 57,
    Caret = 58,
    CaretEq = 59,
    Eq = 60,
    EqEq = 61,
    Lt = 62,
    LtEq = 63,
    LtLt = 64,
    LtLtEq = 65,
    Gt = 66,
    GtEq = 67,
    GtGt = 68,
    GtGtEq = 69,
    Hash = 70,
    HashHash = 71,

    // C++ punctuators (only emitted when `Lang::Cxx`)
    ColonColon = 80,
    ArrowStar = 81,
    DotStar = 82,
    Spaceship = 83,

    /// Unterminated literal, stray byte, or invalid UCN.
    Invalid = 255,
}

impl TokenKind {
    /// True for any string literal variant (`"..."`, `u8"..."`, `u"..."`, `U"..."`, `L"..."`).
    #[inline]
    pub const fn is_string_lit(self) -> bool {
        matches!(
            self,
            TokenKind::StrLit
                | TokenKind::U8StrLit
                | TokenKind::U16StrLit
                | TokenKind::U32StrLit
                | TokenKind::WideStrLit
        )
    }

    /// True for any character literal variant (`'...'`, `u8'...'`, `u'...'`, `U'...'`, `L'...'`).
    #[inline]
    pub const fn is_char_lit(self) -> bool {
        matches!(
            self,
            TokenKind::CharLit
                | TokenKind::U8CharLit
                | TokenKind::U16CharLit
                | TokenKind::U32CharLit
                | TokenKind::WideCharLit
        )
    }

    /// Returns the encoding prefix for string/character literals.
    #[inline]
    pub const fn literal_prefix(self) -> Option<LiteralPrefix> {
        match self {
            TokenKind::StrLit | TokenKind::CharLit => Some(LiteralPrefix::None),
            TokenKind::U8StrLit | TokenKind::U8CharLit => Some(LiteralPrefix::Utf8),
            TokenKind::U16StrLit | TokenKind::U16CharLit => Some(LiteralPrefix::Utf16),
            TokenKind::U32StrLit | TokenKind::U32CharLit => Some(LiteralPrefix::Utf32),
            TokenKind::WideStrLit | TokenKind::WideCharLit => Some(LiteralPrefix::Wide),
            TokenKind::Eof | TokenKind::Newline | TokenKind::Ident | TokenKind::Number
            | TokenKind::HeaderNameAngle | TokenKind::HeaderNameQuote | TokenKind::LParen
            | TokenKind::RParen | TokenKind::LBracket | TokenKind::RBracket | TokenKind::LBrace
            | TokenKind::RBrace | TokenKind::Dot | TokenKind::Ellipsis | TokenKind::Arrow
            | TokenKind::Comma | TokenKind::Semi | TokenKind::Colon | TokenKind::Question
            | TokenKind::Tilde | TokenKind::Bang | TokenKind::BangEq | TokenKind::Plus
            | TokenKind::PlusPlus | TokenKind::PlusEq | TokenKind::Minus | TokenKind::MinusMinus
            | TokenKind::MinusEq | TokenKind::Star | TokenKind::StarEq | TokenKind::Slash
            | TokenKind::SlashEq | TokenKind::Percent | TokenKind::PercentEq | TokenKind::Amp
            | TokenKind::AmpAmp | TokenKind::AmpEq | TokenKind::Pipe | TokenKind::PipePipe
            | TokenKind::PipeEq | TokenKind::Caret | TokenKind::CaretEq | TokenKind::Eq
            | TokenKind::EqEq | TokenKind::Lt | TokenKind::LtEq | TokenKind::LtLt
            | TokenKind::LtLtEq | TokenKind::Gt | TokenKind::GtEq | TokenKind::GtGt
            | TokenKind::GtGtEq | TokenKind::Hash | TokenKind::HashHash | TokenKind::ColonColon
            | TokenKind::ArrowStar | TokenKind::DotStar | TokenKind::Spaceship
            | TokenKind::Invalid => None,
        }
    }

    /// Canonical spelling for fixed punctuators, or `None` for identifiers/literals/sentinels.
    pub const fn punct_str(self) -> Option<&'static str> {
        match self {
            TokenKind::LParen => Some("("),
            TokenKind::RParen => Some(")"),
            TokenKind::LBracket => Some("["),
            TokenKind::RBracket => Some("]"),
            TokenKind::LBrace => Some("{"),
            TokenKind::RBrace => Some("}"),
            TokenKind::Dot => Some("."),
            TokenKind::Ellipsis => Some("..."),
            TokenKind::Arrow => Some("->"),
            TokenKind::Comma => Some(","),
            TokenKind::Semi => Some(";"),
            TokenKind::Colon => Some(":"),
            TokenKind::Question => Some("?"),
            TokenKind::Tilde => Some("~"),
            TokenKind::Bang => Some("!"),
            TokenKind::BangEq => Some("!="),
            TokenKind::Plus => Some("+"),
            TokenKind::PlusPlus => Some("++"),
            TokenKind::PlusEq => Some("+="),
            TokenKind::Minus => Some("-"),
            TokenKind::MinusMinus => Some("--"),
            TokenKind::MinusEq => Some("-="),
            TokenKind::Star => Some("*"),
            TokenKind::StarEq => Some("*="),
            TokenKind::Slash => Some("/"),
            TokenKind::SlashEq => Some("/="),
            TokenKind::Percent => Some("%"),
            TokenKind::PercentEq => Some("%="),
            TokenKind::Amp => Some("&"),
            TokenKind::AmpAmp => Some("&&"),
            TokenKind::AmpEq => Some("&="),
            TokenKind::Pipe => Some("|"),
            TokenKind::PipePipe => Some("||"),
            TokenKind::PipeEq => Some("|="),
            TokenKind::Caret => Some("^"),
            TokenKind::CaretEq => Some("^="),
            TokenKind::Eq => Some("="),
            TokenKind::EqEq => Some("=="),
            TokenKind::Lt => Some("<"),
            TokenKind::LtEq => Some("<="),
            TokenKind::LtLt => Some("<<"),
            TokenKind::LtLtEq => Some("<<="),
            TokenKind::Gt => Some(">"),
            TokenKind::GtEq => Some(">="),
            TokenKind::GtGt => Some(">>"),
            TokenKind::GtGtEq => Some(">>="),
            TokenKind::Hash => Some("#"),
            TokenKind::HashHash => Some("##"),
            TokenKind::ColonColon => Some("::"),
            TokenKind::ArrowStar => Some("->*"),
            TokenKind::DotStar => Some(".*"),
            TokenKind::Spaceship => Some("<=>"),
            TokenKind::Eof | TokenKind::Newline | TokenKind::Ident | TokenKind::Number
            | TokenKind::StrLit | TokenKind::U8StrLit | TokenKind::U16StrLit
            | TokenKind::U32StrLit | TokenKind::WideStrLit | TokenKind::CharLit
            | TokenKind::U8CharLit | TokenKind::U16CharLit | TokenKind::U32CharLit
            | TokenKind::WideCharLit | TokenKind::HeaderNameAngle | TokenKind::HeaderNameQuote
            | TokenKind::Invalid => None,
        }
    }
}

/// C11, C23, GNU, and gated C++ keywords (Phase 7 classification of [`TokenKind::Ident`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Keyword {
    // C89 / C99 / C11
    Auto,
    Break,
    Case,
    Char,
    Const,
    Continue,
    Default,
    Do,
    Double,
    Else,
    Enum,
    Extern,
    Float,
    For,
    Goto,
    If,
    Inline,
    Int,
    Long,
    Register,
    Restrict,
    Return,
    Short,
    Signed,
    Sizeof,
    Static,
    Struct,
    Switch,
    Typedef,
    Union,
    Unsigned,
    Void,
    Volatile,
    While,
    Alignas,
    Alignof,
    Atomic,
    Bool,
    Complex,
    Generic,
    Imaginary,
    Noreturn,
    StaticAssert,
    ThreadLocal,

    // C23
    BitInt,
    Constexpr,
    False,
    Nullptr,
    True,
    Typeof,
    TypeofUnqual,

    // GNU / Apple / Clang extensions
    Extension,
    Attribute,
    Asm,
    AutoType,
    Int128,
    Float16,
    Float128,
    Nonnull,
    Nullable,
    NullUnspecified,

    // C++ keywords (only returned when `Lang::Cxx`)
    Class,
    Namespace,
    Template,
    Typename,
    Public,
    Private,
    Protected,
    Virtual,
    Override,
    Final,
    Using,
    Noexcept,
    Operator,
    Friend,
    Explicit,
    Mutable,
    New,
    Delete,
    This,
    Throw,
    Try,
    Catch,
    Decltype,
    ConstCast,
    DynamicCast,
    ReinterpretCast,
    StaticCast,
    WcharT,
    Char8T,
    Char16T,
    Char32T,
}

impl Keyword {
    /// Classifies an identifier spelling according to `dialect` and `lang`.
    pub fn from_bytes(bytes: &[u8], dialect: CDialect, lang: Lang) -> Option<Keyword> {
        let is_c23 = dialect.is_c23();
        let is_cxx = matches!(lang, Lang::Cxx);
        match bytes {
            b"auto" => Some(Keyword::Auto),
            b"break" => Some(Keyword::Break),
            b"case" => Some(Keyword::Case),
            b"char" => Some(Keyword::Char),
            b"const" | b"__const" | b"__const__" => Some(Keyword::Const),
            b"continue" => Some(Keyword::Continue),
            b"default" => Some(Keyword::Default),
            b"do" => Some(Keyword::Do),
            b"double" => Some(Keyword::Double),
            b"else" => Some(Keyword::Else),
            b"enum" => Some(Keyword::Enum),
            b"extern" => Some(Keyword::Extern),
            b"float" => Some(Keyword::Float),
            b"for" => Some(Keyword::For),
            b"goto" => Some(Keyword::Goto),
            b"if" => Some(Keyword::If),
            b"inline" | b"__inline" | b"__inline__" => Some(Keyword::Inline),
            b"int" => Some(Keyword::Int),
            b"long" => Some(Keyword::Long),
            b"register" => Some(Keyword::Register),
            b"restrict" | b"__restrict" | b"__restrict__" => Some(Keyword::Restrict),
            b"return" => Some(Keyword::Return),
            b"short" => Some(Keyword::Short),
            b"signed" | b"__signed" | b"__signed__" => Some(Keyword::Signed),
            b"sizeof" => Some(Keyword::Sizeof),
            b"static" => Some(Keyword::Static),
            b"struct" => Some(Keyword::Struct),
            b"switch" => Some(Keyword::Switch),
            b"typedef" => Some(Keyword::Typedef),
            b"union" => Some(Keyword::Union),
            b"unsigned" => Some(Keyword::Unsigned),
            b"void" => Some(Keyword::Void),
            b"volatile" | b"__volatile" | b"__volatile__" => Some(Keyword::Volatile),
            b"while" => Some(Keyword::While),
            b"_Alignas" => Some(Keyword::Alignas),
            b"_Alignof" | b"__alignof" | b"__alignof__" => Some(Keyword::Alignof),
            b"_Atomic" => Some(Keyword::Atomic),
            b"_Bool" => Some(Keyword::Bool),
            b"_Complex" | b"__complex" | b"__complex__" => Some(Keyword::Complex),
            b"_Generic" => Some(Keyword::Generic),
            b"_Imaginary" => Some(Keyword::Imaginary),
            b"_Noreturn" => Some(Keyword::Noreturn),
            b"_Static_assert" => Some(Keyword::StaticAssert),
            b"_Thread_local" | b"__thread" => Some(Keyword::ThreadLocal),
            b"_BitInt" => Some(Keyword::BitInt),

            // GNU extensions (always recognized in Gnu11/Gnu17/Gnu23)
            b"__extension__" => Some(Keyword::Extension),
            b"__attribute" | b"__attribute__" => Some(Keyword::Attribute),
            b"asm" | b"__asm" | b"__asm__" => Some(Keyword::Asm),
            b"typeof" | b"__typeof" | b"__typeof__" => Some(Keyword::Typeof),
            b"typeof_unqual" | b"__typeof_unqual__" => Some(Keyword::TypeofUnqual),
            b"__auto_type" => Some(Keyword::AutoType),
            b"__int128" | b"__int128_t" => Some(Keyword::Int128),
            b"_Float16" | b"__fp16" => Some(Keyword::Float16),
            b"_Float128" | b"__float128" => Some(Keyword::Float128),
            b"_Nonnull" => Some(Keyword::Nonnull),
            b"_Nullable" => Some(Keyword::Nullable),
            b"_Null_unspecified" => Some(Keyword::NullUnspecified),

            // C23 / C++ shared keywords
            b"alignas" if is_c23 || is_cxx => Some(Keyword::Alignas),
            b"alignof" if is_c23 || is_cxx => Some(Keyword::Alignof),
            b"bool" if is_c23 || is_cxx => Some(Keyword::Bool),
            b"constexpr" if is_c23 || is_cxx => Some(Keyword::Constexpr),
            b"false" if is_c23 || is_cxx => Some(Keyword::False),
            b"nullptr" if is_c23 || is_cxx => Some(Keyword::Nullptr),
            b"static_assert" if is_c23 || is_cxx => Some(Keyword::StaticAssert),
            b"thread_local" if is_c23 || is_cxx => Some(Keyword::ThreadLocal),
            b"true" if is_c23 || is_cxx => Some(Keyword::True),

            // C++-only keywords
            b"class" if is_cxx => Some(Keyword::Class),
            b"namespace" if is_cxx => Some(Keyword::Namespace),
            b"template" if is_cxx => Some(Keyword::Template),
            b"typename" if is_cxx => Some(Keyword::Typename),
            b"public" if is_cxx => Some(Keyword::Public),
            b"private" if is_cxx => Some(Keyword::Private),
            b"protected" if is_cxx => Some(Keyword::Protected),
            b"virtual" if is_cxx => Some(Keyword::Virtual),
            b"override" if is_cxx => Some(Keyword::Override),
            b"final" if is_cxx => Some(Keyword::Final),
            b"using" if is_cxx => Some(Keyword::Using),
            b"noexcept" if is_cxx => Some(Keyword::Noexcept),
            b"operator" if is_cxx => Some(Keyword::Operator),
            b"friend" if is_cxx => Some(Keyword::Friend),
            b"explicit" if is_cxx => Some(Keyword::Explicit),
            b"mutable" if is_cxx => Some(Keyword::Mutable),
            b"new" if is_cxx => Some(Keyword::New),
            b"delete" if is_cxx => Some(Keyword::Delete),
            b"this" if is_cxx => Some(Keyword::This),
            b"throw" if is_cxx => Some(Keyword::Throw),
            b"try" if is_cxx => Some(Keyword::Try),
            b"catch" if is_cxx => Some(Keyword::Catch),
            b"decltype" if is_cxx => Some(Keyword::Decltype),
            b"const_cast" if is_cxx => Some(Keyword::ConstCast),
            b"dynamic_cast" if is_cxx => Some(Keyword::DynamicCast),
            b"reinterpret_cast" if is_cxx => Some(Keyword::ReinterpretCast),
            b"static_cast" if is_cxx => Some(Keyword::StaticCast),
            b"wchar_t" if is_cxx => Some(Keyword::WcharT),
            b"char8_t" if is_cxx => Some(Keyword::Char8T),
            b"char16_t" if is_cxx => Some(Keyword::Char16T),
            b"char32_t" if is_cxx => Some(Keyword::Char32T),

            _ => None,
        }
    }
}

/// A compact `12 B` zero-copy token referencing a logical byte range inside the lexer's input.
pub struct RawToken {
    pub start: u32,
    pub len: u32,
    pub kind: TokenKind,
    pub flags: TokenFlags,
}

impl RawToken {
    /// Exclusive logical end offset.
    #[inline]
    pub const fn end(self) -> u32 {
        self.start.saturating_add(self.len)
    }

    /// Slices the token's text out of the lexer's input buffer.
    #[inline]
    pub fn bytes<'src>(self, src: &'src [u8]) -> &'src [u8] {
        let s = at(self.start);
        let e = s.saturating_add(at(self.len));
        src.get(s..e).unwrap_or(b"")
    }
}

/// Zero-copy, zero-allocation C11/C23/GNU/C++ lexer over a spliced byte slice (`24 B`).
#[derive(Clone, Copy, Debug)]
pub struct Lexer<'src> {
    src: &'src [u8],
    pos: u32,
    dialect: CDialect,
    lang: Lang,
    at_line_start: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Lexer<'_>>() == 24);

impl<'src> Lexer<'src> {
    /// Creates a new lexer at offset 0 of a Phase 1–2 spliced buffer.
    #[inline]
    pub const fn new(src: &'src [u8], dialect: CDialect, lang: Lang) -> Lexer<'src> {
        Lexer { src, pos: 0, dialect, lang, at_line_start: true }
    }

    /// Resume at an absolute offset in the same spliced buffer, including EOF.
    pub(super) fn resume(
        src: &'src [u8],
        pos: u32,
        at_line_start: bool,
        dialect: CDialect,
        lang: Lang,
    ) -> Option<Self> {
        (at(pos) <= src.len()).then_some(Self { src, pos, dialect, lang, at_line_start })
    }

    /// Current logical byte offset.
    #[inline]
    pub const fn offset(&self) -> u32 {
        self.pos
    }

    /// Underlying spliced source slice.
    #[inline]
    pub const fn source(&self) -> &'src [u8] {
        self.src
    }

    /// Dialect configured for this lexer.
    #[inline]
    pub const fn dialect(&self) -> CDialect {
        self.dialect
    }

    /// Language (`C` or `Cxx`) configured for this lexer.
    #[inline]
    pub const fn lang(&self) -> Lang {
        self.lang
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.src.get(at(self.pos)).copied()
    }

    #[inline]
    fn peek_at(&self, delta: usize) -> Option<u8> {
        self.src.get(at(self.pos).checked_add(delta)?).copied()
    }

    #[inline]
    fn bump(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    /// Skips horizontal whitespace (` `, `\t`, `\x0B`, `\x0C`) and comments (`//...`, `/*...*/`).
    /// Does NOT consume `\n` (newlines are returned as [`TokenKind::Newline`] for `#` directives).
    /// An unfinished block comment is an invalid token, never ordinary EOF.
    fn skip_ws_and_comments(&mut self) -> Result<bool, RawToken> {
        // SourceMap enforces this bound, but callers can also lex a raw slice.
        // Use the reserved offset to report the error once, then return EOF.
        if self.src.len() > at(super::source::MAX_SOURCE_BYTES) {
            if self.pos == u32::MAX {
                return Err(RawToken { start: self.pos, len: 0, kind: TokenKind::Eof, flags: TokenFlags::NONE });
            }
            self.pos = u32::MAX;
            return Err(RawToken { start: 0, len: self.pos, kind: TokenKind::Invalid, flags: TokenFlags::NONE });
        }
        let mut skipped = false;
        loop {
            match self.peek() {
                Some(b' ' | b'\t' | 0x0B | 0x0C) => {
                    self.pos += 1;
                    skipped = true;
                }
                Some(b'/') if self.peek_at(1) == Some(b'/') => {
                    self.pos += 2;
                    while let Some(b) = self.peek() {
                        if b == b'\n' {
                            break;
                        }
                        self.pos += 1;
                    }
                    skipped = true;
                }
                Some(b'/') if self.peek_at(1) == Some(b'*') => {
                    let start = self.pos;
                    self.pos += 2;
                    loop {
                        let Some(b) = self.bump() else {
                            return Err(RawToken {
                                start,
                                len: self.pos - start,
                                kind: TokenKind::Invalid,
                                flags: TokenFlags::INCOMPLETE,
                            });
                        };
                        if b == b'*' && self.peek() == Some(b'/') {
                            self.pos += 1;
                            break;
                        }
                    }
                    skipped = true;
                }
                Some(_) | None => break,
            }
        }
        Ok(skipped)
    }

    /// Lexes a header name (`<...>` or `"..."`) after `#include` / `#include_next` / `__has_include(`.
    ///
    /// If the next token does not begin with `<` or `"`, falls back to normal [`Self::next_token`]
    /// so computed includes (`#include MACRO_NAME`) can be macro-expanded.
    pub fn next_header_name(&mut self) -> RawToken {
        let leading_space = match self.skip_ws_and_comments() {
            Ok(skipped) => skipped,
            Err(token) => return token,
        };
        let mut flags = TokenFlags::NONE;
        if leading_space {
            flags = flags.with(TokenFlags::LEADING_SPACE);
        }
        if self.at_line_start {
            flags = flags.with(TokenFlags::START_OF_LINE);
        }
        let start = self.pos;
        match self.peek() {
            Some(b'<') => {
                self.pos += 1;
                self.at_line_start = false;
                while let Some(b) = self.peek() {
                    if b == b'\n' {
                        return RawToken {
                            start,
                            len: self.pos - start,
                            kind: TokenKind::Invalid,
                            flags,
                        };
                    }
                    self.pos += 1;
                    if b == b'>' {
                        return RawToken {
                            start,
                            len: self.pos - start,
                            kind: TokenKind::HeaderNameAngle,
                            flags,
                        };
                    }
                }
                RawToken { start, len: self.pos - start, kind: TokenKind::Invalid, flags }
            }
            Some(b'"') => {
                self.pos += 1;
                self.at_line_start = false;
                while let Some(b) = self.peek() {
                    if b == b'\n' {
                        return RawToken {
                            start,
                            len: self.pos - start,
                            kind: TokenKind::Invalid,
                            flags,
                        };
                    }
                    self.pos += 1;
                    if b == b'"' {
                        return RawToken {
                            start,
                            len: self.pos - start,
                            kind: TokenKind::HeaderNameQuote,
                            flags,
                        };
                    }
                }
                RawToken { start, len: self.pos - start, kind: TokenKind::Invalid, flags }
            }
            Some(_) | None => {
                // Rewind nothing; reuse `leading_space` by lexing the next regular token.
                let mut tok = self.next_token_after_ws(leading_space);
                if leading_space {
                    tok.flags = tok.flags.with(TokenFlags::LEADING_SPACE);
                }
                tok
            }
        }
    }

    /// Returns the next preprocessing token (emitting [`TokenKind::Newline`] at line endings and
    /// [`TokenKind::Eof`] at the end of input).
    pub fn next_token(&mut self) -> RawToken {
        match self.skip_ws_and_comments() {
            Ok(skipped) => self.next_token_after_ws(skipped),
            Err(token) => token,
        }
    }

    fn next_token_after_ws(&mut self, leading_space: bool) -> RawToken {
        let mut flags = TokenFlags::NONE;
        if leading_space {
            flags = flags.with(TokenFlags::LEADING_SPACE);
        }
        if self.at_line_start {
            flags = flags.with(TokenFlags::START_OF_LINE);
        }

        let start = self.pos;
        let Some(b) = self.peek() else {
            return RawToken { start, len: 0, kind: TokenKind::Eof, flags };
        };

        if b == b'\n' {
            self.pos += 1;
            self.at_line_start = true;
            return RawToken { start, len: 1, kind: TokenKind::Newline, flags };
        }
        self.at_line_start = false;

        // Prefixed string / char literals: `u8"..."`, `u8'...'`, `u"..."`, `u'...'`, `U"..."`, `U'...'`, `L"..."`, `L'...'`
        if b == b'u' && self.peek_at(1) == Some(b'8') {
            match self.peek_at(2) {
                Some(b'"') => {
                    self.pos += 2;
                    return self.lex_quoted(start, b'"', TokenKind::U8StrLit, flags);
                }
                Some(b'\'') if self.dialect.is_c23() || self.lang == Lang::Cxx => {
                    self.pos += 2;
                    return self.lex_quoted(start, b'\'', TokenKind::U8CharLit, flags);
                }
                Some(_) | None => {}
            }
        }
        if matches!(b, b'u' | b'U' | b'L') {
            match self.peek_at(1) {
                Some(b'"') => {
                    let kind = match b {
                        b'u' => TokenKind::U16StrLit,
                        b'U' => TokenKind::U32StrLit,
                        _ => TokenKind::WideStrLit,
                    };
                    self.pos += 1;
                    return self.lex_quoted(start, b'"', kind, flags);
                }
                Some(b'\'') => {
                    let kind = match b {
                        b'u' => TokenKind::U16CharLit,
                        b'U' => TokenKind::U32CharLit,
                        _ => TokenKind::WideCharLit,
                    };
                    self.pos += 1;
                    return self.lex_quoted(start, b'\'', kind, flags);
                }
                Some(_) | None => {}
            }
        }

        // Plain string or char literals
        if b == b'"' {
            return self.lex_quoted(start, b'"', TokenKind::StrLit, flags);
        }
        if b == b'\'' {
            return self.lex_quoted(start, b'\'', TokenKind::CharLit, flags);
        }

        // Identifiers (ASCII, `$`, non-ASCII UTF-8, or leading `\u`/`\U` UCN)
        if is_ident_start(b) || (b == b'\\' && matches!(self.peek_at(1), Some(b'u' | b'U'))) {
            return self.lex_ident(start, flags);
        }

        // Preprocessing numbers: `[0-9]` or `.` followed by `[0-9]`
        if b.is_ascii_digit() || (b == b'.' && self.peek_at(1).is_some_and(|n| n.is_ascii_digit()))
        {
            return self.lex_pp_number(start, flags);
        }

        // Punctuators
        self.lex_punct(start, b, flags)
    }

    fn lex_ident(&mut self, start: u32, mut flags: TokenFlags) -> RawToken {
        while let Some(b) = self.peek() {
            if is_ident_continue(b) {
                self.pos += 1;
            } else if b == b'\\' && matches!(self.peek_at(1), Some(b'u' | b'U')) {
                let Some(consumed) = scan_ucn(self.src, at(self.pos)) else {
                    if self.pos == start {
                        self.pos += 1;
                        return RawToken {
                            start,
                            len: self.pos - start,
                            kind: TokenKind::Invalid,
                            flags,
                        };
                    }
                    break;
                };
                self.pos += consumed;
                flags = flags.with(TokenFlags::HAS_UCN);
            } else {
                break;
            }
        }
        RawToken { start, len: self.pos - start, kind: TokenKind::Ident, flags }
    }

    fn lex_pp_number(&mut self, start: u32, mut flags: TokenFlags) -> RawToken {
        // Consume leading `.` if present, then the first digit.
        if self.peek() == Some(b'.') {
            self.pos += 1;
        }
        if self.peek().is_some() {
            self.pos += 1;
        }
        while let Some(b) = self.peek() {
            match b {
                b'e' | b'E' | b'p' | b'P' => {
                    self.pos += 1;
                    if matches!(self.peek(), Some(b'+' | b'-')) {
                        self.pos += 1;
                    }
                }
                b'\'' if self.dialect.is_c23() || self.lang == Lang::Cxx => {
                    // C23 / C++14 digit separator: `'` followed by a digit or nondigit.
                    if self.peek_at(1).is_some_and(|n| n.is_ascii_alphanumeric() || n == b'_') {
                        self.pos += 2;
                        flags = flags.with(TokenFlags::HAS_DIGIT_SEP);
                    } else {
                        break;
                    }
                }
                b'.' => {
                    self.pos += 1;
                }
                _ if is_ident_continue(b) => {
                    self.pos += 1;
                }
                _ => break,
            }
        }
        RawToken { start, len: self.pos - start, kind: TokenKind::Number, flags }
    }

    fn lex_quoted(
        &mut self,
        start: u32,
        quote: u8,
        kind: TokenKind,
        mut flags: TokenFlags,
    ) -> RawToken {
        // Consume opening quote.
        self.pos += 1;
        while let Some(b) = self.peek() {
            if b == b'\n' {
                return RawToken {
                    start,
                    len: self.pos - start,
                    kind: TokenKind::Invalid,
                    flags: flags.with(TokenFlags::INCOMPLETE),
                };
            }
            self.pos += 1;
            if b == quote {
                return RawToken { start, len: self.pos - start, kind, flags };
            }
            if b == b'\\' {
                if let Some(esc) = self.peek() {
                    if esc == b'\n' {
                        return RawToken {
                            start,
                            len: self.pos - start,
                            kind: TokenKind::Invalid,
                            flags: flags.with(TokenFlags::INCOMPLETE),
                        };
                    }
                    if matches!(esc, b'u' | b'U') {
                        flags = flags.with(TokenFlags::HAS_UCN);
                    }
                    self.pos += 1;
                } else {
                    return RawToken {
                        start,
                        len: self.pos - start,
                        kind: TokenKind::Invalid,
                        flags: flags.with(TokenFlags::INCOMPLETE),
                    };
                }
            }
        }
        RawToken {
            start, len: self.pos - start, kind: TokenKind::Invalid,
            flags: flags.with(TokenFlags::INCOMPLETE),
        }
    }

    fn lex_punct(&mut self, start: u32, b: u8, flags: TokenFlags) -> RawToken {
        let is_cxx = matches!(self.lang, Lang::Cxx);
        self.pos += 1;
        let next = self.peek();
        let next2 = self.peek_at(1);
        let kind = match b {
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b'[' => TokenKind::LBracket,
            b']' => TokenKind::RBracket,
            b'{' => TokenKind::LBrace,
            b'}' => TokenKind::RBrace,
            b',' => TokenKind::Comma,
            b';' => TokenKind::Semi,
            b'?' => TokenKind::Question,
            b'~' => TokenKind::Tilde,
            b'.' => match (next, next2) {
                (Some(b'.'), Some(b'.')) => {
                    self.pos += 2;
                    TokenKind::Ellipsis
                }
                (Some(b'*'), Some(_) | None) if is_cxx => {
                    self.pos += 1;
                    TokenKind::DotStar
                }
                (Some(_) | None, Some(_) | None) => TokenKind::Dot,
            },
            b':' => match next {
                Some(b':') if is_cxx => {
                    self.pos += 1;
                    TokenKind::ColonColon
                }
                // Digraph `:>` -> `]`
                Some(b'>') => {
                    self.pos += 1;
                    TokenKind::RBracket
                }
                Some(_) | None => TokenKind::Colon,
            },
            b'!' => {
                if next == Some(b'=') {
                    self.pos += 1;
                    TokenKind::BangEq
                } else {
                    TokenKind::Bang
                }
            }
            b'+' => match next {
                Some(b'+') => {
                    self.pos += 1;
                    TokenKind::PlusPlus
                }
                Some(b'=') => {
                    self.pos += 1;
                    TokenKind::PlusEq
                }
                Some(_) | None => TokenKind::Plus,
            },
            b'-' => match (next, next2) {
                (Some(b'>'), Some(b'*')) if is_cxx => {
                    self.pos += 2;
                    TokenKind::ArrowStar
                }
                (Some(b'>'), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::Arrow
                }
                (Some(b'-'), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::MinusMinus
                }
                (Some(b'='), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::MinusEq
                }
                (Some(_) | None, Some(_) | None) => TokenKind::Minus,
            },
            b'*' => {
                if next == Some(b'=') {
                    self.pos += 1;
                    TokenKind::StarEq
                } else {
                    TokenKind::Star
                }
            }
            b'/' => {
                if next == Some(b'=') {
                    self.pos += 1;
                    TokenKind::SlashEq
                } else {
                    TokenKind::Slash
                }
            }
            b'%' => match (next, next2) {
                (Some(b'='), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::PercentEq
                }
                // Digraph `%>` -> `}`
                (Some(b'>'), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::RBrace
                }
                // Digraph `%:%:` -> `##`
                (Some(b':'), Some(b'%')) if self.peek_at(2) == Some(b':') => {
                    self.pos += 3;
                    TokenKind::HashHash
                }
                // Digraph `%:` -> `#`
                (Some(b':'), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::Hash
                }
                (Some(_) | None, Some(_) | None) => TokenKind::Percent,
            },
            b'&' => match next {
                Some(b'&') => {
                    self.pos += 1;
                    TokenKind::AmpAmp
                }
                Some(b'=') => {
                    self.pos += 1;
                    TokenKind::AmpEq
                }
                Some(_) | None => TokenKind::Amp,
            },
            b'|' => match next {
                Some(b'|') => {
                    self.pos += 1;
                    TokenKind::PipePipe
                }
                Some(b'=') => {
                    self.pos += 1;
                    TokenKind::PipeEq
                }
                Some(_) | None => TokenKind::Pipe,
            },
            b'^' => {
                if next == Some(b'=') {
                    self.pos += 1;
                    TokenKind::CaretEq
                } else {
                    TokenKind::Caret
                }
            }
            b'=' => {
                if next == Some(b'=') {
                    self.pos += 1;
                    TokenKind::EqEq
                } else {
                    TokenKind::Eq
                }
            }
            b'<' => match (next, next2) {
                (Some(b'<'), Some(b'=')) => {
                    self.pos += 2;
                    TokenKind::LtLtEq
                }
                (Some(b'<'), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::LtLt
                }
                (Some(b'='), Some(b'>')) if is_cxx => {
                    self.pos += 2;
                    TokenKind::Spaceship
                }
                (Some(b'='), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::LtEq
                }
                // Digraph `<:` -> `[` (in C++ `<::` is `<` followed by `::`, not `[` `:`, unless `<:::` or `<::>`)
                (Some(b':'), Some(_) | None)
                    if !(is_cxx
                        && next2 == Some(b':')
                        && !matches!(self.peek_at(2), Some(b':' | b'>'))) =>
                {
                    self.pos += 1;
                    TokenKind::LBracket
                }
                // Digraph `<%` -> `{`
                (Some(b'%'), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::LBrace
                }
                (Some(_) | None, Some(_) | None) => TokenKind::Lt,
            },
            b'>' => match (next, next2) {
                (Some(b'>'), Some(b'=')) => {
                    self.pos += 2;
                    TokenKind::GtGtEq
                }
                (Some(b'>'), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::GtGt
                }
                (Some(b'='), Some(_) | None) => {
                    self.pos += 1;
                    TokenKind::GtEq
                }
                (Some(_) | None, Some(_) | None) => TokenKind::Gt,
            },
            b'#' => {
                if next == Some(b'#') {
                    self.pos += 1;
                    TokenKind::HashHash
                } else {
                    TokenKind::Hash
                }
            }
            _ => TokenKind::Invalid,
        };

        RawToken { start, len: self.pos - start, kind, flags }
    }
}

/// Parses an integer preprocessing-number literal (supporting decimal, `0x` hex, `0b` binary,
/// `0` octal, C23 `'` digit separators, and `u`/`U`/`l`/`L`/`ll`/`LL`/`wb`/`WB` suffixes) into
/// `(value: u64, unsigned: bool)`. Returns `None` for floating-point or invalid integer literals.
pub fn parse_int_literal(bytes: &[u8]) -> Option<(u64, bool)> {
    let literal = decode_integer(bytes)?;
    Some((literal.bits, literal.unsigned))
}

/// A preprocessing integer uses intmax_t/uintmax_t, even on ILP32. Only the
/// parser selects a narrower candidate according to the radix and suffix.
pub(super) struct IntegerLiteral {
    pub(super) bits: u64,
    pub(super) unsigned: bool,
    radix: u32,
    longs: u8,
    bit_precise: bool,
}

pub(super) fn needs_wide_int(bits: u64, unsigned: bool) -> bool {
    if unsigned { u32::try_from(bits).is_err() } else { i32::try_from(bits).is_err() }
}

impl IntegerLiteral {
    pub(super) fn ordinary_type(&self, long_is_64: bool) -> Option<(bool, bool)> {
        // ExprIntLit represents only the ordinary 32- and 64-bit candidates.
        if self.bit_precise {
            return None;
        }
        let wide_suffix = self.longs == 2 || (self.longs == 1 && long_is_64);
        let unsigned = self.unsigned || (!wide_suffix && self.radix != 10
            && needs_wide_int(self.bits, false) && !needs_wide_int(self.bits, true));
        Some((unsigned, wide_suffix || needs_wide_int(self.bits, unsigned)))
    }
}

pub(super) fn dialect_integer(bytes: &[u8], dialect: CDialect, lang: Lang) -> Option<IntegerLiteral> {
    if lang == Lang::C && !dialect.is_c23() && bytes.contains(&b'\'') {
        return None;
    }
    let literal = decode_integer(bytes)?;
    if literal.bit_precise && (!dialect.is_c23() || lang == Lang::Cxx) {
        return None;
    }
    if literal.radix == 2 && lang == Lang::C && matches!(dialect, CDialect::C11 | CDialect::C17) {
        return None;
    }
    Some(literal)
}

fn decode_integer(bytes: &[u8]) -> Option<IntegerLiteral> {
    if bytes.is_empty() {
        return None;
    }
    let mut i = 0;
    let radix: u32;
    if let [b'0', second, ..] = bytes {
        match *second {
            b'x' | b'X' => {
                radix = 16;
                i = 2;
            }
            b'b' | b'B' => {
                radix = 2;
                i = 2;
            }
            b'0'..=b'7' | b'\'' => {
                radix = 8;
                i = 1;
            }
            b'u' | b'U' | b'l' | b'L' | b'w' | b'W' => {
                radix = 10;
            }
            b'.' | b'e' | b'E' | b'p' | b'P' => return None,
            _ => return None,
        }
    } else {
        radix = 10;
    }

    let mut value: u64 = 0;
    let mut saw_digit = radix == 8; // leading `0` itself is a digit for octal `0`
    while let Some(&current) = bytes.get(i) {
        let separator = current == b'\'';
        if separator && !saw_digit {
            return None;
        }
        let at = i + usize::from(separator);
        let b = *bytes.get(at)?;
        let digit = match hex_digit(b) {
            Some(digit) if digit < 10 || radix == 16 => digit,
            Some(_) | None if separator => return None,
            Some(_) | None => break,
        };
        if digit >= radix {
            return None;
        }
        saw_digit = true;
        value = value.checked_mul(u64::from(radix))?.checked_add(u64::from(digit))?;
        i = at + 1;
    }

    if !saw_digit {
        return None;
    }

    // Parse optional integer suffix (`u`/`U`, `l`/`L`, `ll`/`LL`, `wb`/`WB`).
    let suffix = bytes.get(i..)?;
    let mut unsigned = false;
    let mut j = 0;
    let mut longs = 0;
    let mut seen_wb = false;
    while let Some(&letter) = suffix.get(j) {
        match letter {
            b'u' | b'U' if !unsigned => {
                unsigned = true;
                j += 1;
            }
            b'l' | b'L' if longs == 0 && !seen_wb => {
                if suffix.get(j + 1) == Some(&letter) {
                    longs = 2;
                    j += 2;
                } else {
                    longs = 1;
                    j += 1;
                }
            }
            b'w' | b'W'
                if !seen_wb
                    && longs == 0
                    && matches!(
                        (letter, suffix.get(j + 1)),
                        (b'w', Some(b'b')) | (b'W', Some(b'B'))
                    ) =>
            {
                seen_wb = true;
                j += 2;
            }
            _ => return None,
        }
    }

    // Only ordinary non-decimal constants can select an unsigned candidate
    // without U. A wider signed value cannot be represented by this decoder.
    if !unsigned && i64::try_from(value).is_err() {
        if radix == 10 || seen_wb {
            return None;
        }
        unsigned = true;
    }

    Some(IntegerLiteral { bits: value, unsigned, radix, longs, bit_precise: seen_wb })
}

/// Evaluates a C character literal token (e.g. `'a'`, `'\n'`, `'\x41'`, `L'x'`) to its integer value.
pub fn parse_char_literal(bytes: &[u8]) -> Option<i64> {
    parse_target_char_literal(bytes, false, IntKind::UInt)
}

pub(super) fn parse_target_char_literal(bytes: &[u8], char_signed: bool, wchar: IntKind) -> Option<i64> {
    let start_quote = bytes.iter().position(|&b| b == b'\'')?;
    let prefix = bytes.get(..start_quote)?;
    let escape_max = match prefix {
        b"" | b"u8" => u32::from(u8::MAX),
        b"L" if wchar == IntKind::UShort => u32::from(u16::MAX),
        b"u" => u32::from(u16::MAX),
        b"U" | b"L" => u32::MAX,
        _ => return None,
    };
    if bytes.last() != Some(&b'\'') {
        return None;
    }
    let body = bytes.get(start_quote + 1..bytes.len().checked_sub(1)?)?;
    if body.is_empty() {
        return None;
    }
    let mut i = 0;
    let mut acc: u32 = 0;
    let mut remaining = 4u8;
    while let Some(&current) = body.get(i) {
        let first = i == 0;
        if !first && start_quote != 0 {
            return None;
        }
        let ch: u32 = if current == b'\\' {
            i += 1;
            let esc = *body.get(i)?;
            i += 1;
            match esc {
                b'\'' | b'"' | b'?' | b'\\' => u32::from(esc),
                b'a' => 0x07,
                b'b' => 0x08,
                b'e' => 0x1B, // GNU escape
                b'f' => 0x0C,
                b'n' => u32::from(b'\n'),
                b'r' => u32::from(b'\r'),
                b't' => u32::from(b'\t'),
                b'v' => 0x0B,
                b'0'..=b'7' => {
                    let mut val = u32::from(esc - b'0');
                    let mut count = 1;
                    while count < 3 {
                        let Some(digit @ b'0'..=b'7') = body.get(i).copied() else { break };
                        val = (val << 3) | u32::from(digit - b'0');
                        i += 1;
                        count += 1;
                    }
                    if val > escape_max {
                        return None;
                    }
                    val
                }
                b'x' => {
                    let mut val: u32 = 0;
                    let mut saw = false;
                    while let Some(d) = body.get(i).copied().and_then(hex_digit) {
                        val = val.checked_mul(16)?.checked_add(d)?;
                        i += 1;
                        saw = true;
                    }
                    if !saw || val > escape_max {
                        return None;
                    }
                    val
                }
                b'u' | b'U' => {
                    let need = if esc == b'u' { 4 } else { 8 };
                    let mut val: u32 = 0;
                    for _ in 0..need {
                        let d = hex_digit(*body.get(i)?)?;
                        val = (val << 4) | d;
                        i += 1;
                    }
                    let scalar = char::from_u32(val)?;
                    if start_quote == 0 && !scalar.is_ascii() {
                        // Pack the same execution bytes as the UTF-8 source spelling.
                        let mut encoded = [0; 4];
                        for &byte in scalar.encode_utf8(&mut encoded).as_bytes() {
                            remaining = remaining.checked_sub(1)?;
                            acc = (acc << 8) | u32::from(byte);
                        }
                        continue;
                    }
                    if val > escape_max || (start_quote == 2 && !scalar.is_ascii()) {
                        return None;
                    }
                    val
                }
                // An unknown escape must not silently change a #if branch.
                _ => return None,
            }
        } else if start_quote != 0 && !current.is_ascii() {
            let Ok(text) = core::str::from_utf8(body.get(i..)?) else { return None };
            let scalar = text.chars().next()?;
            if start_quote == 2 || u32::from(scalar) > escape_max {
                return None;
            }
            i += scalar.len_utf8();
            u32::from(scalar)
        } else {
            if matches!(current, b'\'' | b'\n' | b'\r') {
                return None;
            }
            i += 1;
            u32::from(current)
        };
        // Ordinary single-byte constants are promoted through plain char.
        // Multicharacter constants instead pack the original byte values.
        if first && i == body.len() && start_quote == 0 && char_signed {
            let Ok(byte) = u8::try_from(ch) else { return None };
            return Some(i64::from(i8::from_ne_bytes([byte])));
        }
        // A fifth execution byte would discard the high byte of the C int.
        remaining = remaining.checked_sub(1)?;
        acc = (acc << 8) | ch;
    }
    // An ordinary multicharacter constant has type int, even in #if.
    let signed = start_quote == 0 || (prefix == b"L" && wchar == IntKind::Int);
    Some(if signed { i64::from(i32::from_ne_bytes(acc.to_ne_bytes())) } else { i64::from(acc) })
}

#[test]
fn integer_signed_range_depends_on_radix_and_suffix() {
    assert_eq!(parse_int_literal(b"9223372036854775807LL"), Some((9_223_372_036_854_775_807, false)));
    assert_eq!(parse_int_literal(b"9223372036854775808"), None);
    assert_eq!(parse_int_literal(b"9223372036854775808L"), None);
    assert_eq!(parse_int_literal(b"18446744073709551615ULL"), Some((u64::MAX, true)));
    assert_eq!(parse_int_literal(b"0xffffffffffffffffLL"), Some((u64::MAX, true)));
    assert_eq!(parse_int_literal(b"0xffffffffffffffffwb"), None);
    assert_eq!(parse_int_literal(b"0xffffffffffffffffuwb"), Some((u64::MAX, true)));
    assert_eq!(parse_int_literal(b"037777777777UL"), Some((u64::from(u32::MAX), true)));
    assert_eq!(parse_int_literal(b"0b101LLu"), Some((5, true)));
    assert_eq!(parse_int_literal(b"08"), None);
    assert_eq!(parse_int_literal(b"1lL"), None);
    assert_eq!(parse_int_literal(b"1uLu"), None);
    assert!(dialect_integer(b"1'2", CDialect::C17, Lang::C).is_none());
    let long = decode_integer(b"0xffffffffL");
    assert_eq!(long.as_ref().and_then(|n| n.ordinary_type(true)), Some((false, true)));
    assert_eq!(long.as_ref().and_then(|n| n.ordinary_type(false)), Some((true, false)));
}

#[test]
fn character_escape_width_and_plain_char_promotion() {
    assert_eq!(parse_char_literal(br"'\8'"), None);
    assert_eq!(parse_char_literal(br"'\q'"), None);
    assert_eq!(parse_target_char_literal(br"L'\xffffffff'", true, IntKind::Int), Some(-1));
    assert_eq!(parse_target_char_literal(br"L'\x10000'", true, IntKind::UShort), None);
    assert_eq!(parse_target_char_literal(br"'\377'", true, IntKind::Int), Some(-1));
    assert_eq!(parse_target_char_literal(br"'\xff'", false, IntKind::Int), Some(255));
    assert_eq!(parse_target_char_literal(br"u8'\xff'", true, IntKind::Int), Some(255));
    assert_eq!(parse_target_char_literal(br"'a\xff'", true, IntKind::Int), Some(0x61ff));
    assert_eq!(parse_char_literal(br"'\400'"), None);
    assert_eq!(parse_char_literal(br"'\x100'"), None);
    assert_eq!(parse_char_literal(br"u'\x100'"), Some(256));
    assert_eq!(parse_char_literal(br"u'\x10000'"), None);
    assert_eq!(parse_char_literal(br"U'\x100000041'"), None);
    assert_eq!(parse_char_literal(br"'\xffABC'"), None);
    assert_eq!(parse_char_literal(br"'\377ABC'"), Some(i64::from(i32::from_be_bytes([0xff, b'A', b'B', b'C']))));
    assert_eq!(parse_char_literal(br"u8'ab'"), None);
    assert_eq!(parse_char_literal(br"u8'\u00e9'"), None);
    assert_eq!(parse_char_literal(br"u'\U0001f600'"), None);
    assert_eq!(parse_char_literal(br"U'\ud800'"), None);
    assert_eq!(parse_char_literal("U'é'".as_bytes()), Some(0xe9));
    assert_eq!(parse_char_literal(br"'\u00e9'"), parse_char_literal("'é'".as_bytes()));
}

#[inline]
pub(super) const fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b == b'$' || b >= 0x80
}

#[inline]
pub(super) const fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$' || b >= 0x80
}

#[inline]
fn hex_digit(b: u8) -> Option<u32> {
    match b {
        b'0'..=b'9' => Some(u32::from(b - b'0')),
        b'a'..=b'f' => Some(u32::from(b - b'a' + 10)),
        b'A'..=b'F' => Some(u32::from(b - b'A' + 10)),
        _ => None,
    }
}

/// Checks for `\uXXXX` (6 bytes) or `\UXXXXXXXX` (10 bytes) starting at `src[pos] == b'\\'`.
fn scan_ucn(src: &[u8], pos: usize) -> Option<u32> {
    if src.get(pos) != Some(&b'\\') {
        return None;
    }
    let width = match src.get(pos + 1) {
        Some(b'u') => 6u32,
        Some(b'U') => 10u32,
        Some(_) | None => return None,
    };
    let end = pos.checked_add(at(width))?;
    for &b in src.get(pos + 2..end)? {
        if !b.is_ascii_hexdigit() {
            return None;
        }
    }
    Some(width)
}
