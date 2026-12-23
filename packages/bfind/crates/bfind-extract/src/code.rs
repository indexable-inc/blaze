//! Fast single-pass lexical code symbol extractor.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, explicit
//! [`blaze_own::SharedAlloc`], zero manual indexed slice loops, strictly bounded output.
//!
//! Supported languages:
//! - Rust (`.rs`)
//! - JavaScript / TypeScript (`.js`, `.mjs`, `.cjs`, `.ts`, `.tsx`, `.jsx`)
//! - Python (`.py`, `.pyi`)
//! - Go (`.go`)
//! - C / C++ (`.c`, `.h`, `.cpp`, `.hpp`, `.cc`, `.hh`, `.cxx`, `.hxx`)
//! - Shell (`.sh`, `.zsh`, `.bash`)

use blaze_int::Int;
use blaze_memchr::{memchr, memchr_iter, memchr2, memchr3, memmem};
use blaze_own::cap::Vec;
use blaze_own::{DropWith, LinearGuard, SharedAlloc, String as OwnString};

/// Default and hard upper bound on extracted symbols per file.
pub const DEFAULT_MAX_SYMBOLS: usize = 2_048;

/// Default and hard upper bound on source bytes scanned per file (4 MiB).
pub const DEFAULT_MAX_CODE_BYTES: usize = 4 * 1024 * 1024;

/// Maximum UTF-8 byte length stored for a single symbol name.
const MAX_SYMBOL_NAME_LEN: usize = 256;

/// Supported source languages for lexical symbol extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CodeLang {
    Rust,
    JsTs,
    Python,
    Go,
    Cpp,
    Shell,
}

impl CodeLang {
    /// Classify a file extension (with or without leading `.`, ASCII case-insensitive).
    #[must_use]
    pub fn from_extension(ext: &str) -> Option<Self> {
        let trimmed = ext.strip_prefix('.').unwrap_or(ext);
        let mut buf = [0u8; 8];
        if trimmed.is_empty() || trimmed.len() > buf.len() {
            return None;
        }
        let len = trimmed.len();
        buf.iter_mut()
            .zip(trimmed.as_bytes().iter())
            .for_each(|(dst, &src)| *dst = src.to_ascii_lowercase());
        let lower = buf.get(..len)?;
        match lower {
            b"rs" => Some(Self::Rust),
            b"js" | b"mjs" | b"cjs" | b"ts" | b"tsx" | b"jsx" => Some(Self::JsTs),
            b"py" | b"pyi" => Some(Self::Python),
            b"go" => Some(Self::Go),
            b"c" | b"h" | b"cpp" | b"hpp" | b"cc" | b"hh" | b"cxx" | b"hxx" => Some(Self::Cpp),
            b"sh" | b"zsh" | b"bash" => Some(Self::Shell),
            _ => None,
        }
    }
}

/// Kind of extracted code symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SymbolKind {
    Fn,
    Struct,
    Enum,
    Trait,
    Impl,
    Type,
    Const,
    Class,
    Interface,
    Import,
}

/// A single extracted code symbol with its 1-based line number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodeSymbol<'a> {
    pub kind: SymbolKind,
    pub name: OwnString<SharedAlloc<'a>>,
    pub line_no: u32,
}

/// Per-file budgets. Each may reduce, but never raise, the standard limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeExtractConfig {
    pub max_symbols: usize,
    pub max_bytes: usize,
}

impl CodeExtractConfig {
    #[must_use]
    pub const fn new(max_symbols: usize, max_bytes: usize) -> Self {
        Self { max_symbols, max_bytes }
    }

    #[must_use]
    pub const fn standard() -> Self {
        Self { max_symbols: DEFAULT_MAX_SYMBOLS, max_bytes: DEFAULT_MAX_CODE_BYTES }
    }
}

/// Extract code symbols from `source` using `max_symbols` and [`DEFAULT_MAX_CODE_BYTES`].
pub fn extract_code_symbols<'a>(
    source: &[u8],
    lang: CodeLang,
    max_symbols: usize,
    alloc: SharedAlloc<'a>,
) -> LinearGuard<Vec<CodeSymbol<'a>>, impl FnOnce(Vec<CodeSymbol<'a>>) + use<'a>> {
    extract_code_symbols_with_config(
        source,
        lang,
        CodeExtractConfig::new(max_symbols, DEFAULT_MAX_CODE_BYTES),
        alloc,
    )
}

/// Extract code symbols from `source` under explicit [`CodeExtractConfig`] bounds.
/// If allocation fails, return the prefix of complete symbols collected so far.
pub fn extract_code_symbols_with_config<'a>(
    source: &[u8],
    lang: CodeLang,
    config: CodeExtractConfig,
    alloc: SharedAlloc<'a>,
) -> LinearGuard<Vec<CodeSymbol<'a>>, impl FnOnce(Vec<CodeSymbol<'a>>) + use<'a>> {
    let mut out = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc.local()));
    if config.max_symbols == 0 || source.is_empty() {
        return out;
    }
    let max_bytes = config.max_bytes.min(DEFAULT_MAX_CODE_BYTES);
    let bounded = source.get(..max_bytes).unwrap_or(source);
    let mut lexer = Lexer::new(bounded, lang);
    let mut emitter = Emitter {
        out: &mut out,
        max: config.max_symbols.min(DEFAULT_MAX_SYMBOLS),
        alloc,
    };

    match lang {
        CodeLang::Rust => extract_rust(&mut lexer, &mut emitter),
        CodeLang::JsTs => extract_jsts(&mut lexer, &mut emitter),
        CodeLang::Python => extract_python(&mut lexer, &mut emitter),
        CodeLang::Go => extract_go(&mut lexer, &mut emitter),
        CodeLang::Cpp => extract_cpp(&mut lexer, &mut emitter),
        CodeLang::Shell => extract_shell(&mut lexer, &mut emitter),
    }

    out
}

struct Emitter<'a, 'out> {
    out: &'out mut Vec<CodeSymbol<'a>>,
    max: usize,
    alloc: SharedAlloc<'a>,
}

impl<'a> Emitter<'a, '_> {
    #[inline]
    fn is_full(&self) -> bool {
        self.out.len() >= self.max
    }

    fn push_bytes(&mut self, kind: SymbolKind, name: &[u8], line_no: u32) {
        if self.is_full() {
            return;
        }
        let trimmed = trim_ascii_whitespace(name);
        if trimmed.is_empty() || memchr(0, trimmed).is_some() {
            return;
        }
        // Validate before truncation so an invalid tail cannot become a valid name.
        let Ok(name) = core::str::from_utf8(trimmed) else {
            return;
        };
        let mut end = name.len().min(MAX_SYMBOL_NAME_LEN);
        while end > 0 && !name.is_char_boundary(end) {
            end -= 1;
        }
        let Some(text) = name.get(..end) else {
            return;
        };
        let mut owned = OwnString::new_in(self.alloc);
        if owned.try_push_str(text).is_err() {
            self.max = self.out.len();
            return;
        }
        let pushed = with alloc = self.alloc.local() {
            self.out.try_push(CodeSymbol { kind, name: owned, line_no })
        };
        if pushed.is_err() {
            self.max = self.out.len();
        }
    }

    fn push_two_parts(&mut self, kind: SymbolKind, a: &[u8], sep: &str, b: &[u8], line_no: u32) {
        if self.is_full() {
            return;
        }
        let a_trim = trim_ascii_whitespace(a);
        let b_trim = trim_ascii_whitespace(b);
        let (Ok(a_str), Ok(b_str)) = (core::str::from_utf8(a_trim), core::str::from_utf8(b_trim))
        else {
            return;
        };
        if a_str.is_empty() || b_str.is_empty() {
            return;
        }
        if a_str.len().saturating_add(sep.len()).saturating_add(b_str.len()) > MAX_SYMBOL_NAME_LEN {
            self.push_bytes(kind, a_trim, line_no);
            return;
        }
        let mut buf = [0u8; MAX_SYMBOL_NAME_LEN];
        let len = append_buf(&mut buf, 0, a_trim);
        let len = append_buf(&mut buf, len, sep.as_bytes());
        let len = append_buf(&mut buf, len, b_trim);
        if let Some(name) = buf.get(..len) {
            self.push_bytes(kind, name, line_no);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TokenKind<'src> {
    Ident(&'src [u8]),
    StrLit(&'src [u8]),
    Punct(u8),
    Newline,
}

#[derive(Clone, Copy, Debug)]
struct Token<'src> {
    kind: TokenKind<'src>,
    line_no: u32,
    at_line_start: bool,
}

struct Lexer<'src> {
    rest: &'src [u8],
    lang: CodeLang,
    line_no: u32,
    at_line_start: bool,
    peeked: Option<Token<'src>>,
}

impl<'src> Lexer<'src> {
    fn new(input: &'src [u8], lang: CodeLang) -> Self {
        Self { rest: input, lang, line_no: 1, at_line_start: true, peeked: None }
    }

    fn peek(&mut self) -> Option<Token<'src>> {
        if self.peeked.is_none() {
            self.peeked = self.scan_next();
        }
        self.peeked
    }

    /// Accept a token already read by peek or peek_non_newline.
    fn consume_peeked(&mut self) {
        self.peeked = None;
    }

    fn next_token(&mut self) -> Option<Token<'src>> {
        if let Some(tok) = self.peeked.take() {
            return Some(tok);
        }
        self.scan_next()
    }

    fn next_non_newline(&mut self) -> Option<Token<'src>> {
        loop {
            let tok = self.next_token()?;
            if !matches!(tok.kind, TokenKind::Newline) {
                return Some(tok);
            }
        }
    }

    fn peek_non_newline(&mut self) -> Option<Token<'src>> {
        loop {
            let tok = self.peek()?;
            if matches!(tok.kind, TokenKind::Newline) {
                self.consume_peeked();
            } else {
                return Some(tok);
            }
        }
    }

    fn consume_rest_of_line(&mut self) -> &'src [u8] {
        self.peeked = None;
        let rest = self.rest;
        match memchr(b'\n', rest).and_then(|pos| rest.split_at_checked(pos)) {
            Some((line, tail)) => {
                self.rest = tail.strip_prefix(b"\n").unwrap_or(tail);
                self.line_no = self.line_no.saturating_add(1);
                self.at_line_start = true;
                line.strip_suffix(b"\r").unwrap_or(line)
            }
            None => {
                let line = self.rest;
                self.rest = b"";
                self.at_line_start = false;
                line
            }
        }
    }

    fn skip_line_comment(&mut self) {
        self.rest = memchr(b'\n', self.rest).and_then(|pos| self.rest.get(pos..)).unwrap_or(b"");
    }

    fn skip_block_comment(&mut self, nested: bool) {
        let mut depth: usize = 1;
        while !self.rest.is_empty() && depth > 0 {
            let rest = self.rest;
            let marker = memchr2(b'*', b'/', rest);
            let Some((skipped, tail)) = marker.and_then(|pos| rest.split_at_checked(pos)) else {
                self.bump_newlines(self.rest);
                self.rest = b"";
                return;
            };
            self.bump_newlines(skipped);
            if let Some(after) = tail.strip_prefix(b"*/") {
                depth = depth.saturating_sub(1);
                self.rest = after;
            } else if let Some(after) = tail.strip_prefix(b"/*").filter(|_| nested) {
                depth = depth.saturating_add(1);
                self.rest = after;
            } else if let Some((_, after)) = tail.split_first() {
                self.rest = after;
            } else {
                self.rest = b"";
            }
        }
    }

    fn bump_newlines(&mut self, slice: &[u8]) {
        let count = memchr_iter(b'\n', slice).count();
        if count > 0 {
            self.line_no = self.line_no.saturating_add(count.saturate::<u32>());
        }
    }

    fn scan_quoted(&mut self, quote: u8, allow_escape: bool) -> Option<&'src [u8]> {
        let start = self.rest;
        let mut scanned: usize = 0;
        let mut cur = self.rest;
        while !cur.is_empty() {
            let hit = if allow_escape {
                memchr3(quote, b'\\', b'\n', cur)
            } else {
                memchr2(quote, b'\n', cur)
            };
            let Some(pos) = hit else {
                self.rest = b"";
                return None;
            };
            scanned = scanned.saturating_add(pos);
            let Some((&b, after)) = cur.get(pos..).and_then(|tail| tail.split_first()) else {
                self.rest = b"";
                return None;
            };
            if b == quote {
                self.rest = after;
                return start.get(..scanned);
            } else if b == b'\n' {
                self.line_no = self.line_no.saturating_add(1);
                scanned = scanned.saturating_add(1);
                cur = after;
            } else {
                // Backslash escape: skip the escaped byte if present.
                if let Some((&esc, after_esc)) = after.split_first() {
                    if esc == b'\n' {
                        self.line_no = self.line_no.saturating_add(1);
                    }
                    scanned = scanned.saturating_add(2);
                    cur = after_esc;
                } else {
                    self.rest = b"";
                    return None;
                }
            }
        }
        self.rest = b"";
        None
    }

    fn scan_triple_quoted(&mut self, delim: &[u8; 3]) -> &'src [u8] {
        let start = self.rest;
        let mut cur = self.rest;
        let mut scanned: usize = 0;
        while !cur.is_empty() {
            let marker = memmem::find(cur, delim);
            let Some((before, tail)) = marker.and_then(|pos| cur.split_at_checked(pos)) else {
                self.bump_newlines(cur);
                self.rest = b"";
                return start;
            };
            let pos = before.len();
            // Count consecutive trailing backslashes right before delimiter.
            let backslashes = before.iter().rev().take_while(|&&b| b == b'\\').count();
            self.bump_newlines(before);
            if backslashes % 2 == 1 {
                // Escaped quote; advance past one byte and keep scanning.
                if let Some((_, after_one)) = tail.split_first() {
                    scanned = scanned.saturating_add(pos).saturating_add(1);
                    cur = after_one;
                    continue;
                }
            }
            scanned = scanned.saturating_add(pos);
            self.rest = tail.get(3..).unwrap_or(b"");
            return start.get(..scanned).unwrap_or(start);
        }
        self.rest = b"";
        start
    }

    fn try_scan_rust_raw_string(&mut self) -> Option<&'src [u8]> {
        // Expect `r` or `br` or `cr` already checked; `self.rest` starts at `r`.
        let after_r = self.rest.strip_prefix(b"r")?;
        let hashes = after_r.iter().take_while(|&&b| b == b'#').count();
        if hashes > 32 {
            return None;
        }
        let after_hashes = after_r.get(hashes..)?;
        let content_start = after_hashes.strip_prefix(b"\"")?;
        let mut cur = content_start;
        let mut scanned: usize = 0;
        while !cur.is_empty() {
            let Some(pos) = memchr(b'"', cur) else {
                self.bump_newlines(cur);
                self.rest = b"";
                return Some(content_start);
            };
            let (before, tail) = cur.split_at_checked(pos)?;
            self.bump_newlines(before);
            let after_quote = tail.strip_prefix(b"\"").unwrap_or(b"");
            let trailing_hashes = after_quote.iter().take(hashes).filter(|&&b| b == b'#').count();
            if trailing_hashes == hashes {
                self.rest = after_quote.get(hashes..).unwrap_or(b"");
                return Some(content_start.get(..scanned.saturating_add(pos)).unwrap_or(content_start));
            }
            scanned = scanned.saturating_add(pos).saturating_add(1);
            cur = after_quote;
        }
        self.rest = b"";
        Some(content_start)
    }

    fn try_skip_rust_char_lit(&mut self) -> bool {
        // `self.rest` starts right after opening `'`.
        if let Some(after_bs) = self.rest.strip_prefix(b"\\") {
            let window = after_bs.get(..12).unwrap_or(after_bs);
            if let Some(end) = memchr(b'\'', window) {
                let inside = window.get(..end).unwrap_or(b"");
                if memchr(b'\n', inside).is_none() {
                    let Some(after) = after_bs.get(end..).and_then(|s| s.strip_prefix(b"'")) else {
                        return false;
                    };
                    self.rest = after;
                    return true;
                }
            }
            return false;
        }
        // Single UTF-8 character followed immediately by `'`.
        let Some((&first, _)) = self.rest.split_first() else {
            return false;
        };
        if first == b'\n' || first == b'\r' || first == b'\'' {
            return false;
        }
        let char_len = utf8_char_width(first);
        let Some(after_char) = self.rest.get(char_len..) else {
            return false;
        };
        if let Some(after_close) = after_char.strip_prefix(b"'") {
            self.rest = after_close;
            return true;
        }
        false
    }

    fn scan_next(&mut self) -> Option<Token<'src>> {
        loop {
            let rest = self.rest;
            let (&b, tail) = rest.split_first()?;
            match b {
                b' ' | b'\t' | b'\r' | 0x0C => {
                    self.rest = tail;
                }
                b'\n' => {
                    let line_no = self.line_no;
                    self.rest = tail;
                    self.line_no = self.line_no.saturating_add(1);
                    let was_start = self.at_line_start;
                    self.at_line_start = true;
                    return Some(Token {
                        kind: TokenKind::Newline,
                        line_no,
                        at_line_start: was_start,
                    });
                }
                b'/' if matches!(
                    self.lang,
                    CodeLang::Rust | CodeLang::JsTs | CodeLang::Go | CodeLang::Cpp
                ) =>
                {
                    if let Some(after) = tail.strip_prefix(b"/") {
                        self.rest = after;
                        self.skip_line_comment();
                        continue;
                    }
                    if let Some(after) = tail.strip_prefix(b"*") {
                        self.rest = after;
                        self.skip_block_comment(matches!(self.lang, CodeLang::Rust));
                        continue;
                    }
                    let tok = self.emit_punct(b, tail);
                    return Some(tok);
                }
                b'#' if matches!(self.lang, CodeLang::Python | CodeLang::Shell) => {
                    self.rest = tail;
                    self.skip_line_comment();
                }
                b'"' => {
                    let line_no = self.line_no;
                    let was_start = self.at_line_start;
                    self.at_line_start = false;
                    if let (CodeLang::Python, Some(after_triple)) =
                        (self.lang, rest.strip_prefix(b"\"\"\""))
                    {
                        self.rest = after_triple;
                        let lit = self.scan_triple_quoted(b"\"\"\"");
                        return Some(Token {
                            kind: TokenKind::StrLit(lit),
                            line_no,
                            at_line_start: was_start,
                        });
                    }
                    self.rest = tail;
                    let lit = self.scan_quoted(b'"', true)?;
                    return Some(Token {
                        kind: TokenKind::StrLit(lit),
                        line_no,
                        at_line_start: was_start,
                    });
                }
                b'\'' => {
                    let line_no = self.line_no;
                    let was_start = self.at_line_start;
                    self.at_line_start = false;
                    if let (CodeLang::Python, Some(after_triple)) =
                        (self.lang, rest.strip_prefix(b"'''"))
                    {
                        self.rest = after_triple;
                        let lit = self.scan_triple_quoted(b"'''");
                        return Some(Token {
                            kind: TokenKind::StrLit(lit),
                            line_no,
                            at_line_start: was_start,
                        });
                    }
                    if matches!(self.lang, CodeLang::Rust) {
                        self.rest = tail;
                        if self.try_skip_rust_char_lit() {
                            return Some(Token {
                                kind: TokenKind::StrLit(b""),
                                line_no,
                                at_line_start: was_start,
                            });
                        }
                        return Some(Token {
                            kind: TokenKind::Punct(b'\''),
                            line_no,
                            at_line_start: was_start,
                        });
                    }
                    self.rest = tail;
                    let allow_escape = !matches!(self.lang, CodeLang::Shell);
                    let lit = self.scan_quoted(b'\'', allow_escape)?;
                    return Some(Token {
                        kind: TokenKind::StrLit(lit),
                        line_no,
                        at_line_start: was_start,
                    });
                }
                b'`' if matches!(self.lang, CodeLang::JsTs | CodeLang::Go) => {
                    let line_no = self.line_no;
                    let was_start = self.at_line_start;
                    self.at_line_start = false;
                    self.rest = tail;
                    let allow_escape = matches!(self.lang, CodeLang::JsTs);
                    let lit = self.scan_quoted(b'`', allow_escape)?;
                    return Some(Token {
                        kind: TokenKind::StrLit(lit),
                        line_no,
                        at_line_start: was_start,
                    });
                }
                b if is_ident_start(b, self.lang) => {
                    let line_no = self.line_no;
                    let was_start = self.at_line_start;
                    self.at_line_start = false;
                    if matches!(self.lang, CodeLang::Rust) && b == b'r' {
                        if let Some(lit) = self.try_scan_rust_raw_string() {
                            return Some(Token {
                                kind: TokenKind::StrLit(lit),
                                line_no,
                                at_line_start: was_start,
                            });
                        }
                    }
                    if matches!(self.lang, CodeLang::Rust)
                        && (b == b'b' || b == b'c')
                        && tail.starts_with(b"r")
                    {
                        self.rest = tail;
                        if let Some(lit) = self.try_scan_rust_raw_string() {
                            return Some(Token {
                                kind: TokenKind::StrLit(lit),
                                line_no,
                                at_line_start: was_start,
                            });
                        }
                        self.rest = rest;
                    }
                    let len = self
                        .rest
                        .iter()
                        .take_while(|&&ch| is_ident_continue(ch, self.lang))
                        .count();
                    let (ident, after) = self.rest.split_at_checked(len)?;
                    self.rest = after;
                    return Some(Token {
                        kind: TokenKind::Ident(ident),
                        line_no,
                        at_line_start: was_start,
                    });
                }
                other => {
                    let tok = self.emit_punct(other, tail);
                    return Some(tok);
                }
            }
        }
    }

    fn emit_punct(&mut self, ch: u8, tail: &'src [u8]) -> Token<'src> {
        let line_no = self.line_no;
        let was_start = self.at_line_start;
        self.at_line_start = false;
        self.rest = tail;
        Token { kind: TokenKind::Punct(ch), line_no, at_line_start: was_start }
    }
}

fn is_ident_start(b: u8, lang: CodeLang) -> bool {
    b.is_ascii_alphabetic()
        || b == b'_'
        || (matches!(lang, CodeLang::JsTs) && b == b'$')
}

fn is_ident_continue(b: u8, lang: CodeLang) -> bool {
    b.is_ascii_alphanumeric()
        || b == b'_'
        || (matches!(lang, CodeLang::JsTs) && b == b'$')
        || (matches!(lang, CodeLang::Shell) && b == b'-')
}

fn utf8_char_width(first: u8) -> usize {
    if first < 0x80 {
        1
    } else if first < 0xE0 {
        2
    } else if first < 0xF0 {
        3
    } else {
        4
    }
}

fn trim_ascii_whitespace(mut bytes: &[u8]) -> &[u8] {
    while let Some((&b, rest)) = bytes.split_first() {
        if b.is_ascii_whitespace() {
            bytes = rest;
        } else {
            break;
        }
    }
    while let Some((&b, rest)) = bytes.split_last() {
        if b.is_ascii_whitespace() {
            bytes = rest;
        } else {
            break;
        }
    }
    bytes
}

/// Only a matching close within the token budget permits parsing the suffix.
fn skip_balanced(lexer: &mut Lexer<'_>, open: u8, close: u8, max_steps: usize) -> bool {
    let mut depth: u32 = 1;
    let mut steps: usize = 0;
    while depth > 0 && steps < max_steps {
        steps += 1;
        let Some(tok) = lexer.next_token() else {
            return false;
        };
        match tok.kind {
            TokenKind::Punct(b) if b == open => depth = depth.saturating_add(1),
            TokenKind::Punct(b) if b == close => depth = depth.saturating_sub(1),
            TokenKind::Ident(_) | TokenKind::StrLit(_) | TokenKind::Punct(_) | TokenKind::Newline => {}
        }
    }
    depth == 0
}

// ============================================================================
// Rust extractor
// ============================================================================

fn extract_rust(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>) {
    while !emitter.is_full() {
        let Some(tok) = lexer.next_non_newline() else {
            break;
        };
        let TokenKind::Ident(word) = tok.kind else {
            continue;
        };
        match word {
            b"fn" => {
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                    lexer.next_non_newline()
                {
                    emitter.push_bytes(SymbolKind::Fn, name, line_no);
                }
            }
            b"struct" => {
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                    lexer.next_non_newline()
                {
                    emitter.push_bytes(SymbolKind::Struct, name, line_no);
                }
            }
            b"enum" => {
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                    lexer.next_non_newline()
                {
                    emitter.push_bytes(SymbolKind::Enum, name, line_no);
                }
            }
            b"trait" => {
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                    lexer.next_non_newline()
                {
                    emitter.push_bytes(SymbolKind::Trait, name, line_no);
                }
            }
            b"type" => {
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                    lexer.next_non_newline()
                {
                    emitter.push_bytes(SymbolKind::Type, name, line_no);
                }
            }
            b"const" => {
                if let Some(next) = lexer.peek_non_newline() {
                    if let TokenKind::Ident(next_word) = next.kind {
                        // `const fn`, `const unsafe fn`, `const extern`: let `fn` handle it.
                        if matches!(next_word, b"fn" | b"unsafe" | b"extern" | b"async") {
                            continue;
                        }
                        lexer.consume_peeked();
                        // Require `:` after const name to distinguish from `const { ... }` or `const N: usize`
                        if let Some(Token { kind: TokenKind::Punct(b':'), .. }) =
                            lexer.peek_non_newline()
                        {
                            emitter.push_bytes(SymbolKind::Const, next_word, next.line_no);
                        }
                    }
                }
            }
            b"static" => {
                let next = lexer.next_non_newline();
                let target = if matches!(next, Some(Token { kind: TokenKind::Ident(b"mut"), .. })) {
                    lexer.next_non_newline()
                } else {
                    next
                };
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) = target {
                    if let Some(Token { kind: TokenKind::Punct(b':'), .. }) =
                        lexer.peek_non_newline()
                    {
                        emitter.push_bytes(SymbolKind::Const, name, line_no);
                    }
                }
            }
            b"impl" => {
                extract_rust_impl(lexer, emitter, tok.line_no);
            }
            b"use" => {
                extract_rust_use(lexer, emitter, tok.line_no);
            }
            _ => {}
        }
    }
}

fn extract_rust_impl(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>, line_no: u32) {
    // Optional `const` or `<generics>`
    if let Some(Token { kind: TokenKind::Ident(b"const"), .. }) = lexer.peek_non_newline() {
        lexer.consume_peeked();
    }
    if let Some(Token { kind: TokenKind::Punct(b'<'), .. }) = lexer.peek_non_newline() {
        lexer.consume_peeked();
        if !skip_balanced(lexer, b'<', b'>', 256) {
            return;
        }
    }
    // Optional `!` (negative impl)
    if let Some(Token { kind: TokenKind::Punct(b'!'), .. }) = lexer.peek_non_newline() {
        lexer.consume_peeked();
    }
    let Some(first_type) = read_rust_type_head(lexer) else {
        return;
    };
    // Skip generics on first type if any.
    if let Some(Token { kind: TokenKind::Punct(b'<'), .. }) = lexer.peek_non_newline() {
        lexer.consume_peeked();
        if !skip_balanced(lexer, b'<', b'>', 256) {
            return;
        }
    }
    if let Some(Token { kind: TokenKind::Ident(b"for"), .. }) = lexer.peek_non_newline() {
        lexer.consume_peeked();
        if let Some(target_type) = read_rust_type_head(lexer) {
            emitter.push_two_parts(SymbolKind::Impl, first_type, " for ", target_type, line_no);
            return;
        }
    }
    emitter.push_bytes(SymbolKind::Impl, first_type, line_no);
}

fn read_rust_type_head<'src>(lexer: &mut Lexer<'src>) -> Option<&'src [u8]> {
    // Skip leading `&`, `'a`, `mut`, `dyn`
    let mut steps = 0usize;
    let mut last_ident: Option<&'src [u8]> = None;
    while steps < 32 {
        steps += 1;
        let tok = lexer.peek_non_newline()?;
        match tok.kind {
            TokenKind::Punct(b'&') | TokenKind::Punct(b'\'') => {
                lexer.consume_peeked();
                if tok.kind == TokenKind::Punct(b'\'') {
                    // Consume lifetime identifier.
                    if let Some(Token { kind: TokenKind::Ident(_), .. }) = lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                    }
                }
            }
            TokenKind::Ident(b"mut" | b"dyn" | b"const") => {
                lexer.consume_peeked();
            }
            TokenKind::Ident(seg) => {
                lexer.consume_peeked();
                last_ident = Some(seg);
                // Check for `::` path continuation.
                if let Some(Token { kind: TokenKind::Punct(b':'), .. }) = lexer.peek_non_newline() {
                    lexer.consume_peeked();
                    if let Some(Token { kind: TokenKind::Punct(b':'), .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        continue;
                    }
                }
                return last_ident;
            }
            TokenKind::Punct(_) | TokenKind::StrLit(_) | TokenKind::Newline => return last_ident,
        }
    }
    last_ident
}

fn extract_rust_use(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>, line_no: u32) {
    let mut buf = [0u8; MAX_SYMBOL_NAME_LEN];
    let mut len = 0usize;
    let mut steps = 0usize;
    while steps < 64 {
        steps += 1;
        let Some(tok) = lexer.next_non_newline() else {
            break;
        };
        match tok.kind {
            TokenKind::Punct(b';') => break,
            TokenKind::Punct(b'{') => {
                if !skip_balanced(lexer, b'{', b'}', 256) {
                    return;
                }
                break;
            }
            TokenKind::Ident(b"as") => {
                // A truncated alias may end at EOF.
                if lexer.peek_non_newline().is_some() {
                    lexer.consume_peeked();
                }
                break;
            }
            TokenKind::Ident(seg) => {
                len = append_buf(&mut buf, len, seg);
            }
            TokenKind::Punct(b':') => {
                len = append_buf(&mut buf, len, b":");
            }
            TokenKind::Punct(b'*') => {
                len = append_buf(&mut buf, len, b"*");
            }
            TokenKind::Punct(_) | TokenKind::StrLit(_) | TokenKind::Newline => break,
        }
    }
    // Strip trailing `::` left before `{`
    let slice = buf.get(..len).unwrap_or(b"");
    let cleaned = slice.strip_suffix(b"::").unwrap_or(slice);
    emitter.push_bytes(SymbolKind::Import, cleaned, line_no);
}

// ============================================================================
// JS / TS extractor
// ============================================================================

fn extract_jsts(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>) {
    let mut brace_depth: u32 = 0;
    while !emitter.is_full() {
        let Some(tok) = lexer.next_non_newline() else {
            break;
        };
        match tok.kind {
            TokenKind::Punct(b'{') => {
                brace_depth = brace_depth.saturating_add(1);
            }
            TokenKind::Punct(b'}') => {
                brace_depth = brace_depth.saturating_sub(1);
            }
            TokenKind::Ident(word) => match word {
                b"function" => {
                    if let Some(Token { kind: TokenKind::Punct(b'*'), .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                    }
                    if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        emitter.push_bytes(SymbolKind::Fn, name, line_no);
                    }
                }
                b"class" => {
                    if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        emitter.push_bytes(SymbolKind::Class, name, line_no);
                    }
                }
                b"interface" => {
                    if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        emitter.push_bytes(SymbolKind::Interface, name, line_no);
                    }
                }
                b"enum" => {
                    if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        emitter.push_bytes(SymbolKind::Enum, name, line_no);
                    }
                }
                b"type" => {
                    if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        if let Some(Token {
                            kind: TokenKind::Punct(b'=' | b'<'),
                            ..
                        }) = lexer.peek_non_newline()
                        {
                            emitter.push_bytes(SymbolKind::Type, name, line_no);
                        }
                    }
                }
                b"const" => {
                    if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        let kind = classify_jsts_const_rhs(lexer, brace_depth);
                        if let Some(sym_kind) = kind {
                            emitter.push_bytes(sym_kind, name, line_no);
                        }
                    }
                }
                b"import" => {
                    extract_jsts_import(lexer, emitter, tok.line_no);
                }
                _ => {}
            },
            TokenKind::Punct(_) | TokenKind::StrLit(_) | TokenKind::Newline => {}
        }
    }
}

fn classify_jsts_const_rhs(lexer: &mut Lexer<'_>, brace_depth: u32) -> Option<SymbolKind> {
    // Optional TS type annotation `: ...` before `=`.
    let mut steps = 0usize;
    while steps < 32 {
        steps += 1;
        let tok = lexer.peek_non_newline()?;
        match tok.kind {
            TokenKind::Punct(b'=') => {
                lexer.consume_peeked();
                break;
            }
            TokenKind::Punct(b';' | b',' | b')' | b'{') => return None,
            TokenKind::Ident(_) | TokenKind::StrLit(_) | TokenKind::Punct(_) | TokenKind::Newline => {
                lexer.consume_peeked();
            }
        }
    }
    // Check RHS: `[async] function` or `[async] (...) =>` or `[async] ident =>`
    if let Some(Token { kind: TokenKind::Ident(b"async"), .. }) = lexer.peek_non_newline() {
        lexer.consume_peeked();
    }
    match lexer.peek_non_newline()?.kind {
        TokenKind::Ident(b"function") => {
            lexer.consume_peeked();
            Some(SymbolKind::Fn)
        }
        TokenKind::Punct(b'(') => {
            lexer.consume_peeked();
            if !skip_balanced(lexer, b'(', b')', 128) {
                return None;
            }
            // Skip optional return type `: RetType` before `=>`
            let mut rsteps = 0usize;
            while rsteps < 24 {
                rsteps += 1;
                let Some(t) = lexer.peek_non_newline() else {
                    break;
                };
                match t.kind {
                    TokenKind::Punct(b'=') => {
                        lexer.consume_peeked();
                        if let Some(Token { kind: TokenKind::Punct(b'>'), .. }) =
                            lexer.peek_non_newline()
                        {
                            lexer.consume_peeked();
                            return Some(SymbolKind::Fn);
                        }
                        break;
                    }
                    TokenKind::Punct(b';' | b'{') => break,
                    TokenKind::Ident(_) | TokenKind::StrLit(_) | TokenKind::Punct(_) | TokenKind::Newline => {
                        lexer.consume_peeked();
                    }
                }
            }
            if brace_depth == 0 { Some(SymbolKind::Const) } else { None }
        }
        TokenKind::Ident(_) => {
            lexer.consume_peeked();
            if let Some(Token { kind: TokenKind::Punct(b'='), .. }) = lexer.peek_non_newline() {
                lexer.consume_peeked();
                if let Some(Token { kind: TokenKind::Punct(b'>'), .. }) = lexer.peek_non_newline() {
                    lexer.consume_peeked();
                    return Some(SymbolKind::Fn);
                }
            }
            if brace_depth == 0 { Some(SymbolKind::Const) } else { None }
        }
        TokenKind::Punct(_) | TokenKind::StrLit(_) | TokenKind::Newline => {
            if brace_depth == 0 { Some(SymbolKind::Const) } else { None }
        }
    }
}

fn extract_jsts_import(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>, line_no: u32) {
    // Handle `import "mod"` or `import ... from "mod"` (skip `import(` dynamic call)
    if let Some(Token { kind: TokenKind::Punct(b'('), .. }) = lexer.peek_non_newline() {
        return;
    }
    let mut steps = 0usize;
    while steps < 64 {
        steps += 1;
        let Some(tok) = lexer.next_non_newline() else {
            return;
        };
        match tok.kind {
            TokenKind::StrLit(module) => {
                emitter.push_bytes(SymbolKind::Import, module, line_no);
                return;
            }
            TokenKind::Punct(b';') => return,
            TokenKind::Ident(_) | TokenKind::Punct(_) | TokenKind::Newline => {}
        }
    }
}

// ============================================================================
// Python extractor
// ============================================================================

fn extract_python(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>) {
    while !emitter.is_full() {
        let Some(tok) = lexer.next_non_newline() else {
            break;
        };
        let TokenKind::Ident(word) = tok.kind else {
            continue;
        };
        match word {
            b"def" => {
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                    lexer.next_non_newline()
                {
                    emitter.push_bytes(SymbolKind::Fn, name, line_no);
                }
            }
            b"class" => {
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                    lexer.next_non_newline()
                {
                    emitter.push_bytes(SymbolKind::Class, name, line_no);
                }
            }
            b"import" => {
                let mut buf = [0u8; MAX_SYMBOL_NAME_LEN];
                let len = read_dotted_path(lexer, &mut buf);
                emitter.push_bytes(SymbolKind::Import, buf.get(..len).unwrap_or(b""), tok.line_no);
            }
            b"from" if tok.at_line_start => {
                let mut buf = [0u8; MAX_SYMBOL_NAME_LEN];
                let len = read_dotted_path(lexer, &mut buf);
                if len > 0 {
                    // Confirm `import` follows on the same line.
                    if let Some(Token { kind: TokenKind::Ident(b"import"), .. }) = lexer.peek() {
                        lexer.consume_peeked();
                        emitter.push_bytes(
                            SymbolKind::Import,
                            buf.get(..len).unwrap_or(b""),
                            tok.line_no,
                        );
                    }
                }
            }
            other if tok.at_line_start && is_screaming_snake_case(other) => {
                if let Some(Token { kind: TokenKind::Punct(b'=' | b':'), .. }) = lexer.peek() {
                    lexer.consume_peeked();
                    emitter.push_bytes(SymbolKind::Const, other, tok.line_no);
                }
            }
            _ => {}
        }
    }
}

fn read_dotted_path(lexer: &mut Lexer<'_>, buf: &mut [u8; MAX_SYMBOL_NAME_LEN]) -> usize {
    let mut len = 0usize;
    let mut steps = 0usize;
    while steps < 32 {
        steps += 1;
        let Some(tok) = lexer.peek() else {
            break;
        };
        match tok.kind {
            TokenKind::Ident(seg) if seg != b"import" && seg != b"as" => {
                lexer.consume_peeked();
                len = append_buf(buf, len, seg);
            }
            TokenKind::Punct(b'.') => {
                lexer.consume_peeked();
                len = append_buf(buf, len, b".");
            }
            TokenKind::Ident(_) | TokenKind::StrLit(_) | TokenKind::Punct(_) | TokenKind::Newline => break,
        }
    }
    len
}

fn is_screaming_snake_case(ident: &[u8]) -> bool {
    let mut has_upper = false;
    for &b in ident {
        if b.is_ascii_uppercase() {
            has_upper = true;
        } else if b.is_ascii_digit() || b == b'_' {
            // ok
        } else {
            return false;
        }
    }
    has_upper && ident.len() >= 2
}

// ============================================================================
// Go extractor
// ============================================================================

fn extract_go(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>) {
    while !emitter.is_full() {
        let Some(tok) = lexer.next_non_newline() else {
            break;
        };
        let TokenKind::Ident(word) = tok.kind else {
            continue;
        };
        match word {
            b"func" => {
                // Skip optional method receiver `(r *Recv)`
                if let Some(Token { kind: TokenKind::Punct(b'('), .. }) = lexer.peek_non_newline() {
                    lexer.consume_peeked();
                    if !skip_balanced(lexer, b'(', b')', 64) {
                        continue;
                    }
                }
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                    lexer.peek_non_newline()
                {
                    lexer.consume_peeked();
                    emitter.push_bytes(SymbolKind::Fn, name, line_no);
                }
            }
            b"type" => {
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                    lexer.next_non_newline()
                {
                    // Skip optional type parameters `[T any]`
                    if let Some(Token { kind: TokenKind::Punct(b'['), .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        if !skip_balanced(lexer, b'[', b']', 64) {
                            continue;
                        }
                    }
                    let kind = match lexer.peek_non_newline().map(|t| t.kind) {
                        Some(TokenKind::Ident(b"struct")) => SymbolKind::Struct,
                        Some(TokenKind::Ident(b"interface")) => SymbolKind::Interface,
                        Some(TokenKind::Ident(_) | TokenKind::Punct(_) | TokenKind::StrLit(_) | TokenKind::Newline)
                        | None => SymbolKind::Type,
                    };
                    emitter.push_bytes(kind, name, line_no);
                }
            }
            b"const" => match lexer.peek_non_newline() {
                Some(Token { kind: TokenKind::Ident(name), line_no, .. }) => {
                    lexer.consume_peeked();
                    emitter.push_bytes(SymbolKind::Const, name, line_no);
                }
                Some(Token { kind: TokenKind::Punct(b'('), .. }) => {
                    lexer.consume_peeked();
                    extract_go_const_block(lexer, emitter);
                }
                Some(Token { kind: TokenKind::Punct(_) | TokenKind::StrLit(_) | TokenKind::Newline, .. })
                | None => {}
            },
            b"import" => match lexer.peek_non_newline() {
                Some(Token { kind: TokenKind::StrLit(pkg), line_no, .. }) => {
                    lexer.consume_peeked();
                    emitter.push_bytes(SymbolKind::Import, pkg, line_no);
                }
                Some(Token { kind: TokenKind::Ident(_), .. }) => {
                    lexer.consume_peeked();
                    if let Some(Token { kind: TokenKind::StrLit(pkg), line_no, .. }) =
                        lexer.next_non_newline()
                    {
                        emitter.push_bytes(SymbolKind::Import, pkg, line_no);
                    }
                }
                Some(Token { kind: TokenKind::Punct(b'('), .. }) => {
                    lexer.consume_peeked();
                    let mut steps = 0usize;
                    while steps < 256 && !emitter.is_full() {
                        steps += 1;
                        let Some(inner) = lexer.next_non_newline() else {
                            break;
                        };
                        match inner.kind {
                            TokenKind::Punct(b')') => break,
                            TokenKind::StrLit(pkg) => {
                                emitter.push_bytes(SymbolKind::Import, pkg, inner.line_no);
                            }
                            TokenKind::Ident(_) | TokenKind::Punct(_) | TokenKind::Newline => {}
                        }
                    }
                }
                Some(Token { kind: TokenKind::Punct(_) | TokenKind::Newline, .. }) | None => {}
            },
            _ => {}
        }
    }
}

fn extract_go_const_block(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>) {
    let mut expect_ident = true;
    let mut steps = 0usize;
    while steps < 512 && !emitter.is_full() {
        steps += 1;
        let Some(tok) = lexer.next_token() else {
            break;
        };
        match tok.kind {
            TokenKind::Punct(b')') => break,
            TokenKind::Newline => expect_ident = true,
            TokenKind::Ident(name) if expect_ident => {
                emitter.push_bytes(SymbolKind::Const, name, tok.line_no);
                expect_ident = false;
            }
            TokenKind::Ident(_) | TokenKind::Punct(_) | TokenKind::StrLit(_) => expect_ident = false,
        }
    }
}

// ============================================================================
// C / C++ extractor
// ============================================================================

fn extract_cpp(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>) {
    let mut prev_ident: Option<(&[u8], u32)> = None;
    let mut saw_type_prefix = false;
    let mut brace_depth: u32 = 0;

    while !emitter.is_full() {
        let Some(tok) = lexer.next_non_newline() else {
            break;
        };
        match tok.kind {
            TokenKind::Punct(b'#') if tok.at_line_start => {
                extract_cpp_preprocessor(lexer, emitter, tok.line_no);
                prev_ident = None;
                saw_type_prefix = false;
            }
            TokenKind::Punct(b'{') => {
                brace_depth = brace_depth.saturating_add(1);
                prev_ident = None;
                saw_type_prefix = false;
            }
            TokenKind::Punct(b'}') => {
                brace_depth = brace_depth.saturating_sub(1);
                prev_ident = None;
                saw_type_prefix = false;
            }
            TokenKind::Punct(b';') => {
                prev_ident = None;
                saw_type_prefix = false;
            }
            TokenKind::Punct(b'(') => {
                if let Some((fn_name, fn_line)) = prev_ident {
                    if saw_type_prefix && brace_depth <= 1 && !is_cpp_control_keyword(fn_name) {
                        if skip_balanced(lexer, b'(', b')', 256) && looks_like_cpp_fn_body(lexer) {
                            emitter.push_bytes(SymbolKind::Fn, fn_name, fn_line);
                        }
                    }
                }
                prev_ident = None;
                saw_type_prefix = false;
            }
            TokenKind::Ident(word) => match word {
                b"struct" => {
                    if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        if matches!(
                            lexer.peek_non_newline().map(|t| t.kind),
                            Some(TokenKind::Punct(b'{' | b':'))
                        ) {
                            emitter.push_bytes(SymbolKind::Struct, name, line_no);
                        } else {
                            saw_type_prefix = true;
                            prev_ident = Some((name, line_no));
                        }
                    }
                }
                b"class" => {
                    if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        if matches!(
                            lexer.peek_non_newline().map(|t| t.kind),
                            Some(TokenKind::Punct(b'{' | b':'))
                        ) {
                            emitter.push_bytes(SymbolKind::Class, name, line_no);
                        } else {
                            saw_type_prefix = true;
                            prev_ident = Some((name, line_no));
                        }
                    }
                }
                b"enum" => {
                    if let Some(Token {
                        kind: TokenKind::Ident(b"class" | b"struct"),
                        ..
                    }) = lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                    }
                    if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                        lexer.peek_non_newline()
                    {
                        lexer.consume_peeked();
                        emitter.push_bytes(SymbolKind::Enum, name, line_no);
                    }
                    prev_ident = None;
                    saw_type_prefix = false;
                }
                b"using" => {
                    if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) =
                        lexer.peek_non_newline()
                    {
                        if name != b"namespace" {
                            lexer.consume_peeked();
                            if let Some(Token { kind: TokenKind::Punct(b'='), .. }) =
                                lexer.peek_non_newline()
                            {
                                emitter.push_bytes(SymbolKind::Type, name, line_no);
                            }
                        }
                    }
                    prev_ident = None;
                    saw_type_prefix = false;
                }
                b"typedef" => {
                    extract_cpp_typedef(lexer, emitter, tok.line_no);
                    prev_ident = None;
                    saw_type_prefix = false;
                }
                _ => {
                    if prev_ident.is_some() {
                        saw_type_prefix = true;
                    }
                    prev_ident = Some((word, tok.line_no));
                }
            },
            TokenKind::Punct(b'*' | b'&' | b':') => {
                if prev_ident.is_some() {
                    saw_type_prefix = true;
                }
            }
            TokenKind::Punct(_) | TokenKind::StrLit(_) | TokenKind::Newline => {}
        }
    }
}

fn looks_like_cpp_fn_body(lexer: &mut Lexer<'_>) -> bool {
    let mut steps = 0usize;
    while steps < 12 {
        steps += 1;
        let Some(tok) = lexer.peek_non_newline() else {
            return false;
        };
        match tok.kind {
            TokenKind::Punct(b'{') => return true,
            TokenKind::Ident(b"const" | b"noexcept" | b"override" | b"final") => {
                lexer.consume_peeked();
            }
            TokenKind::Punct(b'-') => {
                // Trailing return type `-> T`
                lexer.consume_peeked();
            }
            TokenKind::Punct(b'>') => {
                lexer.consume_peeked();
            }
            TokenKind::Ident(_) | TokenKind::StrLit(_) | TokenKind::Punct(_) | TokenKind::Newline => return false,
        }
    }
    false
}

fn is_cpp_control_keyword(word: &[u8]) -> bool {
    matches!(
        word,
        b"if" | b"for" | b"while" | b"switch" | b"catch" | b"return" | b"sizeof" | b"alignof"
            | b"decltype" | b"static_assert"
    )
}

fn extract_cpp_preprocessor(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>, line_no: u32) {
    let Some(Token { kind: TokenKind::Ident(directive), .. }) = lexer.peek() else {
        lexer.consume_rest_of_line();
        return;
    };
    lexer.consume_peeked();
    let rest = trim_ascii_whitespace(lexer.consume_rest_of_line());
    match directive {
        b"include" => {
            let header = if let Some(inner) = rest.strip_prefix(b"<") {
                memchr(b'>', inner)
                    .and_then(|pos| inner.get(..pos))
                    .unwrap_or(b"")
            } else if let Some(inner) = rest.strip_prefix(b"\"") {
                memchr(b'"', inner)
                    .and_then(|pos| inner.get(..pos))
                    .unwrap_or(b"")
            } else {
                b""
            };
            emitter.push_bytes(SymbolKind::Import, header, line_no);
        }
        b"define" => {
            let name_len = rest
                .iter()
                .take_while(|&&b| b.is_ascii_alphanumeric() || b == b'_')
                .count();
            if let Some(name) = rest.get(..name_len) {
                emitter.push_bytes(SymbolKind::Const, name, line_no);
            }
        }
        _ => {}
    }
}

fn extract_cpp_typedef(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>, line_no: u32) {
    let mut last_ident: Option<&[u8]> = None;
    let mut steps = 0usize;
    while steps < 64 {
        steps += 1;
        let Some(tok) = lexer.next_non_newline() else {
            break;
        };
        match tok.kind {
            TokenKind::Punct(b';') => break,
            TokenKind::Punct(b'{') => {
                if !skip_balanced(lexer, b'{', b'}', 256) {
                    return;
                }
            }
            TokenKind::Ident(ident) => last_ident = Some(ident),
            TokenKind::Punct(_) | TokenKind::StrLit(_) | TokenKind::Newline => {}
        }
    }
    if let Some(name) = last_ident {
        emitter.push_bytes(SymbolKind::Type, name, line_no);
    }
}

// ============================================================================
// Shell extractor
// ============================================================================

fn extract_shell(lexer: &mut Lexer<'_>, emitter: &mut Emitter<'_, '_>) {
    while !emitter.is_full() {
        let Some(tok) = lexer.next_non_newline() else {
            break;
        };
        match tok.kind {
            TokenKind::Ident(b"function") => {
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) = lexer.peek() {
                    lexer.consume_peeked();
                    emitter.push_bytes(SymbolKind::Fn, name, line_no);
                }
            }
            TokenKind::Ident(b"source") => {
                let line = trim_ascii_whitespace(lexer.consume_rest_of_line());
                let target = first_shell_word(line);
                emitter.push_bytes(SymbolKind::Import, target, tok.line_no);
            }
            TokenKind::Punct(b'.') if tok.at_line_start => {
                let line = trim_ascii_whitespace(lexer.consume_rest_of_line());
                let target = first_shell_word(line);
                emitter.push_bytes(SymbolKind::Import, target, tok.line_no);
            }
            TokenKind::Ident(b"export" | b"readonly") => {
                if let Some(Token { kind: TokenKind::Ident(name), line_no, .. }) = lexer.peek() {
                    lexer.consume_peeked();
                    emitter.push_bytes(SymbolKind::Const, name, line_no);
                }
            }
            TokenKind::Ident(b"declare") => {
                let mut is_readonly = false;
                let mut steps = 0usize;
                while steps < 6 {
                    steps += 1;
                    let Some(next) = lexer.peek() else {
                        break;
                    };
                    match next.kind {
                        TokenKind::Punct(b'-') => {
                            lexer.consume_peeked();
                            if let Some(Token { kind: TokenKind::Ident(flags), .. }) = lexer.peek()
                            {
                                lexer.consume_peeked();
                                if memchr(b'r', flags).is_some() {
                                    is_readonly = true;
                                }
                            }
                        }
                        TokenKind::Ident(name) => {
                            lexer.consume_peeked();
                            if is_readonly {
                                emitter.push_bytes(SymbolKind::Const, name, next.line_no);
                            }
                            break;
                        }
                        TokenKind::Punct(_) | TokenKind::StrLit(_) | TokenKind::Newline => break,
                    }
                }
            }
            TokenKind::Ident(name) if tok.at_line_start => {
                // `foo()` function definition
                if let Some(Token { kind: TokenKind::Punct(b'('), .. }) = lexer.peek() {
                    lexer.consume_peeked();
                    if let Some(Token { kind: TokenKind::Punct(b')'), .. }) = lexer.peek() {
                        lexer.consume_peeked();
                        emitter.push_bytes(SymbolKind::Fn, name, tok.line_no);
                    }
                }
            }
            TokenKind::Ident(_) | TokenKind::StrLit(_) | TokenKind::Punct(_) | TokenKind::Newline => {}
        }
    }
}

fn first_shell_word(line: &[u8]) -> &[u8] {
    let trimmed = trim_ascii_whitespace(line);
    if let Some(inner) = trimmed.strip_prefix(b"\"") {
        return memchr(b'"', inner)
            .and_then(|pos| inner.get(..pos))
            .unwrap_or(b"");
    }
    if let Some(inner) = trimmed.strip_prefix(b"'") {
        return memchr(b'\'', inner)
            .and_then(|pos| inner.get(..pos))
            .unwrap_or(b"");
    }
    let len = trimmed
        .iter()
        .take_while(|&&b| !b.is_ascii_whitespace() && b != b';' && b != b'#')
        .count();
    trimmed.get(..len).unwrap_or(b"")
}

fn append_buf(buf: &mut [u8; MAX_SYMBOL_NAME_LEN], len: usize, data: &[u8]) -> usize {
    let Some(dst) = buf.get_mut(len..) else {
        return len;
    };
    let take = dst.len().min(data.len());
    if let (Some(d), Some(s)) = (dst.get_mut(..take), data.get(..take)) {
        d.copy_from_slice(s);
    }
    len.saturating_add(take)
}
