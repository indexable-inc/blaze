//! Literal boundaries shared by the item splitter and format lowering.
//! Keep the frame transitions in sync with blaze-lex/src/opaque.rs.

use blaze_lex::{Cpu, FrontmatterAllowed, SkipOptions, Token, TokenKind, tokenize};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Error {
    Unterminated,
    UnterminatedEscape,
    UnmatchedBrace,
    TooManyHashes,
    DepthLimit,
    NoProgress,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Literal {
    pub(crate) len: usize,
    pub(crate) error: Option<Error>,
}

/// Split before looking for the raw terminator, which may be arbitrarily far away.
pub(crate) fn legacy_c_prefix(text: &str, options: SkipOptions) -> Option<usize> {
    if options.c_strings {
        return None;
    }
    match text.as_bytes() {
        [b'c', b'"', ..] => Some(1),
        [b'c', b'r', b'"' | b'#', ..] => Some(2),
        _ => None,
    }
}

/// When the parser consumes only a prefix, restart lexing at its end.
pub(crate) fn token_prefix(kind: TokenKind, options: SkipOptions) -> Option<Token> {
    if !options.regex_literals && kind == TokenKind::GuardedStrPrefix {
        return Some(Token { kind: TokenKind::Pound, len: 1 });
    }
    if kind == TokenKind::ForcedKeywordIdent {
        return Some(Token { kind: TokenKind::Ident, len: 1 });
    }
    if kind == TokenKind::RawLifetime && !options.c_strings {
        return Some(Token { kind: TokenKind::Lifetime { starts_with_number: false }, len: 2 });
    }
    None
}

/// One ordinary expression token.
pub(crate) fn token(text: &str, options: SkipOptions) -> Option<Token> {
    if let Some(len) = legacy_c_prefix(text, options) {
        return Some(Token { kind: TokenKind::Ident, len: u32::try_from(len).ok()? });
    }
    u32::try_from(text.len()).ok()?;
    let next = tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE).next()?;
    Some(token_prefix(next.kind, options).unwrap_or(next))
}

/// Starting after the opening brace of a Unicode escape, leave any
/// terminating quote to the enclosing string, even on malformed input.
pub(crate) fn unicode_end(bytes: &[u8], mut at: usize) -> Result<usize, usize> {
    while bytes.get(at).is_some_and(|&byte| !matches!(byte, b'}' | b'"')) {
        at += 1;
    }
    if bytes.get(at) == Some(&b'}') { Ok(at + 1) } else { Err(at) }
}

fn regex_literal(bytes: &[u8]) -> Option<Literal> {
    if !bytes.starts_with(b"re") {
        return None;
    }
    let mut quote = 2;
    while bytes.get(quote) == Some(&b'#') {
        quote += 1;
    }
    if bytes.get(quote) != Some(&b'"') {
        return None;
    }
    let hashes = bytes.get(2..quote)?;
    let error = (hashes.len() > 255).then_some(Error::TooManyHashes);
    let mut at = quote + 1;
    while let Some(offset) = blaze_memchr::memchr(b'"', bytes.get(at..)?) {
        at += offset + 1;
        if bytes.get(at..)?.starts_with(hashes) {
            return Some(Literal { len: at + hashes.len(), error });
        }
    }
    Some(Literal { len: bytes.len(), error: error.or(Some(Error::Unterminated)) })
}

const MAX_STRINGS: usize = 128;

#[derive(Clone, Copy)]
enum Frame {
    Text,
    Expression(usize),
}

pub(crate) fn scan(text: &str, options: SkipOptions) -> Option<Literal> {
    scan_with_limit(text, options, MAX_STRINGS)
}

/// Format lowering already owns the outer f-string.
pub(crate) fn scan_nested(text: &str, options: SkipOptions) -> Option<Literal> {
    scan_with_limit(text, options, MAX_STRINGS - 1)
}

fn scan_with_limit(text: &str, options: SkipOptions, limit: usize) -> Option<Literal> {
    if options.f_strings && text.starts_with("f\"") {
        return Some(interpolated(text, options, limit));
    }
    if options.regex_literals {
        return regex_literal(text.as_bytes());
    }
    None
}

fn interpolated(text: &str, options: SkipOptions, limit: usize) -> Literal {
    let bytes = text.as_bytes();
    let incomplete = |error| Literal { len: bytes.len(), error: Some(error) };
    let mut frames = [Frame::Text; MAX_STRINGS];
    let mut top = 0;
    let mut at = 2;
    let mut error = None;
    while let Some(&byte) = bytes.get(at) {
        let Some(frame) = frames.get_mut(top) else { return incomplete(Error::DepthLimit) };
        match *frame {
            Frame::Text => match byte {
                b'\\' if bytes.get(at + 1..).is_some_and(|tail| tail.starts_with(b"u{")) => {
                    at = match unicode_end(bytes, at + 3) {
                        Ok(end) => end,
                        Err(end) => {
                            error = error.or(Some(Error::UnterminatedEscape));
                            end
                        }
                    };
                }
                b'\\' => at = (at + 2).min(bytes.len()),
                b'"' => {
                    at += 1;
                    if top == 0 {
                        return Literal { len: at, error };
                    }
                    top -= 1;
                }
                b'{' | b'}' if bytes.get(at + 1) == Some(&byte) => at += 2,
                b'{' => {
                    *frame = Frame::Expression(1);
                    at += 1;
                }
                b'}' => {
                    // Preserve the lexer boundary, but refuse this nested
                    // literal during interpolation just as lowering would.
                    error = error.or(Some(Error::UnmatchedBrace));
                    at += 1;
                }
                _ => at += 1,
            },
            Frame::Expression(depth) => match byte {
                b'{' => {
                    *frame = Frame::Expression(depth + 1);
                    at += 1;
                }
                b'}' => {
                    *frame = if depth == 1 { Frame::Text } else { Frame::Expression(depth - 1) };
                    at += 1;
                }
                // Match outer token recovery even for a diagnosed forced keyword.
                b'k' if bytes.get(at + 1) == Some(&b'#') => at += 1,
                b'#' if !options.regex_literals => at += 1,
                b'f' if bytes.get(at + 1) == Some(&b'"') => {
                    if top + 1 == limit {
                        return incomplete(Error::DepthLimit);
                    }
                    top += 1;
                    let Some(next) = frames.get_mut(top) else { return incomplete(Error::DepthLimit) };
                    *next = Frame::Text;
                    at += 2;
                }
                _ => {
                    if options.regex_literals && byte == b'r' {
                        if let Some(literal) = bytes.get(at..).and_then(regex_literal) {
                            error = error.or(literal.error);
                            at += literal.len;
                            continue;
                        }
                    }
                    let Some(rest) = text.get(at..) else { return incomplete(Error::NoProgress) };
                    if u32::try_from(rest.len()).is_err() { return incomplete(Error::NoProgress); }
                    let Some(next) = tokenize(rest, FrontmatterAllowed::No, Cpu::BASELINE).next() else {
                        return incomplete(Error::NoProgress);
                    };
                    let Ok(len) = usize::try_from(next.len) else {
                        return incomplete(Error::NoProgress);
                    };
                    if len == 0 || !rest.is_char_boundary(len) {
                        return incomplete(Error::NoProgress);
                    }
                    at += len;
                }
            },
        }
    }
    incomplete(Error::Unterminated)
}
