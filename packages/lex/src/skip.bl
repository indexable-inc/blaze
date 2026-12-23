//! The body skipper: given text that starts at `{`, the offset of the `}` that closes it, equal
//! on every input to tokenizing the text (`FrontmatterAllowed::No`) and counting `OpenBrace`
//! and `CloseBrace` tokens, with the parser's prefix splitting and the selected literal forms.
//!
//! Clean 16-byte chunks advance the depth with an ordered brace summary. At a hazard or short
//! tail, a structural scan uses a 64-byte mask of `{ } " ' / #` and jumps between set bits by
//! `trailing_zeros`. The lexer restart position stays at a resolved token boundary even when
//! the scan moves past a partial identifier or UTF-8 character.
//!
//! At each structural byte `q`:
//! - `{` and `}` are tokens: the depth moves.
//! - `/` starts a token (no token that starts on a boring byte holds a `/`): a line comment runs
//!   to the next `\n` by byte search, a block comment to its matching `*/` by searching `/` and
//!   `*` with nesting, and a lone `/` is a `Slash`.
//! - `"` starts a double-quoted string unless `r`, `br`, `cr`, `re` or `f` starts a token right
//!   before it. What is before it is read back: the run of ASCII identifier bytes before `q`,
//!   and the byte before that run. When that byte is whitespace or punctuation that is always a
//!   token of its own (`( ) [ ] { } , ; = : ! & | * < > @ ~ ? $ % ^`), or the run starts where
//!   the scan last stood on a token boundary, the run starts a token: if the run is not a special
//!   prefix, the string's end is found by searching `"` and `\` (a `\` takes the `\` or `"`
//!   after it, rustc_lexer's rule), and its suffix by the exact lexer's `eat_identifier`.
//! - Anything else, and a `"` the masks cannot place, goes to the exact lexer.
//!
//! The fallback rule, and why it is sound: the exact lexer is started only at a token boundary
//! (the run's start, when the byte before it is one of the delimiters above or the last
//! boundary; else after the last ASCII whitespace byte before `q`, or the last boundary), and it
//! lexes whole tokens until one ends past `q`; the scan resumes at that token's end, which is a
//! token boundary. Between the last boundary and `q` there is no structural byte, so the tokens
//! there are identifiers, numbers, whitespace, single-byte punctuation and non-ASCII tokens:
//! none holds a brace, and none extends over whitespace, so a position just after an ASCII
//! whitespace byte there is either a boundary or inside a whitespace token, after which
//! lexing gives the same tokens. Every brace the scan counts is thus a brace token, and every
//! brace inside a string, character, comment or raw string is skipped with the token that holds
//! it, as tokenizing would.

use blaze_int::Int;

use crate::{Cpu, TokenKind};
use crate::classify::{Structure, select_at};
use crate::lexer::{Cursor, Plant, block_comment_end, find_byte, quoted_end, scan_ascii_ident_continue};
use crate::monoid::advance_brace_chunks;
use crate::opaque;

/// Why there is no closing brace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SkipError {
    /// The text does not start with `{`.
    NotAtBrace,
    /// The text ends before the brace closes (inside a string or comment, or with braces open).
    Unclosed,
}

impl core::fmt::Display for SkipError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SkipError::NotAtBrace => f.write_str("a body to skip starts with `{`, and this text does not"),
            SkipError::Unclosed => f.write_str("the body's `{` is never closed: the text ends inside it"),
        }
    }
}

impl core::error::Error for SkipError {}

/// Literal forms that hide braces from the body scanner.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SkipOptions {
    /// The 2021 gate also keeps raw lifetimes whole.
    pub c_strings: bool,
    pub f_strings: bool,
    /// The 2024 gate also consumes reserved `#"` and `##` prefixes whole.
    pub regex_literals: bool,
}

impl SkipOptions {
    /// Ordinary Rust strings (also used for 2018).
    pub const RUST_2015: Self = Self { c_strings: false, f_strings: false, regex_literals: false };
    pub const RUST_2021: Self = Self { c_strings: true, f_strings: true, regex_literals: false };
    pub const CURRENT: Self = Self { c_strings: true, f_strings: true, regex_literals: true };
}

/// The offset in `text` of the `}` that closes the `{` at its start.
pub fn skip_body(cpu: Cpu, text: &str) -> Result<usize, SkipError> {
    skip_body_with(cpu, text, SkipOptions::CURRENT)
}

/// Like [`skip_body`], using the source edition's literal forms.
pub fn skip_body_with(cpu: Cpu, text: &str, options: SkipOptions) -> Result<usize, SkipError> {
    skip_body_in(cpu, text, options, Plant::Clean)
}

pub(crate) fn skip_body_in(cpu: Cpu, text: &str, options: SkipOptions, plant: Plant) -> Result<usize, SkipError> {
    let bytes = text.as_bytes();
    if bytes.first() != Some(&b'{') {
        return Err(SkipError::NotAtBrace);
    }
    let mut scan = Scan { block: usize::MAX, mask: 0 };
    let mut depth = 0usize;
    // Everything before `pos` is resolved, and `pos` is a token boundary.
    let mut pos = 0;
    loop {
        let mut from = pos;
        if depth > 0 && plant == Plant::Clean {
            from = advance_brace_chunks(bytes, &mut pos, &mut depth);
            if depth == 0 {
                return Ok(from);
            }
        }
        let q = scan.next(cpu, bytes, from).ok_or(SkipError::Unclosed)?;
        let byte = *bytes.get(q).ok_or(SkipError::Unclosed)?;
        pos = match byte {
            b'{' => {
                depth += 1;
                q + 1
            }
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Ok(q);
                }
                q + 1
            }
            b'/' => match bytes.get(q + 1) {
                Some(b'/') => {
                    let start = q + 2;
                    let rest = bytes.get(start..).ok_or(SkipError::Unclosed)?;
                    start + find_byte(cpu, rest, b'\n').ok_or(SkipError::Unclosed)?
                }
                Some(b'*') => match block_comment_end(cpu, bytes, q + 2) {
                    (end, true) => end,
                    (_, false) => return Err(SkipError::Unclosed),
                },
                Some(_) | None => q + 1,
            },
            b'"' | b'#' => {
                let quote = byte == b'"';
                let before = bytes.get(pos..q).ok_or(SkipError::Unclosed)?;
                // LexedStr splits k#ident after k in every edition. As for an
                // ordinary identifier, the hash starts a new token here.
                if before.ends_with(b"r")
                    || (options.regex_literals && before.ends_with(b"re"))
                    || (options.f_strings && quote && before.ends_with(b"f"))
                {
                    // A sign may belong to an exponent. If the prefix boundary is
                    // ambiguous, let the lexer distinguish x+f from 1e+f.
                    let start = token_start(bytes, pos, q).unwrap_or_else(|| resync(bytes, pos, q));
                    exact(cpu, text, start, q, options, plant)
                } else if quote {
                    ordinary_string_end(cpu, text, q + 1, plant)?
                } else if options.regex_literals && matches!(bytes.get(q + 1), Some(b'#' | b'"')) {
                    q + 2
                } else {
                    q + 1
                }
            }
            b'\'' => match (bytes.get(q + 1).copied(), bytes.get(q + 2).copied()) {
                // Single-byte ASCII char/byte literal (`'x'` or `b'x'`) without suffix.
                (Some(b1), Some(b'\''))
                    if b1 < 0x80
                        && b1 != b'\\'
                        && b1 != b'\''
                        && !matches!(
                            bytes.get(q + 3),
                            Some(&b) if b.is_ascii_alphabetic() || b == b'_' || b >= 0x80
                        ) =>
                {
                    q + 3
                }
                // Simple ASCII lifetime (`'a`, `'static`, ...) not preceded by `b` (which could be `b'`).
                (Some(b1), b2)
                    if plant == Plant::Clean
                        && (b1.is_ascii_alphabetic() || b1 == b'_')
                        && (q == pos || bytes.get(q - 1) != Some(&b'b'))
                        && b2 != Some(b'\'') =>
                {
                    let start = q + 2;
                    let rest = bytes.get(start..).ok_or(SkipError::Unclosed)?;
                    let end = start + scan_ascii_ident_continue(cpu, rest);
                    match bytes.get(end) {
                        Some(&b) if b == b'\'' || b == b'#' || b >= 0x80 => {
                            let start = token_start(bytes, pos, q).unwrap_or_else(|| resync(bytes, pos, q));
                            exact(cpu, text, start, q, options, plant)
                        }
                        Some(_) | None => end,
                    }
                }
                (Some(_) | None, _) => {
                    let start = token_start(bytes, pos, q).unwrap_or_else(|| resync(bytes, pos, q));
                    exact(cpu, text, start, q, options, plant)
                }
            },
            _ => {
                let start = token_start(bytes, pos, q).unwrap_or_else(|| resync(bytes, pos, q));
                exact(cpu, text, start, q, options, plant)
            }
        };
    }
}

/// The structural bytes, a block of masks at a time.
struct Scan {
    block: usize,
    mask: u64,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Scan>() == 16);

impl Scan {
    /// The first structural byte at or after `from`.
    #[inline(always)]
    fn next(&mut self, cpu: Cpu, bytes: &[u8], from: usize) -> Option<usize> {
        let mut at = from;
        while at < bytes.len() {
            let block = at / 64;
            if block != self.block {
                let [mask] = select_at::<Structure, 1>(cpu, bytes, block * 64);
                self.mask = mask;
                self.block = block;
            }
            let rest = self.mask >> (at % 64);
            if rest != 0 {
                return Some(at + rest.trailing_zeros().widen_to::<usize>());
            }
            at = (block + 1) * 64;
        }
        None
    }
}

fn is_ident_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// A byte that is always a whole token, or whitespace, outside strings and comments.
fn is_delimiter(byte: u8) -> bool {
    matches!(
        byte,
        b'\t' | b'\n'
            | 0x0B
            | 0x0C
            | b'\r'
            | b' '
            | b'('
            | b')'
            | b'['
            | b']'
            | b'{'
            | b'}'
            | b','
            | b';'
            | b'='
            | b':'
            | b'!'
            | b'&'
            | b'|'
            | b'*'
            | b'<'
            | b'>'
            | b'@'
            | b'~'
            | b'?'
            | b'$'
            | b'%'
            | b'^'
    )
}

/// The start of the token that holds `q` or ends right before it, when the bytes say so: the run
/// of ASCII identifier bytes before `q` starts a token when the byte before it is a delimiter
/// or the boundary.
fn token_start(bytes: &[u8], boundary: usize, q: usize) -> Option<usize> {
    let mut start = q;
    while start > boundary && is_ident_byte(*bytes.get(start - 1)?) {
        start -= 1;
    }
    if start == boundary || is_delimiter(*bytes.get(start - 1)?) { Some(start) } else { None }
}

/// The last place before `q` lexing may restart: just after the last ASCII whitespace byte
/// after `boundary`, or `boundary`.
pub(crate) fn resync(bytes: &[u8], boundary: usize, q: usize) -> usize {
    let mut at = q;
    while at > boundary {
        if matches!(bytes.get(at - 1), Some(b'\t' | b'\n' | 0x0B | 0x0C | b'\r' | b' ')) {
            return at;
        }
        at -= 1;
    }
    boundary
}

/// Skip a non-raw string and any identifier suffix.
#[inline]
fn ordinary_string_end(cpu: Cpu, text: &str, start: usize, plant: Plant) -> Result<usize, SkipError> {
    let bytes = text.as_bytes();
    let end = quoted_end(cpu, bytes, start, plant).ok_or(SkipError::Unclosed)?;
    Ok(match bytes.get(end) {
        Some(&b) if b.is_ascii_alphabetic() || b == b'_' || b >= 0x80 => string_suffix(cpu, text, end, plant),
        Some(_) | None => end,
    })
}

/// Eats an identifier suffix after a double-quoted string literal (rare in Rust).
#[cold]
#[inline(never)]
fn string_suffix(cpu: Cpu, text: &str, end: usize, plant: Plant) -> usize {
    let mut suffix = Cursor::new(text, end, false, cpu, plant);
    suffix.eat_identifier();
    suffix.pos()
}

/// The end of the token that holds `q`, lexing whole tokens from the boundary `start`.
#[cold]
#[inline(never)]
fn exact(cpu: Cpu, text: &str, start: usize, q: usize, options: SkipOptions, plant: Plant) -> usize {
    let mut cursor = Cursor::new(text, start, false, cpu, plant);
    loop {
        // q is the first structural byte since start, so a recognized
        // extension necessarily contains it. Fatal errors consume to EOF,
        // leaving the body unclosed rather than exposing an inner brace.
        let at = cursor.pos();
        let Some(rest) = text.get(at..) else {
            return text.len();
        };
        let Some(&first) = rest.as_bytes().first() else {
            return text.len();
        };
        if !options.c_strings && matches!(rest.as_bytes(), [b'c', b'"', ..] | [b'c', b'r', b'"' | b'#', ..]) {
            // Before 2021 the identifier ends before the hash or ordinary string.
            cursor.eat_identifier();
            continue;
        }
        if (options.f_strings && first == b'f') || (options.regex_literals && first == b'r') {
            if let Some(literal) = opaque::scan(rest, options.regex_literals, |rest| {
                Cursor::new(rest, 0, false, cpu, plant).next_end()
            }) {
                return at + literal.len;
            }
        }
        let token = cursor.advance_token();
        let end = cursor.pos();
        if end > q {
            // As in pre-2024 LexedStr, leave the quote in `#"` for the next scan.
            if !options.regex_literals && token.kind == TokenKind::GuardedStrPrefix {
                return q + 1;
            }
            // Before 2021 the name after 'r# can start a fresh literal.
            if !options.c_strings && token.kind == TokenKind::RawLifetime {
                return at + 2;
            }
            return end;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Cpu, SkipOptions, skip_body, skip_body_with};

    #[test]
    fn parser_prefix_splits_change_the_visible_close() {
        fn first_close(body: &str) -> usize {
            let Some(close) = body.find('}') else {
                panic!("missing closing brace in {body:?}");
            };
            close
        }

        let forced = r#"{k#r"\"}" }"#;
        let lifetime = r#"{'r#r"\"}" }"#;
        let guarded = r#"{#"}" }"#;
        let after_ident = r#"{bar#"}" }"#;
        let paired = r#"{##"}" }"#;
        for cpu in Cpu::BASELINE.and_narrower() {
            for options in [SkipOptions::RUST_2015, SkipOptions::RUST_2021, SkipOptions::CURRENT] {
                assert_eq!(skip_body_with(cpu, forced, options), Ok(first_close(forced)));
                let close = if options == SkipOptions::RUST_2015 {
                    first_close(lifetime)
                } else {
                    lifetime.len() - 1
                };
                assert_eq!(skip_body_with(cpu, lifetime, options), Ok(close));
                for body in [guarded, after_ident] {
                    let close = if options == SkipOptions::CURRENT {
                        first_close(body)
                    } else {
                        body.len() - 1
                    };
                    assert_eq!(skip_body_with(cpu, body, options), Ok(close));
                }
                assert_eq!(skip_body_with(cpu, paired, options), Ok(paired.len() - 1));
            }
        }
    }

    #[test]
    fn signs_separate_prefixes_except_in_exponents() {
        for body in [
            r#"{x+f"{"}"}"}"#,
            r#"{x-f"{"}"}"}"#,
            r#"{1e+1+f"{"}"}"}"#,
            // Even with a missing exponent, f is a numeric suffix. The
            // ordinary string containing a lone opening brace must close.
            r#"{1e+f"{"}"#,
            r#"{1E-f"{"}"#,
            r#"{namef"{"}"#,
        ] {
            for cpu in Cpu::BASELINE.and_narrower() {
                assert_eq!(skip_body(cpu, body), Ok(body.len() - 1), "{body}");
            }
        }
    }

    #[test]
    fn regex_and_nested_interpolations_hide_braces_and_quotes() {
        for body in [
            r##"{let p=re#"["}]"#;}"##,
            r##"{x+re#"["}]"#}"##,
            r#"{re"\"}"#,
            r##"{f"{re#"["}]"#}"}"##,
            r#"{f"{f"{ "{" }"}"}"#,
        ] {
            for cpu in Cpu::BASELINE.and_narrower() {
                assert_eq!(skip_body(cpu, body), Ok(body.len() - 1), "{body}");
            }
        }
    }
}
