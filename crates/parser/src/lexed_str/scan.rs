//! The lexer's stage 2: tokens from the byte classes ([`super::classify`]).
//!
//! [`simple`] walks the start bits of a block in a register (simdjson's stage 2): every token
//! up to the block's first special start is an identifier, whitespace or one-byte punctuation,
//! known from its first byte, its length the distance to the next start. So the loop has no
//! test but its own and the keyword probe of an identifier; it packs into the token column a
//! block at a time and adds the block's checkpoints once.
//!
//! [`special`] lexes the token at a special start: numbers in every base, with fractions,
//! exponents and suffixes; line, block (nested) and doc comments, ended by the `\n` and the
//! `/`-or-`*` bitmaps; strings, byte strings, raw strings, raw byte strings, chars and byte
//! chars, ended by the quote bitmap, their escapes checked once with the converter's own
//! messages; lifetimes; raw identifiers; and the ASCII bytes `rustc_lexer` calls unknown. A
//! token it gives is the token `rustc_lexer` lexes there as the converter converts it, with no
//! error. It gives `None`, and the caller asks `rustc_lexer`, for a token with a lexer error, a
//! token an edition splits (a C string, a raw lifetime, `#"` and `##`, an unknown prefix), and
//! a token that starts with or runs into a byte of 0x80 or more outside a string or comment,
//! where only Unicode's tables can say where it ends. That is dispatch by token class, not a
//! second set of rules: the tests check both agree at every offset of every test file.

use blaze_phf::{name_hash_finish, name_hash_start, name_hash_word};
use crate::unescape::{Mode, check_for_errors, unescape_byte, unescape_char};

use super::{
    CHECKPOINT, KIND_BITS, LONG, LexedStr, can_be_raw,
    classify::{
        Classes, NEWLINE, QUOTE, SIMPLE_PUNCT, SLASH_STAR, SPECIAL, START, is_simple_first,
    },
    err_to_msg,
};
use crate::{Edition, SyntaxKind, syntax_kind::keywords};

#[path = "pmull_outline.rs"]
mod pmull_outline;

/// A simple token's kind by its first byte: `IDENT` for an identifier run (the keyword probe
/// decides), `WHITESPACE`, or the punctuation's kind; `EOF` for every special first byte.
const FIRST: [SyntaxKind; 256] = {
    let mut table = [SyntaxKind::EOF; 256];
    let mut b = 0usize;
    while b < 256 {
        let c = b.to_le_bytes()[0];
        if c.is_ascii_alphabetic() || c == b'_' {
            table[b] = SyntaxKind::IDENT;
        } else if matches!(c, b'\t' | b'\n' | 0x0B | 0x0C | b'\r' | b' ') {
            table[b] = SyntaxKind::WHITESPACE;
        }
        b += 1;
    }
    let punct: [SyntaxKind; 25] = [
        SyntaxKind::SEMICOLON,
        SyntaxKind::COMMA,
        SyntaxKind::DOT,
        SyntaxKind::L_PAREN,
        SyntaxKind::R_PAREN,
        SyntaxKind::L_CURLY,
        SyntaxKind::R_CURLY,
        SyntaxKind::L_BRACK,
        SyntaxKind::R_BRACK,
        SyntaxKind::AT,
        SyntaxKind::TILDE,
        SyntaxKind::QUESTION,
        SyntaxKind::COLON,
        SyntaxKind::DOLLAR,
        SyntaxKind::EQ,
        SyntaxKind::BANG,
        SyntaxKind::L_ANGLE,
        SyntaxKind::R_ANGLE,
        SyntaxKind::MINUS,
        SyntaxKind::AMP,
        SyntaxKind::PIPE,
        SyntaxKind::PLUS,
        SyntaxKind::STAR,
        SyntaxKind::CARET,
        SyntaxKind::PERCENT,
    ];
    let mut i = 0;
    while i < punct.len() {
        table[crate::wide(u32::from_le_bytes([SIMPLE_PUNCT[i], 0, 0, 0]))] = punct[i];
        i += 1;
    }
    table
};

/// [`FLAGS`] of a simple first byte: an identifier run or a whitespace run.
const IDENT_RUN: u8 = 1;
const SPACE_RUN: u8 = 2;

const FLAGS: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut b = 0usize;
    while b < 256 {
        if matches!(FIRST[b], SyntaxKind::IDENT) {
            table[b] = IDENT_RUN;
        } else if matches!(FIRST[b], SyntaxKind::WHITESPACE) {
            table[b] = SPACE_RUN;
        }
        b += 1;
    }
    table
};

/// The runs a byte right after them leaves to [`special`]: a quote or `#` after an identifier
/// makes it a prefix (`r#`, `b"`, `br"`, `c"`, an unknown one), and a byte of 0x80 or more may
/// continue either (an identifier, or U+0085, U+200E, U+200F, U+2028 or U+2029). Each of these
/// bytes is a special start, so only the run before a block's first special start is tested.
const STOPS: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut b = 0usize;
    while b < 256 {
        if b >= 0x80 {
            table[b] = IDENT_RUN | SPACE_RUN;
        } else if matches!(b.to_le_bytes()[0], b'#' | b'"' | b'\'') {
            table[b] = IDENT_RUN;
        }
        b += 1;
    }
    table
};

/// [`LexedStr`]'s hash column, there only for [`LexedStr::new_hashed`].
type Names = Option<crate::scratch::Lent<Vec<u64>>>;

/// The kind of the simple token from `p` of `len` bytes. An identifier run is `_`, a keyword of
/// `edition` or `IDENT`, from one read of its bytes: an 8-byte window when it is 8 bytes or
/// fewer, which with `HASH` is also its [`blaze_phf::name_hash`], pushed onto `names`.
#[inline(always)]
fn kind_of<const HASH: bool>(
    text: &str,
    p: usize,
    len: usize,
    edition: Edition,
    names: &mut Names,
) -> SyntaxKind {
    let bytes = text.as_bytes();
    match FIRST[usize::from(bytes[p])] {
        SyntaxKind::IDENT if len <= 8 => {
            let window = keywords::ident_window(bytes, p, len);
            if HASH {
                if let Some(names) = names.as_deref_mut() {
                    names.push(name_hash_finish(name_hash_word(name_hash_start(len), window)));
                }
            }
            match len {
                1 if window == u64::from(b'_') => SyntaxKind::UNDERSCORE,
                _ => keywords::strict_by_window(window, len, edition).unwrap_or(SyntaxKind::IDENT),
            }
        }
        // Longer than every keyword.
        SyntaxKind::IDENT => {
            if HASH {
                if let Some(names) = names.as_deref_mut() {
                    names.push(blaze_phf::name_hash(&bytes[p..p + len]));
                }
            }
            SyntaxKind::IDENT
        }
        kind => kind,
    }
}

/// The packed token from `p` to `e` (a simple token), and for one of [`LONG`] bytes or more its
/// length in `long` as token `index`.
#[inline(always)]
fn pack<const HASH: bool>(
    text: &str,
    (p, e): (usize, usize),
    edition: Edition,
    index: usize,
    (long, names): (&mut Vec<(usize, usize)>, &mut Names),
) -> u32 {
    let len = e - p;
    let kind = kind_of::<HASH>(text, p, len, edition, names).bits();
    if len < crate::wide(LONG) {
        kind | super::offset(len) << KIND_BITS
    } else {
        long.push((index, len));
        kind | LONG << KIND_BITS
    }
}

/// [`pack`] of a token shorter than 64 bytes: one that starts and ends in the same block.
#[inline(always)]
fn pack_short<const HASH: bool>(
    text: &str,
    p: usize,
    e: usize,
    edition: Edition,
    names: &mut Names,
) -> u32 {
    let len = e - p;
    debug_assert!(len < 64);
    let kind = kind_of::<HASH>(text, p, len, edition, names).bits();
    kind | super::offset(len) << KIND_BITS
}

/// How a block's window of tokens closed in [`simple`].
enum Closed {
    /// At the block's end: go on at the next block.
    Block,
    /// For the caller: at the text's end, at a run the byte after it may continue ([`STOPS`]),
    /// or at a special token [`special`] leaves to `rustc_lexer`.
    Stop,
    /// At a special token that ends past the block: its kind and length.
    Past(SyntaxKind, usize),
}

/// Lexes the tokens from `p` (a simple first byte, below the text's length) into `res`: the
/// simple ones a block at a time, and each special one [`special`] decides in the same window
/// when it ends in its block, so a block of text pays the window once however many special
/// tokens it has. Gives where it stopped: the text's end, the start of a run the byte after it
/// may continue ([`STOPS`]), or a special start, for [`special`] or `rustc_lexer`. With
/// `OUTLINE` it stops at every `{` too, before lexing it: the outline lexer asks there whether
/// the brace opens a `fn` body ([`super::members`]).
pub(super) fn simple<const HASH: bool, const OUTLINE: bool>(
    res: &mut LexedStr<'_>,
    classes: &mut Classes<'_>,
    edition: Edition,
    mut p: usize,
) -> usize {
    let text: &str = res.text;
    let bytes = text.as_bytes();
    // lex_with bounds the source to u32::MAX bytes before scanning. Each start
    // is strictly below its end, so the checkpoint casts below are lossless.
    let mut starts = [0u32; 64];
    let mut block = p / 64;
    let blk = *classes.block(block);
    let mut cur_start = blk[START];
    let mut cur_special = blk[SPECIAL];
    // Two shifts, as `p % 64 + 1` may be 64.
    let mut bits = cur_start & ((!0u64 << (p % 64)) << 1);
    loop {
        if bits == 0 {
            block += 1;
            let blk = *classes.block(block);
            cur_start = blk[START];
            cur_special = blk[SPECIAL];
            bits = cur_start;
            continue;
        }
        let LexedStr { checkpoints, tokens, long, names, .. } = &mut *res;
        let at = block * 64;
        let base = tokens.len();
        // A window ends at most 64 tokens: each at a start bit of the block, its own, or (a
        // special one) in the block past the start bit it began at.
        tokens.resize(base + 64, 0);
        let window = &mut tokens[base..base + 64];
        let mut n = 0;
        let closed = 'window: loop {
            let hard = bits & cur_special;
            let first_hard = hard & hard.wrapping_neg();
            // The starts before the first special one (all of them without one).
            let mut run = bits & first_hard.wrapping_sub(1);
            if run != 0 && p < at {
                if OUTLINE && bytes[p] == b'{' {
                    break 'window Closed::Stop;
                }
                // The token carried in from a block before, the one that may be long.
                let e = at + crate::wide(run.trailing_zeros());
                run &= run - 1;
                window[0] = pack::<HASH>(text, (p, e), edition, base, (&mut *long, &mut *names));
                starts[0] = super::offset(p);
                n = 1;
                p = e;
            }
            while run != 0 {
                if OUTLINE && bytes[p] == b'{' {
                    break 'window Closed::Stop;
                }
                let e = at + crate::wide(run.trailing_zeros());
                run &= run - 1;
                window[n & 63] = pack_short::<HASH>(text, p, e, edition, names);
                starts[n & 63] = super::offset(p);
                n += 1;
                p = e;
            }
            if first_hard == 0 {
                break Closed::Block;
            }
            let e = at + crate::wide(first_hard.trailing_zeros());
            let after = bytes.get(e).copied().unwrap_or(0);
            if STOPS[usize::from(after)] & FLAGS[usize::from(bytes[p])] != 0
                || OUTLINE && bytes[p] == b'{'
            {
                break Closed::Stop;
            }
            window[n & 63] =
                pack::<HASH>(text, (p, e), edition, base + n, (&mut *long, &mut *names));
            starts[n & 63] = super::offset(p);
            n += 1;
            p = e;
            // The special tokens from `p` that end in the block, up to a simple first byte.
            loop {
                if p == bytes.len() {
                    break 'window Closed::Stop;
                }
                if is_simple_first(bytes[p]) {
                    break;
                }
                let Some((kind, len)) = special(text, p, classes) else {
                    break 'window Closed::Stop;
                };
                if p + len >= at + 64 {
                    break 'window Closed::Past(kind, len);
                }
                if let Some(names) = names.as_deref_mut().filter(|_| LexedStr::has_name_hash(kind)) {
                    // A raw identifier, as `LexedStr::push` hashes it.
                    let name = &text[p..p + len];
                    names.push(blaze_phf::name_hash(
                        name.strip_prefix("r#").unwrap_or(name).as_bytes(),
                    ));
                }
                window[n & 63] = kind.bits() | super::offset(len) << KIND_BITS;
                starts[n & 63] = super::offset(p);
                n += 1;
                p += len;
            }
            bits = cur_start & ((!0u64 << (p % 64)) << 1);
        };
        tokens.truncate(base + n);
        // Walk checkpoint positions relative to this window without rounding base up.
        let mut i = base.wrapping_neg() % CHECKPOINT;
        while i < n {
            checkpoints.push(starts[i & 63]);
            i += CHECKPOINT;
        }
        match closed {
            Closed::Block => {
                block += 1;
                let blk = *classes.block(block);
                cur_start = blk[START];
                cur_special = blk[SPECIAL];
                bits = cur_start;
            }
            Closed::Stop => return p,
            Closed::Past(kind, len) => {
                res.push(kind, p, len);
                p += len;
                if p == bytes.len() || !is_simple_first(bytes[p]) {
                    return p;
                }
                block = p / 64;
                let blk = *classes.block(block);
                cur_start = blk[START];
                cur_special = blk[SPECIAL];
                bits = cur_start & ((!0u64 << (p % 64)) << 1);
            }
        }
    }
}

/// The token `rustc_lexer` lexes at byte `at` of `text` (a whole text: no frontmatter, `at` a
/// token start below its length), as the converter converts it, when the bytes decide it and it
/// has no lexer error; `None` when `rustc_lexer` must lex it. The kind is final: a raw
/// identifier is `IDENT` whatever its name.
pub(super) fn special(
    text: &str,
    at: usize,
    classes: &mut Classes<'_>,
) -> Option<(SyntaxKind, usize)> {
    let bytes = text.as_bytes();
    let byte = |i: usize| bytes.get(i).copied();
    match bytes[at] {
        b'0'..=b'9' => number(bytes, at, classes),
        b'/' => match byte(at + 1) {
            Some(b'/') => {
                let kind = match byte(at + 2) {
                    Some(b'!') => SyntaxKind::INNER_DOC_COMMENT,
                    Some(b'/') if byte(at + 3) != Some(b'/') => SyntaxKind::OUTER_DOC_COMMENT,
                    Some(_) | None => SyntaxKind::COMMENT,
                };
                let end = classes.next_bit(NEWLINE, at + 2);
                // A doc comment's bare CR is the converter's error to report.
                (kind == SyntaxKind::COMMENT || !classes.bare_cr(bytes, at..end)).then_some((kind, end - at))
            }
            Some(b'*') => block_comment(bytes, at, classes),
            Some(_) | None => Some((SyntaxKind::SLASH, 1)),
        },
        b'#' => match byte(at + 1) {
            Some(b'"' | b'#') => None,
            Some(_) | None => Some((SyntaxKind::POUND, 1)),
        },
        b'"' => {
            let (close, escaped) = close_quote(bytes, at + 1, classes)?;
            let end = suffix_end(bytes, close + 1, classes)?;
            let clean = match escaped {
                true => clean_str(text.get(at + 1..close)?, Mode::Str),
                // A bare CR is the converter's error to report; a CR LF is a line break.
                false => !classes.bare_cr(bytes, at + 1..close),
            };
            clean.then_some((SyntaxKind::STRING, end - at))
        }
        b'\'' => lifetime_or_char(text, at, classes),
        b'r' | b'b' => prefixed(text, at, classes),
        b'`' | b'\\' | 0x00..=0x08 | 0x0E..=0x1F | 0x7F => Some((SyntaxKind::ERROR, 1)),
        _ => None,
    }
}

/// The length of the `fn` body whose `{` is at `at`, through the `}` that closes it, when an
/// outline may leave it unparsed: what [`crate::outline::lazy_block_len`] answers of its tokens,
/// found from the byte classes with no token made. `None` (lex the body as any text) where that
/// answers `None`, and where this cannot see the tokens for certain: a token [`special`] leaves
/// to `rustc_lexer` (a lexer error, a token an edition splits, a byte of 0x80 or more outside a
/// string or comment), any identifier `builtin`, and the text's end.
///
/// The bytes from one special start to the next are simple tokens, a brace or bracket each its
/// own; so only the braces, brackets and `<` there are read, and each special token is skipped
/// whole by [`special`]: a string, raw string, char, byte, lifetime or (nested) block comment
/// holds no brace that counts (`'}'`, `r#"}"#`, `/* } */`). A quote or `#` right after an
/// identifier is a prefixed token from the identifier's start (`b'}'`, `br#"}"#`, `r#x`), as the
/// lexer reads it.
///
/// The refusals are `lazy_block_len`'s, in the order it meets them: an outer attribute or doc
/// comment right before a `}`, a `#` or `<` right before a brace, and an attribute opened 64
/// brackets deep; "right before" is of the next token that is not whitespace or a comment.
pub(super) fn body_len(text: &str, at: usize, classes: &mut Classes<'_>) -> Option<usize> {
    let bytes = text.as_bytes();
    debug_assert_eq!(bytes[at], b'{');
    let ident_byte = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut depth = pmull_outline::Depth::default();
    let mut brackets = 0usize;
    let mut attributes = 0u64;
    // Keep the last token end across blocks. A prefix can start in the previous block.
    let mut p = at;
    let mut base = at & !63;
    while base < bytes.len() {
        let chunk = &bytes[base..bytes.len().min(base + 64)];
        let active = (u64::MAX << (p.max(base) - base)) & (u64::MAX >> (64 - chunk.len()));
        let cr = classes.cr;
        let block = classes.block(base / 64);
        let special_bits = block[SPECIAL] & active;
        let masks = pmull_outline::Masks::read::<true>(chunk);
        let mut bits = special_bits | (masks.events & active);
        if special_bits != 0 && !cr && special_bits & !block[QUOTE] == 0 {
            bits &= !pmull_outline::plain_strings(bytes, base, special_bits);
        }
        while bits != 0 {
            let s = base + crate::wide(bits.trailing_zeros());
            if bits & bits.wrapping_neg() & special_bits != 0 {
                // A quote or `#` right after an identifier: the token is the prefixed one from the
                // identifier's start, whose bytes were read above as the simple ones they are.
                let mut start = s;
                if s > p && matches!(bytes[s], b'"' | b'\'' | b'#') && ident_byte(bytes[s - 1]) {
                    while start > p && ident_byte(bytes[start - 1]) {
                        start -= 1;
                    }
                }
                let (kind, len) = special(text, start, classes)?;
                #[cfg(test)]
                if kind == SyntaxKind::CHAR
                    && &text[start..start + len] == "'}'"
                    && plant::on(plant::Plant::CharCloses)
                {
                    // The planted bug: the char's `}` taken for a close.
                    if depth.brace(b'}', start + 1).is_some() {
                        return Some(start + 2 - at);
                    }
                }
                if kind == SyntaxKind::POUND {
                    match next_token_byte(text, start + 1, classes)? {
                        b'[' if brackets < 64 => attributes |= 1 << brackets,
                        b'[' => return None,
                        b'{' | b'}' => return None,
                        _ => (),
                    }
                } else if kind == SyntaxKind::OUTER_DOC_COMMENT
                    && next_token_byte(text, start + len, classes)? == b'}'
                {
                    return None;
                }
                p = start + len;
                if p >= base + 64 {
                    break;
                }
                bits &= u64::MAX << (p - base);
                continue;
            }
            bits &= bits - 1;
            let i = s;
            match bytes[i] {
                b'{' | b'}' => {
                    if depth.brace(bytes[i], i).is_some() {
                        return Some(i + 1 - at);
                    }
                }
                b'[' => brackets += 1,
                b']' => {
                    brackets = brackets.saturating_sub(1);
                    let top = if brackets < 64 { 1u64 << brackets } else { 0 };
                    if attributes & top != 0 {
                        attributes &= !top;
                        if next_token_byte(text, i + 1, classes)? == b'}' {
                            return None;
                        }
                    }
                }
                b'<' => {
                    if matches!(next_token_byte(text, i + 1, classes)?, b'{' | b'}') {
                        return None;
                    }
                }
                b'b' if !ident_byte(bytes[i - 1])
                    && bytes[i..].starts_with(b"builtin")
                    && bytes.get(i + 7).map_or(true, |&b| !ident_byte(b)) =>
                {
                    return None;
                }
                _ => (),
            }
        }
        base = (base + 64).max(p & !63);
    }
    None
}

/// The first byte of the token at or after `at` that is not whitespace or a comment, as the
/// parser's input has it; `None` at the text's end or at a comment [`special`] leaves to
/// `rustc_lexer`. A byte of 0x80 or more is given as it is: [`body_len`] refuses it when it gets
/// there, which it does before the body ends.
fn next_token_byte(text: &str, mut at: usize, classes: &mut Classes<'_>) -> Option<u8> {
    let bytes = text.as_bytes();
    loop {
        let b = *bytes.get(at)?;
        match b {
            b'\t' | b'\n' | 0x0B | 0x0C | b'\r' | b' ' => at += 1,
            b'/' if matches!(bytes.get(at + 1), Some(b'/' | b'*')) => {
                let (kind, len) = special(text, at, classes)?;
                if kind != SyntaxKind::COMMENT {
                    return Some(b);
                }
                at += len;
            }
            _ => return Some(b),
        }
    }
}

/// `rustc_lexer`'s `number` and literal suffix at the digit at `at`: an integer or a float, or
/// `None` for invalid digits, nondecimal floats, an empty integer or exponent, or a byte of 0x80 or more where an
/// identifier character could continue it.
fn number(bytes: &[u8], at: usize, classes: &mut Classes<'_>) -> Option<(SyntaxKind, usize)> {
    // `rustc_lexer` reads the end of the text as `\0`, which no test below matches either.
    let byte = |i: usize| bytes.get(i).copied().unwrap_or(0);
    let digits = |mut i: usize, hex: bool| -> (usize, bool) {
        let mut any = false;
        loop {
            match byte(i) {
                b'_' => {}
                b'0'..=b'9' => any = true,
                b'a'..=b'f' | b'A'..=b'F' if hex => any = true,
                _ => return (i, any),
            }
            i += 1;
        }
    };
    let exponent = |mut i: usize| -> Option<usize> {
        if matches!(byte(i), b'-' | b'+') {
            i += 1;
        }
        let (end, any) = digits(i, false);
        any.then_some(end)
    };
    let mut i = at + 1;
    let mut decimal = true;
    if bytes[at] == b'0' {
        match byte(i) {
            base @ (b'b' | b'o' | b'x') => {
                decimal = false;
                let (end, any) = digits(i + 1, base == b'x');
                if !any {
                    return None;
                }
                if base != b'x' {
                    let max = if base == b'b' { b'1' } else { b'7' };
                    if bytes[i + 1..end].iter().any(|&b| b != b'_' && b > max) {
                        return None;
                    }
                }
                i = end;
            }
            b'0'..=b'9' | b'_' => i = digits(i, false).0,
            b'.' | b'e' | b'E' => {}
            _ => return Some((SyntaxKind::INT_NUMBER, suffix_end(bytes, i, classes)? - at)),
        }
    } else {
        i = digits(i, false).0;
    }
    let kind = match byte(i) {
        b'.' => match byte(i + 1) {
            b if b >= 0x80 => return None,
            // `0..2` and `1.foo` take no fraction.
            b'.' | b'_' => SyntaxKind::INT_NUMBER,
            b if b.is_ascii_alphabetic() => SyntaxKind::INT_NUMBER,
            _ => {
                i += 1;
                if byte(i).is_ascii_digit() {
                    i = digits(i, false).0;
                    if matches!(byte(i), b'e' | b'E') {
                        i = exponent(i + 1)?;
                    }
                }
                SyntaxKind::FLOAT_NUMBER
            }
        },
        b'e' | b'E' => {
            i = exponent(i + 1)?;
            SyntaxKind::FLOAT_NUMBER
        }
        _ => SyntaxKind::INT_NUMBER,
    };
    if !decimal && kind == SyntaxKind::FLOAT_NUMBER {
        return None;
    }
    Some((kind, suffix_end(bytes, i, classes)? - at))
}

/// The end of the literal suffix at `i` (`rustc_lexer`'s `eat_identifier`): `i` itself when
/// none starts there, or `None` when a byte of 0x80 or more could start or continue it.
#[inline]
fn suffix_end(bytes: &[u8], i: usize, classes: &mut Classes<'_>) -> Option<usize> {
    match bytes.get(i).copied() {
        Some(b) if b.is_ascii_alphabetic() || b == b'_' => {
            let end = classes.next_start(i);
            bytes.get(end).map_or(true, |&b| b < 0x80).then_some(end)
        }
        Some(b) if b >= 0x80 => None,
        Some(_) | None => Some(i),
    }
}

/// `rustc_lexer`'s `block_comment` at the `/*` at `at`, its nesting counted from `/` and `*`
/// bit to bit; `None` when unterminated (an error).
fn block_comment(bytes: &[u8], at: usize, classes: &mut Classes<'_>) -> Option<(SyntaxKind, usize)> {
    let byte = |i: usize| bytes.get(i).copied();
    let kind = match byte(at + 2) {
        Some(b'!') => SyntaxKind::INNER_DOC_COMMENT,
        // `/***` and `/**/` are not doc comments.
        Some(b'*') if !matches!(byte(at + 3), Some(b'*' | b'/')) => SyntaxKind::OUTER_DOC_COMMENT,
        Some(_) | None => SyntaxKind::COMMENT,
    };
    let end = block_end(bytes, at, classes)?;
    (kind == SyntaxKind::COMMENT || !classes.bare_cr(bytes, at..end)).then_some((kind, end - at))
}

fn block_end(bytes: &[u8], at: usize, classes: &mut Classes<'_>) -> Option<usize> {
    let byte = |i: usize| bytes.get(i).copied();
    let (mut from, mut depth) = (at + 2, 1usize);
    loop {
        let found = classes.next_bit(SLASH_STAR, from);
        match (byte(found)?, byte(found + 1)) {
            (b'/', Some(b'*')) => {
                depth += 1;
                from = found + 2;
            }
            (b'*', Some(b'/')) => {
                depth -= 1;
                from = found + 2;
                if depth == 0 {
                    return Some(from);
                }
            }
            _ => from = found + 1,
        }
    }
}

/// The closing `"` of the string whose contents start at `from` (`rustc_lexer`'s
/// `double_quoted_string`), from quote bit to quote bit, a `\` taking the byte after it, and
/// whether there was a `\`; `None` when unterminated (an error).
#[inline]
fn close_quote(bytes: &[u8], mut from: usize, classes: &mut Classes<'_>) -> Option<(usize, bool)> {
    let mut escaped = false;
    loop {
        let found = classes.next_bit(QUOTE, from);
        match bytes.get(found) {
            Some(b'"') => return Some((found, escaped)),
            // A `\`: the byte after it is never the end (a byte, so a UTF-8 lead at most; the
            // rest of its character has no quote bit).
            Some(_) if found + 1 < bytes.len() => (from, escaped) = (found + 2, true),
            Some(_) | None => return None,
        }
    }
}

/// The closing `'` of the char whose contents start at `i` (`rustc_lexer`'s
/// `single_quoted_string` past the one-character case, a byte at a time: a UTF-8 continuation
/// byte matches no arm); `None` when unterminated (an error).
fn close_char(bytes: &[u8], mut i: usize) -> Option<usize> {
    loop {
        match bytes.get(i).copied() {
            Some(b'\'') => return Some(i),
            Some(b'/') | None => return None,
            Some(b'\n') if bytes.get(i + 1) != Some(&b'\'') => return None,
            Some(b'\\') => i += 2,
            Some(_) => i += 1,
        }
    }
}

/// The closing `'` of a char or byte whose contents start at `i`: right after one character
/// that is not `\`, else [`close_char`].
#[inline]
fn close_single(bytes: &[u8], i: usize) -> Option<usize> {
    let first = *bytes.get(i)?;
    // `i` is a character boundary, so `first` is ASCII or a UTF-8 lead.
    let len = if first < 0x80 { 1 } else { crate::wide(first.leading_ones()) };
    if first != b'\\' && bytes.get(i + len) == Some(&b'\'') {
        return Some(i + len);
    }
    close_char(bytes, i)
}

/// Whether the converter gives no error for these string contents: every escape error it
/// would report has no message.
fn clean_str(text: &str, mode: Mode) -> bool {
    let mut clean = true;
    check_for_errors(text, mode, |_, error| clean &= err_to_msg(&error, mode).is_empty());
    clean
}

/// `rustc_lexer`'s `lifetime_or_char` at the `'` at `at`.
fn lifetime_or_char(
    text: &str,
    at: usize,
    classes: &mut Classes<'_>,
) -> Option<(SyntaxKind, usize)> {
    let bytes = text.as_bytes();
    // A lone `'` at the end is an unterminated char.
    let first = *bytes.get(at + 1)?;
    let first_len = if first < 0x80 { 1 } else { crate::wide(first.leading_ones()) };
    if bytes.get(at + 1 + first_len) != Some(&b'\'') {
        if first >= 0x80 {
            // Whether it is a lifetime is Unicode's `XID_Start`.
            return None;
        }
        if first.is_ascii_digit() {
            // A lifetime that starts with a number, or a char of more than one: errors.
            return None;
        }
        if first.is_ascii_alphabetic() || first == b'_' {
            // `'r#` is a raw lifetime or an unknown prefix, which editions split.
            if first == b'r' && bytes.get(at + 2) == Some(&b'#') {
                return None;
            }
            let end = classes.next_start(at + 1);
            return match bytes.get(end).copied() {
                // A char of more than one character, an unknown prefix, or a longer name.
                Some(b'\'' | b'#') => None,
                Some(b) if b >= 0x80 => None,
                Some(_) | None => Some((SyntaxKind::LIFETIME_IDENT, end - at)),
            };
        }
    }
    let close = close_single(bytes, at + 1)?;
    let end = suffix_end(bytes, close + 1, classes)?;
    unescape_char(text.get(at + 1..close)?)
        .err()
        .map_or(true, |e| err_to_msg(&e, Mode::Char).is_empty())
        .then_some((SyntaxKind::CHAR, end - at))
}

/// `rustc_lexer`'s `r` and `b` prefixes at the identifier run at `at`: a raw identifier, a raw
/// string, a raw byte string, a byte string or a byte. Every other prefix (`c`, `cr` and the
/// unknown ones) is the editions' to split, and not a prefix at all is not a token here.
fn prefixed(text: &str, at: usize, classes: &mut Classes<'_>) -> Option<(SyntaxKind, usize)> {
    let bytes = text.as_bytes();
    let run = classes.next_start(at);
    match (&bytes[at..run], bytes.get(run).copied()) {
        (b"r", Some(b'#')) => match bytes.get(run + 1).copied() {
            Some(b) if b.is_ascii_alphabetic() || b == b'_' => {
                let end = classes.next_start(run + 1);
                let name = text.get(run + 1..end)?;
                (bytes.get(end).map_or(true, |&b| b < 0x80) && can_be_raw(name))
                    .then_some((SyntaxKind::IDENT, end - at))
            }
            // Whether it is a raw identifier is Unicode's `XID_Start`.
            Some(b) if b >= 0x80 => None,
            Some(_) | None => raw_string(bytes, at, run, SyntaxKind::STRING, classes),
        },
        (b"r", Some(b'"')) => raw_string(bytes, at, run, SyntaxKind::STRING, classes),
        (b"br", Some(b'#' | b'"')) => raw_string(bytes, at, run, SyntaxKind::BYTE_STRING, classes),
        (b"b", Some(b'"')) => {
            let (close, escaped) = close_quote(bytes, run + 1, classes)?;
            let end = suffix_end(bytes, close + 1, classes)?;
            let content = text.get(run + 1..close)?;
            let clean = match escaped {
                true => clean_str(content, Mode::ByteStr),
                false => content.is_ascii() && !classes.bare_cr(bytes, run + 1..close),
            };
            clean.then_some((SyntaxKind::BYTE_STRING, end - at))
        }
        (b"b", Some(b'\'')) => {
            let close = close_single(bytes, run + 1)?;
            let end = suffix_end(bytes, close + 1, classes)?;
            unescape_byte(text.get(run + 1..close)?)
                .err()
                .map_or(true, |e| err_to_msg(&e, Mode::Byte).is_empty())
                .then_some((SyntaxKind::BYTE, end - at))
        }
        _ => None,
    }
}

/// `rustc_lexer`'s `raw_double_quoted_string` and suffix, the token starting at `at` and its
/// `#`s at `hashes`: the end is the first `"` with as many `#`s after it, found from quote bit
/// to quote bit. `None` for more than 255 `#`s, no `"` after them, or no end (errors).
fn raw_string(
    bytes: &[u8],
    at: usize,
    hashes: usize,
    kind: SyntaxKind,
    classes: &mut Classes<'_>,
) -> Option<(SyntaxKind, usize)> {
    let n = bytes[hashes..].iter().take_while(|&&b| b == b'#').count();
    let open = hashes + n;
    if n > 255 || bytes.get(open) != Some(&b'"') {
        return None;
    }
    let mut from = open + 1;
    let close = loop {
        let found = classes.next_bit(QUOTE, from);
        match bytes.get(found) {
            None => return None,
            Some(b'"')
                if bytes[found + 1..].iter().take(n).take_while(|&&b| b == b'#').count() == n =>
            {
                break found + 1 + n;
            }
            // A `"` with too few `#`s, or a `\`, which a raw string does not escape with.
            Some(_) => from = found + 1,
        }
    };
    // The suffix is an identifier, so only bytes inside the quotes must be ASCII.
    if classes.bare_cr(bytes, open + 1..close)
        || (kind == SyntaxKind::BYTE_STRING && bytes[open + 1..close - 1 - n].iter().any(|&b| b >= 0x80))
    {
        return None;
    }
    Some((kind, suffix_end(bytes, close, classes)? - at))
}

/// The outline lexer's planted bugs and its switch, for the tests' controls (rule 23): set for
/// one thread by [`plant::with`].
#[cfg(test)]
pub(crate) mod plant {
    use core::cell::Cell;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) enum Plant {
        Clean,
        /// [`super::body_len`] takes the `}` of a `'}'` char for a close.
        CharCloses,
        /// No body is skipped: the outline lexer lexes every token, as [`super::super::LexedStr::new`].
        SkipOff,
    }

    std::thread_local! {
        static PLANTED: Cell<Plant> = const { Cell::new(Plant::Clean) };
    }

    pub(crate) fn on(plant: Plant) -> bool {
        PLANTED.with(Cell::get) == plant
    }

    pub(crate) fn with<R>(plant: Plant, body: impl FnOnce() -> R) -> R {
        let before = PLANTED.with(|p| p.replace(plant));
        let out = body();
        PLANTED.with(|p| p.set(before));
        out
    }
}

#[cfg(test)]
mod tests {
    use blaze_ids::rng::SplitMix64;

    use super::super::{
        Converter, LexedStr,
        classify::{Classes, is_simple_first},
        differential,
    };
    use super::special;
    use crate::Edition;

    /// Wherever [`special`] gives a token, it is the token `rustc_lexer` lexes there as the
    /// converter converts it, with no error: at every character boundary of the parser's
    /// sources, its test files and random texts.
    #[test]
    fn special_lexes_as_rustc_lexer() {
        let mut rng = SplitMix64::new(11);
        let mut texts = differential::parser_files();
        texts.extend((0..3000).map(|_| differential::random_text(&mut rng)));
        for text in &texts {
            let mut classes = Classes::new(text.as_bytes(), true);
            for at in (0..text.len()).filter(|&at| text.is_char_boundary(at)) {
                let Some((kind, len)) = special(text, at, &mut classes) else { continue };
                let rest = &text[at..];
                let Some(reference) = rustc_lexer::tokenize(rest, rustc_lexer::FrontmatterAllowed::No).next() else {
                    panic!("expected a token at {at}");
                };
                let mut conv = Converter::new(Edition::CURRENT, rest);
                conv.extend_token(&reference.kind, &rest[..crate::wide(reference.len)]);
                assert!(
                    (kind, len) == (conv.res.raw_kind(0), conv.offset)
                        && conv.res.tokens.len() == 1
                        && conv.res.error.is_empty(),
                    "at {at} of {:?}: {:?}",
                    &text[at..text.len().min(at + 40)],
                    (kind, len, reference.kind),
                );
            }
        }
    }

    /// In real Rust, the parser's own sources, `special` decides at least 99 in 100 of the
    /// tokens at a special first byte: `rustc_lexer` lexes only what has a lexer error, what an
    /// edition splits, or what runs into a byte of 0x80 or more.
    #[test]
    fn special_decides_nearly_every_special_token() {
        let (mut asked, mut decided) = (0usize, 0usize);
        for text in differential::parser_sources() {
            let lexed = LexedStr::lex::<false>(Edition::CURRENT, &text);
            let mut classes = Classes::new(text.as_bytes(), true);
            for i in 0..lexed.len() {
                let at = lexed.text_start(i);
                if is_simple_first(text.as_bytes()[at]) {
                    continue;
                }
                asked += 1;
                decided += usize::from(special(&text, at, &mut classes).is_some());
            }
        }
        assert!(asked > 5_000, "{asked} special tokens in the parser's sources");
        assert!(decided * 100 >= asked * 99, "special decides {decided} of {asked}");
    }
}
