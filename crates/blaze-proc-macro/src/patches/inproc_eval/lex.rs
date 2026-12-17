//! Borrow the original spellings. Validate literals and delimiters even in skipped branches.

use super::{Alloc, BailReason, GuardedVec};
use BailReason::{Limit, Syntax};

const SOURCE_LIMIT: usize = 64 * 1024;

pub(super) fn tokens<'s, 'm>(source: &'s str) -> Result<GuardedVec<'m, &'s str>, BailReason> using alloc: Alloc<'m> {
    if source.len() > SOURCE_LIMIT {
        return Err(Limit);
    }
    let mut rest = source;
    let mut result = GuardedVec::new();
    let mut closers = GuardedVec::new();
    while let Some(&first) = rest.as_bytes().first() {
        if first.is_ascii_whitespace() {
            rest = rest.get(1..).ok_or(Syntax)?;
            continue;
        }
        if rest.starts_with("//") {
            rest = rest.split_once('\n').map_or("", |(_, tail)| tail);
            continue;
        }
        if rest.starts_with("/*") {
            rest = rest.get(comment_len(rest.as_bytes())?..).ok_or(Syntax)?;
            continue;
        }
        if result.len() == 4096 {
            return Err(Limit);
        }

        let bytes = rest.as_bytes();
        let len = if matches!(bytes,
            [b'"', ..] | [b'b', b'"' | b'\'', ..]
            | [b'r', b'"' | b'#', ..] | [b'b', b'r', b'"' | b'#', ..]
        ) {
            scan_literal(bytes, |_| {})?
        } else if first.is_ascii_alphanumeric() || first == b'_' {
            bytes.iter().take_while(|c| c.is_ascii_alphanumeric() || **c == b'_').count()
        } else if rest.starts_with("'static") {
            if bytes.get("'static".len()).map_or(false, |b| b.is_ascii_alphanumeric() || *b == b'_') {
                return Err(Syntax);
            }
            "'static".len()
        } else if matches!(rest.get(..2), Some("::" | "==" | "!=" | "=>" | "->" | "||" | "&&")) {
            2
        } else {
            match first {
                b'(' => closers.push(b')'),
                b'[' => closers.push(b']'),
                b'{' => closers.push(b'}'),
                b')' | b']' | b'}' => {
                    if closers.pop() != Some(first) {
                        return Err(Syntax);
                    }
                }
                b';' | b':' | b',' | b'.' | b'=' | b'&' | b'!' | b'<' | b'>' => {}
                _other => return Err(Syntax),
            }
            if closers.len() > 32 {
                return Err(Limit);
            }
            1
        };
        result.push(rest.get(..len).ok_or(Syntax)?);
        rest = rest.get(len..).ok_or(Syntax)?;
    }
    if !closers.is_empty() {
        return Err(Syntax);
    }
    Ok(result)
}

fn comment_len(bytes: &[u8]) -> Result<usize, BailReason> {
    let mut at = 2;
    let mut depth = 1;
    while at < bytes.len() {
        let tail = bytes.get(at..).ok_or(Syntax)?;
        if tail.starts_with(b"/*") {
            depth += 1;
            if depth > 32 {
                return Err(Limit);
            }
            at += 2;
        } else if tail.starts_with(b"*/") {
            depth -= 1;
            at += 2;
            if depth == 0 {
                return Ok(at);
            }
        } else {
            at += 1;
        }
    }
    Err(Syntax)
}

pub(super) fn literal<'m>(token: &str) -> Result<GuardedVec<'m, u8>, BailReason> using alloc: Alloc<'m> {
    let mut decoded = GuardedVec::with_capacity(token.len().min(SOURCE_LIMIT));
    if scan_literal(token.as_bytes(), |byte| decoded.push(byte))? != token.len() {
        return Err(Syntax);
    }
    Ok(decoded)
}

// Every successful end offset follows an ASCII closing delimiter and is a UTF-8 boundary.
fn scan_literal(bytes: &[u8], mut emit: impl FnMut(u8)) -> Result<usize, BailReason> {
    let binary = bytes.starts_with(b"b");
    let mut at = usize::from(binary);
    let raw = bytes.get(at) == Some(&b'r');
    let mut hashes = 0;
    if raw {
        at += 1;
        hashes = bytes.get(at..).ok_or(Syntax)?.iter().take_while(|&&c| c == b'#').count();
        if hashes > 255 {
            return Err(Syntax);
        }
        at += hashes;
    }
    let quote = *bytes.get(at).ok_or(Syntax)?;
    let single = quote == b'\'' && binary && !raw;
    if quote != b'"' && !single {
        return Err(Syntax);
    }
    at += 1;
    let mut emitted = false;
    while let Some(&c) = bytes.get(at) {
        at += 1;
        if c == quote && bytes.get(at..at + hashes).map_or(false, |s| s.iter().all(|&b| b == b'#')) {
            if single && !emitted {
                return Err(Syntax);
            }
            return Ok(at + hashes);
        }
        if (binary && !c.is_ascii()) || (single && (emitted || matches!(c, b'\n' | b'\r' | b'\t'))) {
            return Err(Syntax);
        }

        if c == b'\r' {
            if bytes.get(at) != Some(&b'\n') {
                return Err(Syntax);
            }
            at += 1;
            emit(b'\n');
        } else if c == b'\\' && !raw {
            let escaped = *bytes.get(at).ok_or(Syntax)?;
            at += 1;
            match escaped {
                b'\\' | b'"' | b'\'' => emit(escaped),
                b'n' => emit(b'\n'),
                b'r' => emit(b'\r'),
                b't' => emit(b'\t'),
                b'0' => emit(0),
                b'x' => {
                    let Some(&[hi, lo]) = bytes.get(at..at + 2) else { return Err(Syntax) };
                    let hex = |c: u8| char::from(c).to_digit(16).ok_or(Syntax);
                    let byte = u8::try_from(hex(hi)? * 16 + hex(lo)?).map_err(|_| Syntax)?;
                    if !binary && !byte.is_ascii() {
                        return Err(Syntax);
                    }
                    emit(byte);
                    at += 2;
                }
                b'\n' | b'\r' if !single => {
                    if escaped == b'\r' && bytes.get(at) != Some(&b'\n') {
                        return Err(Syntax);
                    }
                    while matches!(bytes.get(at), Some(b' ' | b'\t' | b'\r' | b'\n')) {
                        if bytes.get(at) == Some(&b'\r') && bytes.get(at + 1) != Some(&b'\n') {
                            return Err(Syntax);
                        }
                        at += 1;
                    }
                    continue;
                }
                _other => return Err(Syntax),
            }
        } else {
            emit(c);
        }
        emitted = true;
    }
    Err(Syntax)
}
