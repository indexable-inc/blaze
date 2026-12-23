//! Lossless text tokenizers for line, word, and character diffs.
//!
//! Every tokenizer returns borrowed [`Token`] slices with explicit byte spans `(start, end)` into
//! the input text so coalescing requires zero string copies, zero pointer casts, and zero
//! panicking slice indexes.

use core::hash::{Hash, Hasher};

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};

/// A borrowed token slice together with its byte span `[start..end)` in the source string.
/// Equality and hashing compare only `text`, so identical tokens at different offsets match.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Token<'a> {
    pub(crate) text: &'a str,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

impl PartialEq for Token<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
    }
}

impl Eq for Token<'_> {}

impl Hash for Token<'_> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.text.hash(state);
    }
}

/// Split `text` into line slices where every line keeps its trailing `\n` (if present).
pub(crate) fn split_lines<'a>(text: &'a str) -> Result<Vec<&'a str>, AllocFailure> using alloc: Alloc<'_> {
    collect_lines(text, |token| token.text)
}

/// Split `text` into line [`Token`]s with byte spans.
pub(crate) fn split_line_tokens<'a>(text: &'a str) -> Result<Vec<Token<'a>>, AllocFailure> using alloc: Alloc<'_> {
    collect_lines(text, |token| token)
}

fn collect_lines<'a, T>(
    text: &'a str,
    mut map: impl FnMut(Token<'a>) -> T,
) -> Result<Vec<T>, AllocFailure> using alloc: Alloc<'_> {
    let mut out = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    let mut start = 0;
    blaze_memchr::simd::try_for_each_newline(text.as_bytes(), |newline| {
        let end = newline + 1;
        // An ASCII newline ends at a UTF-8 character boundary.
        if let Some(line) = text.get(start..end) {
            with alloc = alloc { out.try_push(map(Token { text: line, start, end })) }
                .map_err(|r| r.why)?;
            start = end;
        }
        Ok::<(), AllocFailure>(())
    })?;
    if let Some(line) = text.get(start..).filter(|line| !line.is_empty()) {
        out.try_push(map(Token { text: line, start, end: text.len() }))
            .map_err(|r| r.why)?;
    }
    Ok(LinearGuard::dismiss(out))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WordKind {
    Word,
    Space,
    Punct,
}

fn char_kind(ch: char) -> WordKind {
    if ch.is_alphanumeric() || ch == '_' {
        WordKind::Word
    } else if ch.is_whitespace() {
        WordKind::Space
    } else {
        WordKind::Punct
    }
}

/// Split `text` into lossless word/whitespace/punctuation [`Token`]s with byte spans.
pub(crate) fn split_word_tokens<'a>(text: &'a str) -> Result<Vec<Token<'a>>, AllocFailure> using alloc: Alloc<'_> {
    let mut out = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    let mut iter = text.char_indices();
    let Some((mut start, first)) = iter.next() else {
        return Ok(LinearGuard::dismiss(out));
    };
    let mut kind = char_kind(first);
    let mut prev_nl = first == '\n';

    for (idx, ch) in iter {
        let next_kind = char_kind(ch);
        let split = match (kind, next_kind) {
            (WordKind::Punct, _) | (_, WordKind::Punct) => true,
            (WordKind::Word, WordKind::Word) => false,
            (WordKind::Space, WordKind::Space) => prev_nl || ch == '\n',
            (WordKind::Word, WordKind::Space) | (WordKind::Space, WordKind::Word) => true,
        };
        if split {
            if let Some(slice) = text.get(start..idx) {
                out.try_push(Token { text: slice, start, end: idx })
                    .map_err(|r| r.why)?;
            }
            start = idx;
            kind = next_kind;
        }
        prev_nl = ch == '\n';
    }
    if let Some(slice) = text.get(start..) {
        out.try_push(Token { text: slice, start, end: text.len() })
            .map_err(|r| r.why)?;
    }
    Ok(LinearGuard::dismiss(out))
}

/// Split `text` into single Unicode scalar [`Token`]s with byte spans.
pub(crate) fn split_char_tokens<'a>(text: &'a str) -> Result<Vec<Token<'a>>, AllocFailure> using alloc: Alloc<'_> {
    let mut out = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    for (idx, ch) in text.char_indices() {
        let end = idx + ch.len_utf8();
        if let Some(slice) = text.get(idx..end) {
            out.try_push(Token { text: slice, start: idx, end })
                .map_err(|r| r.why)?;
        }
    }
    Ok(LinearGuard::dismiss(out))
}

/// Strip a single trailing `\n` from a line slice, returning `(body, had_lf)`.
#[inline]
pub(crate) fn strip_lf(line: &str) -> (&str, bool) {
    match line.strip_suffix('\n') {
        Some(body) => (body, true),
        None => (line, false),
    }
}
