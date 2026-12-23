//! Generic [`TextBuffer`] trait and UTF-8 / line / word / delimiter navigation primitives.

use blaze_own::cap::String;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};

use crate::Span;

// Bound eager reservations only. Large edits grow as their text is appended.
pub(crate) const MAX_INITIAL_EDIT_BYTES: usize = 64 * 1024;

/// Minimal text container interface operated on by [`crate::VimMachine`].
///
/// Any host text representation (a `String`, another crate's string, rope snapshot, or
/// shell editor buffer) can implement these two methods and immediately gain full Vim editing.
pub trait TextBuffer {
    /// Current UTF-8 contents of the buffer.
    fn text(&self) -> &str;

    /// Replace byte range `start..end` (guaranteed valid UTF-8 char boundaries) with `insert`.
    fn replace_range(&mut self, start: usize, end: usize, insert: &str);
}

/// Allocator-explicit owned UTF-8 buffer for `no_std` callers and tests.
pub struct OwnedBuf<'a> {
    storage: LinearGuard<(String, Alloc<'a>), for<'b> fn((String, Alloc<'b>))>,
}

impl core::fmt::Debug for OwnedBuf<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_tuple("OwnedBuf").field(&self.as_str()).finish()
    }
}

impl PartialEq for OwnedBuf<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for OwnedBuf<'_> {}

impl<'a> OwnedBuf<'a> {
    pub fn try_from_str_in(s: &str, alloc: Alloc<'a>) -> Result<Self, AllocFailure> {
        let text = with alloc = alloc { String::try_from_str(s) }?;
        fn release(#[blaze::consumes] (text, alloc): (String, Alloc<'_>)) {
            text.drop_with(alloc);
        }
        let release: for<'b> fn((String, Alloc<'b>)) = release;
        Ok(Self { storage: LinearGuard::new((text, alloc), release) })
    }

    pub fn as_str(&self) -> &str {
        self.storage.0.as_str()
    }
}

impl TextBuffer for OwnedBuf<'_> {
    #[inline]
    fn text(&self) -> &str {
        self.storage.0.as_str()
    }

    fn replace_range(&mut self, start: usize, end: usize, insert: &str) {
        let s = clamp_boundary(self.storage.0.as_str(), start);
        let e = clamp_boundary(self.storage.0.as_str(), end).max(s);
        with alloc = self.storage.1 {
            if e == self.storage.0.len() {
                self.storage.0.truncate(s);
                self.storage.0.push_str(insert);
                return;
            }
            let old = self.storage.0.as_str();
            let Some(head) = old.get(..s) else { return };
            let Some(tail) = old.get(e..) else { return };
            let bytes = head.len().saturating_add(tail.len()).saturating_add(insert.len());
            let mut next = String::with_capacity(bytes.min(MAX_INITIAL_EDIT_BYTES));
            next.push_str(head);
            next.push_str(insert);
            next.push_str(tail);
            replace_linear(&mut self.storage.0, next).free();
        }
    }
}

// =============================================================================
// UTF-8 char-boundary & line helpers
// =============================================================================

#[inline]
pub fn clamp_boundary(s: &str, idx: usize) -> usize {
    let mut i = idx.min(s.len());
    while i > 0 && !s.is_char_boundary(i) {
        i -= 1;
    }
    i
}

#[inline]
pub fn prev_char(s: &str, idx: usize) -> usize {
    let mut i = idx.min(s.len()).saturating_sub(1);
    while i > 0 && !s.is_char_boundary(i) {
        i -= 1;
    }
    i
}

#[inline]
pub fn next_char(s: &str, idx: usize) -> usize {
    let i = clamp_boundary(s, idx);
    s.get(i..).and_then(|tail| tail.chars().next()).and_then(|ch| i.checked_add(ch.len_utf8())).unwrap_or(s.len())
}

#[inline]
pub fn char_at(s: &str, idx: usize) -> Option<char> {
    let i = clamp_boundary(s, idx);
    s.get(i..)?.chars().next()
}

/// Byte span `[start, end)` of the line containing `idx` (excluding trailing `\n`).
pub fn line_bounds(s: &str, idx: usize) -> Span {
    let i = clamp_boundary(s, idx);
    let start = s.get(..i).and_then(|head| head.rfind('\n')).and_then(|p| p.checked_add(1)).unwrap_or(0);
    let end = s.get(i..).and_then(|tail| tail.find('\n')).and_then(|r| i.checked_add(r)).unwrap_or(s.len());
    Span::new(start, end)
}

/// Byte span `[start, end)` of the full line including its trailing `\n` (or preceding `\n` on the last line).
pub fn line_bounds_with_newline(s: &str, idx: usize) -> Span {
    let lb = line_bounds(s, idx);
    if lb.end < s.len() && s.as_bytes().get(lb.end) == Some(&b'\n') {
        Span::new(lb.start, lb.end + 1)
    } else if lb.start > 0 && s.as_bytes().get(lb.start - 1) == Some(&b'\n') {
        Span::new(lb.start - 1, lb.end)
    } else {
        lb
    }
}

/// Byte offset of first non-blank character on the line containing `idx` (or line start if blank).
pub fn first_non_blank(s: &str, idx: usize) -> usize {
    let lb = line_bounds(s, idx);
    let Some(line) = s.get(lb.start..lb.end) else { return lb.start };
    for (rel, ch) in line.char_indices() {
        if !matches!(ch, ' ' | '\t') {
            return lb.start.checked_add(rel).unwrap_or(lb.end);
        }
    }
    lb.start
}

/// Last valid cursor position on the line containing `idx` in Normal mode (last char, or `lb.start` if empty).
pub fn normal_line_last_char(s: &str, idx: usize) -> usize {
    let lb = line_bounds(s, idx);
    if lb.end > lb.start { prev_char(s, lb.end) } else { lb.start }
}

/// Clamp `idx` to a valid Normal-mode cursor offset on its current line (never sitting on `\n`
/// unless the line is empty, and never at `s.len()` unless the line is empty).
pub fn clamp_normal_cursor(s: &str, idx: usize) -> usize {
    let i = clamp_boundary(s, idx);
    let at_end = i == s.len() || s.as_bytes().get(i) == Some(&b'\n');
    if at_end && i > 0 && s.as_bytes().get(i - 1) != Some(&b'\n') {
        prev_char(s, i)
    } else {
        i
    }
}

/// Byte offset of character column `col` within line slice `line`.
pub fn nth_char_offset(line: &str, col: usize) -> usize {
    line.char_indices().nth(col).map_or(line.len(), |(idx, _)| idx)
}

/// 0-based `(line, col_chars)` of byte offset `idx`.
pub fn line_col(s: &str, idx: usize) -> (usize, usize) {
    let i = clamp_boundary(s, idx);
    let line = s.bytes().take(i).filter(|&b| b == b'\n').count();
    (line, line_column(s, i))
}

/// Vertical motions need only the column, independent of the number of preceding lines.
pub(crate) fn line_column(s: &str, idx: usize) -> usize {
    let Some(before) = s.get(..clamp_boundary(s, idx)) else { return 0 };
    before.rsplit('\n').next().map_or(0, |line| line.chars().count())
}

/// Move up or down `delta` lines while attempting to preserve `target_col`.
pub fn move_vertical(s: &str, idx: usize, delta: isize, target_col: usize, normal_clamp: bool) -> usize {
    let mut line = line_bounds(s, idx);
    for _ in 0..delta.unsigned_abs() {
        if delta < 0 {
            if line.start == 0 {
                break;
            }
            line = line_bounds(s, line.start - 1);
        } else {
            if line.end >= s.len() {
                break;
            }
            line = line_bounds(s, line.end + 1);
        }
    }
    let Some(content) = s.get(line.start..line.end) else { return line.start };
    let raw = line.start.checked_add(nth_char_offset(content, target_col)).unwrap_or(line.end);
    if normal_clamp { clamp_normal_cursor(s, raw) } else { raw }
}

// =============================================================================
// Vim word / WORD classification & motions
// =============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CharClass {
    Whitespace,
    Word,
    Punct,
}

#[inline]
pub fn classify(ch: char, big_word: bool) -> CharClass {
    if ch.is_whitespace() {
        CharClass::Whitespace
    } else if big_word || ch.is_alphanumeric() || ch == '_' {
        CharClass::Word
    } else {
        CharClass::Punct
    }
}

/// Vim `w` / `W`: forward to the start of the next word / WORD.
pub fn motion_word_forward(s: &str, idx: usize, big_word: bool) -> usize {
    let len = s.len();
    let mut i = clamp_boundary(s, idx);
    let Some(first) = char_at(s, i) else { return len };
    let start_cls = classify(first, big_word);
    if start_cls != CharClass::Whitespace {
        while let Some(c) = char_at(s, i) {
            if classify(c, big_word) != start_cls {
                break;
            }
            i = next_char(s, i);
        }
    }
    while char_at(s, i).map_or(false, char::is_whitespace) {
        i = next_char(s, i);
    }
    i
}

/// Vim `b` / `B`: backward to the start of the current or previous word / WORD.
pub fn motion_word_backward(s: &str, idx: usize, big_word: bool) -> usize {
    let mut i = clamp_boundary(s, idx);
    if i == 0 {
        return 0;
    }
    i = prev_char(s, i);
    while i > 0 && char_at(s, i).map_or(false, char::is_whitespace) {
        i = prev_char(s, i);
    }
    let cls = match char_at(s, i) {
        Some(c) => classify(c, big_word),
        None => return 0,
    };
    while i > 0 {
        let p = prev_char(s, i);
        if char_at(s, p).map(|c| classify(c, big_word)) != Some(cls) {
            break;
        }
        i = p;
    }
    i
}

/// Vim `e` / `E`: forward to the end (last char) of the current or next word / WORD.
pub fn motion_word_end(s: &str, idx: usize, big_word: bool) -> usize {
    let len = s.len();
    let mut i = clamp_boundary(s, idx);
    if i >= len {
        return len;
    }
    let next = next_char(s, i);
    if next >= len {
        return i;
    }
    i = next;
    while i < len && char_at(s, i).map_or(false, char::is_whitespace) {
        i = next_char(s, i);
    }
    let Some(first) = char_at(s, i) else { return prev_char(s, len) };
    let cls = classify(first, big_word);
    loop {
        let n = next_char(s, i);
        if n >= len || char_at(s, n).map(|c| classify(c, big_word)) != Some(cls) {
            return i;
        }
        i = n;
    }
}

/// Vim `ge` / `gE`: backward to the end of the previous word / WORD.
pub fn motion_word_end_backward(s: &str, idx: usize, big_word: bool) -> usize {
    let mut i = clamp_boundary(s, idx);
    if i == 0 {
        return 0;
    }
    let start_cls = char_at(s, i).map(|c| classify(c, big_word));
    if let Some(cls) = start_cls.filter(|&cls| cls != CharClass::Whitespace) {
        // Step past the beginning of the current word.
        while i > 0 {
            let p = prev_char(s, i);
            if char_at(s, p).map(|c| classify(c, big_word)) != Some(cls) {
                i = p;
                break;
            }
            i = p;
            if i == 0 {
                return 0;
            }
        }
    } else {
        i = prev_char(s, i);
    }
    while i > 0 && char_at(s, i).map_or(false, char::is_whitespace) {
        i = prev_char(s, i);
    }
    i
}

/// Vim `%`: jump to matching delimiter `()`, `[]`, `{}`, `<>` on or after cursor on the current line.
pub fn motion_match_bracket(s: &str, idx: usize) -> Option<usize> {
    let lb = line_bounds(s, idx);
    let mut i = clamp_boundary(s, idx);
    let mut open_pos = None;
    while i < lb.end {
        if let Some(ch @ ('(' | ')' | '[' | ']' | '{' | '}' | '<' | '>')) = char_at(s, i) {
            open_pos = Some((i, ch));
            break;
        }
        i = next_char(s, i);
    }
    let (pos, ch) = open_pos?;
    match ch {
        '(' | '[' | '{' | '<' => {
            let close = matching_close(ch);
            let mut depth = 1usize;
            let mut p = next_char(s, pos);
            while p < s.len() {
                if let Some(c) = char_at(s, p) {
                    if c == ch {
                        depth = depth.checked_add(1)?;
                    } else if c == close {
                        depth = depth.checked_sub(1)?;
                        if depth == 0 {
                            return Some(p);
                        }
                    }
                }
                p = next_char(s, p);
            }
            None
        }
        ')' | ']' | '}' | '>' => {
            let open = matching_open(ch);
            let mut depth = 1usize;
            let mut p = pos;
            while p > 0 {
                p = prev_char(s, p);
                if let Some(c) = char_at(s, p) {
                    if c == ch {
                        depth = depth.checked_add(1)?;
                    } else if c == open {
                        depth = depth.checked_sub(1)?;
                        if depth == 0 {
                            return Some(p);
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}

#[inline]
pub const fn matching_close(open: char) -> char {
    match open {
        '(' => ')',
        '[' => ']',
        '{' => '}',
        '<' => '>',
        other => other,
    }
}

#[inline]
pub const fn matching_open(close: char) -> char {
    match close {
        ')' => '(',
        ']' => '[',
        '}' => '{',
        '>' => '<',
        other => other,
    }
}

/// Paragraph motion: `{` (backward) or `}` (forward) to blank-line boundary.
pub fn motion_paragraph(s: &str, idx: usize, forward: bool) -> usize {
    if s.is_empty() {
        return 0;
    }
    if forward {
        let mut lb = line_bounds(s, idx);
        // Skip current blank lines, then skip non-blank lines until next blank line or EOF.
        let mut seen_non_blank = !s.get(lb.start..lb.end).map_or(false, |line| line.trim().is_empty());
        while lb.end < s.len() {
            let next_start = lb.end + 1;
            lb = line_bounds(s, next_start);
            let is_blank = s.get(lb.start..lb.end).map_or(false, |line| line.trim().is_empty());
            if is_blank && seen_non_blank {
                return lb.start;
            }
            if !is_blank {
                seen_non_blank = true;
            }
        }
        s.len()
    } else {
        let mut lb = line_bounds(s, idx);
        let mut seen_non_blank = !s.get(lb.start..lb.end).map_or(false, |line| line.trim().is_empty());
        while lb.start > 0 {
            let prev_end = lb.start - 1;
            lb = line_bounds(s, prev_end);
            let is_blank = s.get(lb.start..lb.end).map_or(false, |line| line.trim().is_empty());
            if is_blank && seen_non_blank {
                return lb.start;
            }
            if !is_blank {
                seen_non_blank = true;
            }
        }
        0
    }
}
