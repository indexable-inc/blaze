//! Pluggable [`TextObjectResolver`] abstraction and composable built-in text objects:
//!
//! - [`BuiltinObjects`]: standard Vim words (`w`/`W`), quotes (`"`/`'`/`` ` ``), balanced
//!   delimiters (`()`/`[]`/`{}`/`<>`), paragraphs (`p`), sentences (`s`), and lines (`l`).
//! - [`DelimSegmentObject`]: general separator-delimited segment object (e.g. `i|`/`a|` for
//!   shell pipeline stages, `i/`/`a/` for path segments, `i,`/`a,` for comma arguments!).
//! - [`ChainObjects`]: zero-cost static composition of custom domain resolvers (AST, shell,
//!   JSON, etc.) with [`BuiltinObjects`].

use crate::buffer::{
    CharClass, char_at, clamp_boundary, clamp_normal_cursor, classify, line_bounds, next_char, prev_char,
};
use crate::{MotionKind, Span};

/// Inner (`i`) vs Around (`a`) scope of a Vim text object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObjectScope {
    Inner,
    Around,
}

/// Pluggable text-object resolver.
///
/// Implement this trait for any structured domain (AST functions `f`, blocks `b`, shell
/// pipelines `|`, markdown sections, table cells) and compose it with [`BuiltinObjects`]
/// via [`ChainObjects`].
pub trait TextObjectResolver {
    fn resolve(
        &self,
        text: &str,
        cursor: usize,
        scope: ObjectScope,
        key: char,
        count: usize,
    ) -> Option<(Span, MotionKind)>;
}

/// Compose a domain-specific `Primary` resolver in front of a `Fallback` resolver.
#[derive(Clone, Copy, Debug, Default)]
pub struct ChainObjects<Primary, Fallback> {
    pub primary: Primary,
    pub fallback: Fallback,
}

impl<P, F> TextObjectResolver for ChainObjects<P, F>
where
    P: TextObjectResolver,
    F: TextObjectResolver,
{
    #[inline]
    fn resolve(
        &self,
        text: &str,
        cursor: usize,
        scope: ObjectScope,
        key: char,
        count: usize,
    ) -> Option<(Span, MotionKind)> {
        self.primary
            .resolve(text, cursor, scope, key, count)
            .or_else(|| self.fallback.resolve(text, cursor, scope, key, count))
    }
}

/// Standard Vim text objects (`w`, `W`, `"`, `'`, `` ` ``, `(`, `)`, `b`, `[`, `]`, `{`, `}`, `B`, `<`, `>`, `p`, `s`, `l`).
#[derive(Clone, Copy, Debug, Default)]
pub struct BuiltinObjects;

impl TextObjectResolver for BuiltinObjects {
    fn resolve(
        &self,
        text: &str,
        cursor: usize,
        scope: ObjectScope,
        key: char,
        count: usize,
    ) -> Option<(Span, MotionKind)> {
        if text.is_empty() {
            return None;
        }
        let n = count.max(1);
        match key {
            'w' => word_object(text, cursor, scope, false, n).map(|sp| (sp, MotionKind::Charwise)),
            'W' => word_object(text, cursor, scope, true, n).map(|sp| (sp, MotionKind::Charwise)),
            '"' | '\'' | '`' => {
                quote_object(text, cursor, scope, key).map(|sp| (sp, MotionKind::Charwise))
            }
            '(' | ')' | 'b' => {
                pair_object(text, cursor, scope, '(', ')', n).map(|sp| (sp, MotionKind::Charwise))
            }
            '[' | ']' => {
                pair_object(text, cursor, scope, '[', ']', n).map(|sp| (sp, MotionKind::Charwise))
            }
            '{' | '}' | 'B' => {
                pair_object(text, cursor, scope, '{', '}', n).map(|sp| (sp, MotionKind::Charwise))
            }
            '<' | '>' => {
                pair_object(text, cursor, scope, '<', '>', n).map(|sp| (sp, MotionKind::Charwise))
            }
            'p' => paragraph_object(text, cursor, scope, n).map(|sp| (sp, MotionKind::Linewise)),
            's' => sentence_object(text, cursor, scope, n).map(|sp| (sp, MotionKind::Charwise)),
            'l' => line_object(text, cursor, scope),
            _ => None,
        }
    }
}

/// General separator-delimited segment text object (e.g. `|` for pipeline stages, `/` for path
/// segments, `,` for comma-separated arguments).
///
/// - `Inner` (`i<key>`): trimmed segment between adjacent delimiters containing `cursor`.
/// - `Around` (`a<key>`): segment plus one adjacent delimiter (and surrounding spaces for `|`/`,`).
#[derive(Clone, Copy, Debug)]
pub struct DelimSegmentObject {
    pub key: char,
    pub delim: char,
    pub trim_ws: bool,
}

impl TextObjectResolver for DelimSegmentObject {
    fn resolve(
        &self,
        text: &str,
        cursor: usize,
        scope: ObjectScope,
        key: char,
        _count: usize,
    ) -> Option<(Span, MotionKind)> {
        if key != self.key || text.is_empty() {
            return None;
        }
        let lb = line_bounds(text, cursor);
        let cur = clamp_boundary(text, cursor).clamp(lb.start, lb.end);
        let seg = segment_around_delim(text, lb, cur, self.delim, scope, self.trim_ws)?;
        Some((seg, MotionKind::Charwise))
    }
}

/// Shell-oriented text objects layered on top of [`BuiltinObjects`]:
/// - `i|` / `a|`: shell pipeline stage (`where size > 1KB`)
/// - `i/` / `a/`: path segment (`blaze-sh` in `crates/blaze-sh/src`)
/// - `i,` / `a,`: comma-separated list/arg item
/// - All standard [`BuiltinObjects`] (`iw`, `i"`, `i(`, `i{`, `ip`, etc.).
#[derive(Clone, Copy, Debug, Default)]
pub struct ShellObjects;

impl TextObjectResolver for ShellObjects {
    fn resolve(
        &self,
        text: &str,
        cursor: usize,
        scope: ObjectScope,
        key: char,
        count: usize,
    ) -> Option<(Span, MotionKind)> {
        const PIPE: DelimSegmentObject = DelimSegmentObject { key: '|', delim: '|', trim_ws: true };
        const PATH: DelimSegmentObject = DelimSegmentObject { key: '/', delim: '/', trim_ws: false };
        const ARG: DelimSegmentObject = DelimSegmentObject { key: ',', delim: ',', trim_ws: true };

        PIPE.resolve(text, cursor, scope, key, count)
            .or_else(|| PATH.resolve(text, cursor, scope, key, count))
            .or_else(|| ARG.resolve(text, cursor, scope, key, count))
            .or_else(|| BuiltinObjects.resolve(text, cursor, scope, key, count))
    }
}

// =============================================================================
// Text-object geometry helpers
// =============================================================================

fn word_object(
    text: &str,
    cursor: usize,
    scope: ObjectScope,
    big_word: bool,
    count: usize,
) -> Option<Span> {
    let cur = clamp_boundary(text, cursor);
    let idx = if cur >= text.len() { prev_char(text, text.len()) } else { cur };
    let cls = classify(char_at(text, idx)?, big_word);

    let mut start = idx;
    while start > 0 {
        let p = prev_char(text, start);
        if char_at(text, p).map(|c| classify(c, big_word)) != Some(cls) {
            break;
        }
        start = p;
    }

    let mut end = next_char(text, idx);
    while end < text.len() && char_at(text, end).map(|c| classify(c, big_word)) == Some(cls) {
        end = next_char(text, end);
    }

    // Inner objects count whitespace runs. Around objects include the separator
    // with a word, even when the cursor starts in the separator.
    let counted = if scope == ObjectScope::Around && cls == CharClass::Whitespace { 0 } else { 1 };
    for _ in counted..count {
        let mut next = end;
        if scope == ObjectScope::Around {
            while char_at(text, next).is_some_and(char::is_whitespace) {
                next = next_char(text, next);
            }
        }
        let Some(first) = char_at(text, next) else { break };
        end = next_char(text, next);
        let next_cls = classify(first, big_word);
        while end < text.len() && char_at(text, end).map(|c| classify(c, big_word)) == Some(next_cls) {
            end = next_char(text, end);
        }
    }

    if scope == ObjectScope::Around && cls != CharClass::Whitespace {
        let mut after = end;
        while after < text.len()
            && matches!(char_at(text, after), Some(' ' | '\t'))
        {
            after = next_char(text, after);
        }
        if after > end {
            end = after;
        } else {
            // No trailing whitespace: include leading whitespace on the same line instead.
            while start > 0 && matches!(char_at(text, prev_char(text, start)), Some(' ' | '\t')) {
                start = prev_char(text, start);
            }
        }
    }

    Some(Span::new(start, end))
}

fn quote_object(text: &str, cursor: usize, scope: ObjectScope, quote: char) -> Option<Span> {
    let lb = line_bounds(text, cursor);
    let cur = clamp_boundary(text, cursor).clamp(lb.start, lb.end);
    let line = text.get(lb.start..lb.end)?;
    let rel_cur = cur.checked_sub(lb.start)?;

    // The first pair ending at or beyond the cursor encloses it or follows it.
    let mut opening: Option<usize> = None;
    let mut escaped = false;
    for (i, ch) in line.char_indices() {
        if escaped {
            escaped = false;
        } else if ch == '\\' && quote != '\'' {
            escaped = true;
        } else if ch == quote {
            if let Some(start) = opening.take() {
                if i >= rel_cur {
                    let end = lb.start.checked_add(i)?;
                    return Some(match scope {
                        ObjectScope::Inner => Span::new(start.checked_add(quote.len_utf8())?, end),
                        ObjectScope::Around => Span::new(start, end.checked_add(quote.len_utf8())?),
                    });
                }
            } else {
                opening = Some(lb.start.checked_add(i)?);
            }
        }
    }
    None
}

fn pair_object(
    text: &str,
    cursor: usize,
    scope: ObjectScope,
    open: char,
    close: char,
    count: usize,
) -> Option<Span> {
    let cur = clamp_boundary(text, cursor);
    let cur_on_open = char_at(text, cur) == Some(open);

    // Search backward for the `count`-th enclosing unmatched `open` delimiter.
    let mut remaining = count;
    let mut depth = 0usize;
    let mut open_pos = None;
    let mut p = cur;

    if cur_on_open {
        open_pos = Some(cur);
        remaining = remaining.checked_sub(1)?;
    }

    while remaining > 0 && p > 0 {
        p = prev_char(text, p);
        if let Some(ch) = char_at(text, p) {
            if ch == close {
                depth = depth.checked_add(1)?;
            } else if ch == open {
                if depth == 0 {
                    open_pos = Some(p);
                    remaining = remaining.checked_sub(1)?;
                } else {
                    depth = depth.checked_sub(1)?;
                }
            }
        }
    }

    // If not inside a pair, look forward on the current line for the next `open` (standard Vim).
    let open_idx = match open_pos {
        Some(idx) if remaining == 0 => idx,
        // A missing outer level must not retarget a counted edit to a sibling.
        Some(_) => return None,
        None if count > 1 => return None,
        None => {
            let lb = line_bounds(text, cur);
            let mut q = cur;
            let mut found = None;
            while q < lb.end {
                if char_at(text, q) == Some(open) {
                    found = Some(q);
                    break;
                }
                q = next_char(text, q);
            }
            found?
        }
    };

    // Match forward from `open_idx` to its balancing `close`.
    let mut fwd_depth = 1usize;
    let mut q = next_char(text, open_idx);
    let mut close_idx = None;
    while q < text.len() {
        if let Some(ch) = char_at(text, q) {
            if ch == open {
                fwd_depth = fwd_depth.checked_add(1)?;
            } else if ch == close {
                fwd_depth = fwd_depth.checked_sub(1)?;
                if fwd_depth == 0 {
                    close_idx = Some(q);
                    break;
                }
            }
        }
        q = next_char(text, q);
    }
    let close_idx = close_idx?;

    match scope {
        ObjectScope::Inner => Some(Span::new(open_idx.checked_add(open.len_utf8())?, close_idx)),
        ObjectScope::Around => Some(Span::new(open_idx, close_idx.checked_add(close.len_utf8())?)),
    }
}

fn paragraph_object(text: &str, cursor: usize, scope: ObjectScope, count: usize) -> Option<Span> {
    let lb = line_bounds(text, cursor);
    let on_blank = text.get(lb.start..lb.end)?.trim().is_empty();

    let mut start = lb.start;
    while start > 0 {
        let prev = line_bounds(text, start - 1);
        let prev_blank = text.get(prev.start..prev.end)?.trim().is_empty();
        if prev_blank != on_blank {
            break;
        }
        start = prev.start;
    }

    let mut end = lb.end;
    let mut cur_blank = on_blank;
    let mut groups = 0usize;
    while end < text.len() {
        let next = line_bounds(text, end + 1);
        let nb = text.get(next.start..next.end)?.trim().is_empty();
        if nb != cur_blank {
            groups = groups.checked_add(1)?;
            let target_groups = match scope {
                ObjectScope::Inner => count,
                ObjectScope::Around => count.saturating_mul(2),
            };
            if groups >= target_groups {
                break;
            }
            cur_blank = nb;
        }
        end = next.end;
    }
    if end < text.len() && text.as_bytes().get(end) == Some(&b'\n') {
        end += 1;
    }
    Some(Span::new(start, end))
}

fn sentence_object(text: &str, cursor: usize, scope: ObjectScope, count: usize) -> Option<Span> {
    let cur = clamp_normal_cursor(text, cursor);
    let mut start = cur;
    while start > 0 {
        let p = prev_char(text, start);
        if matches!(char_at(text, p), Some('.' | '!' | '?' | '\n')) {
            break;
        }
        start = p;
    }
    while start < text.len() && matches!(char_at(text, start), Some(' ' | '\t')) {
        start = next_char(text, start);
    }

    let mut end = cur.max(start);
    let mut remaining = count;
    while let Some(ch) = char_at(text, end) {
        if ch == '\n' {
            break;
        }
        end = next_char(text, end);
        if matches!(ch, '.' | '!' | '?') {
            remaining = remaining.checked_sub(1)?;
            if remaining == 0 {
                break;
            }
        }
    }
    if scope == ObjectScope::Around {
        while end < text.len() && matches!(char_at(text, end), Some(' ' | '\t')) {
            end = next_char(text, end);
        }
    }
    Some(Span::new(start, end))
}

fn line_object(text: &str, cursor: usize, scope: ObjectScope) -> Option<(Span, MotionKind)> {
    let lb = line_bounds(text, cursor);
    match scope {
        ObjectScope::Inner => {
            let mut s = lb.start;
            let mut e = lb.end;
            while s < e && matches!(char_at(text, s), Some(' ' | '\t')) {
                s = next_char(text, s);
            }
            while e > s && matches!(char_at(text, prev_char(text, e)), Some(' ' | '\t')) {
                e = prev_char(text, e);
            }
            Some((Span::new(s, e), MotionKind::Charwise))
        }
        ObjectScope::Around => {
            let end = if lb.end < text.len() && text.as_bytes().get(lb.end) == Some(&b'\n') {
                lb.end + 1
            } else {
                lb.end
            };
            Some((Span::new(lb.start, end), MotionKind::Linewise))
        }
    }
}

fn segment_around_delim(
    text: &str,
    lb: Span,
    cur: usize,
    delim: char,
    scope: ObjectScope,
    trim_ws: bool,
) -> Option<Span> {
    let line = text.get(lb.start..lb.end)?;
    let rel_cur = cur.saturating_sub(lb.start);
    let d_len = delim.len_utf8();

    // Retain only the two surrounding unquoted delimiters, even on very long lines.
    let mut left_delim = None;
    let mut right_delim = None;
    let mut in_quote: Option<char> = None;
    let mut escaped = false;
    for (i, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if let Some(q) = in_quote {
            if ch == '\\' && q == '"' {
                escaped = true;
            } else if ch == q {
                in_quote = None;
            }
            continue;
        }
        if matches!(ch, '"' | '\'' | '`') {
            in_quote = Some(ch);
            continue;
        }
        if ch == delim {
            let after = i.checked_add(d_len)?;
            if after <= rel_cur {
                left_delim = Some((i, after));
            } else {
                right_delim = Some(i);
                break;
            }
        }
    }
    if left_delim.is_none() && right_delim.is_none() {
        return None;
    }
    let seg_s = left_delim.map_or(0, |(_, after)| after);
    let seg_e = right_delim.unwrap_or(line.len());

    match scope {
        ObjectScope::Inner => {
            let mut s = lb.start.checked_add(seg_s)?;
            let mut e = lb.start.checked_add(seg_e)?;
            if trim_ws {
                while s < e && matches!(char_at(text, s), Some(' ' | '\t')) {
                    s = next_char(text, s);
                }
                while e > s && matches!(char_at(text, prev_char(text, e)), Some(' ' | '\t')) {
                    e = prev_char(text, e);
                }
            }
            Some(Span::new(s, e))
        }
        ObjectScope::Around => {
            // Include the following delimiter (and its trailing space if `trim_ws`), or the
            // preceding delimiter when on the last segment.
            let (s, e) = if let Some(rd) = right_delim {
                let mut start = lb.start.checked_add(seg_s)?;
                if trim_ws && left_delim.is_some() {
                    while start < lb.start.checked_add(rd)?
                        && matches!(char_at(text, start), Some(' ' | '\t'))
                    {
                        start = next_char(text, start);
                    }
                }
                let mut end = lb.start.checked_add(rd)?.checked_add(d_len)?;
                if trim_ws {
                    while end < lb.end && matches!(char_at(text, end), Some(' ' | '\t')) {
                        end = next_char(text, end);
                    }
                }
                (start, end)
            } else if let Some((ld, _)) = left_delim {
                let mut start = lb.start.checked_add(ld)?;
                if trim_ws {
                    while start > lb.start
                        && matches!(char_at(text, prev_char(text, start)), Some(' ' | '\t'))
                    {
                        start = prev_char(text, start);
                    }
                }
                (start, lb.start.checked_add(seg_e)?)
            } else {
                (lb.start.checked_add(seg_s)?, lb.start.checked_add(seg_e)?)
            };
            Some(Span::new(s, e))
        }
    }
}
