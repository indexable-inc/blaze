//! Path patterns, the dialect of gitignore and of a package's declared files: matched by
//! segments, so no wildcard ever matches a `/`. The one matcher of it (`tools/homes.txt`):
//! blaze-roots' `Glob` calls it. git's ignore rules match bytes, not characters, so blaze-git's
//! `ignore`, blaze-build-script's `git_ignore` and astlog's walk keep their matchers until this
//! module has a bytewise form.
//!
//! In a pattern:
//!
//! - a segment `**` matches any number of whole segments, none included (`a/**/b` matches
//!   `a/b` and `a/x/y/b`), except a last one, which matches one at least: `src/**` is what is
//!   inside `src`, not `src` (gitignore's and cargo `include`'s reading). A `**` inside a
//!   segment with other characters is a `*` (git's reading; blaze-roots refuses it before);
//! - in a segment, `*` matches any run of characters and `?` one character;
//! - `[...]` one character in the class, `[!...]` or `[^...]` one out of it: single characters,
//!   ranges `a-z`, POSIX names `[:alpha:]` (ASCII, as git's), a `]` first is itself, `\x` is `x`;
//! - `\x` outside a class is the character `x`; every other character matches itself.
//!
//! What a pattern can not be is refused when it is made ([`PathPattern::new`]), so a match
//! never meets a malformed one: an unclosed class, an unknown class name, a `\` at the end, or a
//! `/` inside a class or after a `\` (a token never matches a `/`, so such a pattern is a
//! mistake, not a way to match one).
//!
//! Matching is iterative with one point to go back to at each level (the last `**` among
//! segments, the last `*` in a segment), which is complete for a language whose only
//! multi-segment token is `**` and whose other tokens are one character each: linear in the
//! path for a pattern without wildcards, `O(pattern * path)` at worst, no recursion, nothing
//! allocated, no limit on depth. A pattern and a path are `&str`, split into segments at `/`;
//! both are relative and canonical (no leading `/`, no empty segment): blaze-roots' `RelPath`
//! and git's stripped rule are.

#![blaze::sans_io]

use core::fmt;

/// Why text is not a [`PathPattern`]; `at` is the byte offset of the token at fault.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathPatternError {
    /// No text: a pattern that matches nothing is left out, not written.
    Empty,
    /// A `[` with no `]` after it.
    UnclosedClass { at: usize },
    /// A `[:name:]` that is not one of POSIX's twelve.
    UnknownClass { at: usize },
    /// A `\` with nothing after it.
    TrailingEscape { at: usize },
    /// A `/` inside a class or after a `\`: no token matches a `/`.
    SlashInToken { at: usize },
}

impl fmt::Display for PathPatternError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PathPatternError::Empty => f.write_str("an empty path pattern"),
            PathPatternError::UnclosedClass { at } => write!(f, "the `[` at byte {at} has no `]`"),
            PathPatternError::UnknownClass { at } => {
                write!(f, "the class name at byte {at} is not one of POSIX's (`[:alpha:]`, ...)")
            }
            PathPatternError::TrailingEscape { at } => write!(f, "the `\\` at byte {at} escapes nothing"),
            PathPatternError::SlashInToken { at } => {
                write!(f, "the `/` at byte {at} is inside a class or escaped: no token matches a `/`")
            }
        }
    }
}

impl core::error::Error for PathPatternError {}

/// A checked path pattern over borrowed text. `Copy`: it is the text, checked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PathPattern<'p> {
    text: &'p str,
}

impl<'p> PathPattern<'p> {
    /// `text` as a pattern, refused by [`PathPatternError`] when it can not be one.
    pub fn new(text: &'p str) -> Result<PathPattern<'p>, PathPatternError> {
        if text.is_empty() {
            return Err(PathPatternError::Empty);
        }
        let bytes = text.as_bytes();
        let mut at = 0;
        while let Some(&byte) = bytes.get(at) {
            match byte {
                b'\\' => match bytes.get(at + 1) {
                    None => return Err(PathPatternError::TrailingEscape { at }),
                    Some(b'/') => return Err(PathPatternError::SlashInToken { at: at + 1 }),
                    Some(&first) => at += 1 + char_len(first),
                },
                b'[' => at = class_end(text, at)?,
                _ => at += 1,
            }
        }
        Ok(PathPattern { text })
    }

    pub fn as_str(self) -> &'p str {
        self.text
    }

    /// Whether the pattern has no wildcard, class or escape: it matches only its own text, which
    /// a caller may compare directly.
    pub fn is_literal(self) -> bool {
        !self.text.bytes().any(|byte| matches!(byte, b'*' | b'?' | b'[' | b'\\'))
    }

    /// Whether the file `path` matches.
    pub fn matches(self, path: &str) -> bool {
        let (mut pattern, mut path) = (self.text, path);
        // Every segment after the last globstar has one fixed position.
        // Consume it once instead of retrying a long suffix at every depth.
        let mut suffix = false;
        if !pattern.starts_with('/') && !path.starts_with('/') {
            while let Some((prefix, segment)) = pattern.rsplit_once('/') {
                if segment == "**" {
                    break;
                }
                let (parent, name) = path.rsplit_once('/').unwrap_or(("", path));
                if path.is_empty() || !segment_matches(segment, name) {
                    return false;
                }
                pattern = prefix;
                path = parent;
                suffix = true;
            }
        }
        let (mut p, mut s) = (start(pattern), start(path));
        // The last `**` seen: the pattern position after it and the path position it next
        // tries to swallow one more segment from.
        let mut back: Option<(usize, usize)> = None;
        while !done(path, s) {
            if !done(pattern, p) {
                let Some((segment, after)) = segment_at(pattern, p) else { return false };
                if segment == "**" {
                    if done(pattern, after) {
                        // A last `**` matches what is inside: at least the segment left here.
                        return true;
                    }
                    back = Some((after, s));
                    p = after;
                    continue;
                }
                let Some((name, next)) = segment_at(path, s) else { return false };
                if segment_matches(segment, name) {
                    p = after;
                    s = next;
                    continue;
                }
            }
            let Some((after, from)) = back else {
                return false;
            };
            let Some((_, next)) = segment_at(path, from) else { return false };
            back = Some((after, next));
            p = after;
            s = next;
        }
        // A globstar before the peeled suffix can still match zero segments.
        // A globstar at the end of the original pattern requires one.
        while !done(pattern, p) {
            let Some((segment, after)) = segment_at(pattern, p) else { return false };
            if segment != "**" || (!suffix && done(pattern, after)) {
                return false;
            }
            p = after;
        }
        true
    }

    /// Whether some file beneath the directory `dir` could match: what a listing of `dir` may
    /// show (a directory the pattern cannot reach is not listed).
    pub fn reaches(self, dir: &str) -> bool {
        let (pattern, mut p, mut s) = (self.text, start(self.text), start(dir));
        while !done(dir, s) {
            if done(pattern, p) {
                return false;
            }
            let Some((segment, after)) = segment_at(pattern, p) else { return false };
            if segment == "**" {
                return true;
            }
            let Some((name, next)) = segment_at(dir, s) else { return false };
            if !segment_matches(segment, name) {
                return false;
            }
            p = after;
            s = next;
        }
        // Every segment of `dir` matched one of the pattern's: a file beneath it must still match
        // the rest, which needs the pattern to go on past `dir`.
        !done(pattern, p)
    }
}

/// A text's first segment position: none for the empty text.
#[inline]
fn start(text: &str) -> usize {
    if text.is_empty() { 1 } else { 0 }
}

/// Whether the position is past the text's last segment.
#[inline]
fn done(text: &str, at: usize) -> bool {
    at > text.len()
}

/// The segment at `at` and the position of the one after it (past the text after the last).
#[inline]
fn segment_at(text: &str, at: usize) -> Option<(&str, usize)> {
    let rest = text.get(at..)?;
    match rest.split_once('/') {
        Some((segment, _)) => Some((segment, at + segment.len() + 1)),
        None => Some((rest, text.len() + 1)),
    }
}

/// The length of the UTF-8 character whose first byte is `first` (both texts are `&str`).
#[inline]
fn char_len(first: u8) -> usize {
    match first {
        0x00..=0x7f => 1,
        0xc0..=0xdf => 2,
        0xe0..=0xef => 3,
        _ => 4,
    }
}

/// The character at byte `at` of `text` (a character boundary) and its length.
#[inline]
fn char_at(text: &str, at: usize) -> Option<(char, usize)> {
    let ch = text.get(at..)?.chars().next()?;
    Some((ch, ch.len_utf8()))
}

/// An ordinary star separates literal runs. Matching each interior run
/// at its earliest position leaves the most room for subsequent runs.
pub(super) fn literal_runs(pattern: &str, text: &str) -> bool {
    let Some((head, tail)) = pattern.split_once('*') else {
        return pattern == text;
    };
    let Some(text) = text.strip_prefix(head) else { return false };
    let mut runs = tail.rsplit('*');
    let Some(suffix) = runs.next() else { return false };
    let Some(mut remaining) = text.strip_suffix(suffix) else { return false };
    for run in runs.rev() {
        if !run.is_empty() {
            let Some((_, rest)) = remaining.split_once(run) else { return false };
            remaining = rest;
        }
    }
    true
}

/// One segment against one pattern segment, `*` with one point to go back to.
fn segment_matches(pattern: &str, text: &str) -> bool {
    if !pattern.contains(['?', '[', '\\']) {
        return literal_runs(pattern, text);
    }
    let pat = pattern.as_bytes();
    let (mut p, mut t) = (0, 0);
    let mut back: Option<(usize, usize)> = None;
    while t < text.len() {
        let Some((ch, len)) = char_at(text, t) else { return false };
        if let Some(&byte) = pat.get(p) {
            match byte {
                b'*' => {
                    while pat.get(p) == Some(&b'*') {
                        p += 1;
                    }
                    back = Some((p, t));
                    continue;
                }
                b'?' => {
                    p += 1;
                    t += len;
                    continue;
                }
                b'[' => {
                    let Ok((inside, after)) = class_matches(pattern, p, ch) else { return false };
                    if inside {
                        p = after;
                        t += len;
                        continue;
                    }
                }
                b'\\' => {
                    let Some((literal, width)) = char_at(pattern, p + 1) else { return false };
                    if literal == ch {
                        p += 1 + width;
                        t += len;
                        continue;
                    }
                }
                _ => {
                    let Some((literal, width)) = char_at(pattern, p) else { return false };
                    if literal == ch {
                        p += width;
                        t += len;
                        continue;
                    }
                }
            }
        }
        let Some((after, from)) = back else {
            return false;
        };
        let Some((_, width)) = char_at(text, from) else { return false };
        let next = from + width;
        back = Some((after, next));
        p = after;
        t = next;
    }
    pat.get(p..).is_some_and(|tail| tail.iter().all(|byte| *byte == b'*'))
}

/// POSIX's class names, with what each holds (ASCII, as git's wildmatch).
const NAMED: [(&str, fn(char) -> bool); 12] = [
    ("alnum", |c| c.is_ascii_alphanumeric()),
    ("alpha", |c| c.is_ascii_alphabetic()),
    ("blank", |c| c == ' ' || c == '\t'),
    ("cntrl", |c| c.is_ascii_control()),
    ("digit", |c| c.is_ascii_digit()),
    ("graph", |c| c.is_ascii_graphic()),
    ("lower", |c| c.is_ascii_lowercase()),
    ("print", |c| c.is_ascii_graphic() || c == ' '),
    ("punct", |c| c.is_ascii_punctuation()),
    ("space", |c| c.is_ascii_whitespace() || c == '\u{0b}'),
    ("upper", |c| c.is_ascii_uppercase()),
    ("xdigit", |c| c.is_ascii_hexdigit()),
];

/// One item of a class: a character, a range, or a POSIX name.
enum Item {
    One(char),
    Range(char, char),
    Named(fn(char) -> bool),
}

/// The item at `at` inside a class opened at `open`, and the position after it; `Ok(None)` at
/// the class's `]`. Every refusal of [`PathPattern::new`] inside a class is made here, so the
/// check and the match read a class the same way.
fn class_item(text: &str, open: usize, first: bool, at: usize) -> Result<Option<(Item, usize)>, PathPatternError> {
    let bytes = text.as_bytes();
    let one = |at: usize| -> Result<(char, usize), PathPatternError> {
        match bytes.get(at) {
            None => Err(PathPatternError::UnclosedClass { at: open }),
            Some(b'/') => Err(PathPatternError::SlashInToken { at }),
            Some(b'\\') => match bytes.get(at + 1) {
                None => Err(PathPatternError::UnclosedClass { at: open }),
                Some(b'/') => Err(PathPatternError::SlashInToken { at: at + 1 }),
                Some(_) => {
                    let (ch, len) = char_at(text, at + 1).ok_or(PathPatternError::UnclosedClass { at: open })?;
                    Ok((ch, at + 1 + len))
                }
            },
            Some(_) => {
                let (ch, len) = char_at(text, at).ok_or(PathPatternError::UnclosedClass { at: open })?;
                Ok((ch, at + len))
            }
        }
    };
    match bytes.get(at) {
        None => return Err(PathPatternError::UnclosedClass { at: open }),
        Some(b']') if !first => return Ok(None),
        Some(b'[') if bytes.get(at + 1) == Some(&b':') => {
            let name_at = at + 2;
            let Some((name, _)) = text.get(name_at..).and_then(|rest| rest.split_once(":]")) else {
                return Err(PathPatternError::UnclosedClass { at: open });
            };
            return match NAMED.iter().find(|(known, _)| *known == name) {
                Some((_, holds)) => Ok(Some((Item::Named(*holds), name_at + name.len() + 2))),
                None => Err(PathPatternError::UnknownClass { at }),
            };
        }
        Some(_) => {}
    }
    let (low, after) = one(at)?;
    if bytes.get(after) == Some(&b'-') && !matches!(bytes.get(after + 1), Some(b']') | None) {
        // Leave even unknown names for the named-class check. Stopping at the next
        // bracket keeps the total lookahead linear.
        if let Some(rest) = text.get(after + 1..).and_then(|tail| tail.strip_prefix("[:")) {
            if rest.split_inclusive(['[', ']']).next().is_some_and(|part| part.ends_with(":]")) {
                return Ok(Some((Item::One(low), after)));
            }
        }
        let (high, end) = one(after + 1)?;
        return Ok(Some((Item::Range(low, high), end)));
    }
    Ok(Some((Item::One(low), after)))
}

/// The position after the class opened at `open`, or why it is no class.
fn class_end(text: &str, open: usize) -> Result<usize, PathPatternError> {
    let mut at = open + 1;
    if matches!(text.as_bytes().get(at), Some(b'!' | b'^')) {
        at += 1;
    }
    let mut first = true;
    while let Some((_, after)) = class_item(text, open, first, at)? {
        first = false;
        at = after;
    }
    Ok(at + 1)
}

/// Whether `ch` is in the class opened at `open` (checked by [`PathPattern::new`]), and the
/// position after the class.
fn class_matches(text: &str, open: usize, ch: char) -> Result<(bool, usize), PathPatternError> {
    let mut at = open + 1;
    let negated = matches!(text.as_bytes().get(at), Some(b'!' | b'^'));
    if negated {
        at += 1;
    }
    let (mut inside, mut first) = (false, true);
    while let Some((item, after)) = class_item(text, open, first, at)? {
        inside |= match item {
            Item::One(one) => one == ch,
            Item::Range(low, high) => (low..=high).contains(&ch),
            Item::Named(holds) => holds(ch),
        };
        first = false;
        at = after;
    }
    Ok((inside != negated, at + 1))
}

#[cfg(test)]
mod tests;
