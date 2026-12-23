//! Path patterns, the dialect of gitignore and of a package's declared files: matched by
//! segments, so no wildcard ever matches a `/`. The one matcher of it (`compiler/tools/dev/homes.txt`):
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
use core::str::CharIndices;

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
        let mut chars = text.char_indices();
        while let Some((at, ch)) = chars.next() {
            match ch {
                '\\' => match chars.next() {
                    None => return Err(PathPatternError::TrailingEscape { at }),
                    Some((at, '/')) => return Err(PathPatternError::SlashInToken { at }),
                    Some(_) => {}
                },
                '[' => {
                    class(&mut chars, at, None)?;
                }
                _ => {}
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
        // Save both tails so a failed match can give the last ** one more segment.
        let mut back = None;
        while let Some(names) = s {
            if let Some(rest) = p {
                let (segment, after) = segment_at(rest);
                if segment == "**" {
                    if after.is_none() {
                        return true;
                    }
                    back = Some((after, names));
                    p = after;
                    continue;
                }
                let (name, next) = segment_at(names);
                if segment_matches(segment, name) {
                    p = after;
                    s = next;
                    continue;
                }
            }
            let Some((after, from)) = back else { return false };
            s = segment_at(from).1;
            back = s.map(|next| (after, next));
            p = after;
        }
        // Only a peeled suffix lets the final globstar match zero segments.
        while let Some(rest) = p {
            let (segment, after) = segment_at(rest);
            if segment != "**" || (!suffix && after.is_none()) {
                return false;
            }
            p = after;
        }
        true
    }

    /// Whether some file beneath the directory `dir` could match: what a listing of `dir` may
    /// show (a directory the pattern cannot reach is not listed).
    pub fn reaches(self, dir: &str) -> bool {
        let (mut p, mut s) = (start(self.text), start(dir));
        while let Some(names) = s {
            let Some(rest) = p else { return false };
            let (segment, after) = segment_at(rest);
            if segment == "**" {
                return true;
            }
            let (name, next) = segment_at(names);
            if !segment_matches(segment, name) {
                return false;
            }
            p = after;
            s = next;
        }
        p.is_some()
    }
}

// Empty input has no segments. After a slash an empty tail is one segment.
fn start(text: &str) -> Option<&str> {
    (!text.is_empty()).then_some(text)
}

fn segment_at(text: &str) -> (&str, Option<&str>) {
    match text.split_once('/') {
        Some((segment, rest)) => (segment, Some(rest)),
        None => (text, None),
    }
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
    let (mut pat, mut input) = (pattern.char_indices(), text.chars());
    let mut back = None;
    while !input.as_str().is_empty() {
        let token = pat.next();
        if matches!(token, Some((_, '*'))) {
            back = Some((pat.clone(), input.clone()));
            continue;
        }
        let Some(ch) = input.next() else { return false };
        let matched = match token {
            Some((_, '?')) => true,
            Some((at, '[')) => {
                let Ok(inside) = class(&mut pat, at, Some(ch)) else { return false };
                inside
            }
            Some((_, '\\')) => pat.next().is_some_and(|(_, literal)| literal == ch),
            Some((_, literal)) => literal == ch,
            None => false,
        };
        if !matched {
            let Some((after, mut from)) = back else { return false };
            if from.next().is_none() {
                return false;
            }
            pat = after;
            input = from;
            back = Some((pat.clone(), input.clone()));
        }
    }
    pat.all(|(_, c)| c == '*')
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

fn class_char(chars: &mut CharIndices<'_>, open: usize) -> Result<char, PathPatternError> {
    let unclosed = PathPatternError::UnclosedClass { at: open };
    let mut next = chars.next().ok_or(unclosed)?;
    if next.1 == '\\' {
        next = chars.next().ok_or(unclosed)?;
    }
    match next {
        (at, '/') => Err(PathPatternError::SlashInToken { at }),
        (_, ch) => Ok(ch),
    }
}

fn class_item(chars: &mut CharIndices<'_>, open: usize) -> Result<Item, PathPatternError> {
    if let Some(body) = chars.as_str().strip_prefix("[:") {
        let unclosed = PathPatternError::UnclosedClass { at: open };
        let (name, tail) = body.split_once(":]").ok_or(unclosed)?;
        let Some((_, holds)) = NAMED.iter().find(|(known, _)| *known == name) else {
            return Err(PathPatternError::UnknownClass { at: chars.offset() });
        };
        while chars.as_str().len() > tail.len() {
            chars.next().ok_or(unclosed)?;
        }
        return Ok(Item::Named(*holds));
    }
    let low = class_char(chars, open)?;
    let Some(high) = chars.as_str().strip_prefix('-') else { return Ok(Item::One(low)) };
    if high.is_empty() || high.starts_with(']') {
        return Ok(Item::One(low));
    }
    // Leave even unknown names for the named-class check. Stop at the next bracket.
    if let Some(rest) = high.strip_prefix("[:") {
        if rest.split_inclusive(['[', ']']).next().is_some_and(|part| part.ends_with(":]")) {
            return Ok(Item::One(low));
        }
    }
    chars.next().ok_or(PathPatternError::UnclosedClass { at: open })?;
    Ok(Item::Range(low, class_char(chars, open)?))
}

/// Consume a class after its opening bracket, validating and optionally matching it.
fn class(chars: &mut CharIndices<'_>, open: usize, ch: Option<char>) -> Result<bool, PathPatternError> {
    let negated = chars.as_str().starts_with(['!', '^']);
    if negated {
        chars.next().ok_or(PathPatternError::UnclosedClass { at: open })?;
    }
    let mut inside = false;
    loop {
        // The first `]` is a literal.
        let item = class_item(chars, open)?;
        if let Some(ch) = ch {
            inside |= match item {
                Item::One(one) => one == ch,
                Item::Range(low, high) => (low..=high).contains(&ch),
                Item::Named(holds) => holds(ch),
            };
        }
        if chars.as_str().starts_with(']') {
            chars.next().ok_or(PathPatternError::UnclosedClass { at: open })?;
            return Ok(inside != negated);
        }
    }
}

#[cfg(test)]
mod tests;
