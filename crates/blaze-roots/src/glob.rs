//! [`Glob`]: a package's declared file pattern, matched against a [`RelPath`] by segments.
//!
//! The language is [`blaze_glob::path::PathPattern`]'s, the one home of path patterns: a
//! segment `**` matches any number of whole segments (none included), except a trailing one,
//! which matches one at least (`src/**` is what is inside `src`, as gitignore and cargo's
//! `include` read it); in any other segment `*` matches any run of characters, `?` one
//! character and `[...]` one of a class, never a `/`; `\x` is `x`. A pattern is in the canonical
//! form of a [`RelPath`] (no leading `/`, no empty, `.` or `..` segment), so it cannot reach
//! outside its root either, and `**` mixed into a segment (`a**`) is refused here as ambiguous.

#![blaze::sans_io]

use blaze_glob::path::{PathPattern, PathPatternError};

use crate::path::RelPath;

/// Why text is not a [`Glob`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GlobError {
    /// Not in a [`RelPath`]'s canonical form (a leading `/`, an empty, `.` or `..` segment).
    NotRelative,
    /// `**` inside a segment with other characters (`a**`): ambiguous, refused.
    MixedDoubleStar,
    /// No path pattern: empty, an unclosed class, an unknown class name, a `\` at the end, or a
    /// `/` inside a class or after a `\`.
    Pattern(PathPatternError),
}

/// A checked pattern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Glob<'g>(PathPattern<'g>, MatchKind);

/// Avoid retrying an anchored literal suffix at each character or directory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MatchKind {
    Literal,
    NameSuffix,
    PathSuffix,
    General,
}

/// Only adjacent wildcard tokens are ambiguous. The shared parser has already
/// checked every escape and class, so skip those tokens without interpreting them.
fn mixed_double_star(segment: &str) -> bool {
    if segment == "**" || !segment.contains("**") {
        return false;
    }
    let mut chars = segment.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '*' if chars.as_str().starts_with('*') => return true,
            '\\' => {
                chars.next();
            }
            '[' => {
                if chars.as_str().starts_with(['!', '^']) {
                    chars.next();
                }
                let mut first = true;
                while let Some(item) = chars.next() {
                    if item == ']' && !first {
                        break;
                    }
                    first = false;
                    if item == '[' && chars.as_str().starts_with(':') {
                        // A validated POSIX class ends at its own ":]".
                        chars.by_ref().any(|c| c == ']');
                    } else {
                        if item == '\\' {
                            chars.next();
                        }
                        if let Some(high) = chars.as_str().strip_prefix('-') {
                            // As in blaze_glob's class_item, a POSIX name cannot be
                            // a range endpoint. Leave the dash and name as separate items.
                            let named = high.strip_prefix("[:").map_or(false, |rest| {
                                rest.split_inclusive(['[', ']']).next().map_or(false, |part| part.ends_with(":]"))
                            });
                            if !high.starts_with(']') && !named {
                                chars.next();
                                if chars.next() == Some('\\') {
                                    chars.next();
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    false
}

impl<'g> Glob<'g> {
    pub fn new(text: &'g str) -> Result<Glob<'g>, GlobError> {
        let pattern = PathPattern::new(text).map_err(GlobError::Pattern)?;
        if RelPath::new(text, u32::MAX).is_err() {
            return Err(GlobError::NotRelative);
        }
        if text.split('/').any(mixed_double_star) {
            return Err(GlobError::MixedDoubleStar);
        }
        let literal = |tail: &str| !tail.bytes().any(|b| matches!(b, b'*' | b'?' | b'[' | b'\\'));
        let kind = if pattern.is_literal() {
            MatchKind::Literal
        } else if text.strip_prefix("**/").map_or(false, literal) {
            MatchKind::PathSuffix
        } else if text.strip_prefix('*').map_or(false, literal) {
            MatchKind::NameSuffix
        } else {
            MatchKind::General
        };
        Ok(Glob(pattern, kind))
    }

    pub fn as_str(self) -> &'g str {
        self.0.as_str()
    }

    /// Whether the file `path` matches.
    pub fn matches(self, path: RelPath<'_>) -> bool {
        let name = path.as_str();
        match self.1 {
            MatchKind::Literal => name == self.as_str(),
            MatchKind::PathSuffix => self.as_str().strip_prefix("**/")
                .and_then(|tail| name.strip_suffix(tail))
                .map_or(false, |head| head.is_empty() || head.ends_with('/')),
            MatchKind::NameSuffix => !name.is_empty() && self.as_str().strip_prefix('*')
                .and_then(|tail| name.strip_suffix(tail))
                .map_or(false, |head| !head.contains('/')),
            MatchKind::General => self.0.matches(name),
        }
    }

    /// Whether some file beneath the directory `dir` could match: what a listing of `dir` may
    /// show (a directory the pattern cannot reach is not listed).
    pub fn reaches(self, dir: RelPath<'_>) -> bool {
        self.0.reaches(dir.as_str())
    }
}
