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
pub struct Glob<'g>(PathPattern<'g>);

impl<'g> Glob<'g> {
    pub fn new(text: &'g str) -> Result<Glob<'g>, GlobError> {
        let pattern = PathPattern::new(text).map_err(GlobError::Pattern)?;
        if RelPath::new(text, u32::MAX).is_err() {
            return Err(GlobError::NotRelative);
        }
        if text.split('/').any(|segment| segment != "**" && segment.contains("**")) {
            return Err(GlobError::MixedDoubleStar);
        }
        Ok(Glob(pattern))
    }

    pub fn as_str(self) -> &'g str {
        self.0.as_str()
    }

    /// Whether the file `path` matches.
    pub fn matches(self, path: RelPath<'_>) -> bool {
        self.0.matches(path.as_str())
    }

    /// Whether some file beneath the directory `dir` could match: what a listing of `dir` may
    /// show (a directory the pattern cannot reach is not listed).
    pub fn reaches(self, dir: RelPath<'_>) -> bool {
        self.0.reaches(dir.as_str())
    }
}
