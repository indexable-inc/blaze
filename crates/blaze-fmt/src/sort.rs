// Follows `src/tools/rustfmt/src/sort.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use crate::iter::{EitherOrBoth, IterExt};

/// Iterator which breaks an identifier into various [VersionChunk]s.
struct VersionChunkIter<'a> {
    ident: &'a str,
}

impl<'a> VersionChunkIter<'a> {
    pub(crate) fn new(ident: &'a str) -> Self {
        Self { ident }
    }
}

impl<'a> Iterator for VersionChunkIter<'a> {
    type Item = VersionChunk<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        if let Some(rest) = self.ident.strip_prefix('_') {
            self.ident = rest;
            return Some(VersionChunk::Underscore);
        }

        let numeric = self.ident.chars().next()?.is_ascii_digit();
        let end = self
            .ident
            .find(|c: char| c == '_' || c.is_ascii_digit() != numeric)
            .unwrap_or(self.ident.len());
        let (source, rest) = self.ident.split_at_checked(end)?;
        self.ident = rest;
        if !numeric {
            return Some(VersionChunk::Str(source));
        }

        // Compare arbitrarily long digit runs without parsing them into an integer.
        let value = source.trim_start_matches('0');
        Some(VersionChunk::Number {
            value,
            zeros: source.len() - value.len(),
            source,
        })
    }
}

/// Represents a chunk in the version-sort algorithm
#[derive(Debug, PartialEq, Eq)]
enum VersionChunk<'a> {
    /// A single `_` in an identifier. Underscores are sorted before all other characters.
    Underscore,
    /// A &str chunk in the version sort.
    Str(&'a str),
    /// A numeric chunk in the version sort. Keeps track of the numeric value and leading zeros.
    Number {
        value: &'a str,
        zeros: usize,
        source: &'a str,
    },
}

/// Determine which side of the version-sort comparison had more leading zeros.
#[derive(Debug, PartialEq, Eq)]
enum MoreLeadingZeros {
    Left,
    Right,
    Equal,
}

/// Compare two identifiers based on the version sorting algorithm described in [the style guide]
///
/// [the style guide]: https://doc.rust-lang.org/nightly/style-guide/#sorting
pub(crate) fn version_sort(a: &str, b: &str) -> core::cmp::Ordering {
    let iter_a = VersionChunkIter::new(a);
    let iter_b = VersionChunkIter::new(b);
    let mut more_leading_zeros = MoreLeadingZeros::Equal;

    for either_or_both in iter_a.zip_longest(iter_b) {
        match either_or_both {
            EitherOrBoth::Left(_) => return core::cmp::Ordering::Greater,
            EitherOrBoth::Right(_) => return core::cmp::Ordering::Less,
            EitherOrBoth::Both(a, b) => match (a, b) {
                (VersionChunk::Underscore, VersionChunk::Underscore) => {
                    continue;
                }
                (VersionChunk::Underscore, _) => return core::cmp::Ordering::Less,
                (_, VersionChunk::Underscore) => return core::cmp::Ordering::Greater,
                (VersionChunk::Str(ca), VersionChunk::Str(cb))
                | (VersionChunk::Str(ca), VersionChunk::Number { source: cb, .. })
                | (VersionChunk::Number { source: ca, .. }, VersionChunk::Str(cb)) => {
                    match ca.cmp(&cb) {
                        core::cmp::Ordering::Equal => {
                            continue;
                        }
                        order @ (core::cmp::Ordering::Less | core::cmp::Ordering::Greater) => return order,
                    }
                }
                (
                    VersionChunk::Number {
                        value: va,
                        zeros: lza,
                        ..
                    },
                    VersionChunk::Number {
                        value: vb,
                        zeros: lzb,
                        ..
                    },
                ) => match va.len().cmp(&vb.len()).then_with(|| va.cmp(vb)) {
                    core::cmp::Ordering::Equal => {
                        if lza == lzb {
                            continue;
                        }

                        if more_leading_zeros == MoreLeadingZeros::Equal && lza > lzb {
                            more_leading_zeros = MoreLeadingZeros::Left;
                        } else if more_leading_zeros == MoreLeadingZeros::Equal && lza < lzb {
                            more_leading_zeros = MoreLeadingZeros::Right;
                        }
                        continue;
                    }
                    order @ (core::cmp::Ordering::Less | core::cmp::Ordering::Greater) => return order,
                },
            },
        }
    }

    match more_leading_zeros {
        MoreLeadingZeros::Equal => core::cmp::Ordering::Equal,
        MoreLeadingZeros::Left => core::cmp::Ordering::Less,
        MoreLeadingZeros::Right => core::cmp::Ordering::Greater,
    }
}
