//! [`Ident`]: a version's pre-release or build metadata as written, up to [`INLINE`] bytes in
//! place and longer in the caller's allocator; [`Prerelease`] and [`BuildMetadata`] order it as
//! SemVer and the `semver` crate do.

use core::{
    alloc::Allocator,
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
};

use blaze_own::{
    FixedString, String,
    planted::{NoPlant, Planted},
};

use crate::SemverPlant;

/// The most bytes an identifier keeps in place. Cargo's pre-releases and build metadata are
/// almost all shorter (`alpha.1`, `rc.2`, `20260101`), so a version allocates only past this.
pub const INLINE: usize = 23;

/// Dotted identifiers as written, validated by the parse that made them; empty means none.
pub struct Ident<A: Allocator> {
    repr: Repr<A>,
}

enum Repr<A: Allocator> {
    Inline(FixedString<INLINE>),
    Heap(String<A>),
}

impl<A: Allocator> Ident<A> {
    /// No identifiers; allocates nothing.
    pub const EMPTY: Ident<A> = Ident { repr: Repr::Inline(FixedString::new()) };

    /// `text`, already validated: in place when it fits, else copied into `alloc`.
    pub(crate) fn from_valid(text: &str, alloc: A) -> Ident<A> {
        let mut inline = FixedString::new();
        match inline.try_push_str(text) {
            Ok(()) => Ident { repr: Repr::Inline(inline) },
            Err(full) => Ident { repr: Repr::Heap(String::from_str_in(full.value, alloc)) },
        }
    }

    /// The identifiers as written, dots included.
    pub fn as_str(&self) -> &str {
        match &self.repr {
            Repr::Inline(text) => text.as_str(),
            Repr::Heap(text) => text.as_str(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.as_str().is_empty()
    }

    /// Whether the text lives in the allocator, not in place.
    pub fn is_heap(&self) -> bool {
        matches!(self.repr, Repr::Heap(_))
    }
}

impl<A: Allocator + Clone> Clone for Ident<A> {
    fn clone(&self) -> Ident<A> {
        match &self.repr {
            Repr::Inline(text) => Ident { repr: Repr::Inline(*text) },
            Repr::Heap(text) => Ident { repr: Repr::Heap(text.clone()) },
        }
    }
}

impl<A: Allocator, B: Allocator> PartialEq<Ident<B>> for Ident<A> {
    fn eq(&self, other: &Ident<B>) -> bool {
        self.as_str() == other.as_str()
    }
}

impl<A: Allocator> Eq for Ident<A> {}

impl<A: Allocator> Hash for Ident<A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

impl<A: Allocator> fmt::Display for Ident<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl<A: Allocator> fmt::Debug for Ident<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

/// A component whose scan cannot be charged to the preceding equal prefix.
/// Store the significant digits too, so repeated comparisons never rescan leading zeros.
#[derive(Clone, Copy)]
pub(crate) struct Long {
    start: usize,
    end: usize,
    digits: Option<usize>,
}

fn significant(word: &str) -> Option<&str> {
    (!word.is_empty() && word.bytes().all(|c| c.is_ascii_digit())).then(|| word.trim_start_matches('0'))
}

/// Each retained component more than doubles the next offset. Even the longest
/// addressable string therefore fits in one entry per bit, with no heap allocation.
#[inline(never)]
pub(crate) fn with_long_components(text: &str, compare: impl FnOnce(&[Long]) -> bool) -> bool {
    let mut entries = [Long { start: 0, end: 0, digits: None }; core::mem::size_of::<usize>() * 8];
    let (mut count, mut start) = (0, 0);
    for word in text.split('.') {
        let end = start + word.len();
        if word.len() > start {
            let Some(entry) = entries.get_mut(count) else { return false };
            *entry = Long { start, end, digits: significant(word).map(str::len) };
            count += 1;
        }
        start = end + 1;
    }
    entries.get(..count).is_some_and(compare)
}

/// Numeric identifiers sort by value then spelling length, before alphanumeric ones.
fn cmp_identifier(a: &str, digits: Option<&str>, b: &str) -> Ordering {
    match (digits, significant(b)) {
        (Some(ta), Some(tb)) => {
            ta.len().cmp(&tb.len()).then_with(|| ta.cmp(tb)).then_with(|| a.len().cmp(&b.len()))
        }
        (Some(_), None) => Ordering::Less,
        (None, Some(_)) => Ordering::Greater,
        (None, None) => a.cmp(b),
    }
}

/// Dotted identifiers in order, a shorter list first when it is a prefix of the other.
/// Every component before the first mismatch costs its matching bytes in b. At the
/// mismatch a longer scan of a is covered by the index shared by all comparators.
fn cmp_dotted(a: &str, b: &str, plant: impl Planted<SemverPlant>, mut long: &[Long]) -> Ordering {
    let as_text = plant.has(SemverPlant::NumbersAsText);
    let mut start = 0;
    for y in b.split('.') {
        let Some(tail) = a.get(start..).filter(|s| !s.is_empty()) else {
            return Ordering::Less;
        };
        let (x, digits) = match long.split_first() {
            Some((entry, rest)) if entry.start == start => {
                long = rest;
                let Some(word) = a.get(start..entry.end) else { return Ordering::Less };
                let digits = entry.digits.and_then(|len| word.get(word.len().checked_sub(len)?..));
                (word, digits)
            }
            Some(_) | None => {
                let word = tail.split_once('.').map_or(tail, |(word, _)| word);
                (word, significant(word))
            }
        };
        let order = match as_text {
            true => x.cmp(y),
            false => cmp_identifier(x, digits, y),
        };
        if order != Ordering::Equal {
            return order;
        }
        start += x.len() + 1;
    }
    (a.len() + 1).cmp(&start)
}

macro_rules! dotted {
    ($(#[$meta:meta])* $name:ident, $empty_first:expr) => {
        $(#[$meta])*
        pub struct $name<A: Allocator>(pub Ident<A>);

        impl<A: Allocator> $name<A> {
            /// None; allocates nothing.
            pub const EMPTY: $name<A> = $name(Ident::EMPTY);

            pub fn as_str(&self) -> &str {
                self.0.as_str()
            }

            pub fn is_empty(&self) -> bool {
                self.0.is_empty()
            }

            /// `Ord`'s order with a planted bug from `plant`: the seam the precedence oracle's
            /// control drives. `Ord` passes `NoPlant`, and the order is the code as it is.
            pub fn cmp_planted(&self, other: &$name<A>, plant: impl Planted<SemverPlant>) -> Ordering {
                match (self.is_empty(), other.is_empty()) {
                    (true, true) => Ordering::Equal,
                    (true, false) => if $empty_first { Ordering::Less } else { Ordering::Greater },
                    (false, true) => if $empty_first { Ordering::Greater } else { Ordering::Less },
                    (false, false) => cmp_dotted(self.as_str(), other.as_str(), plant, &[]),
                }
            }
        }

        impl<A: Allocator + Clone> Clone for $name<A> {
            fn clone(&self) -> $name<A> {
                $name(self.0.clone())
            }
        }

        impl<A: Allocator, B: Allocator> PartialEq<$name<B>> for $name<A> {
            fn eq(&self, other: &$name<B>) -> bool {
                self.0 == other.0
            }
        }

        impl<A: Allocator> Eq for $name<A> {}

        impl<A: Allocator> Hash for $name<A> {
            fn hash<H: Hasher>(&self, state: &mut H) {
                self.0.hash(state);
            }
        }

        impl<A: Allocator> PartialOrd for $name<A> {
            fn partial_cmp(&self, other: &$name<A>) -> Option<Ordering> {
                Some(self.cmp(other))
            }
        }

        impl<A: Allocator> Ord for $name<A> {
            fn cmp(&self, other: &$name<A>) -> Ordering {
                self.cmp_planted(other, NoPlant)
            }
        }

        impl<A: Allocator> fmt::Display for $name<A> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(self.as_str())
            }
        }

        impl<A: Allocator> fmt::Debug for $name<A> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Debug::fmt(self.as_str(), f)
            }
        }
    };
}

dotted!(
    /// A pre-release (`alpha.1`). The empty one orders after every other: `1.0.0-rc.1 < 1.0.0`.
    Prerelease,
    false
);

dotted!(
    /// Build metadata (`20260101.sha.5114f85`). Precedence ignores it; `Version`'s `Ord` puts
    /// the empty one first, then compares as a pre-release's identifiers.
    BuildMetadata,
    true
);

impl<A: Allocator> Prerelease<A> {
    /// `text` as a pre-release, checked as a version's would be, in `alloc` past [`INLINE`]
    /// bytes. The empty text is [`Prerelease::EMPTY`].
    pub fn new_in(text: &str, alloc: A) -> Result<Prerelease<A>, crate::Error> {
        if text.is_empty() {
            return Ok(Prerelease::EMPTY);
        }
        let mut cursor = crate::Cursor::new(text, crate::Limits::CARGO)?;
        cursor.identifiers(crate::Part::Pre)?;
        match cursor.at == text.len() {
            true => Ok(Prerelease(Ident::from_valid(text, alloc))),
            false => Err(cursor.unexpected(crate::Part::Pre)),
        }
    }
}

impl<A: Allocator> BuildMetadata<A> {
    /// `text` as build metadata, checked as a version's would be, in `alloc` past [`INLINE`]
    /// bytes. The empty text is [`BuildMetadata::EMPTY`].
    pub fn new_in(text: &str, alloc: A) -> Result<BuildMetadata<A>, crate::Error> {
        if text.is_empty() {
            return Ok(BuildMetadata::EMPTY);
        }
        let mut cursor = crate::Cursor::new(text, crate::Limits::CARGO)?;
        cursor.identifiers(crate::Part::Build)?;
        match cursor.at == text.len() {
            true => Ok(BuildMetadata(Ident::from_valid(text, alloc))),
            false => Err(cursor.unexpected(crate::Part::Build)),
        }
    }
}

/// The order of two pre-releases' texts, both non-empty and validated, whatever allocators
/// hold them.
pub(crate) fn cmp_pre_text(a: &str, b: &str, long: &[Long]) -> Ordering {
    cmp_dotted(a, b, NoPlant, long)
}
