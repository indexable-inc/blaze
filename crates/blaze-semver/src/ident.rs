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
    DropWith, Erased, FixedString, cap,
    planted::{NoPlant, Planted},
    replace_linear,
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
    Heap { text: cap::String, storage: A },
}

impl<A: Allocator> Drop for Ident<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        if let Repr::Heap { text, storage } = &mut self.repr {
            let erased = Erased::new(&*storage);
            replace_linear(text, cap::String::new()).drop_with(erased.handle());
        }
    }
}

impl<A: Allocator> Ident<A> {
    /// No identifiers; allocates nothing.
    pub const EMPTY: Ident<A> = Ident { repr: Repr::Inline(FixedString::new()) };

    /// Keep validated text in place when it fits and copy longer text into `storage`.
    pub(crate) fn from_valid(text: &str, storage: A) -> Ident<A> {
        let mut inline = FixedString::new();
        match inline.try_push_str(text) {
            Ok(()) => Ident { repr: Repr::Inline(inline) },
            Err(full) => {
                let erased = Erased::new(&storage);
                let text = with alloc = erased.handle() { cap::String::from_str(full.value) };
                Ident { repr: Repr::Heap { text, storage } }
            }
        }
    }

    /// The identifiers as written, dots included.
    pub fn as_str(&self) -> &str {
        match &self.repr {
            Repr::Inline(text) => text.as_str(),
            Repr::Heap { text, .. } => text.as_str(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.as_str().is_empty()
    }

    /// Whether the text lives in the allocator, not in place.
    pub fn is_heap(&self) -> bool {
        matches!(&self.repr, Repr::Heap { .. })
    }
}

impl<A: Allocator + Clone> Clone for Ident<A> {
    fn clone(&self) -> Ident<A> {
        match &self.repr {
            Repr::Inline(text) => Ident { repr: Repr::Inline(*text) },
            Repr::Heap { text, storage } => Ident::from_valid(text.as_str(), storage.clone()),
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

impl<A: Allocator> Ident<A> {
    fn parse_part(text: &str, part: crate::Part, alloc: A) -> Result<Self, crate::Error> {
        if text.is_empty() {
            return Ok(Self::EMPTY);
        }
        let mut cursor = crate::Cursor::new(text, crate::Limits::CARGO, part)?;
        cursor.identifiers(part)?;
        match cursor.at == text.len() {
            true => Ok(Self::from_valid(text, alloc)),
            false => Err(cursor.unexpected(part)),
        }
    }

    fn cmp_with_empty(&self, other: &Self, empty: Ordering, plant: impl Planted<SemverPlant>) -> Ordering {
        match (self.is_empty(), other.is_empty()) {
            (true, true) => Ordering::Equal,
            (true, false) => empty,
            (false, true) => empty.reverse(),
            (false, false) => cmp_dotted(self.as_str(), other.as_str(), plant, &[]),
        }
    }
}

/// A pre-release (`alpha.1`). The empty one orders after every other: `1.0.0-rc.1 < 1.0.0`.
pub struct Prerelease<A: Allocator>(pub Ident<A>);

impl<A: Allocator> Prerelease<A> {
    /// No identifiers. Allocates nothing.
    pub const EMPTY: Prerelease<A> = Prerelease(Ident::EMPTY);

    /// Validate `text` as a pre-release, storing it in `alloc` past [`INLINE`] bytes.
    /// Empty text produces [`Prerelease::EMPTY`].
    pub fn new_in(text: &str, alloc: A) -> Result<Prerelease<A>, crate::Error> {
        Ident::parse_part(text, crate::Part::Pre, alloc).map(Prerelease)
    }

    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Compare with the precedence oracle's planted bug. `Ord` passes `NoPlant`.
    pub fn cmp_planted(&self, other: &Prerelease<A>, plant: impl Planted<SemverPlant>) -> Ordering {
        self.0.cmp_with_empty(&other.0, Ordering::Greater, plant)
    }
}

impl<A: Allocator + Clone> Clone for Prerelease<A> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<A: Allocator, B: Allocator> PartialEq<Prerelease<B>> for Prerelease<A> {
    fn eq(&self, other: &Prerelease<B>) -> bool {
        self.0 == other.0
    }
}

impl<A: Allocator> Eq for Prerelease<A> {}

impl<A: Allocator> Hash for Prerelease<A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl<A: Allocator> PartialOrd for Prerelease<A> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<A: Allocator> Ord for Prerelease<A> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_planted(other, NoPlant)
    }
}

impl<A: Allocator> fmt::Display for Prerelease<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl<A: Allocator> fmt::Debug for Prerelease<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}

/// Build metadata (`20260101.sha.5114f85`). Precedence ignores it. `Version`'s `Ord` puts
/// the empty one first, then compares as a pre-release's identifiers.
pub struct BuildMetadata<A: Allocator>(pub Ident<A>);

impl<A: Allocator> BuildMetadata<A> {
    /// No identifiers. Allocates nothing.
    pub const EMPTY: BuildMetadata<A> = BuildMetadata(Ident::EMPTY);

    /// Validate `text` as build metadata, storing it in `alloc` past [`INLINE`] bytes.
    /// Empty text produces [`BuildMetadata::EMPTY`].
    pub fn new_in(text: &str, alloc: A) -> Result<BuildMetadata<A>, crate::Error> {
        Ident::parse_part(text, crate::Part::Build, alloc).map(BuildMetadata)
    }

    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Compare with the precedence oracle's planted bug. `Ord` passes `NoPlant`.
    pub fn cmp_planted(&self, other: &BuildMetadata<A>, plant: impl Planted<SemverPlant>) -> Ordering {
        self.0.cmp_with_empty(&other.0, Ordering::Less, plant)
    }
}

impl<A: Allocator + Clone> Clone for BuildMetadata<A> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<A: Allocator, B: Allocator> PartialEq<BuildMetadata<B>> for BuildMetadata<A> {
    fn eq(&self, other: &BuildMetadata<B>) -> bool {
        self.0 == other.0
    }
}

impl<A: Allocator> Eq for BuildMetadata<A> {}

impl<A: Allocator> Hash for BuildMetadata<A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl<A: Allocator> PartialOrd for BuildMetadata<A> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<A: Allocator> Ord for BuildMetadata<A> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_planted(other, NoPlant)
    }
}

impl<A: Allocator> fmt::Display for BuildMetadata<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl<A: Allocator> fmt::Debug for BuildMetadata<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}

/// The order of two pre-releases' texts, both non-empty and validated, whatever allocators
/// hold them.
pub(crate) fn cmp_pre_text(a: &str, b: &str, long: &[Long]) -> Ordering {
    cmp_dotted(a, b, NoPlant, long)
}
