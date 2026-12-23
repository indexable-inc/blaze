//! One level of a directory as columns: what [`crate::Effect::Entries`] completes with
//! ([`crate::Done::Entries`]). packages/runtime/std.md, "What std makes easy to get slow".
//!
//! In place of `Vec<(FileName, Stamp)>` (an `Arc<str>` allocated per entry, the directory's name
//! copied into each, 56 bytes of pair), a [`Listing`] holds the entries' own names (one part
//! each, never the directory's) end to end in one sorted byte buffer with their `u32` ends, and
//! beside them two columns in the same order: the [`Stamp`]s and the [`Kind`]s. A listing of `n`
//! entries is a constant number of allocations, whatever `n` is.
//!
//! The rules every driver and the simulation keep, through [`ListingBuilder`], the one way to
//! make a listing:
//! - **Order** is by the names' bytes (rule 25): never the directory's own order, which differs
//!   between file systems, machines and runs.
//! - **`.` and `..`** are not entries (they are the directory and its parent, in every one) and
//!   are left out wherever a system's call hands them over (Linux's `getdents64`).
//! - **A name that is not one part** (empty, with a `/` or a NUL) cannot come from a file
//!   system: it fails the listing ([`ListingError::NotAName`]), as a driver's bug.
//! - **A name that is not UTF-8** (Linux allows any bytes) fails the listing, naming the
//!   directory and the name (its bytes escaped): blaze's names are text, and a listing that
//!   quietly dropped one would say the file is not there ([`ListingError::NotUtf8`]).
//! - **Bounded** (rule 18): more than [`MOST_ENTRIES`] entries or [`MOST_NAME_BYTES`] bytes of
//!   names fails the listing, naming the directory, before anything past the cap is held.

use std::{alloc::Global, fmt};

use blaze_own::{LenIdx as _, Share};

use crate::{DirName, FileName, Stamp};

fn slice_text<'a>(bytes: &'a [u8], ends: &[u32], i: usize) -> &'a str {
    let Some(&end) = ends.get(i) else { return "" };
    let start = i.checked_sub(1).and_then(|at| ends.get(at)).copied().unwrap_or(0);
    let Some(text) = bytes.get(start.to_usize()..end.to_usize()) else { return "" };
    core::str::from_utf8(text).unwrap_or_default()
}

fn first_unordered(bytes: &[u8], ends: &[u32]) -> Option<usize> {
    (1..ends.len()).find(|&i| slice_text(bytes, ends, i - 1) >= slice_text(bytes, ends, i))
}

/// Entries one listing holds at most: 2^20. A directory past it is a tree to split, not one to
/// list in one answer; the cap keeps a listing's columns under 64 MiB of stamps.
pub const MOST_ENTRIES: usize = 1 << 20;

/// Bytes of names one listing holds at most: 64 MiB (a name is at most 255 bytes on APFS, ext4
/// and XFS, so 2^20 names average 64 bytes at the cap). Under `u32::MAX`, which the ends allow.
pub const MOST_NAME_BYTES: usize = 64 << 20;

/// What an entry is, from its stamp's type bits: a column of its own, one byte an entry, so
/// a walk that wants the directories (or the files) reads one byte each and no stamp.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Kind {
    File,
    Dir,
    /// A symbolic link, stamped itself and not followed.
    Link,
    /// A FIFO, a socket or a device.
    Other,
    /// Gone between the listing and its stamp ([`Stamp::GONE`]).
    Gone,
    /// The system would say nothing of it ([`Stamp::UNKNOWN`]).
    Unknown,
}

impl Kind {
    /// Of `stamp`, by its type bits.
    pub fn of(stamp: &Stamp) -> Kind {
        if stamp.is_unknown() {
            Kind::Unknown
        } else if stamp.is_gone() {
            Kind::Gone
        } else if stamp.is_dir() {
            Kind::Dir
        } else if stamp.is_file() {
            Kind::File
        } else if stamp.is_link() {
            Kind::Link
        } else {
            Kind::Other
        }
    }
}

/// One entry's own name in a [`Listing`]: one part, never empty, `.` or `..`, with no `/`, and
/// UTF-8. A view into the listing's names: no allocation. [`Listing::file`] makes the
/// [`FileName`] under the root where one is needed (an effect takes it owned).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Leaf<'a>(&'a str);

impl<'a> Leaf<'a> {
    pub fn as_str(self) -> &'a str {
        self.0
    }
}

impl fmt::Display for Leaf<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

/// Why a listing could not be made: each names the directory ([module](self)).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ListingError {
    /// More than [`MOST_ENTRIES`] entries.
    TooManyEntries { dir: DirName, most: usize },
    /// More than [`MOST_NAME_BYTES`] bytes of names.
    TooManyNameBytes { dir: DirName, most: usize },
    /// A name that is not UTF-8; `name` is its bytes, escaped.
    NotUtf8 { dir: DirName, name: String },
    /// A name that is not one part: empty, or with a `/` or a NUL.
    NotAName { dir: DirName, name: String },
    /// One name twice: no file system lists one so.
    Twice { dir: DirName, name: String },
    /// The allocator refused the columns' room.
    OutOfMemory { dir: DirName, bytes: usize },
}

impl fmt::Display for ListingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ListingError::TooManyEntries { dir, most } => {
                write!(f, "{dir}: a listing of more than {most} entries is refused (listing cap)")
            }
            ListingError::TooManyNameBytes { dir, most } => {
                write!(f, "{dir}: a listing of more than {most} bytes of names is refused (listing cap)")
            }
            ListingError::NotUtf8 { dir, name } => {
                write!(f, "{dir}/{name}: a name that is not UTF-8; blaze's names are text, rename it")
            }
            ListingError::NotAName { dir, name } => {
                write!(f, "{dir}: the system listed {name:?}, which is not one part of a name")
            }
            ListingError::Twice { dir, name } => write!(f, "{dir}: the system listed {name} twice"),
            ListingError::OutOfMemory { dir, bytes } => {
                write!(f, "{dir}: the allocator refused {bytes} bytes for its listing")
            }
        }
    }
}

impl core::error::Error for ListingError {}

impl From<ListingError> for std::io::Error {
    fn from(error: ListingError) -> std::io::Error {
        let kind = match &error {
            ListingError::NotUtf8 { .. } | ListingError::NotAName { .. } | ListingError::Twice { .. } => {
                std::io::ErrorKind::InvalidData
            }
            ListingError::OutOfMemory { .. } => std::io::ErrorKind::OutOfMemory,
            ListingError::TooManyEntries { .. } | ListingError::TooManyNameBytes { .. } => {
                std::io::ErrorKind::FileTooLarge
            }
        };
        std::io::Error::new(kind, error)
    }
}

/// The entries of one directory as a driver finds them, in any order, made into a [`Listing`]
/// by [`ListingBuilder::finish`]: the one way to make one, so every listing keeps the
/// [module](self)'s rules.
pub struct ListingBuilder {
    dir: DirName,
    name_bytes: Vec<u8, Global>,
    name_ends: Vec<u32, Global>,
    stamps: Vec<Stamp, Global>,
}

impl ListingBuilder {
    /// For the directory `dir`, the driver's root or a directory named under it.
    pub fn new(dir: impl Into<DirName>) -> ListingBuilder {
        ListingBuilder {
            dir: dir.into(),
            name_bytes: Vec::new_in(Global),
            name_ends: Vec::new_in(Global),
            stamps: Vec::new_in(Global),
        }
    }

    /// The entry `name`, as the system gave its bytes, with its stamp. `.` and `..` are left
    /// out; anything else that is not a name, and a name past a cap, fails ([module](self)).
    pub fn push(&mut self, name: &[u8], stamp: Stamp) -> Result<(), ListingError> {
        if name == b"." || name == b".." {
            return Ok(());
        }
        let dir = &self.dir;
        if name.is_empty() || name.contains(&b'/') || name.contains(&0) {
            // alloc: an error path.
            let name = name.escape_ascii().to_string();
            return Err(ListingError::NotAName { dir: dir.share(), name });
        }
        let Ok(text) = core::str::from_utf8(name) else {
            // alloc: an error path.
            let name = name.escape_ascii().to_string();
            return Err(ListingError::NotUtf8 { dir: dir.share(), name });
        };
        if self.name_ends.len() >= MOST_ENTRIES {
            return Err(ListingError::TooManyEntries { dir: dir.share(), most: MOST_ENTRIES });
        }
        let too_long = || ListingError::TooManyNameBytes { dir: dir.share(), most: MOST_NAME_BYTES };
        let end = self.name_bytes.len().checked_add(text.len())
            .filter(|&end| end <= MOST_NAME_BYTES)
            .ok_or_else(too_long)?;
        let end = u32::try_from(end).map_err(|_| too_long())?;
        let refused = |bytes| ListingError::OutOfMemory { dir: dir.share(), bytes };
        self.stamps.try_reserve(1).map_err(|_| refused(size_of::<Stamp>()))?;
        self.name_ends.try_reserve(1).map_err(|_| refused(size_of::<u32>()))?;
        self.name_bytes.try_reserve(text.len()).map_err(|_| refused(text.len()))?;
        self.name_bytes.extend_from_slice(text.as_bytes());
        self.name_ends.push(end);
        self.stamps.push(stamp);
        Ok(())
    }

    /// The listing, sorted by the names' bytes: one sort of a `u32` index and one copy of the
    /// names in order, or none when they came sorted (the simulation's, and many file
    /// systems'). Fails on a name listed twice.
    pub fn finish(self) -> Result<Listing, ListingError> {
        let ListingBuilder { dir, name_bytes, name_ends, stamps } = self;
        let (name_bytes, name_ends, stamps) = if first_unordered(&name_bytes, &name_ends).is_none() {
            (name_bytes, name_ends, stamps)
        } else {
            let refused = |bytes| ListingError::OutOfMemory { dir: dir.share(), bytes };
            let n = name_ends.len();
            let mut order: Vec<u32, Global> = Vec::new_in(Global);
            order.try_reserve_exact(n).map_err(|_| refused(n * size_of::<u32>()))?;
            // `n` is at most MOST_ENTRIES, so each index fits.
            let count = u32::try_from(n)
                .map_err(|_| ListingError::TooManyEntries { dir: dir.share(), most: MOST_ENTRIES })?;
            order.extend(0..count);
            order.sort_unstable_by(|&a, &b| {
                slice_text(&name_bytes, &name_ends, a.to_usize())
                    .cmp(slice_text(&name_bytes, &name_ends, b.to_usize()))
            });
            let mut sorted_bytes: Vec<u8, Global> = Vec::new_in(Global);
            sorted_bytes.try_reserve_exact(name_bytes.len()).map_err(|_| refused(name_bytes.len()))?;
            let mut sorted_ends: Vec<u32, Global> = Vec::new_in(Global);
            sorted_ends.try_reserve_exact(n).map_err(|_| refused(n * size_of::<u32>()))?;
            let mut in_order: Vec<Stamp, Global> = Vec::new_in(Global);
            in_order.try_reserve_exact(n).map_err(|_| refused(n * size_of::<Stamp>()))?;
            for &at in &order {
                let idx = at.to_usize();
                let text = slice_text(&name_bytes, &name_ends, idx);
                sorted_bytes.extend_from_slice(text.as_bytes());
                let end = u32::try_from(sorted_bytes.len()).map_err(|_| {
                    ListingError::TooManyNameBytes { dir: dir.share(), most: MOST_NAME_BYTES }
                })?;
                sorted_ends.push(end);
                let stamp = stamps.get(idx).ok_or_else(|| ListingError::NotAName {
                    dir: dir.share(),
                    name: text.to_owned(),
                })?;
                in_order.push(*stamp);
            }
            if let Some(i) = first_unordered(&sorted_bytes, &sorted_ends) {
                let twice = slice_text(&sorted_bytes, &sorted_ends, i);
                // alloc: an error path.
                return Err(ListingError::Twice { dir, name: twice.to_owned() });
            }
            (sorted_bytes, sorted_ends, in_order)
        };
        let mut kinds: Vec<Kind, Global> = Vec::new_in(Global);
        kinds
            .try_reserve_exact(stamps.len())
            .map_err(|_| ListingError::OutOfMemory { dir: dir.share(), bytes: stamps.len() })?;
        kinds.extend(stamps.iter().map(Kind::of));
        Ok(Listing { dir, name_bytes, name_ends, stamps, kinds })
    }
}

/// What is directly in one directory: names, stamps and kinds as columns, sorted by the names'
/// bytes ([module](self)). Read by index (`0..len()`), or found by name in `O(log n)`.
pub struct Listing {
    /// The directory listed: the driver's root, or one named under it.
    dir: DirName,
    /// Every entry's own name bytes end to end, sorted strictly increasing by bytes.
    name_bytes: Vec<u8, Global>,
    /// Where each entry's name ends in `name_bytes`.
    name_ends: Vec<u32, Global>,
    /// Entry `i`'s stamp: a symbolic link's own, not followed.
    stamps: Vec<Stamp, Global>,
    /// Entry `i`'s kind, of its stamp.
    kinds: Vec<Kind, Global>,
}

impl Listing {
    /// The directory listed: the driver's root, or one named under it.
    pub fn dir(&self) -> &DirName {
        &self.dir
    }

    pub fn len(&self) -> usize {
        self.stamps.len()
    }

    pub fn is_empty(&self) -> bool {
        self.stamps.is_empty()
    }

    #[inline]
    fn name_at(&self, i: usize) -> &str {
        slice_text(&self.name_bytes, &self.name_ends, i)
    }

    /// Entry `i`'s own name, or empty for an absent row.
    #[track_caller]
    pub fn leaf(&self, i: usize) -> Leaf<'_> {
        Leaf(self.name_at(i))
    }

    #[track_caller]
    pub fn stamp(&self, i: usize) -> Stamp {
        self.stamps.get(i).copied().unwrap_or(Stamp::UNKNOWN)
    }

    #[track_caller]
    pub fn kind(&self, i: usize) -> Kind {
        self.kinds.get(i).copied().unwrap_or(Kind::Unknown)
    }

    /// The stamps, in the names' order.
    pub fn stamps(&self) -> &[Stamp] {
        &self.stamps
    }

    /// The kinds, in the names' order.
    pub fn kinds(&self) -> &[Kind] {
        &self.kinds
    }

    /// The index of the entry named `leaf` (one part), by binary search.
    pub fn find(&self, leaf: &str) -> Option<usize> {
        let mut lo = 0usize;
        let mut hi = self.name_ends.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.name_at(mid).cmp(leaf) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(mid),
            }
        }
        None
    }

    /// The index of the entry whose name under the root is `file` (`dir/leaf`, or `leaf` in
    /// the root); `None` for a name not directly in this directory.
    pub fn find_file(&self, file: &str) -> Option<usize> {
        let leaf = match self.dir.name() {
            Some(dir) => file.strip_prefix(dir.as_str())?.strip_prefix('/')?,
            None => file,
        };
        self.find(leaf)
    }

    /// Entry `i`'s name under the root (`dir/leaf`, or `leaf` in the root), made: for an
    /// effect, which takes it owned. Missing rows yield an overlength, unopenable component.
    #[track_caller]
    pub fn file(&self, i: usize) -> FileName {
        // alloc: one name made, the effect's.
        let mut joined = String::new();
        self.file_into(i, &mut joined);
        // An absent row must never name an existing file or its parent directory.
        FileName::new(&joined).unwrap_or_else(|| FileName("?".repeat(FileName::JOINED_MOST + 1).into()))
    }

    /// Entry `i`'s name under the root (`dir/leaf`, or `leaf` in the root), written into
    /// `into` (cleared first). Missing rows leave the buffer empty.
    #[track_caller]
    pub fn file_into<'s>(&self, i: usize, into: &'s mut String) -> &'s str {
        into.clear();
        let leaf = self.name_at(i);
        if leaf.is_empty() {
            return into;
        }
        if let Some(dir) = self.dir.name() {
            into.push_str(dir.as_str());
            into.push('/');
        }
        into.push_str(leaf);
        into
    }

    /// Each entry's own name and stamp, in order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (Leaf<'_>, Stamp)> + '_ {
        (0..self.name_ends.len()).map(|i| Leaf(self.name_at(i))).zip(self.stamps.iter().copied())
    }

    /// Keeps the entries `keep` says to, in order: one copy of the kept names, and none when
    /// all are kept.
    pub fn retain(&mut self, mut keep: impl FnMut(Leaf<'_>, &Stamp) -> bool) {
        let kept: Vec<bool, Global> = {
            let mut kept = Vec::with_capacity_in(self.len(), Global);
            kept.extend(self.iter().map(|(leaf, stamp)| keep(leaf, &stamp)));
            kept
        };
        if kept.iter().all(|it| *it) {
            return;
        }
        let bytes: usize = (0..self.name_ends.len())
            .zip(&kept)
            .filter(|it| *it.1)
            .map(|(i, _)| self.name_at(i).len())
            .sum();
        let count = kept.iter().filter(|it| **it).count();
        let mut next_bytes = Vec::with_capacity_in(bytes, Global);
        let mut next_ends = Vec::with_capacity_in(count, Global);
        for (i, &keep_row) in kept.iter().enumerate() {
            if keep_row {
                next_bytes.extend_from_slice(self.name_at(i).as_bytes());
                // A subset of the bounded original. Leave the listing intact on overflow.
                let Ok(end) = u32::try_from(next_bytes.len()) else { return };
                next_ends.push(end);
            }
        }
        let mut rows = kept.iter();
        self.stamps.retain(|_| rows.next().copied().unwrap_or(false));
        let mut rows = kept.iter();
        self.kinds.retain(|_| rows.next().copied().unwrap_or(false));
        self.name_bytes = next_bytes;
        self.name_ends = next_ends;
    }

    /// Each stamp passed through `change` (a test that floors times): the kinds follow.
    pub fn map_stamps(&mut self, mut change: impl FnMut(&mut Stamp)) {
        for (stamp, kind) in self.stamps.iter_mut().zip(self.kinds.iter_mut()) {
            change(stamp);
            *kind = Kind::of(stamp);
        }
    }

    /// The bytes this holds from its allocator.
    pub fn heap_bytes(&self) -> usize {
        self.name_bytes.capacity()
            + self.name_ends.capacity() * size_of::<u32>()
            + self.stamps.capacity() * size_of::<Stamp>()
            + self.kinds.capacity() * size_of::<Kind>()
    }
}

impl Clone for Listing {
    // clone: a test keeping what it saw; a completion moves to its owner.
    fn clone(&self) -> Listing {
        Listing {
            dir: self.dir.share(),
            name_bytes: self.name_bytes.clone(),
            name_ends: self.name_ends.clone(),
            stamps: self.stamps.clone(),
            kinds: self.kinds.clone(),
        }
    }
}

impl PartialEq for Listing {
    fn eq(&self, other: &Listing) -> bool {
        self.dir == other.dir
            && self.name_ends == other.name_ends
            && self.name_bytes == other.name_bytes
            && self.stamps == other.stamps
    }
}

impl Eq for Listing {}

impl fmt::Debug for Listing {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Listing").field("dir", &self.dir).field("entries", &DebugEntries(self)).finish()
    }
}

struct DebugEntries<'a>(&'a Listing);

impl fmt::Debug for DebugEntries<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.0.iter().map(|(leaf, stamp)| (leaf.as_str(), stamp))).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::{DirName, FileName, Kind, ListingBuilder, ListingError, MOST_ENTRIES, MOST_NAME_BYTES, Stamp};
    use crate::{ok, some};

    fn dir() -> DirName {
        some(FileName::new("src")).into()
    }

    fn file(size: u64) -> Stamp {
        Stamp { ino: size + 1, size, mtime_ns: 1, ctime_ns: 1, dev: 1, mode: crate::S_IFREG | 0o644 }
    }

    /// Any names in any order come out sorted by their bytes, each stamp beside its own name;
    /// each is found by name, and by its name under the root; `.` and `..` are no entries.
    #[test]
    fn a_listing_is_sorted_by_bytes_with_its_columns_beside() {
        blaze_sim::check(blaze_sim::Config::DEFAULT, |tape| {
            let count = tape.index(40, "entries");
            let mut names: Vec<String> = Vec::new();
            for _ in 0..count {
                let len = 1 + tape.index(4, "length");
                // Letters of both cases, punctuation that sorts between them, a two-byte letter.
                let name: String = (0..len)
                    .map(|_| ['a', 'B', '-', '.', '_', '0', 'é'][tape.index(7, "letter")])
                    .collect();
                if !names.contains(&name) && name != "." && name != ".." {
                    names.push(name);
                }
            }
            let mut builder = ListingBuilder::new(dir());
            ok(builder.push(b".", file(0)));
            for (at, name) in (0u64..).zip(&names) {
                ok(builder.push(name.as_bytes(), file(at)));
            }
            ok(builder.push(b"..", file(0)));
            let listing = ok(builder.finish());
            let mut sorted: Vec<(&str, u64)> =
                (0u64..).zip(&names).map(|(at, it)| (it.as_str(), at)).collect();
            sorted.sort_unstable_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
            let got: Vec<(&str, u64)> = listing.iter().map(|(leaf, stamp)| (leaf.as_str(), stamp.size)).collect();
            assert_eq!(got, sorted);
            for (at, (name, _)) in sorted.iter().enumerate() {
                assert_eq!(listing.find(name), Some(at));
                assert_eq!(listing.find_file(&format!("src/{name}")), Some(at));
                assert_eq!(listing.file(at).as_str(), format!("src/{name}"));
                assert_eq!(listing.kind(at), Kind::File);
            }
            assert_eq!(listing.find("."), None);
            assert_eq!(listing.find_file("srcx/a"), None);
        });
    }

    /// The stated rule for what is not a name: a `/` or a NUL, or empty, fails naming the
    /// directory; bytes that are not UTF-8 fail naming the directory and the name escaped; a
    /// name twice fails.
    #[test]
    fn what_is_not_a_name_fails_the_listing_naming_it() {
        let push = |name: &[u8]| ListingBuilder::new(dir()).push(name, file(0));
        assert!(matches!(push(b"a/b"), Err(ListingError::NotAName { .. })));
        assert!(matches!(push(b"a\0"), Err(ListingError::NotAName { .. })));
        assert!(matches!(push(b""), Err(ListingError::NotAName { .. })));
        let refused = push(b"caf\xe9").unwrap_err();
        assert_eq!(refused, ListingError::NotUtf8 { dir: dir(), name: "caf\\xe9".into() });
        assert_eq!(refused.to_string(), "src/caf\\xe9: a name that is not UTF-8; blaze's names are text, rename it");
        let mut twice = ListingBuilder::new(dir());
        ok(twice.push(b"b", file(0)));
        ok(twice.push(b"a", file(0)));
        ok(twice.push(b"b", file(1)));
        assert_eq!(twice.finish().unwrap_err(), ListingError::Twice { dir: dir(), name: "b".into() });
    }

    /// A listing stops at its caps with a refusal naming the directory, before it holds more:
    /// the count of entries, and the bytes of names.
    #[test]
    fn a_listing_past_its_caps_is_refused() {
        // A push checks the caps; that no name is there twice is `finish`'s, so one name
        // pushed again fills them.
        let mut many = ListingBuilder::new(dir());
        for _ in 0..MOST_ENTRIES {
            ok(many.push(b"a", file(0)));
        }
        assert_eq!(
            many.push(b"one-more", file(0)),
            Err(ListingError::TooManyEntries { dir: dir(), most: MOST_ENTRIES })
        );
        let mut long = ListingBuilder::new(dir());
        for _ in 0..MOST_NAME_BYTES / 256 {
            ok(long.push(&[b'a'; 256], file(0)));
        }
        assert_eq!(
            long.push(b"x", file(0)),
            Err(ListingError::TooManyNameBytes { dir: dir(), most: MOST_NAME_BYTES })
        );
    }

    /// `retain` keeps the order and the columns together.
    #[test]
    fn retain_keeps_the_columns_together() {
        let mut builder = ListingBuilder::new(dir());
        for (at, name) in (0u64..).zip(["d", "a", "c", "b"]) {
            ok(builder.push(name.as_bytes(), file(at)));
        }
        let mut listing = ok(builder.finish());
        listing.retain(|leaf, _| leaf.as_str() != "b");
        let got: Vec<_> = listing.iter().map(|(leaf, stamp)| (leaf.as_str(), stamp.size)).collect();
        assert_eq!(got, [("a", 1), ("c", 2), ("d", 0)]);
        assert_eq!(listing.find("c"), Some(1));
        assert_eq!(listing.clone(), listing);
    }
}
