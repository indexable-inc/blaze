//! Canonical `blaze tree 3` listing rules (`#![no_std]`, sans-IO, explicit allocator).
//!
//! ```text
//! blaze tree 3\n
//! <kind> <blake3 hex of the bytes> <length> <path>\n   one line a file, sorted by the path's bytes
//! ```

#![blaze::sans_io]

use core::fmt;

use blaze_own::{Alloc, AllocFailure, BTreeMap, FixedString, String, Vec, btree::Entry, cap};
use blaze_text::{Put, Show, Writes as _};

use crate::{Blake3, Cut};

/// The listing format's name and version, its first line.
pub const HEADER: &str = "blaze tree 3\n";

/// What a listed path is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    File,
    Exec,
    Link,
    /// A git submodule (gitlink, mode `0o160000`): its bytes are its 20-byte pinned commit SHA-1.
    Submodule,
}

impl Kind {
    pub const fn name(self) -> &'static str {
        match self {
            Kind::File => "file",
            Kind::Exec => "exec",
            Kind::Link => "link",
            Kind::Submodule => "submodule",
        }
    }

    pub fn named(name: &str) -> Option<Kind> {
        [Kind::File, Kind::Exec, Kind::Link, Kind::Submodule]
            .into_iter()
            .find(|it| it.name() == name)
    }

    fn bad_length(self, len: u64) -> Option<&'static str> {
        match self {
            Kind::Link if len == 0 => Some("is a link with an empty target"),
            Kind::Submodule if len != 20 => Some("is a submodule whose length is not 20 bytes"),
            Kind::File | Kind::Exec | Kind::Link | Kind::Submodule => None,
        }
    }
}

/// One borrowed entry for [`listing_in`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TreeEntry<'a> {
    pub path: &'a str,
    pub kind: Kind,
    pub blake3: Blake3,
    pub len: u64,
}

/// Why a tree failed the canonical `blaze tree 3` rules (zero heap allocation).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TreeProblem {
    Path { path: Cut, why: &'static str },
    Twice { path: Cut },
    Under { path: Cut, under: Cut },
    Alloc(AllocFailure),
}

impl Show for TreeProblem {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            TreeProblem::Path { path, why } => {
                out.str("the tree's path ").show(path).str(" ").str(why);
            }
            TreeProblem::Twice { path } => {
                out.str("the tree has the path ")
                    .show(path)
                    .str(" twice, or spelled two ways that a case-insensitive disk takes for one name");
            }
            TreeProblem::Under { path, under } => {
                out.str("the tree's ").show(under).str(" is under ").show(path).str(", which is a file");
            }
            TreeProblem::Alloc(failure) => {
                blaze_text::PutDisplay::put_display(out, failure);
            }
        }
    }
}

impl fmt::Display for TreeProblem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TreeProblem::Path { path, why } => write!(f, "the tree's path {path} {why}"),
            TreeProblem::Twice { path } => write!(
                f,
                "the tree has the path {path} twice, or spelled two ways that a case-insensitive disk takes for one name"
            ),
            TreeProblem::Under { path, under } => {
                write!(f, "the tree's {under} is under {path}, which is a file")
            }
            TreeProblem::Alloc(failure) => fmt::Display::fmt(failure, f),
        }
    }
}

impl core::error::Error for TreeProblem {}

/// Path restrictions shared by listed names and relative link targets.
pub(crate) fn bad_relative_path(path: &str) -> Option<&'static str> {
    if path.contains('\n') {
        return Some("has a newline");
    }
    if path.starts_with('/') {
        return Some("is absolute");
    }
    if path.contains('\0') {
        return Some("contains a NUL");
    }
    if path.contains('\\') {
        return Some("contains a backslash");
    }
    if path.split('/').any(|part| matches!(part.as_bytes(), [drive, b':', ..] if drive.is_ascii_alphabetic())) {
        return Some("has a drive-qualified part");
    }
    if path.split('/').any(|part| part.eq_ignore_ascii_case(".git")) {
        return Some("is in a `.git`, which is the repository's, not the tree's");
    }
    None
}

/// Why `path` cannot be listed, if it cannot.
pub fn bad_path(path: &str) -> Option<&'static str> {
    if let Some(why) = bad_relative_path(path) {
        return Some(why);
    }
    path.split('/').find_map(|part| match part {
        "" => Some("has an empty part"),
        "." | ".." => Some("has a `.` or `..` part"),
        _ => None,
    })
}

/// Borrowed proof of the path grammar. Uniqueness requires the entire tree.
#[derive(Clone, Copy)]
pub(crate) struct VerifiedTreePath<'p>(&'p str);

impl<'p> VerifiedTreePath<'p> {
    pub(crate) fn check(path: &'p str) -> Result<Self, &'static str> {
        match bad_path(path) {
            Some(why) => Err(why),
            None => Ok(Self(path)),
        }
    }

    pub(crate) fn as_str(&self) -> &'p str {
        self.0
    }
}

/// Unicode 16 D145, streamed without scratch space. On NFD input every
/// nonidentity mapping in FOLD emits only NFD starters (see table invariant
/// below). Inserting starters can split a sorted run but cannot disorder it,
/// so the final NFD pass is the identity.
fn folded_chars(path: &str) -> impl Iterator<Item = char> + '_ {
    blaze_unicode::nfd_chars(path).flat_map(|ch| {
        let mapping = casefold_char(ch);
        mapping.is_none().then_some(ch).into_iter().chain(mapping.unwrap_or("").chars())
    })
}

/// `path` folded for a caseless, normalization-insensitive compare (Unicode 16, D145).
pub fn fold_in<'a>(path: &str, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, AllocFailure> {
    let mut folded = String::try_with_capacity_in(path.len().min(4096), alloc)?;
    for ch in folded_chars(path) {
        folded.try_push(ch)?;
    }
    Ok(folded)
}

/// Full Unicode case-fold table lookup (statuses C and F of `CaseFolding.txt`).
pub fn casefold_char(ch: char) -> Option<&'static str> {
    match crate::casefold::FOLD.binary_search_by_key(&ch, |row| row.0) {
        Ok(at) => crate::casefold::FOLD.get(at).map(|row| row.1),
        Err(_) => None,
    }
}

enum Name<'p> {
    Dir { id: usize, spelling: &'p str, descendant: &'p str },
    File(&'p str),
}

/// Checks every canonical tree rule over `entries` (already sorted by path bytes).
pub fn check_in<'a>(entries: &[TreeEntry<'_>], alloc: Alloc<'a>) -> Result<(), TreeProblem> {
    verify_in(entries, alloc).map(|_| ())
}

/// Both constructors establish grammar, entry lengths and byte order before
/// interning names. A duplicate file is caught by the component check.
struct OrderedTree<'e, 'p>(&'e [TreeEntry<'p>]);

/// A collision-free tree. The borrow freezes both order and spelling for
/// the duration of encoding or digest computation.
pub(crate) struct VerifiedTree<'e, 'p>(&'e [TreeEntry<'p>]);

impl VerifiedTree<'_, '_> {
    pub(crate) fn digest(&self) -> [u8; 32] {
        let mut listing = blaze_ids::b3::Hasher::new();
        listing.update(HEADER.as_bytes());
        for entry in self.0 {
            hash_entry(&mut listing, entry);
        }
        listing.finalize()
    }
}

pub(crate) fn verify_in<'e, 'p>(
    entries: &'e [TreeEntry<'p>],
    alloc: Alloc<'_>,
) -> Result<VerifiedTree<'e, 'p>, TreeProblem> {
    let mut previous = None;
    for entry in entries {
        let path = VerifiedTreePath::check(entry.path).map_err(|why| TreeProblem::Path {
            path: Cut::of(entry.path.as_bytes()), why,
        })?;
        let why = entry.kind.bad_length(entry.len).or_else(|| {
            previous.is_some_and(|path: &str| path > entry.path)
                .then_some("is out of byte order")
        });
        if let Some(why) = why {
            return Err(TreeProblem::Path { path: Cut::of(entry.path.as_bytes()), why });
        }
        previous = Some(path.as_str());
    }
    verify_names_in(OrderedTree(entries), alloc)
}

fn verify_names_in<'e, 'p>(
    ordered: OrderedTree<'e, 'p>,
    alloc: Alloc<'_>,
) -> Result<VerifiedTree<'e, 'p>, TreeProblem> {
    let entries = ordered.0;
    // Intern components in listing order. The first conflicting entry determines the
    // diagnostic, including which descendant established a directory before a file.
    // Fold once per path and borrow keys from that storage, even for deep paths.
    with alloc = alloc {
        let mut folded = cap::Vec::try_with_capacity(entries.len().min(4096))
            .map_err(TreeProblem::Alloc)?;
        for entry in entries {
            folded.try_push(fold_in(entry.path, alloc).map_err(TreeProblem::Alloc)?)
                .map_err(|e| TreeProblem::Alloc(e.why))?;
        }
        let mut names = BTreeMap::new_in(alloc);
        for (entry, key) in entries.iter().zip(folded.iter()) {
            let path = entry.path;
            let mut parent = None;
            let mut start = 0usize;
            // NFD and full case folding preserve every slash.
            for (part, spelling) in key.as_str().split('/').zip(path.split('/')) {
                // Each spelling consumes a disjoint part of the borrowed
                // path. Advance across a separator only when one remains.
                let end = start.checked_add(spelling.len()).ok_or_else(|| TreeProblem::Path {
                    path: Cut::of(path.as_bytes()),
                    why: "has a component offset overflow",
                })?;
                let file = end == path.len();
                let id = names.len();
                match names.entry((parent, part)) {
                    Entry::Vacant(slot) => {
                        let name = if file { Name::File(path) } else { Name::Dir { id, spelling, descendant: path } };
                        slot.try_insert(name).map_err(|e| TreeProblem::Alloc(e.why))?;
                        parent = Some(id);
                    }
                    Entry::Occupied(slot) => match slot.get() {
                        Name::File(existing) if !file => {
                            return Err(TreeProblem::Under {
                                path: Cut::of(existing.as_bytes()),
                                under: Cut::of(path.as_bytes()),
                            });
                        }
                        Name::Dir { descendant, .. } if file => {
                            return Err(TreeProblem::Under {
                                path: Cut::of(path.as_bytes()),
                                under: Cut::of(descendant.as_bytes()),
                            });
                        }
                        Name::Dir { id, spelling: previous, .. } if *previous == spelling => {
                            parent = Some(*id);
                        }
                        Name::File(_) | Name::Dir { .. } => {
                            let prefix = path.as_bytes().get(..end).ok_or_else(|| TreeProblem::Path {
                                path: Cut::of(path.as_bytes()),
                                why: "has an invalid component boundary",
                            })?;
                            return Err(TreeProblem::Twice { path: Cut::of(prefix) });
                        }
                    },
                }
                if end < path.len() {
                    start = end + 1;
                }
            }
        }
        Ok(VerifiedTree(entries))
    }
}

/// The canonical `blaze tree 3` listing of `entries` (sorted by path first), allocated in `alloc`.
pub fn listing_in<'a>(
    entries: &mut [TreeEntry<'_>],
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, TreeProblem> {
    entries.sort_unstable_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));
    let verified = verify_in(entries, alloc)?;
    let mut out = String::new_in(alloc);
    out.try_push_str(HEADER).map_err(TreeProblem::Alloc)?;
    for entry in verified.0 {
        with_entry_parts(entry, |parts| {
            parts.into_iter().try_for_each(|part| out.try_push_str(part))
        }).map_err(TreeProblem::Alloc)?;
    }
    Ok(out.into_bytes())
}

/// One encoding for both the listing and the zero-copy reader's tree digest.
fn with_entry_parts<R>(entry: &TreeEntry<'_>, emit: impl FnOnce([&str; 8]) -> R) -> R {
    let hex = entry.blake3.hex();
    // u64::MAX is twenty decimal digits.
    let mut len = FixedString::<20>::new();
    len.int(entry.len);
    emit([entry.kind.name(), " ", hex.as_str(), " ", len.as_str(), " ", entry.path, "\n"])
}

pub(crate) fn hash_entry(hasher: &mut blaze_ids::b3::Hasher, entry: &TreeEntry<'_>) {
    with_entry_parts(entry, |parts| {
        for part in parts {
            hasher.update(part.as_bytes());
        }
    });
}

/// A malformed listing, or a tree that could not be validated. Line zero denotes
/// invalid UTF-8, diagnosed before interpreting the header.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ParseProblem {
    NoHeader,
    Line { line: usize, why: &'static str },
    Blake3 { line: usize, error: blaze_hex::DecodeError },
    Tree(TreeProblem),
}

impl Show for ParseProblem {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        blaze_text::PutDisplay::put_display(out, self);
    }
}

impl fmt::Display for ParseProblem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoHeader => write!(f, "the listing does not start `{}`", HEADER.trim_end()),
            Self::Line { line, why } => write!(f, "line {line} of the tree's listing {why}"),
            Self::Blake3 { line, error } => {
                write!(f, "line {line} of the tree's listing has no lower-case BLAKE3 of 64 digits: {error}")
            }
            Self::Tree(problem) => fmt::Display::fmt(problem, f),
        }
    }
}

impl core::error::Error for ParseProblem {}

/// Read exactly the encoding produced by [`listing_in`], borrowing paths from `bytes`.
/// Split on LF alone because tree 3 preserves CR and tabs as path bytes.
pub fn parse_in<'p, 'a>(
    bytes: &'p [u8],
    alloc: Alloc<'a>,
) -> Result<Vec<TreeEntry<'p>, Alloc<'a>>, ParseProblem> {
    let text = core::str::from_utf8(bytes)
        .map_err(|error| ParseProblem::Line {
            line: 0,
            why: if error.error_len().is_some() { "contains invalid UTF-8" } else { "ends in incomplete UTF-8" },
        })?;
    let body = text.strip_prefix(HEADER).ok_or(ParseProblem::NoHeader)?;
    let mut entries: Vec<TreeEntry<'p>, Alloc<'a>> = Vec::new_in(alloc);
    let mut rest = body;
    while !rest.is_empty() {
        let (line, next) = rest.split_once('\n').unwrap_or((rest, ""));
        rest = next;
        let line_no = entries.len() + 2;
        let refused = |why| ParseProblem::Line { line: line_no, why };
        let mut parts = line.splitn(3, ' ');
        let kind = parts
            .next()
            .and_then(Kind::named)
            .ok_or(refused("has no kind of file, exec, link or submodule"))?;
        let hex = parts.next().ok_or(refused("has no BLAKE3"))?;
        let blake3 = blaze_hex::decode_lower_array::<32>(hex.as_bytes())
            .map_err(|error| ParseProblem::Blake3 { line: line_no, error })?;
        let rest = parts.next().ok_or(refused("has no length"))?;
        let (len, path) = rest.split_once(' ').ok_or(refused("has no path"))?;
        if len.is_empty()
            || !len.bytes().all(|it| it.is_ascii_digit())
            || (len.len() > 1 && len.starts_with('0'))
        {
            return Err(refused("has no length in decimal digits with no leading zero"));
        }
        let len = len.bytes().try_fold(0u64, |n, digit| {
            n.checked_mul(10)?.checked_add(u64::from(digit - b'0'))
        }).ok_or(refused("has a length past 64 bits"))?;
        let path = VerifiedTreePath::check(path)
            .map_err(|_| refused("has a path a tree can't have"))?.as_str();
        if let Some(why) = kind.bad_length(len) {
            if kind == Kind::Link {
                return Err(ParseProblem::Tree(TreeProblem::Path {
                    path: Cut::of(path.as_bytes()), why,
                }));
            }
            return Err(refused(why));
        }
        if entries.last().is_some_and(|it| it.path.as_bytes() >= path.as_bytes()) {
            return Err(refused("is not after the line before it"));
        }
        entries.try_push(TreeEntry { path, kind, blake3: Blake3(blake3), len })
            .map_err(|e| ParseProblem::Tree(TreeProblem::Alloc(e.why)))?;
    }
    if !text.ends_with('\n') {
        return Err(ParseProblem::Line {
            line: entries.len() + 1,
            why: "does not end in a newline",
        });
    }
    verify_names_in(OrderedTree(&entries), alloc).map_err(ParseProblem::Tree)?;
    Ok(entries)
}

#[cfg(test)]
mod tests {
    use blaze_own::FixedString;
    use blaze_text::Put;

    use super::{HEADER, Kind, ParseProblem, TreeEntry, TreeProblem, check_in, listing_in, parse_in};
    use crate::{Blake3, must_ok};

    #[test]
    fn reachable_fold_mappings_preserve_nfd_and_separators() {
        let mut previous = None;
        for &(key, mapping) in crate::casefold::FOLD {
            assert!(previous < Some(key));
            previous = Some(key);
            assert_ne!(key, '/');
            assert!(!mapping.is_empty() && !mapping.contains('/'));
            let mut buf = [0u8; 4];
            if blaze_unicode::nfd_chars(key.encode_utf8(&mut buf)).eq(core::iter::once(key)) {
                assert!(mapping.chars().all(|ch| blaze_unicode::combining_class(ch) == 0));
                assert!(blaze_unicode::nfd_chars(mapping).eq(mapping.chars()));
            }
        }
    }

    fn file(path: &str) -> TreeEntry<'_> {
        TreeEntry { path, kind: Kind::File, blake3: Blake3([0xab; 32]), len: 0 }
    }

    fn listing(rows: &[(&str, &str)]) -> FixedString<512> {
        let mut out = FixedString::new();
        out.put_str("blaze tree 3\n");
        for &(kind, rest) in rows {
            out.put_str(kind);
            out.put_str(" abababababababababababababababababababababababababababababababab ");
            out.put_str(rest);
        }
        must_ok(out.text(), "fixture fits");
        out
    }

    #[test]
    fn listing_round_trips_borrowed_paths_and_all_modes() {
        let alloc = blaze_own::testing::heap().alloc();
        let empty = must_ok(listing_in(&mut [], alloc), "list empty tree");
        assert_eq!(empty.as_slice(), HEADER.as_bytes());
        assert!(must_ok(parse_in(&empty, alloc), "parse empty tree").is_empty());
        let mut entries = [
            TreeEntry { kind: Kind::Submodule, len: 20, ..file("v8") },
            TreeEntry { kind: Kind::Link, len: 1, ..file("d/l") },
            file(" a b\t\r"),
            TreeEntry { kind: Kind::Exec, len: u64::MAX, ..file("d/é") },
        ];
        let bytes = must_ok(listing_in(&mut entries, alloc), "list all modes");
        let expected = listing(&[("file", "0  a b\t\r\n"), ("link", "1 d/l\n"),
            ("exec", "18446744073709551615 d/é\n"), ("submodule", "20 v8\n")]);
        assert_eq!(bytes.as_slice(), expected.as_bytes());
        let mut parsed = must_ok(parse_in(&bytes, alloc), "parse all modes");
        assert_eq!(parsed.as_slice(), &entries[..]);
        assert!(bytes.as_slice().as_ptr_range().contains(&parsed[0].path.as_ptr()));
        let relisted = must_ok(listing_in(&mut parsed, alloc), "relist parsed entries");
        assert_eq!(relisted.as_slice(), bytes.as_slice());
    }

    #[test]
    fn empty_link_targets_cannot_be_listed_or_parsed() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut entries = [TreeEntry { kind: Kind::Link, ..file("l") }];
        assert!(matches!(listing_in(&mut entries, alloc), Err(TreeProblem::Path { .. })));
        let bytes = listing(&[("link", "0 l\n")]);
        assert!(matches!(parse_in(bytes.as_bytes(), alloc), Err(ParseProblem::Tree(TreeProblem::Path { .. }))));
    }

    #[test]
    fn parse_and_relist_propagate_allocation_failures() {
        let bytes = listing(&[("file", "0 é/a\n"), ("file", "0 é/b\n")]);
        let result = blaze_own::testing::every_failure(&blaze_own::testing::heap().alloc(), |allocator| {
            let erased = blaze_own::Erased::new(allocator);
            let alloc = erased.handle();
            let mut entries = parse_in(bytes.as_bytes(), alloc)?;
            let listing = listing_in(&mut entries, alloc).map_err(ParseProblem::Tree)?;
            assert_eq!(listing.as_slice(), bytes.as_bytes());
            Ok::<(), ParseProblem>(())
        });
        must_ok(result, "each failed allocation returns an error and releases prior allocations");
    }

    #[test]
    fn parse_refuses_noncanonical_lines_in_wire_order() {
        let alloc = blaze_own::testing::heap().alloc();
        assert!(matches!(parse_in(b"\xff", alloc), Err(ParseProblem::Line { line: 0, .. })));
        for text in ["", "blaze tree 3", "blaze tree 2\n", "blaze tree 3\r\n"] {
            assert!(matches!(parse_in(text.as_bytes(), alloc), Err(ParseProblem::NoHeader)));
        }
        for text in [
            "blaze tree 3\nfile ab 1 f\n",
            "blaze tree 3\nfile Abababababababababababababababababababababababababababababababab 1 f\n",
        ] {
            assert!(matches!(parse_in(text.as_bytes(), alloc), Err(ParseProblem::Blake3 { line: 2, .. })));
        }
        for text in [
            "blaze tree 3\n\n", "blaze tree 3\ndir\n", "blaze tree 3\nfile\n",
        ] {
            assert!(matches!(parse_in(text.as_bytes(), alloc), Err(ParseProblem::Line { line: 2, .. })), "{text:?}");
        }
        for text in [
            listing(&[("file", "1\n")]),
            listing(&[("file", " a\n")]),
            listing(&[("file", "+1 a\n")]),
            listing(&[("file", "01 a\n")]),
            listing(&[("file", "18446744073709551616 a\n")]),
            listing(&[("submodule", "19 a\n")]),
            listing(&[("file", "1 ../a\n")]),
            listing(&[("file", "1 a")]),
        ] {
            assert!(matches!(parse_in(text.as_bytes(), alloc), Err(ParseProblem::Line { line: 2, .. })), "{text:?}");
        }
        for text in [
            listing(&[("file", "1 b\n"), ("file", "1 a\n")]),
            listing(&[("file", "1 a\n"), ("file", "1 a\n")]),
        ] {
            assert!(matches!(parse_in(text.as_bytes(), alloc), Err(ParseProblem::Line { line: 3, .. })));
        }
    }

    #[test]
    fn tree_checks_components_and_reports_first_conflicting_entry() {
        let alloc = blaze_own::testing::heap().alloc();
        for path in ["", "/a", "a/", "a//b", ".", "x/..", "a/.GiT/b", "x/c:f", "a\0", "a\\b", "a\n"] {
            assert!(matches!(listing_in(&mut [file(path)], alloc), Err(TreeProblem::Path { .. })));
        }
        assert!(matches!(check_in(&[file("z"), file("a")], alloc), Err(TreeProblem::Path { .. })));
        for (a, b) in [("a", "a"), ("ß", "SS"), ("é/a", "e\u{301}/b"), ("a/ﬀ", "a/ff")] {
            assert!(matches!(listing_in(&mut [file(a), file(b)], alloc), Err(TreeProblem::Twice { .. })));
        }
        let aliases = listing(&[("file", "0 Z\n"), ("file", "0 s\n"),
            ("file", "0 z\n"), ("file", "0 ſ\n")]);
        assert!(matches!(parse_in(aliases.as_bytes(), alloc),
            Err(ParseProblem::Tree(TreeProblem::Twice { path })) if path.bytes() == b"z"));
        let nested = listing(&[("file", "0 SS/a!\n"), ("file", "0 SS/a/b\n"),
            ("link", "1 ß\n")]);
        assert!(matches!(parse_in(nested.as_bytes(), alloc),
            Err(ParseProblem::Tree(TreeProblem::Under { path, under }))
                if path.bytes() == "ß".as_bytes() && under.bytes() == b"SS/a!"));
        assert!(matches!(check_in(&[file("A"), file("a!"), file("a/b")], alloc),
            Err(TreeProblem::Under { path, under }) if path.bytes() == b"A" && under.bytes() == b"a/b"));
    }
}
