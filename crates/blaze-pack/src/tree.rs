//! Canonical `blaze tree 3` listing rules (`#![no_std]`, sans-IO, explicit allocator).
//!
//! ```text
//! blaze tree 3\n
//! <kind> <blake3 hex of the bytes> <length> <path>\n   one line a file, sorted by the path's bytes
//! ```

#![blaze::sans_io]

use core::fmt;

use blaze_own::{Alloc, AllocFailure, FixedString, String, Vec};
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
                let _ = blaze_text::PutDisplay::put_display(out, failure);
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
    None
}

/// Why `path` cannot be listed, if it cannot.
pub fn bad_path(path: &str) -> Option<&'static str> {
    if path.contains('\n') {
        return Some("has a newline");
    }
    if let Some(why) = bad_relative_path(path) {
        return Some(why);
    }
    path.split('/').find_map(|part| match part {
        "" => Some("has an empty part"),
        "." | ".." => Some("has a `.` or `..` part"),
        _ if part.eq_ignore_ascii_case(".git") => {
            Some("is in a `.git`, which is the repository's, not the tree's")
        }
        _ => None,
    })
}

/// `path` folded for a caseless, normalization-insensitive compare (Unicode 16, D145):
/// NFD -> full case fold (`casefold::FOLD`) -> NFD.
pub fn fold_in<'a>(path: &str, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, AllocFailure> {
    let mut folded = String::try_with_capacity_in(path.len(), alloc)?;
    for it in blaze_unicode::nfd_chars(path) {
        match casefold_char(it) {
            Some(text) => folded.try_push_str(text)?,
            None => folded.try_push(it)?,
        }
    }
    let mut decomposed = String::try_with_capacity_in(folded.len(), alloc)?;
    for ch in blaze_unicode::nfd_chars(folded.as_str()) {
        decomposed.try_push(ch)?;
    }
    Ok(decomposed)
}

/// Full Unicode case-fold table lookup (statuses C and F of `CaseFolding.txt`).
pub fn casefold_char(ch: char) -> Option<&'static str> {
    match crate::casefold::FOLD.binary_search_by_key(&ch, |row| row.0) {
        Ok(at) => Some(crate::casefold::FOLD[at].1),
        Err(_) => None,
    }
}

struct Name<'p, 'a> {
    path: &'p str,
    folded: String<Alloc<'a>>,
}

enum Conflict<'p> {
    Twice(&'p str),
    Under { file: &'p str, dir: &'p str },
}

impl Name<'_, '_> {
    // Slash is a normalization starter and case folding preserves component boundaries.
    fn parts(&self) -> impl Iterator<Item = (&str, &str)> {
        self.folded.as_str().split('/').zip(self.path.split('/'))
    }

    // Before the first conflict both spellings are identical, so a single raw offset
    // suffices even when folding expands a component (e.g. ß to ss).
    fn conflict<'n>(&'n self, other: &'n Self) -> Option<(&'n str, Conflict<'n>)> {
        let (mut folded_at, mut at) = (0, 0);
        for ((folded, a), (other_folded, b)) in self.parts().zip(other.parts()) {
            if folded != other_folded {
                return None;
            }
            let a_end = at + a.len();
            let b_end = at + b.len();
            folded_at += folded.len();
            let a_file = a_end == self.path.len();
            let b_file = b_end == other.path.len();
            if a != b || a_file || b_file {
                let conflict = match (a_file, b_file) {
                    (true, false) => Conflict::Under { file: self.path, dir: &other.path[..b_end] },
                    (false, true) => Conflict::Under { file: other.path, dir: &self.path[..a_end] },
                    (true, true) | (false, false) => Conflict::Twice(&other.path[..b_end]),
                };
                return Some((&self.folded.as_str()[..folded_at], conflict));
            }
            at = a_end + 1;
            folded_at += 1;
        }
        None
    }
}

/// Checks every canonical tree rule over `entries` (already sorted by path bytes).
pub fn check_in<'a>(entries: &[TreeEntry<'_>], alloc: Alloc<'a>) -> Result<(), TreeProblem> {
    let mut previous = None;
    for entry in entries {
        let why = bad_path(entry.path).or_else(|| {
            (entry.kind == Kind::Submodule && entry.len != 20)
                .then_some("is a submodule whose length is not 20 bytes")
        }).or_else(|| {
            previous.is_some_and(|path: &str| path > entry.path)
                .then_some("is out of byte order")
        });
        if let Some(why) = why {
            return Err(TreeProblem::Path { path: Cut::of(entry.path.as_bytes()), why });
        }
        previous = Some(entry.path);
    }
    let mut names: Vec<Name<'_, 'a>, Alloc<'a>> =
        Vec::try_with_capacity_in(entries.len(), alloc).map_err(TreeProblem::Alloc)?;
    for entry in entries {
        let folded = fold_in(entry.path, alloc).map_err(TreeProblem::Alloc)?;
        names.push(Name { path: entry.path, folded });
    }
    // Group siblings by folded component then spelling, with a file before its children.
    // A conflicting ancestor always precedes any conflicting descendant in byte order.
    // Keep the first pair on ties to preserve the canonical diagnostic across spellings.
    names.sort_unstable_by(|a, b| a.parts().cmp(b.parts()));
    let first = names
        .windows(2)
        .filter_map(|pair| pair[0].conflict(&pair[1]))
        .min_by(|a, b| a.0.cmp(b.0));
    match first {
        None => Ok(()),
        Some((_, Conflict::Twice(path))) => Err(TreeProblem::Twice { path: Cut::of(path.as_bytes()) }),
        Some((_, Conflict::Under { file, dir })) => {
            let under = entries
                .iter()
                .find(|it| it.path.starts_with(dir) && it.path[dir.len()..].starts_with('/'))
                .expect("directory prefix came from a tree entry");
            Err(TreeProblem::Under {
                path: Cut::of(file.as_bytes()),
                under: Cut::of(under.path.as_bytes()),
            })
        }
    }
}

/// The canonical `blaze tree 3` listing of `entries` (sorted by path first), allocated in `alloc`.
pub fn listing_in<'a>(
    entries: &mut [TreeEntry<'_>],
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, TreeProblem> {
    entries.sort_unstable_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));
    check_in(entries, alloc)?;
    let mut out = String::new_in(alloc);
    out.try_push_str(HEADER).map_err(TreeProblem::Alloc)?;
    for entry in entries.iter() {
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
