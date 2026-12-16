//! Owned entries for the canonical [`blaze_pack::tree`] listing used by blaze-audit's
//! Git pins and [`crate::pack`]. Each file is listed by its BLAKE3 so two trees can
//! share the same file in the store.
//!
//! `length` is the file's length in decimal, with no leading zero: with it a lookup knows
//! how large each file is without reading any file.
//!
//! `kind` is `file`, `exec` (a file with any executable bit), `link` (a symlink, its bytes
//! where it points) or `submodule` (a gitlink `0o160000`, its bytes its 20-byte pinned commit
//! SHA-1). A path is `/`-separated UTF-8 with no empty, `.`, `..` or `.git` part, drive
//! prefix, NUL, backslash or newline. Directories are not listed, and no path is
//! twice or both a file and a directory, compared by Unicode canonical caseless match, so that no
//! listing written out on a case-insensitive file system (APFS, NTFS) puts a file under
//! another file or a symlink. [`parse`] refuses all of it as [`listing`] does. A change to any
//! of this is `blaze tree 4`.

use alloc::{borrow::ToOwned, string::String, vec::Vec};
use core::fmt;

use blaze_own::Alloc;
pub use blaze_pack::tree::Kind;
use blaze_pack::tree::{self, TreeEntry, TreeProblem};

use crate::digest::Blake3;

/// One line of a listing.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Entry {
    pub path: String,
    pub kind: Kind,
    pub blake3: Blake3,
    pub len: u64,
}

/// Why a tree could not be listed or parsed. Path diagnostics retain the first
/// 96 bytes, replacing any partial final character with U+FFFD.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TreeRefused {
    /// A path with a forbidden component, character or prefix.
    Path {
        path: String,
        why: &'static str,
    },
    /// Two entries, or two directories entries are under, whose paths are one path to a
    /// case- and normalization-insensitive disk but are spelled differently (or the
    /// same: an entry listed twice). `path` is one spelling.
    Twice {
        path: String,
    },
    /// `path` is a file and `under` is listed beneath it after Unicode folding.
    Under {
        path: String,
        under: String,
    },
    /// A listing's line `line` (from 1) is not `<kind> <hex> <len> <path>`, or is out of order.
    Line {
        line: usize,
        why: &'static str,
    },
    /// A listing's line `line` (from 1) has no BLAKE3 of 64 lowercase hex digits.
    Blake3 {
        line: usize,
        error: blaze_hex::DecodeError,
    },
    NoHeader,
    Alloc(blaze_own::AllocFailure),
}

impl fmt::Display for TreeRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TreeRefused::Path { path, why } => write!(f, "the tree's path {path:?} {why}"),
            TreeRefused::Twice { path } => {
                write!(
                    f,
                    "the tree has the path {path:?} twice, or spelled two ways that a case-insensitive disk takes for one name"
                )
            }
            TreeRefused::Under { path, under } => {
                write!(f, "the tree's {under:?} is under {path:?}, which is a file")
            }
            TreeRefused::Line { line, why } => write!(f, "line {line} of the tree's listing {why}"),
            TreeRefused::Blake3 { line, error } => {
                write!(f, "line {line} of the tree's listing has no lower-case BLAKE3 of 64 digits: {error}")
            }
            TreeRefused::Alloc(failure) => fmt::Display::fmt(failure, f),
            TreeRefused::NoHeader => {
                write!(f, "the listing does not start `{}`", tree::HEADER.trim_end())
            }
        }
    }
}

impl core::error::Error for TreeRefused {}

// A 96-byte diagnostic prefix can end in the middle of a UTF-8 character.
fn cut_to_string(cut: blaze_pack::Cut) -> String {
    let mut path = String::with_capacity(cut.bytes().len());
    for chunk in cut.as_str_lossy_chunks() {
        path.push_str(chunk.valid());
        if !chunk.invalid().is_empty() {
            path.push('\u{fffd}');
        }
    }
    path
}

impl From<TreeProblem> for TreeRefused {
    fn from(problem: TreeProblem) -> Self {
        match problem {
            TreeProblem::Path { path, why } => Self::Path { path: cut_to_string(path), why },
            TreeProblem::Twice { path } => Self::Twice { path: cut_to_string(path) },
            TreeProblem::Under { path, under } => Self::Under {
                path: cut_to_string(path),
                under: cut_to_string(under),
            },
            TreeProblem::Alloc(failure) => Self::Alloc(failure),
        }
    }
}

fn with_tree_entries<R>(
    entries: &[Entry],
    run: impl FnOnce(&mut [TreeEntry<'_>], Alloc<'_>) -> Result<R, TreeProblem>,
) -> Result<R, TreeRefused> {
    let mut borrowed: Vec<TreeEntry<'_>> = entries
        .iter()
        .map(|entry| TreeEntry {
            path: &entry.path,
            kind: entry.kind,
            blake3: entry.blake3,
            len: entry.len,
        })
        .collect();
    // Give pack the same global allocator as the entry buffer, including in no_std builds.
    let erased = blaze_own::Erased::new(*borrowed.allocator());
    run(borrowed.as_mut_slice(), erased.handle()).map_err(TreeRefused::from)
}

/// The listing of `entries`, sorted in place by path first.
pub fn listing(entries: &mut [Entry]) -> Result<Vec<u8>, TreeRefused> {
    entries.sort_unstable_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));
    with_tree_entries(entries, |borrowed, alloc| {
        let out = tree::listing_in(borrowed, alloc)?;
        let len = out.len();
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(len).map_err(|_| match core::alloc::Layout::array::<u8>(len) {
            Ok(layout) => TreeProblem::Alloc(blaze_own::AllocFailure::Refused {
                what: "tree listing",
                layout,
            }),
            Err(_) => TreeProblem::Alloc(blaze_own::AllocFailure::CapacityOverflow {
                what: "tree listing",
                len: 0,
                additional: len,
            }),
        })?;
        bytes.extend_from_slice(out.as_slice());
        Ok(bytes)
    })
}

/// The entries of a listing [`listing`] wrote, in its order; anything else is refused.
pub fn parse(bytes: &[u8]) -> Result<Vec<Entry>, TreeRefused> {
    let text = core::str::from_utf8(bytes)
        .map_err(|_| TreeRefused::Line { line: 0, why: "is not UTF-8" })?;
    let body = text.strip_prefix(tree::HEADER).ok_or(TreeRefused::NoHeader)?;
    let mut entries: Vec<Entry> = Vec::new(); // alloc: once a tree read
    for (at, line) in body.split_terminator('\n').enumerate() {
        let line_no = at + 2;
        let refused = |why| TreeRefused::Line { line: line_no, why };
        let mut parts = line.splitn(3, ' ');
        let kind = parts
            .next()
            .and_then(Kind::named)
            .ok_or(refused("has no kind of file, exec, link or submodule"))?;
        let hex = parts.next().ok_or(refused("has no BLAKE3"))?;
        let blake3 = blaze_hex::decode_lower_array::<32>(hex.as_bytes())
            .map_err(|error| TreeRefused::Blake3 { line: line_no, error })?;
        let rest = parts.next().ok_or(refused("has no length"))?;
        let (len, path) = rest.split_once(' ').ok_or(refused("has no path"))?;
        if len.is_empty()
            || !len.bytes().all(|it| it.is_ascii_digit())
            || (len.len() > 1 && len.starts_with('0'))
        {
            return Err(refused("has no length in decimal digits with no leading zero"));
        }
        let len: u64 = len.parse().map_err(|_| refused("has a length past 64 bits"))?;
        if kind == Kind::Submodule && len != 20 {
            return Err(refused("is a submodule whose length is not 20 bytes"));
        }
        if tree::bad_path(path).is_some() {
            return Err(refused("has a path a tree can't have"));
        }
        if entries.last().is_some_and(|it| it.path.as_bytes() >= path.as_bytes()) {
            return Err(refused("is not after the line before it"));
        }
        entries.push(Entry { path: path.to_owned(), kind, blake3: Blake3(blake3), len }); // alloc: once an entry
    }
    if !text.ends_with('\n') {
        return Err(TreeRefused::Line {
            line: body.lines().count() + 1,
            why: "does not end in a newline",
        });
    }
    // The rules a listing is written under, over what was read: a listing that is not one
    // [`listing`] could write is never written out (a file under a symlink).
    with_tree_entries(&entries, |borrowed, alloc| tree::check_in(borrowed, alloc))?;
    Ok(entries)
}
