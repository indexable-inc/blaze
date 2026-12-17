//! Owned entries for the canonical [`blaze_pack::tree`] listing used by blaze-audit's
//! Git pins and [`crate::pack`]. Each file is listed by its BLAKE3 so two trees can
//! share the same file in the store.
//!
//! `length` is the file's length in decimal, with no leading zero: with it a lookup knows
//! how large each file is without reading any file.
//!
//! `kind` is `file`, `exec` (a file with any executable bit), `link` (a symlink, its bytes
//! where it points) or `submodule` (a gitlink `0o160000`, its bytes its 20-byte pinned commit
//! SHA-1). A path is `/`-separated UTF-8 with no empty, `.`, `..`, `.git` or `.bgit` part, drive
//! prefix, colon, NUL, backslash or newline. Directories are not listed, and no path is
//! twice or both a file and a directory, compared by Unicode canonical caseless match, so that no
//! listing written out on a case-insensitive file system (APFS, NTFS) puts a file under
//! another file or a symlink. [`parse`] refuses all of it as [`listing`] does. A change to any
//! of this is `blaze tree 4`.

use alloc::{alloc::Global, collections::TryReserveError, string::String, vec::Vec};
use core::fmt;

use blaze_own::{AllocFailure, DropWith, Erased, LinearGuard, blaze_int::Cast, cap::Vec as CapVec};
pub use blaze_pack::tree::Kind;
use blaze_pack::tree::{self, ParseProblem, TreeEntry, TreeProblem};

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
    Alloc(AllocFailure),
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
            TreeRefused::Line { line, why } => {
                fmt::Display::fmt(&ParseProblem::Line { line: *line, why: *why }, f)
            }
            TreeRefused::Blake3 { line, error } => {
                fmt::Display::fmt(&ParseProblem::Blake3 { line: *line, error: *error }, f)
            }
            TreeRefused::NoHeader => fmt::Display::fmt(&ParseProblem::NoHeader, f),
            TreeRefused::Alloc(failure) => fmt::Display::fmt(failure, f),
        }
    }
}

impl core::error::Error for TreeRefused {}

// TryReserveError's kind is unstable. For an empty buffer reserving exactly
// len, the requested layout distinguishes overflow from allocator refusal.
fn reserve_failure<T>(_error: TryReserveError, what: &'static str, len: usize) -> AllocFailure {
    match core::alloc::Layout::array::<T>(len) {
        Ok(layout) => AllocFailure::Refused { what, layout },
        Err(_) => AllocFailure::CapacityOverflow { what, len: 0, additional: len },
    }
}

fn tree_buffer<T>(what: &'static str, len: usize) -> Result<Vec<T>, TreeRefused> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(len).map_err(|error| TreeRefused::Alloc(reserve_failure::<T>(error, what, len)))?;
    Ok(buffer)
}

fn path_buffer(len: usize) -> Result<String, AllocFailure> {
    let mut path = String::new();
    path.try_reserve_exact(len).map_err(|error| reserve_failure::<u8>(error, "tree path", len))?;
    Ok(path)
}

fn cut_to_string(cut: blaze_pack::Cut) -> Result<String, AllocFailure> {
    // A Cut holds at most 96 bytes, each at worst replaced by one three-byte U+FFFD.
    let mut path = path_buffer(cut.bytes().len() * 3)?;
    for chunk in cut.as_str_lossy_chunks() {
        path.push_str(chunk.valid());
        if !chunk.invalid().is_empty() {
            path.push('\u{fffd}');
        }
    }
    Ok(path)
}

impl From<TreeProblem> for TreeRefused {
    fn from(problem: TreeProblem) -> Self {
        match problem {
            TreeProblem::Path { path, why } => cut_to_string(path).map(|path| Self::Path { path, why }),
            TreeProblem::Twice { path } => cut_to_string(path).map(|path| Self::Twice { path }),
            TreeProblem::Under { path, under } => cut_to_string(path).and_then(|path| {
                cut_to_string(under).map(|under| Self::Under { path, under })
            }),
            TreeProblem::Alloc(failure) => Err(failure),
        }
        .unwrap_or_else(Self::Alloc)
    }
}

impl From<ParseProblem> for TreeRefused {
    fn from(problem: ParseProblem) -> Self {
        match problem {
            ParseProblem::NoHeader => Self::NoHeader,
            ParseProblem::Line { line, why } => Self::Line { line, why },
            ParseProblem::Blake3 { line, error } => Self::Blake3 { line, error },
            ParseProblem::Tree(problem) => Self::from(problem),
        }
    }
}

pub(crate) fn metadata_part(part: &str) -> bool {
    let part = part.trim_end_matches([' ', '.']);
    part.eq_ignore_ascii_case(".git") || part.eq_ignore_ascii_case(".bgit")
}

fn bad_part(part: &str) -> Option<&'static str> {
    if metadata_part(part) {
        return Some("names repository metadata");
    }
    // Win32 strips trailing dots/spaces and interprets a colon as a stream separator.
    if part.contains(':') || part.ends_with([' ', '.']) {
        return Some("has a nonportable Windows component");
    }
    None
}

pub(crate) fn bad_path(path: &str) -> Option<&'static str> {
    tree::bad_path(path).or_else(|| path.split('/').find_map(bad_part))
}

// Bound both copies of the listing and the component index built by blaze-pack.
const MAX_ENTRIES: usize = Cast::<u32, usize>::widen(crate::unpack::Limits::REAL.pack.most_files);
const MAX_PATH: usize = Cast::<u16, usize>::widen(crate::unpack::Limits::REAL.pack.most_path);
pub(crate) const MAX_PATH_BYTES: usize = 32 << 20;
pub(crate) const MAX_COMPONENTS: usize = 2 << 20;

fn check_paths<'p>(
    paths: impl Iterator<Item = &'p str>,
    refused: impl Fn(usize, &str, &'static str) -> TreeRefused,
) -> Result<(), TreeRefused> {
    let mut bytes = 0;
    let mut components = 0;
    for (at, path) in paths.enumerate() {
        if at >= MAX_ENTRIES || path.len() > MAX_PATH {
            return Err(refused(at, path, "exceeds the tree entry or path limit"));
        }
        bytes += path.len();
        for part in path.split('/') {
            if let Some(why) = bad_part(part) {
                return Err(refused(at, path, why));
            }
            components += 1;
        }
        if bytes > MAX_PATH_BYTES || components > MAX_COMPONENTS {
            return Err(refused(at, path, "exceeds the tree path index limit"));
        }
    }
    Ok(())
}

/// The listing of `entries`, sorted in place by path first.
pub fn listing(entries: &mut [Entry]) -> Result<Vec<u8>, TreeRefused> {
    check_paths(entries.iter().map(|entry| entry.path.as_str()), |_, path, why| {
        TreeProblem::Path { path: blaze_pack::Cut::of(path.as_bytes()), why }.into()
    })?;
    entries.sort_unstable_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));
    let erased = Erased::new(Global);
    let alloc = erased.handle();
    let mut borrowed = LinearGuard::new(
        with alloc = alloc { CapVec::try_with_capacity(entries.len()) }.map_err(TreeRefused::Alloc)?,
        move |v: CapVec<TreeEntry<'_>>| v.drop_with(alloc),
    );
    with alloc = alloc {
        for entry in entries.iter() {
            borrowed.try_push(TreeEntry {
                path: &entry.path,
                kind: entry.kind,
                blake3: entry.blake3,
                len: entry.len,
            }).map_err(|refused| TreeRefused::Alloc(refused.why))?;
        }
    }
    let out = tree::listing_in(borrowed.as_mut_slice(), alloc)?;
    let mut bytes = tree_buffer("tree listing", out.len())?;
    bytes.extend_from_slice(out.as_slice());
    Ok(bytes)
}

/// The entries of a listing [`listing`] wrote, in its order; anything else is refused.
pub fn parse(bytes: &[u8]) -> Result<Vec<Entry>, TreeRefused> {
    // At most 97 non-path bytes per row (kind, hex, length, spaces and newline).
    if bytes.len() > tree::HEADER.len() + MAX_PATH_BYTES + 97 * MAX_ENTRIES {
        return Err(TreeRefused::Line { line: 0, why: "exceeds the tree listing limit" });
    }
    let body = bytes.strip_prefix(tree::HEADER.as_bytes()).ok_or(TreeRefused::NoHeader)?;
    let text = core::str::from_utf8(body).map_err(|error| TreeRefused::Line {
        line: 2 + body.iter().take(error.valid_up_to()).filter(|&&b| b == b'\n').count(),
        why: "is not UTF-8",
    })?;
    // A malformed row without three separators cannot yield an entry in parse_in.
    let paths = text.split_terminator('\n').map(|row| row.splitn(4, ' ').nth(3).unwrap_or(""));
    check_paths(paths, |at, _, why| TreeRefused::Line { line: at + 2, why })?;
    let erased = Erased::new(Global);
    let parsed = tree::parse_in(bytes, erased.handle())?;
    let mut entries = tree_buffer::<Entry>("tree entries", parsed.len())?;
    for entry in parsed.iter() {
        let mut path = path_buffer(entry.path.len()).map_err(TreeRefused::Alloc)?;
        path.push_str(entry.path);
        entries.push(Entry { path, kind: entry.kind, blake3: entry.blake3, len: entry.len });
    }
    Ok(entries)
}
