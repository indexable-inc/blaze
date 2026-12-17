//! A commit's files: its tree walked from an [`Index`](crate::Index), each file handed out with its path,
//! mode and the blob to read. A name that could leave the checkout or mean something to git (`..`, `.`, `.git`
//! in any case, a slash or backslash) is refused naming its path. Sibling names are compared
//! using per-character Unicode lowercase without normalization. Paths retain their original UTF-8.
//! A submodule (mode `0o160000`,
//! a gitlink) is handed out as [`Mode::Submodule`] carrying its pinned commit [`Oid`] with
//! `object: None`, since its commit lives in another repository rather than this pack.

#![blaze::sans_io]

use core::{alloc::Allocator, fmt};

use blaze_own::{AllocFailure, Vec, planted::Planted};

use crate::{
    oid::{Kind, Oid},
    pack::{Found, PackError, PackWhy, PlantedIndex},
    plant::GitFetchPlant,
};

/// How much a tree may hold: every field is the caller's choice, [`Limits::SHIPPED`] the values
/// a real repository is walked under (D165).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// The most files handed out. Also budgets up to most_depth directory visits per file slot
    /// (at least one slot), including directories that contain no files.
    pub most_files: u32,
    /// The most bytes of one path.
    pub most_path: u16,
    /// The most directories deep: a directory of `k` components past it is refused.
    pub most_depth: u16,
}

impl Limits {
    /// For real repositories: 200,000 files, 4 KiB paths, 128 directories deep (blaze-fetch's
    /// `Limits::REAL` names the same values).
    pub const SHIPPED: Limits = Limits { most_files: 200_000, most_path: 4096, most_depth: 128 };
}

/// A file's mode.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    File,
    Exec,
    /// A symbolic link: its bytes are the target, for the caller to check before making it.
    Symlink,
    /// A gitlink (mode `0o160000`): a submodule pinned to `oid` in another repository.
    /// There is no blob in this pack (`File::object` is `None`).
    Submodule,
}

/// One file (or gitlink submodule) of the tree.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct File<'a> {
    /// `/`-separated, relative, each part checked.
    pub path: &'a str,
    pub mode: Mode,
    pub oid: Oid,
    /// The blob: its size, and what [`Index::read`](crate::Index::read) takes.
    /// `None` for [`Mode::Submodule`].
    pub object: Option<Found>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TreeWhy {
    /// The object is missing from the pack.
    Missing { oid: Oid },
    /// The object is of another kind than the walk needs.
    NotKind { oid: Oid, want: Kind },
    /// The commit has no `tree` line first.
    Commit,
    /// A tree entry is cut short or has no `mode name\0id` shape.
    Entry,
    /// An unsafe, nonportable or colliding path component.
    Name,
    Mode { mode: u32 },
    PathOver { most: u16 },
    FilesOver { most: u32 },
    DepthOver { most: u16 },
    /// A tree or commit whose bytes did not read back from the pack.
    Read(PackWhy),
    Alloc(AllocFailure),
}

/// A refused tree: the path it was found at (cut to 96 bytes) and why.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct TreeError {
    path: [u8; 96],
    len: usize,
    utf8: Option<core::str::Utf8Error>,
    pub why: TreeWhy,
}

impl TreeError {
    pub fn new_for_store(path: &[u8], why: TreeWhy) -> TreeError {
        TreeError::new(path, why)
    }

    fn new(path: &[u8], why: TreeWhy) -> TreeError {
        let mut copy = [0u8; 96];
        let len = path.len().min(copy.len());
        copy[..len].copy_from_slice(&path[..len]);
        TreeError { path: copy, len, utf8: None, why }
    }

    fn child(parent: &[u8], name: &[u8], why: TreeWhy) -> TreeError {
        let mut error = TreeError::new(parent, why);
        let mut len = error.len;
        if len > 0 && len < error.path.len() {
            error.path[len] = b'/';
            len += 1;
        }
        let take = name.len().min(error.path.len() - len);
        error.path[len..len + take].copy_from_slice(&name[..take]);
        error.len = len + take;
        error
    }

    /// The path's bytes, as far as kept.
    pub fn path(&self) -> &[u8] {
        &self.path[..self.len]
    }
}

impl fmt::Display for TreeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("git tree at `")?;
        for &b in self.path() {
            match b {
                b' '..=b'~' => write!(f, "{}", char::from(b))?,
                _ => write!(f, "\\x{b:02x}")?,
            }
        }
        f.write_str("`: ")?;
        match self.why {
            TreeWhy::Missing { oid } => write!(f, "object {oid} is not in the pack"),
            TreeWhy::NotKind { oid, want } => write!(f, "object {oid} is no {}", want.name()),
            TreeWhy::Commit => f.write_str("the commit has no tree"),
            TreeWhy::Entry => f.write_str("a tree entry with no `mode name\\0id` shape"),
            TreeWhy::Name => f.write_str("an unsafe, nonportable or colliding path component"),
            TreeWhy::Mode { mode } => write!(f, "mode {mode:o}, no file, link, submodule or directory"),
            TreeWhy::PathOver { most } => write!(f, "a path longer than the most allowed, {most} bytes"),
            TreeWhy::FilesOver { most } => write!(f, "more files than the most allowed, {most}"),
            TreeWhy::DepthOver { most } => write!(f, "directories deeper than the most allowed, {most}"),
            TreeWhy::Read(why) => write!(f, "{}", PackError { entry: None, at: 0, why }),
            TreeWhy::Alloc(e) => write!(f, "{e}"),
        }
    }
}

impl fmt::Debug for TreeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TreeError({self})")
    }
}

impl core::error::Error for TreeError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(self.utf8.as_ref()?)
    }
}

/// One directory being walked: its bytes, the next entry's offset, and its path's length.
struct Open<B: Allocator> {
    tree: Vec<u8, B>,
    pos: usize,
    path_len: usize,
}

/// Walks `commit`'s tree using `read_object` (which reads `Kind::Commit` and `Kind::Tree` objects
/// by [`Oid`], verified again here before parsing) and invokes `visit(path, mode, oid)` for every file entry in
/// deterministic git tree order. Shares the exact entry parsing, path validation, and limits
/// enforcement with [`files`].
pub fn walk_with<B: Allocator + Copy>(
    commit: Oid,
    limits: Limits,
    alloc: B,
    mut read_object: impl FnMut(Oid, Kind, &[u8], &mut Vec<u8, B>) -> Result<(), TreeError>,
    mut visit: impl FnMut(&str, Mode, Oid) -> Result<(), TreeError>,
) -> Result<(), TreeError> {
    walk(
        &mut (), commit, limits, alloc, blaze_own::planted::NoPlant,
        |_, oid, kind, path, out| {
            read_object(oid, kind, path, out)?;
            if crate::oid_of(kind, out) != oid {
                return Err(TreeError::new(path, TreeWhy::Read(PackWhy::Id { want: oid })));
            }
            Ok(())
        },
        |_, path, mode, oid| visit(path, mode, oid),
    )
}

/// Every file of `commit`'s tree, handed to `visit` in tree order: its path, mode and the
/// object to read ([`Index::read`](crate::Index::read)). Only the trees on the path being
/// walked are held. The walk's plant is the index's ([`PlantedIndex::plant`]): `NoPlant` for a
/// shipped [`Index`](crate::Index).
pub fn files<A: Allocator + Clone, B: Allocator + Clone, P: Planted<GitFetchPlant>>(
    index: &mut PlantedIndex<'_, A, P>,
    commit: Oid,
    limits: Limits,
    alloc: B,
    mut visit: impl FnMut(File<'_>),
) -> Result<(), TreeError> {
    let plant = index.plant();
    walk(index, commit, limits, alloc, plant, object::<A, B, P>, |index, path, mode, oid| {
        let object = match mode {
            Mode::Submodule => None,
            Mode::File | Mode::Exec | Mode::Symlink => Some(find(index, oid, Kind::Blob, path.as_bytes())?),
        };
        visit(File { path, mode, oid, object });
        Ok(())
    })
}

fn walk<S, B: Allocator + Clone>(
    source: &mut S,
    commit: Oid,
    limits: Limits,
    alloc: B,
    plant: impl Planted<GitFetchPlant>,
    mut read: impl FnMut(&mut S, Oid, Kind, &[u8], &mut Vec<u8, B>) -> Result<(), TreeError>,
    mut visit: impl FnMut(&mut S, &str, Mode, Oid) -> Result<(), TreeError>,
) -> Result<(), TreeError> {
    let at_root = |why| TreeError::new(b"", why);
    let mut body = Vec::new_in(alloc.clone());
    read(source, commit, Kind::Commit, b"", &mut body)?;
    let root = body
        .strip_prefix(b"tree ")
        .and_then(|rest| rest.get(..41))
        .and_then(|line| line.strip_suffix(b"\n"))
        .and_then(Oid::parse_hex)
        .ok_or(at_root(TreeWhy::Commit))?;
    drop(body);
    let storage = blaze_own::Erased::new(&alloc);
    let mut path = crate::scratch::<u8>(storage.handle());
    let mut stack = crate::scratch::<Open<B>>(storage.handle());
    // Each file can consume at most most_depth ancestors. Charge even empty
    // directories, so repeated references to empty subtrees cannot escape the budget.
    let mut dirs_left = u64::from(limits.most_files.max(1)) * u64::from(limits.most_depth);
    let mut files_left = limits.most_files;
    let mut open = |source: &mut S, oid: Oid, path: &[u8], depth: usize| -> Result<Open<B>, TreeError> {
        let mut tree = Vec::new_in(alloc.clone());
        read(source, oid, Kind::Tree, path, &mut tree)?;
        let mut remaining = tree.as_slice();
        let mut names = crate::scratch::<&str>(storage.handle());
        while !remaining.is_empty() {
            let (mode, bytes, _, next) = entry(remaining).ok_or_else(|| TreeError::new(path, TreeWhy::Entry))?;
            remaining = &remaining[next..];
            let refuse = |why| TreeError::child(path, bytes, why);
            if path.len() + usize::from(!path.is_empty()) + bytes.len() > usize::from(limits.most_path) {
                return Err(refuse(TreeWhy::PathOver { most: limits.most_path }));
            }
            let name = core::str::from_utf8(bytes).map_err(|cause| TreeError {
                utf8: Some(cause),
                ..refuse(TreeWhy::Name)
            })?;
            if !good_name(name, plant) {
                return Err(refuse(TreeWhy::Name));
            }
            if mode == 0o040000 {
                if depth >= usize::from(limits.most_depth) {
                    return Err(refuse(TreeWhy::DepthOver { most: limits.most_depth }));
                }
                dirs_left = dirs_left.checked_sub(1)
                    .ok_or_else(|| refuse(TreeWhy::FilesOver { most: limits.most_files }))?;
            } else {
                files_left = files_left.checked_sub(1)
                    .ok_or_else(|| refuse(TreeWhy::FilesOver { most: limits.most_files }))?;
            }
            with alloc = storage.handle() { names.try_push(name) }
                .map_err(|r| refuse(TreeWhy::Alloc(r.why)))?;
        }
        // Check every sibling before delivering any, including symlink/directory
        // conflicts. Keep the original bytes in Git order for the actual walk.
        names.as_mut_slice().sort_unstable_by(|a, b| folded(a).cmp(folded(b)));
        for pair in names.as_slice().windows(2) {
            if folded(pair[0]).eq(folded(pair[1])) {
                return Err(TreeError::child(path, pair[1].as_bytes(), TreeWhy::Name));
            }
        }
        drop(names);
        Ok(Open { tree, pos: 0, path_len: path.len() })
    };
    let first = open(source, root, b"", 0)?;
    with alloc = storage.handle() { stack.try_push(first) }
        .map_err(|r| at_root(TreeWhy::Alloc(r.why)))?;
    while let Some(top) = stack.as_mut_slice().last_mut() {
        if top.pos == top.tree.len() {
            drop(stack.pop());
            continue;
        }
        let base = top.path_len;
        path.truncate(base);
        let (mode, name, oid, next) = entry(&top.tree[top.pos..])
            .ok_or_else(|| TreeError::new(path.as_slice(), TreeWhy::Entry))?;
        top.pos += next;
        if base > 0 {
            with alloc = storage.handle() { path.try_push(b'/') }
                .map_err(|r| TreeError::new(&[], TreeWhy::Alloc(r.why)))?;
        }
        with alloc = storage.handle() { path.try_extend_from_slice(name) }
            .map_err(|e| TreeError::new(&[], TreeWhy::Alloc(e)))?;
        let refuse = |why| TreeError::new(path.as_slice(), why);
        let mode = match mode {
            0o040000 => {
                let child = open(source, oid, path.as_slice(), stack.len())?;
                with alloc = storage.handle() { stack.try_push(child) }
                    .map_err(|r| refuse(TreeWhy::Alloc(r.why)))?;
                continue;
            }
            0o100644 | 0o100664 => Mode::File,
            0o100755 => Mode::Exec,
            0o120000 => Mode::Symlink,
            0o160000 => Mode::Submodule,
            mode => return Err(refuse(TreeWhy::Mode { mode })),
        };
        let text = core::str::from_utf8(path.as_slice()).map_err(|cause| TreeError {
            utf8: Some(cause),
            ..refuse(TreeWhy::Name)
        })?;
        visit(source, text, mode, oid)?;
    }
    Ok(())
}

fn find<A: Allocator + Clone, P: Planted<GitFetchPlant>>(
    index: &PlantedIndex<'_, A, P>,
    oid: Oid,
    want: Kind,
    path: &[u8],
) -> Result<Found, TreeError> {
    let found = index.find(&oid).ok_or(TreeError::new(path, TreeWhy::Missing { oid }))?;
    if found.kind != want {
        return Err(TreeError::new(path, TreeWhy::NotKind { oid, want }));
    }
    Ok(found)
}

/// The object `oid`, of kind `want`, read whole into `out`.
fn object<A: Allocator + Clone, B: Allocator, P: Planted<GitFetchPlant>>(
    index: &mut PlantedIndex<'_, A, P>,
    oid: Oid,
    want: Kind,
    path: &[u8],
    out: &mut Vec<u8, B>,
) -> Result<(), TreeError> {
    let found = find(index, oid, want, path)?;
    index.read_vec(found, out).map_err(|e| TreeError::new(path, TreeWhy::Read(e.why)))
}

/// One tree entry: its mode, name, id and length.
fn entry(bytes: &[u8]) -> Option<(u32, &[u8], Oid, usize)> {
    let space = bytes.iter().position(|&b| b == b' ')?;
    let digits = &bytes[..space];
    if digits.is_empty() || digits.len() > 6 || !digits.iter().all(|b| (b'0'..=b'7').contains(b)) {
        return None;
    }
    let mode = digits.iter().fold(0u32, |m, &b| m * 8 + u32::from(b - b'0'));
    let nul = space + 1 + bytes[space + 1..].iter().position(|&b| b == 0)?;
    let name = &bytes[space + 1..nul];
    let id = bytes.get(nul + 1..nul + 21)?;
    let mut oid = [0u8; 20];
    oid.copy_from_slice(id);
    Some((mode, name, Oid(oid), nul + 21))
}

fn folded(name: &str) -> impl Iterator<Item = char> + '_ {
    name.chars().flat_map(char::to_lowercase)
}

fn good_name(name: &str, plant: impl Planted<GitFetchPlant>) -> bool {
    if name == ".." && plant.has(GitFetchPlant::ParentNameTaken) {
        return true;
    }
    if name.is_empty()
        || name.ends_with('.')
        || name.ends_with(' ')
        || name.eq_ignore_ascii_case("git~1")
        || name.bytes().any(|b| b.is_ascii_control() || matches!(b, b'/' | b'\\' | b':' | b'"' | b'*' | b'?' | b'<' | b'>' | b'|'))
    {
        return false;
    }
    // Strip ignorable characters only when checking for aliases of Git's metadata directory.
    if name.chars()
        .filter(|&c| !matches!(c,
            '\u{ad}' | '\u{34f}' | '\u{61c}' | '\u{200b}'..='\u{200f}' | '\u{202a}'..='\u{202e}'
            | '\u{2060}'..='\u{206f}' | '\u{fe00}'..='\u{fe0f}' | '\u{feff}'
        ))
        .map(|c| c.to_ascii_lowercase())
        .eq(".git".chars())
    {
        return false;
    }
    // Win32 resolves these stems as devices even with an extension.
    let stem = name.split_once('.').map_or(name, |(stem, _)| stem).trim_end_matches(' ');
    if ["con", "prn", "aux", "nul", "conin$", "conout$"].iter().any(|s| stem.eq_ignore_ascii_case(s)) {
        return false;
    }
    if let Some(prefix) = stem.get(..3) {
        if prefix.eq_ignore_ascii_case("com") || prefix.eq_ignore_ascii_case("lpt") {
            return !matches!(&stem[3..], "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" | "¹" | "²" | "³");
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::oid_of;

    #[test]
    fn portable_components() {
        let plant = blaze_own::planted::NoPlant;
        for name in [
            "C:dir", "foo:bar", ".git.", "GIT~1", ".GiT", ".G\u{200c}it", "\u{feff}.git", ".git\u{202e}",
            ".g\u{2060}it", ".gi\u{ad}t", ".\u{34f}git", ".git\u{61c}", ".g\u{fe0f}it",
            "NUL.txt", "com1", "COM¹.txt", "lpt²", "LpT³", "a\0b", "a\x7fb", ".. ",
        ] {
            assert!(!good_name(name, plant), "{name:?}");
        }
        for name in ["console.rs", ".gitignore", "café", "cafe\u{301}", "日本語", "a\u{200c}b"] {
            assert!(good_name(name, plant), "{name:?}");
        }
        assert!(folded("CAFÉ").eq(folded("café")));
        assert!(folded("İ").eq(folded("i\u{307}")));
        assert!(!folded("café").eq(folded("cafe\u{301}")));
    }

    #[test]
    fn preflight_reports_the_bounded_entry_path() {
        let run = |head: &[u8], limits: Limits| {
            let heap = blaze_own::testing::heap().alloc();
            let mut child = crate::scratch::<u8>(heap);
            let mut root = crate::scratch::<u8>(heap);
            with alloc = heap {
                child.extend_from_slice(head);
                child.extend_from_slice(&[1; 20]);
                root.extend_from_slice(b"40000 src\0");
                root.extend_from_slice(&oid_of(Kind::Tree, child.as_slice()).0);
            }
            let body = std::format!("tree {}\n", oid_of(Kind::Tree, root.as_slice()));
            walk_with(
                oid_of(Kind::Commit, body.as_bytes()),
                limits,
                heap,
                |_, kind, path, out| {
                    let bytes: &[u8] = match kind {
                        Kind::Commit => body.as_bytes(),
                        Kind::Tree if path.is_empty() => root.as_slice(),
                        Kind::Tree => child.as_slice(),
                        Kind::Blob | Kind::Tag => panic!("unexpected read"),
                    };
                    out.try_extend_from_slice(bytes).map_err(|e| TreeError::new(path, TreeWhy::Alloc(e)))
                },
                |_, _, _| panic!("invalid entry delivered"),
            )
            .expect_err("preflight must fail")
        };
        let limits = Limits::SHIPPED;
        let file = b"100644 a\0";
        assert_eq!(run(file, Limits { most_path: 2, ..limits }).path(), b"src");
        assert_eq!(run(file, Limits { most_path: 4, ..limits }).path(), b"src/a");
        assert_eq!(run(file, Limits { most_files: 0, ..limits }).path(), b"src/a");
        assert_eq!(run(b"40000 sub\0", Limits { most_depth: 1, ..limits }).path(), b"src/sub");
        assert_eq!(run(b"100644 ..\0", limits).path(), b"src/..");
        let invalid = run(b"100644 \xff\0", limits);
        assert_eq!(invalid.path(), b"src/\xff");
        assert!(core::error::Error::source(&invalid).is_some());
        let error = TreeError::child(&[b'x'; 94], b"abc", TreeWhy::Name);
        assert_eq!(&error.path()[94..], b"/a");
        assert_eq!(TreeError::child(&[b'x'; 100], b"a", TreeWhy::Name).path(), &[b'x'; 96]);
    }

    #[test]
    fn validate_before_visiting() {
        let heap = blaze_own::testing::heap().alloc();
        let mut tree = crate::scratch::<u8>(heap);
        with alloc = heap {
            for head in [&b"120000 Link\0"[..], b"100644 other\0", b"40000 link\0"] {
                tree.extend_from_slice(head);
                tree.extend_from_slice(&[1; 20]);
            }
        }
        let root = oid_of(Kind::Tree, tree.as_slice());
        let body = std::format!("tree {root}\n\n");
        let commit = oid_of(Kind::Commit, body.as_bytes());
        let run = |want: Oid, commit_bytes: &[u8], tree_bytes: &[u8], limits: Limits| {
            walk_with(
                want,
                limits,
                heap,
                |_, kind, path, out| {
                    let bytes = match kind {
                        Kind::Commit => commit_bytes,
                        Kind::Tree => tree_bytes,
                        Kind::Blob | Kind::Tag => panic!("unexpected read"),
                    };
                    out.try_extend_from_slice(bytes).map_err(|e| TreeError::new(path, TreeWhy::Alloc(e)))
                },
                |_, _, _| panic!("invalid directory delivered"),
            )
            .map_err(|e| e.why)
        };
        let limits = Limits::SHIPPED;
        assert_eq!(run(commit, body.as_bytes(), tree.as_slice(), limits), Err(TreeWhy::Name));
        assert_eq!(run(commit, b"", tree.as_slice(), limits), Err(TreeWhy::Read(PackWhy::Id { want: commit })));
        assert_eq!(run(commit, body.as_bytes(), b"", limits), Err(TreeWhy::Read(PackWhy::Id { want: root })));
        let malformed = std::format!("tree {root}extra\n");
        let bad = malformed.as_bytes();
        assert_eq!(run(oid_of(Kind::Commit, bad), bad, tree.as_slice(), limits), Err(TreeWhy::Commit));

        let mut unicode = crate::scratch::<u8>(heap);
        with alloc = heap {
            for head in ["100644 CAFÉ\0", "100644 café\0"] {
                unicode.extend_from_slice(head.as_bytes());
                unicode.extend_from_slice(&[1; 20]);
            }
        }
        let body = std::format!("tree {}\n", oid_of(Kind::Tree, unicode.as_slice()));
        let commit = oid_of(Kind::Commit, body.as_bytes());
        assert_eq!(run(commit, body.as_bytes(), unicode.as_slice(), limits), Err(TreeWhy::Name));

        let mut dirs = crate::scratch::<u8>(heap);
        with alloc = heap {
            for name in [b"40000 a\0", b"40000 b\0"] {
                dirs.extend_from_slice(name);
                dirs.extend_from_slice(&oid_of(Kind::Tree, b"").0);
            }
        }
        let body = std::format!("tree {}\n", oid_of(Kind::Tree, dirs.as_slice()));
        let commit = oid_of(Kind::Commit, body.as_bytes());
        let bounded = Limits { most_files: 1, most_depth: 1, ..limits };
        assert_eq!(run(commit, body.as_bytes(), dirs.as_slice(), bounded), Err(TreeWhy::FilesOver { most: 1 }));
    }
}
