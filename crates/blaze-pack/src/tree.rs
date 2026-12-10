//! Canonical `blaze tree 3` listing rules (`#![no_std]`, sans-IO, explicit allocator).
//!
//! ```text
//! blaze tree 3\n
//! <kind> <blake3 hex of the bytes> <length> <path>\n   one line a file, sorted by the path's bytes
//! ```

#![blaze::sans_io]

use core::fmt;

use blaze_own::{Alloc, AllocFailure, String, Vec};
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

/// Why `path` cannot be listed, if it cannot.
pub fn bad_path(path: &str) -> Option<&'static str> {
    if path.contains('\n') {
        return Some("has a newline");
    }
    if path.starts_with('/') {
        return Some("is absolute");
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
    let mut decomposed = String::try_with_capacity_in(path.len(), alloc)?;
    for ch in blaze_unicode::nfd_chars(path) {
        decomposed.try_push(ch)?;
    }
    let mut folded = String::try_with_capacity_in(decomposed.len(), alloc)?;
    for it in decomposed.chars() {
        match crate::casefold::FOLD.binary_search_by_key(&it, |row| row.0) {
            Ok(at) => folded.try_push_str(crate::casefold::FOLD[at].1)?,
            Err(_) => folded.try_push(it)?,
        }
    }
    decomposed.clear();
    for ch in blaze_unicode::nfd_chars(folded.as_str()) {
        decomposed.try_push(ch)?;
    }
    Ok(decomposed)
}

/// Full Unicode case-fold table lookup (statuses C and F of `CaseFolding.txt`).
pub fn casefold_char(ch: char) -> Option<&'static str> {
    crate::casefold::FOLD
        .binary_search_by_key(&ch, |row| row.0)
        .ok()
        .map(|at| crate::casefold::FOLD[at].1)
}

/// Checks every canonical tree rule over `entries` (already sorted by path bytes).
pub fn check_in<'a>(entries: &[TreeEntry<'_>], alloc: Alloc<'a>) -> Result<(), TreeProblem> {
    for entry in entries {
        let why = bad_path(entry.path).or_else(|| {
            (entry.kind == Kind::Submodule && entry.len != 20)
                .then_some("is a submodule whose length is not 20 bytes")
        });
        if let Some(why) = why {
            return Err(TreeProblem::Path { path: Cut::of(entry.path.as_bytes()), why });
        }
    }
    let mut names: Vec<(String<Alloc<'a>>, &str, bool), Alloc<'a>> =
        Vec::try_with_capacity_in(entries.len(), alloc).map_err(TreeProblem::Alloc)?;
    for entry in entries {
        for (at, _) in entry.path.match_indices('/') {
            let folded = fold_in(&entry.path[..at], alloc).map_err(TreeProblem::Alloc)?;
            names.try_reserve(1).map_err(TreeProblem::Alloc)?;
            names.push((folded, &entry.path[..at], true));
        }
        let folded = fold_in(entry.path, alloc).map_err(TreeProblem::Alloc)?;
        names.try_reserve(1).map_err(TreeProblem::Alloc)?;
        names.push((folded, entry.path, false));
    }
    names.sort_unstable_by(|a, b| {
        a.0.as_str().cmp(b.0.as_str()).then_with(|| a.1.cmp(b.1)).then_with(|| a.2.cmp(&b.2))
    });
    names.dedup_by(|b, a| a.0.as_str() == b.0.as_str() && a.1 == b.1 && a.2 && b.2);
    for pair in names.windows(2) {
        let (folded_a, a, a_dir) = (pair[0].0.as_str(), pair[0].1, pair[0].2);
        let (folded_b, b, b_dir) = (pair[1].0.as_str(), pair[1].1, pair[1].2);
        if folded_a != folded_b {
            continue;
        }
        if a_dir != b_dir {
            let (file, dir) = if a_dir { (b, a) } else { (a, b) };
            let under = entries
                .iter()
                .find(|it| it.path.starts_with(dir) && it.path[dir.len()..].starts_with('/'));
            return Err(TreeProblem::Under {
                path: Cut::of(file.as_bytes()),
                under: Cut::of(under.map_or(dir, |it| it.path).as_bytes()),
            });
        }
        return Err(TreeProblem::Twice { path: Cut::of(b.as_bytes()) });
    }
    Ok(())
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
    let mut len_buf = [0u8; 20];
    for entry in entries.iter() {
        out.try_push_str(entry.kind.name()).map_err(TreeProblem::Alloc)?;
        out.try_push(' ').map_err(TreeProblem::Alloc)?;
        let hex = entry.blake3.hex();
        out.try_push_str(hex.as_str()).map_err(TreeProblem::Alloc)?;
        out.try_push(' ').map_err(TreeProblem::Alloc)?;
        let len_str = format_u64(entry.len, &mut len_buf);
        out.try_push_str(len_str).map_err(TreeProblem::Alloc)?;
        out.try_push(' ').map_err(TreeProblem::Alloc)?;
        out.try_push_str(entry.path).map_err(TreeProblem::Alloc)?;
        out.try_push('\n').map_err(TreeProblem::Alloc)?;
    }
    Ok(out.into_bytes())
}

fn format_u64(mut n: u64, buf: &mut [u8; 20]) -> &str {
    if n == 0 {
        buf[19] = b'0';
        return core::str::from_utf8(&buf[19..]).unwrap_or("0");
    }
    let mut i = 20;
    while n > 0 {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
    }
    core::str::from_utf8(&buf[i..]).unwrap_or("0")
}
