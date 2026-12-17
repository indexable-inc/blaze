//! The digest of a source tree: what pins a git checkout (and the advisory database) where a
//! commit id cannot. Git names commits by SHA-1 or SHA-256. In either case, blaze hashes
//! the checked-out tree independently using blaze-fetch's canonical listing.
//!
//! **What is hashed, exactly.** The listing `blaze tree 3` ([`blaze_fetch::tree`]) of the
//! tree's files: one line a file, sorted by the path's bytes, each `<kind> <BLAKE3 of its
//! bytes> <length> <path>`, where kind is `file`, `exec` (any executable bit) or `link` (a
//! symlink, its bytes where it points) or `submodule` (a gitlink's commit bytes);
//! paths `/`-separated UTF-8 relative to the tree's root.
//! Directories are not listed; nothing of a `.git` (the repository's own, not the tree's) is
//! listed, nor the files at the root a fetcher writes ([`MARKERS`]). The digest is the pin's
//! algorithm over the listing's bytes: BLAKE3 for what blaze records, SHA-256 or SHA-512 where
//! a person wrote one ([`blaze_fetch::Algo`]; md5 and SHA-1 are refused by name when a pin is
//! read). It is the digest blaze-fetch's `Source::Git` is pinned by, so one tree has one digest
//! wherever blaze names it.
//!
//! Beyond the listing's own rules (no `..` part, no two paths one name on a case-insensitive
//! disk, nothing under a file), a tree whose symlink points out of it is refused
//! ([`TreeRefused::Escapes`]): a build that follows it would read a file no digest covers.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use alloc::{borrow::ToOwned, string::String, string::ToString};
use alloc::alloc::Global;
use core::{cmp::Ordering, fmt};

use blaze_fetch::tree::{Entry, listing};
use blaze_fetch::{Algo, Blake3, Digest};
use blaze_own::{Alloc, Erased};

pub use blaze_fetch::tree::Kind;

/// Files at a tree's root that are a fetcher's, not the commit's: cargo's `.cargo-ok` and the
/// mark blaze writes into a package it keeps on disk (`.blaze-ok`). Never hashed.
pub const MARKERS: [&str; 2] = [".cargo-ok", ".blaze-ok"];

/// The most files a tree may have: the largest real crate repositories hold some tens of
/// thousands; a million is a tree no build reads, refused before it is listed.
pub const MOST_FILES: usize = 1 << 20;

/// The most bytes a tree's files may hold together: 4 GiB, past any source tree, so a tree
/// that would take the machine's memory to hash is refused by name.
pub const MOST_BYTES: u64 = 4 << 30;

// File bytes exclude listing names. Charge these independently before cloning,
// sorting or expanding them, including names omitted from the final digest.
pub(crate) const MOST_PATH_BYTES: usize = 4096;
const MOST_NAMES_BYTES: usize = 128 << 20;
const MOST_COMPONENTS: usize = 256;

/// One file of a tree, as a driver read it. Drivers must capture a stable snapshot
/// under the root without following symlinks, and use those same bytes after pinning.
#[derive(Clone, Copy, Debug)]
pub struct TreeFile<'a> {
    /// `/`-separated, relative to the tree's root.
    pub path: &'a str,
    pub kind: Kind,
    /// Its bytes; a symlink's are where it points.
    pub bytes: &'a [u8],
}

/// Why a tree has no digest.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TreeRefused {
    /// The symlink `path` cannot be resolved inside the tree within the limits.
    Escapes { path: String, target: String },
    /// The tree breaks a rule of the listing ([`blaze_fetch::tree::TreeRefused`]).
    Listing(String),
    TooMany { files: usize },
    TooBig { bytes: u64 },
}

impl fmt::Display for TreeRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TreeRefused::Escapes { path, target } => write!(
                f,
                "the symlink `{path}` to `{target}` is invalid, outside the tree, cyclic or beyond the resolution limits"
            ),
            TreeRefused::Listing(why) => f.write_str(why),
            TreeRefused::TooMany { files } => {
                write!(f, "the tree has {files} files, more than the {MOST_FILES} a source tree may")
            }
            TreeRefused::TooBig { bytes } => {
                write!(f, "the tree's files hold {bytes} bytes, more than the {MOST_BYTES} a source tree may")
            }
        }
    }
}

/// Whether `path` is left out of every tree's digest: in a `.git`, or a root [`MARKERS`] file.
pub fn skipped(path: &str) -> bool {
    MARKERS.contains(&path) || path.split('/').any(|part| part.eq_ignore_ascii_case(".git"))
}

/// Count the original link as the first hop, including when it points directly to a file.
const MAX_SYMLINK_HOPS: usize = 40;

/// Whether a single symlink leaves the tree, cycles, exceeds a resolution limit,
/// or visits a name excluded from its digest.
pub fn escapes(path: &str, target: &str) -> bool {
    if path.len() > MOST_PATH_BYTES || path.starts_with('/') {
        return true;
    }
    // Match the spelling used by resolution, including for a self-reference.
    let mut key = String::new();
    for part in path.split('/').filter(|part| !part.is_empty() && *part != ".") {
        if !key.is_empty() {
            key.push('/');
        }
        key.push_str(part);
    }
    let heap = Erased::new(Global);
    with alloc = heap.handle() { resolves_outside(&key, target, &[(&key, target)]) }
}

fn link_order(a: &str, b: &str) -> Ordering {
    a.bytes().map(|c| c.to_ascii_lowercase()).cmp(b.bytes().map(|c| c.to_ascii_lowercase()))
}

fn bad_target(target: &str) -> bool {
    target.is_empty()
        || target.len() > MOST_PATH_BYTES
        || target.starts_with('/')
        || target.contains('\\')
        || target.contains(':')
        || target.contains('\0')
}

/// Expand a link before consuming the suffix that follows it, especially a subsequent
/// `..`. The listing guarantees no link can occur in the original link's parent path.
fn resolves_outside(path: &str, target: &str, links: &[(&str, &str)]) -> bool using alloc: Alloc<'_> {
    if path.is_empty() || path.len() > MOST_PATH_BYTES || path.starts_with('/')
        || path.contains('\\') || path.contains('\0') || bad_target(target)
    {
        return true;
    }
    let mut resolved = String::new();
    let mut offsets = crate::scratch(alloc);
    let mut parents = path.split('/').filter(|s| !s.is_empty() && *s != ".").peekable();
    while let Some(part) = parents.next() {
        if offsets.len() >= MOST_COMPONENTS || part == ".." || excluded_component(part, resolved.is_empty())
            || matches!(part.as_bytes(), [drive, b':', ..] if drive.is_ascii_alphabetic())
        {
            return true;
        }
        if parents.peek().is_some() {
            offsets.push(resolved.len());
            if !resolved.is_empty() {
                resolved.push('/');
            }
            resolved.push_str(part);
        }
    }

    let mut hops = 1;
    let mut pending = crate::scratch(alloc);
    pending.push((path, target.split('/')));
    while let Some((_, parts)) = pending.last_mut() {
        match parts.next() {
            None => {
                pending.pop();
            }
            Some("" | ".") => {}
            Some("..") => {
                let Some(offset) = offsets.pop() else { return true };
                resolved.truncate(offset);
            }
            Some(name) => {
                if offsets.len() >= MOST_COMPONENTS || excluded_component(name, resolved.is_empty()) {
                    return true;
                }
                let offset = resolved.len();
                if offset != 0 {
                    resolved.push('/');
                }
                resolved.push_str(name);
                if resolved.len() > MOST_PATH_BYTES {
                    return true;
                }
                match links.binary_search_by(|(key, _)| link_order(key, &resolved)) {
                    Ok(index) => {
                        if hops == MAX_SYMLINK_HOPS {
                            return true;
                        }
                        hops += 1;
                        resolved.truncate(offset);
                        let Some(&(key, next)) = links.get(index) else { return true };
                        // A repeated active expansion cycles. Once popped, a
                        // link can be used again by a later component.
                        if pending.iter().any(|(active, _)| *active == key) {
                            return true;
                        }
                        pending.push((key, next.split('/')));
                    }
                    Err(_) => offsets.push(offset),
                }
            }
        }
    }
    false
}

fn excluded_component(name: &str, root: bool) -> bool {
    name.eq_ignore_ascii_case(".git")
        || (root && MARKERS.iter().any(|marker| name.eq_ignore_ascii_case(marker)))
}

/// The digest in `algo` of the tree of `files`, in any order: see the module's text for what
/// is hashed.
pub fn digest(files: &[TreeFile<'_>], algo: Algo) -> Result<Digest, TreeRefused> {
    if files.len() > MOST_FILES {
        return Err(TreeRefused::TooMany { files: files.len() });
    }
    let names = files.iter().fold(0usize, |total, file| total.saturating_add(file.path.len()));
    if names > MOST_NAMES_BYTES {
        return Err(TreeRefused::Listing("tree paths exceed 128 MiB in total".to_owned()));
    }
    // Check totals before hashing. A prefix crossing the budget depends on directory order.
    let mut bytes = 0u64;
    let heap = Erased::new(Global);
    let alloc = heap.handle();
    let mut included = crate::scratch(alloc);
    let mut targets = crate::scratch(alloc);
    for file in files {
        if file.path.len() > MOST_PATH_BYTES || file.path.split('/').nth(MOST_COMPONENTS).is_some() {
            return Err(TreeRefused::Listing("tree path exceeds 4096 bytes or 256 components".to_owned()));
        }
        if skipped(file.path) {
            continue;
        }
        // Saturate individual lengths like the total. Either overflow exceeds MOST_BYTES.
        let len = u64::try_from(file.bytes.len()).unwrap_or(u64::MAX);
        bytes = bytes.saturating_add(len);
        with alloc = alloc {
            included.push((file, len));
            if file.kind == Kind::Link {
                targets.push((file.path, file.bytes));
            }
        }
    }
    if bytes > MOST_BYTES {
        return Err(TreeRefused::TooBig { bytes });
    }
    // Check symlinks in path order before hashing. Compare contents only for duplicate links.
    if targets.iter().any(|(_, target)| target.len() > MOST_PATH_BYTES) {
        return Err(TreeRefused::Listing("symlink target exceeds 4096 bytes".to_owned()));
    }
    targets.sort_unstable_by(|a, b| link_order(a.0, b.0).then_with(|| a.cmp(b)));
    let mut links = crate::scratch(alloc);
    with alloc = alloc { links.reserve_exact(targets.len()); }
    for &(path, raw) in targets.iter() {
        let target = core::str::from_utf8(raw).map_err(|why| TreeRefused::Escapes {
            path: path.to_owned(),
            target: why.to_string(),
        })?;
        if bad_target(target) {
            return Err(TreeRefused::Escapes { path: path.to_owned(), target: target.to_owned() });
        }
        with alloc = alloc { links.push((path, target)); }
    }
    drop(targets);
    let mut entries = crate::scratch(alloc);
    with alloc = alloc {
        entries.extend_from_iter(included.iter().map(|&(file, len)| Entry {
            path: file.path.to_owned(),
            kind: file.kind,
            blake3: Blake3::of(file.bytes),
            len,
        }));
    }
    drop(included);
    let listed = listing(&mut entries).map_err(|it| TreeRefused::Listing(it.to_string()))?;
    with alloc = alloc {
        for &(path, target) in links.iter() {
            if resolves_outside(path, target, &links) {
                return Err(TreeRefused::Escapes { path: path.to_owned(), target: target.to_owned() });
            }
        }
    }
    Ok(Digest::of(algo, &listed))
}
