//! Read added lines and renames from a zero-context Git diff.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use super::{BaseError, commit_id};
use crate::git;

/// The lines each file has that a base did not, from `git diff --unified=0`'s hunks: by path
/// from the root, the line numbers in the tree.
pub fn added_lines(diff: &str) -> Result<BTreeMap<String, BTreeSet<usize>>, BaseError> {
    since_of(diff).map(|it| it.added)
}

/// What the tree says of itself against a base, from one `git diff --break-rewrites --find-renames
/// --unified=0`: the lines each file has that the base did not (a renamed file's against the
/// file it was renamed from, so a file moved unchanged adds none), and each file git finds
/// renamed, by its rule (50% alike), as (its path at the base, its path now),
/// both from the root.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Since {
    pub added: BTreeMap<String, BTreeSet<usize>>,
    pub renamed: Vec<(String, String)>,
}

impl Since {
    /// Whether the line `line` (from 1) of the file `path` was added since the base.
    pub fn is_added(&self, path: &str, line: usize) -> bool {
        self.added.get(path).is_some_and(|lines| lines.contains(&line))
    }
}

/// [`Since`] from the text of `git diff --find-renames --unified=0`.
pub fn since_of(diff: &str) -> Result<Since, BaseError> {
    let mut out = Since::default();
    let mut file: Option<String> = None;
    let mut from: Option<String> = None;
    // A path git quoted (a byte it would not print bare) is refused, not read wrong.
    let bare = |path: &str| -> Result<String, BaseError> {
        if path.starts_with('"') { Err(BaseError::Quoted { text: path.to_owned() }) } else { Ok(path.to_owned()) }
    };
    // The lines of the hunk being read, which are text, never a header (`+++ x` is a line `++ x`).
    let mut lines = diff.lines();
    while let Some(line) = lines.next() {
        if line.starts_with("diff --git ") {
            from = None;
            file = None;
            continue;
        }
        if let Some(path) = line.strip_prefix("rename from ") {
            from = Some(bare(path)?);
            continue;
        }
        if let Some(path) = line.strip_prefix("rename to ") {
            let Some(was) = from.take() else { return Err(BaseError::Rename { text: line.to_owned() }) };
            out.renamed.push((was, bare(path)?));
            continue;
        }
        if let Some(path) = line.strip_prefix("+++ ") {
            // `/dev/null` for a file deleted: no line of it is in the tree.
            let path = path.strip_suffix('\t').unwrap_or(path);
            file = match path.strip_prefix("b/") {
                Some(path) => Some(bare(path)?),
                None if path == "/dev/null" => None,
                None => return Err(BaseError::Quoted { text: path.to_owned() }),
            };
            continue;
        }
        let Some(hunk) = line.strip_prefix("@@ ") else { continue };
        let bad = || BaseError::Hunk { text: line.to_owned() };
        let mut fields = hunk.split_whitespace();
        let mut range = |sign: char| -> Option<(usize, usize)> {
            let it = fields.next()?.strip_prefix(sign)?;
            let (from, len) = it.split_once(',').unwrap_or((it, "1"));
            Some((from.parse().ok()?, len.parse().ok()?))
        };
        let (old_at, mut removed) = range('-').ok_or_else(bad)?;
        let (at, len) = range('+').ok_or_else(bad)?;
        if fields.next() != Some("@@") || (removed > 0 && old_at == 0) || (len > 0 && at == 0) {
            return Err(bad());
        }
        old_at.checked_add(removed).ok_or_else(bad)?;
        let end = at.checked_add(len).ok_or_else(bad)?;
        // Validate the body before allocating anything based on declared counts.
        let mut added = len;
        while removed > 0 || added > 0 {
            let body = lines.next().ok_or_else(bad)?;
            match body.as_bytes().first() {
                Some(b'-') => removed = removed.checked_sub(1).ok_or_else(bad)?,
                Some(b'+') => added = added.checked_sub(1).ok_or_else(bad)?,
                Some(b'\\') => {}
                Some(_) | None => return Err(bad()),
            }
        }
        if let Some(path) = &file {
            out.added.entry(path.clone()).or_default().extend(at..end);
        }
    }
    Ok(out)
}

/// [`Since`] the commit `base`, for the files under crates/ (git's rename limit lifted, so a
/// crate split into many files is still read as renames). Break rewrites so a file
/// moved over an existing re-export is eligible for the same similarity check.
pub fn since(root: &Path, base: &str) -> Result<Since, BaseError> {
    let id = commit_id(root, base)?;
    let diff = git(root, &[
        "diff", "--no-color", "--no-ext-diff", "--no-textconv", "--src-prefix=a/", "--dst-prefix=b/",
        "--break-rewrites", "--find-renames", "-l0", "--unified=0", "--inter-hunk-context=0", &id, "--", "crates",
    ])
        .map_err(|why| BaseError::Git { base: base.to_owned(), what: "diff the tree", why })?;
    since_of(&diff)
}
