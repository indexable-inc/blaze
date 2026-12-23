//! Zero-copy `.git/index` (`DIRC` versions 2, 3, and 4) and recursive `TREE` cache-tree parser.
//!
//! For index v2 and v3, every entry path is stored as a `(start, len)` span into the mapped
//! index buffer: zero per-entry string allocations, zero path copies. For v4 (prefix-compressed
//! paths), all reconstructed paths are packed into one contiguous byte arena in the caller's
//! allocator.
//!
//! The `TREE` extension is parsed into a flat node table so staged-change diffing against `HEAD`
//! can prune any unchanged directory subtree in O(1) without reading its tree object.

#![blaze::sans_io]

use blaze_git_fetch::Oid;
use blaze_memchr::memchr;
use blaze_own::{Alloc, planted::Planted};

use crate::guarded::Scratch;
use crate::{ErrorKind, GitError, GitFile, GitStatusPlant, Limits};

/// One entry in `.git/index`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IndexEntry {
    pub path_start: u32,
    pub path_len: u32,
    pub ctime_sec: u32,
    pub ctime_nsec: u32,
    pub mtime_sec: u32,
    pub mtime_nsec: u32,
    pub dev: u32,
    pub ino: u32,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub size: u32,
    pub oid: Oid,
    /// Stage 0 = normal, 1 = base, 2 = ours, 3 = theirs.
    pub stage: u8,
    pub assume_valid: bool,
    pub skip_worktree: bool,
    pub intent_to_add: bool,
}

impl IndexEntry {
    /// File type bits (`mode & 0o170000`).
    #[inline]
    pub const fn mode_type(self) -> u32 {
        self.mode & 0o170000
    }

    #[inline]
    pub const fn is_regular(self) -> bool {
        self.mode_type() == 0o100000
    }

    #[inline]
    pub const fn is_symlink(self) -> bool {
        self.mode_type() == 0o120000
    }

    #[inline]
    pub const fn is_gitlink(self) -> bool {
        self.mode_type() == 0o160000
    }

    #[inline]
    pub const fn is_sparse_dir(self) -> bool {
        self.mode_type() == 0o040000
    }

    #[inline]
    pub const fn is_executable(self) -> bool {
        self.mode & 0o111 != 0
    }
}

/// One node in the `.git/index` `TREE` cache-tree extension.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CacheTreeNode {
    /// Byte span of this node's path component in the original index bytes (empty for root).
    pub name_start: u32,
    pub name_len: u32,
    /// Number of index entries covered by this subtree, or `-1` if invalidated.
    pub entry_count: i32,
    /// Tree OID when `entry_count >= 0`.
    pub oid: Option<Oid>,
    /// First child node index in [`CacheTree::nodes`], or `u32::MAX` if none.
    pub first_child: u32,
    /// Next sibling node index in [`CacheTree::nodes`], or `u32::MAX` if none.
    pub next_sibling: u32,
}

/// Parsed recursive `TREE` cache-tree extension.
pub struct CacheTree<'a> {
    pub nodes: Scratch<'a, CacheTreeNode>,
}

impl<'a> CacheTree<'a> {
    /// Root tree OID when the root cache-tree entry is valid.
    pub fn root_oid(&self) -> Option<Oid> {
        self.nodes.first().and_then(|root| root.oid)
    }

    /// Look up a direct child of `parent_idx` by directory component name `name`.
    pub fn find_child<'b>(&self, index_bytes: &'b [u8], parent_idx: u32, name: &[u8]) -> Option<u32> {
        find_child(&self.nodes, index_bytes, parent_idx, name)
    }

    /// Name slice of `node_idx` in `index_bytes`, empty for an invalid node or span.
    #[inline]
    pub fn name<'b>(&self, index_bytes: &'b [u8], node_idx: u32) -> &'b [u8] {
        let Some(node) = self.nodes.get(crate::index32(node_idx)) else { return &[] };
        index_bytes.get(crate::index32(node.name_start)..)
            .and_then(|tail| tail.get(..crate::index32(node.name_len)))
            .unwrap_or_default()
    }
}

fn find_child(nodes: &[CacheTreeNode], raw: &[u8], parent_idx: u32, name: &[u8]) -> Option<u32> {
    let mut child = nodes.get(crate::index32(parent_idx))?.first_child;
    let mut previous = parent_idx;
    while child != u32::MAX && child > previous {
        let node = nodes.get(crate::index32(child))?;
        let end = node.name_start.checked_add(node.name_len)?;
        let node_name = raw.get(crate::index32(node.name_start)..crate::index32(end))?;
        // Git's cache-tree children sort by length first, then by bytes.
        if node_name == name {
            return Some(child);
        }
        previous = child;
        child = node.next_sibling;
    }
    None
}

/// One unmerged (conflicted) path in `.git/index` (stages 1..=3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ConflictEntry {
    pub path_start: u32,
    pub path_len: u32,
    /// Bitmask of present conflict stages: bit 1 = base, bit 2 = ours, bit 3 = theirs.
    pub stage_mask: u8,
}

/// Parsed `.git/index` borrowing v2/v3 paths from the input buffer.
pub struct ParsedIndex<'i, 'a> {
    /// Original index bytes (used to slice v2/v3 paths and cache-tree names).
    raw: &'i [u8],
    /// Flat path buffer populated only for v4 prefix-compressed indexes.
    v4_paths: Scratch<'a, u8>,
    is_v4: bool,
    /// Normal (stage 0) entries in sorted byte order.
    pub entries: Scratch<'a, IndexEntry>,
    /// Distinct conflicted paths (stages 1..=3) in sorted byte order.
    pub conflicts: Scratch<'a, ConflictEntry>,
    /// Number of distinct paths that have at least one unmerged (stage 1..=3) entry.
    pub conflicted_count: u32,
    /// Optional recursive `TREE` cache-tree extension.
    pub cache_tree: Option<CacheTree<'a>>,
    pub version: u32,
}

impl<'i, 'a> ParsedIndex<'i, 'a> {
    /// Path bytes of `entry`.
    #[inline]
    pub fn path_bytes<'s>(&'s self, entry: &IndexEntry) -> &'s [u8] {
        self.view().path_bytes(entry)
    }

    /// Path of `entry` as UTF-8 (`None` if non-UTF-8 raw bytes).
    #[inline]
    pub fn path_str<'s>(&'s self, entry: &IndexEntry) -> Option<&'s str> {
        self.view().path_str(entry)
    }

    /// Binary search for exact stage-0 entry `path`.
    pub fn find_entry(&self, path: &[u8]) -> Option<usize> {
        self.view().find_entry(path)
    }

    /// Range of stage-0 entries strictly inside directory `dir` (`""` = all entries).
    pub fn entries_in_dir_range(&self, dir: &[u8]) -> core::ops::Range<usize> {
        if dir.is_empty() {
            return 0..self.entries.len();
        }
        let view = self.view();
        let start = view.dir_start(dir);
        let tail = self.entries.get(start..).unwrap_or_default();
        let end = start + tail.partition_point(|entry| view.in_dir(entry, dir));
        start..end
    }

    /// Whether any stage-0 entry lies strictly under `dir`.
    pub fn has_tracked_below(&self, dir: &[u8]) -> bool {
        self.view().has_tracked_below(dir)
    }

    /// Original raw bytes (for `CacheTree::find_child`).
    #[inline]
    pub fn raw_bytes(&self) -> &'i [u8] {
        self.raw
    }

    /// Borrow a lightweight O(1) view for lookup/diffing without re-parsing.
    #[inline]
    pub fn view(&self) -> IndexView<'_> {
        IndexView {
            raw: self.raw,
            v4_paths: &self.v4_paths,
            is_v4: self.is_v4,
            entries: &self.entries,
            conflicts: &self.conflicts,
            cache_tree: self.cache_tree.as_ref().map(|ct| ct.nodes.as_slice()),
        }
    }
}

/// Zero-cost borrowed view over an already-parsed index (5 slices + 1 bool, zero allocations).
#[derive(Clone, Copy)]
pub struct IndexView<'a> {
    pub raw: &'a [u8],
    pub v4_paths: &'a [u8],
    pub is_v4: bool,
    pub entries: &'a [IndexEntry],
    pub conflicts: &'a [ConflictEntry],
    pub cache_tree: Option<&'a [CacheTreeNode]>,
}

impl<'a> IndexView<'a> {
    #[inline]
    fn path_slice(&self, start: u32, len: u32) -> Option<&'a [u8]> {
        let bytes = if self.is_v4 { self.v4_paths } else { self.raw };
        bytes.get(crate::index32(start)..)?.get(..crate::index32(len))
    }

    /// Returns an empty path for a span outside this view.
    #[inline]
    pub fn path_bytes(&self, entry: &IndexEntry) -> &'a [u8] {
        self.path_slice(entry.path_start, entry.path_len).unwrap_or_default()
    }

    /// Returns an empty path for a span outside this view.
    #[inline]
    pub fn conflict_path_bytes(&self, entry: &ConflictEntry) -> &'a [u8] {
        self.path_slice(entry.path_start, entry.path_len).unwrap_or_default()
    }

    #[inline]
    pub fn has_conflict(&self, path: &[u8]) -> bool {
        if self.conflicts.is_empty() {
            return false;
        }
        self.conflicts.binary_search_by(|c| self.conflict_path_bytes(c).cmp(path)).is_ok()
    }

    #[inline]
    pub fn path_str(&self, entry: &IndexEntry) -> Option<&'a str> {
        core::str::from_utf8(self.path_slice(entry.path_start, entry.path_len)?).ok()
    }

    pub fn find_entry(&self, path: &[u8]) -> Option<usize> {
        self.entries.binary_search_by(|entry| self.path_bytes(entry).cmp(path)).ok()
    }

    pub fn has_tracked_below(&self, dir: &[u8]) -> bool {
        if dir.is_empty() {
            return !self.entries.is_empty();
        }
        self.entries.get(self.dir_start(dir)).is_some_and(|entry| self.in_dir(entry, dir))
    }

    fn dir_start(&self, dir: &[u8]) -> usize {
        self.entries.partition_point(|entry| {
            let p = self.path_bytes(entry);
            match p.strip_prefix(dir) {
                Some(rest) => rest.first().map_or(true, |&byte| byte < b'/'),
                None => p < dir,
            }
        })
    }

    fn in_dir(&self, entry: &IndexEntry, dir: &[u8]) -> bool {
        let p = self.path_bytes(entry);
        p.starts_with(dir) && p.get(dir.len()) == Some(&b'/')
    }

    pub fn cache_tree_root_oid(&self) -> Option<Oid> {
        self.cache_tree?.first()?.oid
    }

    pub fn cache_tree_find_child(&self, parent_idx: u32, name: &[u8]) -> Option<u32> {
        find_child(self.cache_tree?, self.raw, parent_idx, name)
    }
}

/// Owned parsed index parts (keeps raw bytes + parsed tables together so `.git/index` is parsed
/// once per status run).
pub(crate) struct OwnedIndex<'a> {
    raw: Scratch<'a, u8>,
    v4_paths: Scratch<'a, u8>,
    is_v4: bool,
    entries: Scratch<'a, IndexEntry>,
    conflicts: Scratch<'a, ConflictEntry>,
    cache_tree: Option<CacheTree<'a>>,
}

impl<'a> OwnedIndex<'a> {
    pub(crate) fn parse(
        raw: Scratch<'a, u8>,
        limits: Limits,
        plant: impl Planted<GitStatusPlant>,
    ) -> Result<OwnedIndex<'a>, GitError> using alloc: Alloc<'a> {
        let ParsedIndex { v4_paths, is_v4, entries, conflicts, cache_tree, .. } =
            parse_index_body(&raw, limits, plant)?;
        Ok(OwnedIndex { raw, v4_paths, is_v4, entries, conflicts, cache_tree })
    }

    #[inline]
    pub(crate) fn view(&self) -> IndexView<'_> {
        IndexView {
            raw: &self.raw,
            v4_paths: &self.v4_paths,
            is_v4: self.is_v4,
            entries: &self.entries,
            conflicts: &self.conflicts,
            cache_tree: self.cache_tree.as_ref().map(|ct| ct.nodes.as_slice()),
        }
    }
}

#[inline]
fn be32(bytes: &[u8], at: usize) -> Result<u32, GitError> {
    let tail = bytes.get(at..).ok_or_else(|| err(at, ErrorKind::Malformed))?;
    let word = crate::read_array(tail).ok_or_else(|| err(at, ErrorKind::Malformed))?;
    Ok(u32::from_be_bytes(word))
}

#[inline]
fn be16(bytes: &[u8], at: usize) -> Result<u16, GitError> {
    let tail = bytes.get(at..).ok_or_else(|| err(at, ErrorKind::Malformed))?;
    let word = crate::read_array(tail).ok_or_else(|| err(at, ErrorKind::Malformed))?;
    Ok(u16::from_be_bytes(word))
}

#[inline]
fn err(at: usize, kind: ErrorKind) -> GitError {
    GitError { file: GitFile::Index, at: crate::offset(at), kind }
}

// Match bgit's index I/O budget for both mapped and expanded v4 path spans.
const MAX_INDEX_BYTES: usize = 512 << 20;

/// Parse `.git/index` (`DIRC` v2, v3, or v4) in place into `alloc`.
pub fn parse_index<'i, 'a>(
    bytes: &'i [u8],
    limits: Limits,
    alloc: Alloc<'a>,
    plant: impl Planted<GitStatusPlant>,
) -> Result<ParsedIndex<'i, 'a>, GitError> {
    with alloc = alloc { parse_index_body(bytes, limits, plant) }
}

fn index_header(bytes: &[u8], limits: Limits) -> Result<(u32, u32), GitError> {
    if bytes.len() < 12 + 20 || !bytes.starts_with(b"DIRC") {
        return Err(err(0, ErrorKind::Malformed));
    }
    let version = be32(bytes, 4)?;
    if !(2..=4).contains(&version) {
        return Err(err(4, ErrorKind::UnsupportedVersion(version)));
    }
    let count = be32(bytes, 8)?;
    let most = limits.most_index_entries.min(Limits::SHIPPED.most_index_entries);
    if count > most {
        return Err(err(8, ErrorKind::TooManyEntries { count, most }));
    }
    if bytes.len() > MAX_INDEX_BYTES {
        return Err(err(0, ErrorKind::BudgetExceeded));
    }
    let end = bytes.len() - 20;
    // 62 fixed bytes plus at least two bytes of path, padding or v4 prefix.
    if crate::index32(count) > (end - 12) / 64 {
        return Err(err(8, ErrorKind::Malformed));
    }
    // index.skipHash supplies no integrity proof. Require a real digest.
    let trailer = bytes.get(end..).ok_or_else(|| err(end, ErrorKind::Malformed))?;
    let body = bytes.get(..end).ok_or_else(|| err(end, ErrorKind::Malformed))?;
    if blaze_sha1::digest(body).as_slice() != trailer {
        return Err(err(end, ErrorKind::ChecksumMismatch));
    }

    Ok((version, count))
}

fn delimited(bytes: &[u8], at: usize, end: usize, delimiter: u8) -> Result<&[u8], GitError> {
    let tail = bytes.get(at..end).ok_or_else(|| err(at, ErrorKind::Malformed))?;
    memchr(delimiter, tail)
        .and_then(|len| tail.get(..len))
        .ok_or_else(|| err(at, ErrorKind::Malformed))
}

fn parse_index_body<'i, 'a>(
    bytes: &'i [u8],
    limits: Limits,
    plant: impl Planted<GitStatusPlant>,
) -> Result<ParsedIndex<'i, 'a>, GitError> using alloc: Alloc<'a> {
    let (version, count) = index_header(bytes, limits)?;
    let mut entries = Scratch::with_capacity(crate::index32(count));
    let mut conflicts = Scratch::new();
    let end = bytes.len() - 20;
    let is_v4 = version == 4;
    let mut v4_paths = Scratch::new();
    let mut prev_v4 = Scratch::new();
    let mut previous: Option<(usize, usize, u8)> = None;

    let mut conflicted_count: u32 = 0;
    let mut pending_conflict: Option<ConflictEntry> = None;

    let mut at: usize = 12;
    for _ in 0..count {
        let start = at;
        if start + 62 > end {
            return Err(err(start, ErrorKind::Malformed));
        }
        let ctime_sec = be32(bytes, start)?;
        let ctime_nsec = be32(bytes, start + 4)?;
        let mtime_sec = be32(bytes, start + 8)?;
        let mtime_nsec = be32(bytes, start + 12)?;
        let dev = be32(bytes, start + 16)?;
        let ino = be32(bytes, start + 20)?;
        let mode = be32(bytes, start + 24)?;
        let uid = be32(bytes, start + 28)?;
        let gid = be32(bytes, start + 32)?;
        let size = be32(bytes, start + 36)?;
        let oid = Oid(bytes.get(start + 40..end).and_then(crate::read_array)
            .ok_or_else(|| err(start, ErrorKind::Malformed))?);
        let flags = be16(bytes, start + 60)?;

        let assume_valid = flags & 0x8000 != 0;
        let has_extended = flags & 0x4000 != 0;
        let [high, _] = flags.to_be_bytes();
        let stage = (high >> 4) & 0x03;
        let name_len_hint = usize::from(flags & 0x0fff);

        at = start + 62;
        let mut skip_worktree = false;
        let mut intent_to_add = false;
        if has_extended {
            if version < 3 || at + 2 > end {
                return Err(err(start, ErrorKind::Malformed));
            }
            let ext = be16(bytes, at)?;
            if ext & !0x6000 != 0 {
                return Err(err(at, ErrorKind::Malformed));
            }
            skip_worktree = ext & 0x4000 != 0;
            intent_to_add = ext & 0x2000 != 0;
            at += 2;
        }

        let (path_start, path_len) = if is_v4 {
            let mut pos = at;
            let mut byte = *bytes.get(pos).filter(|_| pos < end).ok_or_else(|| err(pos, ErrorKind::Malformed))?;
            pos += 1;
            let mut drop = u64::from(byte & 0x7f);
            while byte & 0x80 != 0 {
                byte = *bytes.get(pos).filter(|_| pos < end).ok_or_else(|| err(pos, ErrorKind::Malformed))?;
                pos += 1;
                drop = drop
                    .checked_add(1)
                    .and_then(|d| d.checked_mul(128))
                    .ok_or_else(|| err(pos, ErrorKind::Malformed))?
                    | u64::from(byte & 0x7f);
            }
            let drop = crate::narrow::<_, usize>(drop, err(at, ErrorKind::Malformed))?;
            let kept = prev_v4.len().checked_sub(drop).ok_or_else(|| err(at, ErrorKind::Malformed))?;
            let suffix = delimited(bytes, pos, end, 0)?;
            let len = kept + suffix.len();
            if len > crate::MAX_PATH_BYTES + 1 || len > MAX_INDEX_BYTES - v4_paths.len() {
                return Err(err(pos, ErrorKind::BudgetExceeded));
            }
            prev_v4.truncate(kept);
            prev_v4.extend_from_slice(suffix);
            at = pos + suffix.len() + 1;

            let p_start = v4_paths.len();
            v4_paths.extend_from_slice(&prev_v4);
            (p_start, prev_v4.len())
        } else {
            let p_start = at;
            let p_len = delimited(bytes, at, end, 0)?.len();
            let entry_len = (at + p_len) - start;
            // Git pads v2/v3 entries with 1..=8 NUL bytes to a multiple of 8 bytes.
            at = entry_len
                .checked_add(8)
                .and_then(|len| start.checked_add(len & !7))
                .ok_or_else(|| err(start, ErrorKind::Malformed))?;
            let padding = bytes.get(p_start + p_len..at).ok_or_else(|| err(start, ErrorKind::Malformed))?;
            if at > end || padding.iter().any(|&b| b != 0) {
                return Err(err(start, ErrorKind::Malformed));
            }
            (p_start, p_len)
        };

        let paths: &[u8] = if is_v4 { &v4_paths } else { bytes };
        let path_slice = paths.get(path_start..path_start + path_len)
            .ok_or_else(|| err(start, ErrorKind::Malformed))?;
        let worktree_path = match mode {
            0o040000 if skip_worktree && stage == 0 => {
                path_slice.strip_suffix(b"/").ok_or_else(|| err(start, ErrorKind::Malformed))?
            }
            0o100644 | 0o100755 | 0o120000 | 0o160000 => path_slice,
            _ => return Err(err(start, ErrorKind::Malformed)),
        };
        if path_len.min(0x0fff) != name_len_hint || !crate::valid_entry_path(worktree_path, mode) {
            return Err(err(start, ErrorKind::Malformed));
        }
        let same_as_last = if let Some((offset, len, last_stage)) = previous {
            let last = paths.get(offset..offset + len).ok_or_else(|| err(start, ErrorKind::Malformed))?;
            match last.cmp(path_slice) {
                core::cmp::Ordering::Less => false,
                core::cmp::Ordering::Equal if last_stage != 0 && last_stage < stage => true,
                core::cmp::Ordering::Equal | core::cmp::Ordering::Greater => {
                    return Err(err(start, ErrorKind::Malformed));
                }
            }
        } else {
            false
        };
        previous = Some((path_start, path_len, stage));
        let path_start = crate::narrow::<_, u32>(path_start, err(start, ErrorKind::BudgetExceeded))?;
        let path_len = crate::narrow::<_, u32>(path_len, err(start, ErrorKind::BudgetExceeded))?;

        if stage > 0 {
            if !plant.has(GitStatusPlant::SkipConflictCount) {
                let stage_bit = 1u8 << stage;
                if same_as_last {
                    let entry = pending_conflict.as_mut().ok_or_else(|| err(start, ErrorKind::Malformed))?;
                    entry.stage_mask |= stage_bit;
                } else {
                    conflicted_count = conflicted_count.saturating_add(1);
                    let entry = ConflictEntry { path_start, path_len, stage_mask: stage_bit };
                    if let Some(previous) = pending_conflict.replace(entry) {
                        conflicts.push(previous);
                    }
                }
            }
            continue;
        }

        entries.push(IndexEntry {
            path_start,
            path_len,
            ctime_sec,
            ctime_nsec,
            mtime_sec,
            mtime_nsec,
            dev,
            ino,
            mode,
            uid,
            gid,
            size,
            oid,
            stage,
            assume_valid,
            skip_worktree,
            intent_to_add,
        });
    }
    if let Some(entry) = pending_conflict {
        conflicts.push(entry);
    }

    // Parse extensions (TREE cache-tree; refuse split index `link`).
    let mut cache_tree = None;
    while at < end {
        if at + 8 > end {
            return Err(err(at, ErrorKind::Malformed));
        }
        let sig = bytes.get(at..at + 4).ok_or_else(|| err(at, ErrorKind::Malformed))?;
        let ext_len = crate::index32(be32(bytes, at + 4)?);
        let data_start = at + 8;
        let Some(data_end) = data_start.checked_add(ext_len) else {
            return Err(err(at, ErrorKind::Malformed));
        };
        if data_end > end {
            return Err(err(at, ErrorKind::Malformed));
        }
        match sig {
            b"link" => return Err(err(at, ErrorKind::SplitIndexUnsupported)),
            b"TREE" => {
                if cache_tree.is_some() {
                    return Err(err(at, ErrorKind::Malformed));
                }
                cache_tree = Some(parse_cache_tree(bytes, data_start, data_end, limits, count)?);
            }
            b"sdir" if ext_len == 0 => {}
            tag if tag.first().is_some_and(u8::is_ascii_uppercase) => {}
            _ => return Err(err(at, ErrorKind::Malformed)),
        }
        at = data_end;
    }

    Ok(ParsedIndex {
        raw: bytes,
        version,
        is_v4,
        entries,
        conflicts,
        v4_paths,
        conflicted_count,
        cache_tree,
    })
}

/// Parse the recursive `TREE` extension iteratively using an explicit stack (bounded depth).
fn parse_cache_tree<'a>(
    bytes: &[u8],
    start: usize,
    end: usize,
    limits: Limits,
    count: u32,
) -> Result<CacheTree<'a>, GitError> using alloc: Alloc<'a> {
    let mut nodes = Scratch::<CacheTreeNode>::new();
    let count = crate::narrow::<_, i32>(count, err(start, ErrorKind::BudgetExceeded))?;
    // Stack frames: (node_idx, remaining_children, last_child_idx).
    let mut stack: Scratch<'a, (u32, u32, u32)> = Scratch::new();
    let mut pos = start;
    let most = limits.most_cache_tree_nodes.min(Limits::SHIPPED.most_cache_tree_nodes);
    let depth = limits.most_dir_depth.min(Limits::SHIPPED.most_dir_depth);

    while pos < end {
        let my_idx = crate::narrow::<_, u32>(nodes.len(), err(pos, ErrorKind::BudgetExceeded))?;
        if my_idx >= most {
            return Err(err(
                pos,
                ErrorKind::TooManyEntries {
                    count: my_idx.checked_add(1).ok_or_else(|| err(pos, ErrorKind::BudgetExceeded))?,
                    most,
                },
            ));
        }
        let name = delimited(bytes, pos, end, 0)?;
        if nodes.is_empty() {
            if !name.is_empty() {
                return Err(err(pos, ErrorKind::Malformed));
            }
        } else if stack.is_empty() || !crate::valid_git_entry(name, 0o040000) {
            return Err(err(pos, ErrorKind::Malformed));
        }
        let name_start = crate::narrow::<_, u32>(pos, err(pos, ErrorKind::BudgetExceeded))?;
        let name_len = crate::narrow::<_, u32>(name.len(), err(pos, ErrorKind::BudgetExceeded))?;
        pos += name.len() + 1;

        let counts = delimited(bytes, pos, end, b'\n')?;
        let counts_str =
            core::str::from_utf8(counts).map_err(|e| err(pos + e.valid_up_to(), ErrorKind::Malformed))?;
        let (ec_str, sc_str) =
            counts_str.split_once(' ').ok_or_else(|| err(pos, ErrorKind::Malformed))?;
        let bad_count = |at, cause: core::num::ParseIntError| {
            use core::num::IntErrorKind;
            let kind = if matches!(cause.kind(), IntErrorKind::PosOverflow | IntErrorKind::NegOverflow) {
                ErrorKind::BudgetExceeded
            } else {
                ErrorKind::Malformed
            };
            err(at, kind)
        };
        let entry_count: i32 = ec_str.parse().map_err(|e| bad_count(pos, e))?;
        let subtree_count: u32 = sc_str.parse().map_err(|e| bad_count(pos + ec_str.len() + 1, e))?;
        if entry_count < -1 || entry_count > count
            || (nodes.is_empty() && entry_count >= 0 && entry_count != count)
        {
            return Err(err(pos, ErrorKind::Malformed));
        }
        pos += counts.len() + 1;

        let oid = if entry_count >= 0 {
            let o = Oid(bytes.get(pos..end).and_then(crate::read_array)
                .ok_or_else(|| err(pos, ErrorKind::Malformed))?);
            pos += 20;
            Some(o)
        } else {
            None
        };

        nodes.push(CacheTreeNode {
            name_start,
            name_len,
            entry_count,
            oid,
            first_child: u32::MAX,
            next_sibling: u32::MAX,
        });

        // Attach to parent if stack is non-empty.
        if let Some((parent_idx, rem, last_child)) = stack.last_mut() {
            if *last_child == u32::MAX {
                nodes.get_mut(crate::index32(*parent_idx)).ok_or_else(|| err(pos, ErrorKind::Malformed))?
                    .first_child = my_idx;
            } else {
                nodes.get_mut(crate::index32(*last_child)).ok_or_else(|| err(pos, ErrorKind::Malformed))?
                    .next_sibling = my_idx;
            }
            *last_child = my_idx;
            *rem -= 1;
        }

        if subtree_count > 0 {
            if stack.len() >= usize::from(depth) {
                return Err(err(pos, ErrorKind::DepthExceeded { most: depth }));
            }
            stack.push((my_idx, subtree_count, u32::MAX));
        } else {
            while let Some(&(_, rem, _)) = stack.last() {
                if rem == 0 {
                    stack.pop();
                } else {
                    break;
                }
            }
        }
    }

    if nodes.is_empty() || !stack.is_empty() {
        return Err(err(end, ErrorKind::Malformed));
    }

    Ok(CacheTree { nodes })
}
