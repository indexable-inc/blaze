//! Dual-hash BLAKE3 + Git SHA-1 content-addressed identity and canonical Merkle object formats.
//!
//! Every VCS object in Virtual-First `bgit` has a deterministic 1-to-1 dual identity
//! [`DualId`] (`(B3Id, Oid)`):
//! - **Blobs** use [`FILE_DOMAIN`] (`"blaze v2 bgit vfs file 1"`) for deterministic BLAKE3
//!   blob identity alongside Git's SHA-1 `oid_of(Blob, raw)` so zero re-hashing happens at the
//!   GitHub wire boundary.
//! - **Trees** ([`B3TreeView`]) store entries sorted in Git's exact [`git_tree_name_cmp`] order
//!   with both `(child_b3, child_sha1)` plus recursive `(subtree_files, subtree_bytes)` counters,
//!   enabling O(log K) mmap lookups, O(1) subtree diff pruning, and exact Git tree SHA-1
//!   reconstruction without reading any child blob or subdirectory.
//! - **Commits** ([`B3CommitView`]) and **Tags** ([`B3TagView`]) preserve raw Git bytes verbatim
//!   (including `gpgsig`, `encoding`, `mergetag`, and custom headers) while carrying resolved
//!   BLAKE3 DAG pointers.

#![blaze::sans_io]

use core::{cmp::Ordering, fmt};

use blaze_git_fetch::{Kind as ObjectKind, Oid, oid_of};
use blaze_hash::{BuildKeyHasher, cap::Map};
use blaze_memchr::memchr;
use blaze_own::{
    Alloc,
    cap::Vec as CapVec,
    planted::{NoPlant, Planted},
};
use blaze_sha1::Sha1;

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Guarded, Scratch, guard},
    pack_write::format_usize_dec,
    plant::GitEnginePlant,
    slab::{MAX_OBJECT_BYTES, SlabPayload},
    storage::{ObjectStore, Signature, ZERO_OID, encode_commit_into, git_tree_name_cmp, u16_le, u32_le, u64_le},
};

/// BLAKE3 `derive_key` context string for `bgit` blob leaves (`file_b3`).
pub const FILE_DOMAIN: &str = "blaze v2 bgit vfs file 1";
/// BLAKE3 `derive_key` context string for canonical `B3Tree` nodes.
pub const TREE_DOMAIN: &str = "bgit v1 tree";
/// BLAKE3 `derive_key` context string for canonical `B3Commit` nodes.
pub const COMMIT_DOMAIN: &str = "bgit v1 commit";
/// BLAKE3 `derive_key` context string for canonical `B3Tag` nodes.
pub const TAG_DOMAIN: &str = "bgit v1 tag";
/// BLAKE3 `derive_key` context string for submodule gitlink (`0o160000`) references.
pub const GITLINK_DOMAIN: &str = "bgit v1 gitlink";

/// SHA-1 of Git's canonical empty tree (`SHA1("tree 0\0")`).
pub const EMPTY_TREE_SHA1: Oid = Oid([
    0x4b, 0x82, 0x5d, 0xc6, 0x42, 0xcb, 0x6e, 0xb9, 0xa0, 0x60, 0xe5, 0x4b, 0xf8, 0xd6, 0x92,
    0x88, 0xfb, 0xee, 0x49, 0x04,
]);

/// 32-byte native BLAKE3 content identity.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct B3Id(pub [u8; 32]);

impl B3Id {
    /// All-zero sentinel representing absence (e.g. unborn HEAD commit).
    pub const ZERO: B3Id = B3Id([0u8; 32]);

    #[inline]
    pub const fn is_zero(self) -> bool {
        let b = self.0;
        let mut i = 0;
        while i < 32 {
            if b[i] != 0 {
                return false;
            }
            i += 1;
        }
        true
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Lowercase ASCII hex representation (64 bytes, zero allocation).
    pub fn hex(&self) -> [u8; 64] {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = [0u8; 64];
        for (i, &b) in self.0.iter().enumerate() {
            out[2 * i] = HEX[usize::from(b >> 4)];
            out[2 * i + 1] = HEX[usize::from(b & 0x0f)];
        }
        out
    }

    /// Parses a 64-byte ASCII hex string into a [`B3Id`].
    pub fn parse_hex(bytes: &[u8]) -> Option<B3Id> {
        if bytes.len() != 64 {
            return None;
        }
        let mut out = [0u8; 32];
        for i in 0..32 {
            let hi = hex_nibble(bytes[2 * i])?;
            let lo = hex_nibble(bytes[2 * i + 1])?;
            out[i] = (hi << 4) | lo;
        }
        Some(B3Id(out))
    }
}

#[inline]
const fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

impl fmt::Display for B3Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let hex = self.hex();
        let s = core::str::from_utf8(&hex).map_err(|_| fmt::Error)?;
        f.write_str(s)
    }
}

impl fmt::Debug for B3Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let hex = self.hex();
        let s = core::str::from_utf8(&hex[..16]).map_err(|_| fmt::Error)?;
        write!(f, "B3Id({s}..)")
    }
}

/// Deterministic 1-to-1 pair of native BLAKE3 [`B3Id`] and Git wire SHA-1 [`Oid`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DualId {
    pub b3: B3Id,
    pub sha1: Oid,
}

impl DualId {
    pub const ZERO: DualId = DualId { b3: B3Id::ZERO, sha1: ZERO_OID };

    #[inline]
    pub const fn is_zero(self) -> bool {
        self.b3.is_zero()
    }
}

/// Computes Blaze's exact file `ContentId` (`blaze_blake3::derive_key(FILE_DOMAIN, raw)`).
#[inline]
pub fn file_b3(raw: &[u8]) -> B3Id {
    B3Id(blaze_blake3::derive_key(FILE_DOMAIN, raw))
}

/// Computes the dual `(B3Id, Oid)` identity of a raw blob payload.
#[inline]
pub fn blob_dual_id(raw: &[u8]) -> DualId {
    DualId { b3: file_b3(raw), sha1: oid_of(ObjectKind::Blob, raw) }
}

/// Computes the canonical BLAKE3 ID of the empty `B3Tree`.
#[inline]
pub fn empty_tree_b3() -> B3Id {
    B3Id(blaze_blake3::derive_key(TREE_DOMAIN, &[]))
}

/// Returns the canonical dual `(B3Id, Oid)` of the empty tree.
#[inline]
pub fn empty_tree_dual() -> DualId {
    DualId { b3: empty_tree_b3(), sha1: EMPTY_TREE_SHA1 }
}

/// Computes the deterministic BLAKE3 identity of a Git submodule (`0o160000`) gitlink commit OID.
#[inline]
pub fn gitlink_b3(commit_oid: Oid) -> B3Id {
    B3Id(blaze_blake3::derive_key(GITLINK_DOMAIN, &commit_oid.0))
}

// ---------------------------------------------------------------------------
// Canonical `B3Tree` binary format
// ---------------------------------------------------------------------------

/// Byte size of the `B3Tree` header (`count u32 | subtree_files u32 | subtree_bytes u64`).
pub const B3_TREE_HEADER_LEN: usize = 16;
/// Byte size of each fixed-width entry record in `B3Tree` (8-byte aligned!).
///
/// Layout: `mode u32 | name_off u32 | name_len u16 | pad u16 | child_b3 [u8; 32] | child_sha1 [u8; 20]`.
pub const B3_TREE_ENTRY_LEN: usize = 64;

// One decoded directory also needs sort indices and owned VFS entries.
pub(crate) const MAX_TREE_ENTRIES: usize = 1 << 20;

/// Borrowed input entry for encoding a canonical `B3Tree`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct B3TreeBuildEntry<'b> {
    pub mode: u32,
    pub name: &'b [u8],
    pub child_b3: B3Id,
    pub child_sha1: Oid,
    /// Recursive count of leaf files (1 for non-dir; child's `subtree_files` for dir).
    pub subtree_files: u32,
    /// Recursive byte sum of leaf files (blob len for non-dir; child's `subtree_bytes` for dir).
    pub subtree_bytes: u64,
}

impl B3TreeBuildEntry<'_> {
    #[inline]
    pub const fn is_dir(self) -> bool {
        self.mode == 0o040000
    }
}

/// One decoded entry borrowed directly from a [`B3TreeView`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct B3TreeEntry<'b> {
    pub mode: u32,
    pub name: &'b [u8],
    pub child_b3: B3Id,
    pub child_sha1: Oid,
}

impl B3TreeEntry<'_> {
    #[inline]
    pub const fn is_dir(self) -> bool {
        self.mode == 0o040000
    }
}

/// Formats a Git octal mode without leading zeros (e.g. `40000`, `100644`, `100755`, `120000`).
#[inline]
fn format_octal_mode(mode: u32, buf: &mut [u8; 11]) -> &[u8] {
    let mut pos = buf.len();
    let mut m = mode;
    if m == 0 {
        pos -= 1;
        buf[pos] = b'0';
    } else {
        while m != 0 {
            pos -= 1;
            buf[pos] = b'0' + (m & 7) as u8;
            m >>= 3;
        }
    }
    &buf[pos..]
}

/// A Git component whose byte length fits the canonical tree record.
pub fn tree_name_valid(name: &[u8]) -> bool {
    name.len() <= usize::from(u16::MAX) && crate::valid_git_component(name)
}

fn valid_tree_child(mode: u32, name: &[u8], b3: B3Id, sha1: Oid) -> bool {
    name.len() <= usize::from(u16::MAX)
        && crate::valid_git_entry(name, mode)
        && !b3.is_zero()
        && sha1 != ZERO_OID
        && matches!(mode, 0o040000 | 0o100644 | 0o100755 | 0o120000 | 0o160000)
        && (mode != 0o160000 || b3 == gitlink_b3(sha1))
}

/// Encodes `entries` into the canonical `B3Tree` binary format into `out` (cleared first) and
/// returns its exact [`DualId`] (`(tree_b3, tree_sha1)`).
pub fn encode_b3_tree(
    entries: &[B3TreeBuildEntry<'_>],
    out: &mut CapVec<u8>,
) -> Result<DualId, GitError> using alloc: Alloc<'_> {
    encode_b3_tree_into_planted(entries, out, NoPlant)
}

/// Encodes `entries` into canonical `B3Tree` binary format with an optional planted bug control.
pub fn encode_b3_tree_into_planted<P: Planted<GitEnginePlant>>(
    entries: &[B3TreeBuildEntry<'_>],
    out: &mut CapVec<u8>,
    plant: P,
) -> Result<DualId, GitError> using alloc: Alloc<'_> {
    if entries.len() > MAX_TREE_ENTRIES {
        return Err(GitError { file: GitFile::MerkleTree, at: 0, kind: ErrorKind::BudgetExceeded });
    }
    let count = u32::try_from(entries.len()).map_err(|_| GitError {
        file: GitFile::MerkleTree,
        at: 0,
        kind: ErrorKind::BudgetExceeded,
    })?;
    for (i, e) in entries.iter().enumerate() {
        if !valid_tree_child(e.mode, e.name, e.child_b3, e.child_sha1)
            || (!e.is_dir() && e.subtree_files != 1)
            || (e.subtree_files == 0 && e.subtree_bytes != 0)
            || (e.mode == 0o160000 && e.subtree_bytes != 0)
        {
            return Err(GitError {
                file: GitFile::MerkleTree,
                at: i as u64,
                kind: ErrorKind::Malformed,
            });
        }
    }

    let mut order = Scratch::with_capacity(entries.len());
    order.extend_from_iter(0..entries.len());
    // A file and directory with the same name can straddle "name-x" in Git order.
    order.sort_unstable_by(|&a, &b| entries[a].name.cmp(entries[b].name));
    for pair in order.windows(2) {
        if entries[pair[0]].name == entries[pair[1]].name {
            return Err(GitError {
                file: GitFile::MerkleTree,
                at: pair[1] as u64,
                kind: ErrorKind::Malformed,
            });
        }
    }
    if !plant.has(GitEnginePlant::WrongTreeSortOrder) && entries.iter().any(|e| e.is_dir()) {
        order.sort_unstable_by(|&a, &b| {
            let ea = entries[a];
            let eb = entries[b];
            git_tree_name_cmp(ea.name, ea.is_dir(), eb.name, eb.is_dir())
        });
    }

    let mut subtree_files = 0u32;
    let mut subtree_bytes = 0u64;
    let mut names_total = 0usize;
    let mut git_body_len = 0usize;
    let mut octal_buf = [0u8; 11];

    for (pos, &idx) in order.iter().enumerate() {
        let e = entries[idx];
        let overflow = GitError {
            file: GitFile::MerkleTree,
            at: pos as u64,
            kind: ErrorKind::BudgetExceeded,
        };
        subtree_files = subtree_files.checked_add(e.subtree_files).ok_or(overflow)?;
        subtree_bytes = subtree_bytes.checked_add(e.subtree_bytes).ok_or(overflow)?;
        names_total = names_total.checked_add(e.name.len()).ok_or(overflow)?;
        let mode_bytes = format_octal_mode(e.mode, &mut octal_buf);
        git_body_len = git_body_len
            .checked_add(mode_bytes.len() + 1 + e.name.len() + 1 + 20)
            .ok_or(GitError {
                file: GitFile::MerkleTree,
                at: pos as u64,
                kind: ErrorKind::BudgetExceeded,
            })?;
    }
    if u32::try_from(names_total).is_err() {
        return Err(GitError {
            file: GitFile::MerkleTree,
            at: 0,
            kind: ErrorKind::BudgetExceeded,
        });
    }

    // Reserve exact total size: header + entries table + name arena.
    let total_bytes = entries.len().checked_mul(B3_TREE_ENTRY_LEN)
        .and_then(|n| n.checked_add(B3_TREE_HEADER_LEN))
        .and_then(|n| n.checked_add(names_total))
        .filter(|&n| n <= MAX_OBJECT_BYTES)
        .ok_or(GitError { file: GitFile::MerkleTree, at: 0, kind: ErrorKind::BudgetExceeded })?;
    out.clear();
    out.reserve(total_bytes);

    // Header (16B).
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&subtree_files.to_le_bytes());
    out.extend_from_slice(&subtree_bytes.to_le_bytes());

    // Stream both BLAKE3 (TREE_DOMAIN) and Git SHA-1 ("tree <len>\0...") in one pass.
    let mut b3_hasher = blaze_blake3::Hasher::new_derive_key(TREE_DOMAIN);
    let mut sha1_hasher = Sha1::new();
    let mut dec_buf = [0u8; 20];
    sha1_hasher.update(b"tree ");
    sha1_hasher.update(format_usize_dec(git_body_len, &mut dec_buf));
    sha1_hasher.update(&[0u8]);

    let mut name_off = 0u32;
    for &idx in order.iter() {
        let e = entries[idx];
        let name_len = e.name.len() as u16;
        out.extend_from_slice(&e.mode.to_le_bytes());
        out.extend_from_slice(&name_off.to_le_bytes());
        out.extend_from_slice(&name_len.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&e.child_b3.0);
        out.extend_from_slice(&e.child_sha1.0);
        name_off += u32::from(name_len);

        // BLAKE3 canonical tree entry encoding: mode(u32 LE) || name_len(u16 LE) || name || child_b3(32B).
        b3_hasher.update(&e.mode.to_le_bytes());
        b3_hasher.update(&name_len.to_le_bytes());
        b3_hasher.update(e.name);
        b3_hasher.update(&e.child_b3.0);

        // Git SHA-1 canonical tree entry encoding: <octal-mode> <name>\0<20-byte-sha1>.
        let mode_bytes = format_octal_mode(e.mode, &mut octal_buf);
        sha1_hasher.update(mode_bytes);
        sha1_hasher.update(b" ");
        sha1_hasher.update(e.name);
        sha1_hasher.update(&[0u8]);
        sha1_hasher.update(&e.child_sha1.0);
    }

    // Name arena.
    for &idx in order.iter() {
        out.extend_from_slice(entries[idx].name);
    }

    let b3 = B3Id(b3_hasher.finalize());
    let sha1 = Oid(sha1_hasher.finish());
    Ok(DualId { b3, sha1 })
}

/// Zero-copy mmap view over a canonical `B3Tree` binary record.
#[derive(Clone, Copy, Debug)]
pub struct B3TreeView<'b> {
    bytes: &'b [u8],
    count: u32,
    subtree_files: u32,
    subtree_bytes: u64,
    arena_off: usize,
}

impl<'b> B3TreeView<'b> {
    /// Checks the full table and packed arena before exposing binary search or hash reconstruction.
    pub fn parse(bytes: &'b [u8]) -> Result<B3TreeView<'b>, GitError> {
        if bytes.len() < B3_TREE_HEADER_LEN {
            return Err(GitError {
                file: GitFile::MerkleTree,
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
        let count = u32_le(bytes, 0);
        if count as usize > MAX_TREE_ENTRIES || bytes.len() > MAX_OBJECT_BYTES {
            return Err(GitError { file: GitFile::MerkleTree, at: 0, kind: ErrorKind::BudgetExceeded });
        }
        let subtree_files = u32_le(bytes, 4);
        let subtree_bytes = u64_le(bytes, 8);
        let table_bytes = (count as usize).checked_mul(B3_TREE_ENTRY_LEN).ok_or(GitError {
            file: GitFile::MerkleTree,
            at: 0,
            kind: ErrorKind::Malformed,
        })?;
        let arena_off = B3_TREE_HEADER_LEN.checked_add(table_bytes).ok_or(GitError {
            file: GitFile::MerkleTree,
            at: 0,
            kind: ErrorKind::Malformed,
        })?;
        if arena_off > bytes.len() {
            return Err(GitError {
                file: GitFile::MerkleTree,
                at: arena_off as u64,
                kind: ErrorKind::Malformed,
            });
        }
        let view = B3TreeView { bytes, count, subtree_files, subtree_bytes, arena_off };
        let bad = |at: usize| GitError {
            file: GitFile::MerkleTree, at: at as u64, kind: ErrorKind::Malformed,
        };
        let mut previous: Option<B3TreeEntry<'b>> = None;
        let mut next_name = arena_off;
        let mut leaves = 0u32;
        for i in 0..count {
            let off = B3_TREE_HEADER_LEN + i as usize * B3_TREE_ENTRY_LEN;
            let e = view.entry(i)?;
            if u32_le(bytes, off + 4) as usize != next_name - arena_off
                || u16_le(bytes, off + 10) != 0
                || !valid_tree_child(e.mode, e.name, e.child_b3, e.child_sha1)
            {
                return Err(bad(off));
            }
            if let Some(prev) = previous {
                if git_tree_name_cmp(prev.name, prev.is_dir(), e.name, e.is_dir()) != Ordering::Less {
                    return Err(bad(off));
                }
            }
            previous = Some(e);
            // entry() bounded this contiguous name by bytes.len().
            next_name += e.name.len();
            if !e.is_dir() {
                leaves += 1;
            }
        }
        if next_name != bytes.len() || u32::try_from(next_name - arena_off).is_err()
            || leaves > subtree_files || (leaves == count && leaves != subtree_files)
            || (subtree_files == 0 && subtree_bytes != 0)
        {
            return Err(bad(0));
        }
        if leaves != 0 && leaves != count {
            // Search only after proving strict Git order over the entire table.
            for i in 0..count {
                let e = view.entry(i)?;
                if e.is_dir() && view.binary_search_kind(e.name, false)?.is_some() {
                    return Err(bad(B3_TREE_HEADER_LEN + i as usize * B3_TREE_ENTRY_LEN));
                }
            }
        }
        Ok(view)
    }

    #[inline]
    pub const fn len(&self) -> u32 {
        self.count
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    #[inline]
    pub const fn subtree_files(&self) -> u32 {
        self.subtree_files
    }

    #[inline]
    pub const fn subtree_bytes(&self) -> u64 {
        self.subtree_bytes
    }

    #[inline]
    pub const fn raw_bytes(&self) -> &'b [u8] {
        self.bytes
    }

    /// Reads entry `idx` in O(1) directly from the mapped bytes.
    pub fn entry(&self, idx: u32) -> Result<B3TreeEntry<'b>, GitError> {
        if idx >= self.count {
            return Err(GitError {
                file: GitFile::MerkleTree,
                at: u64::from(idx),
                kind: ErrorKind::Malformed,
            });
        }
        let off = B3_TREE_HEADER_LEN + (idx as usize) * B3_TREE_ENTRY_LEN;
        let mode = u32_le(self.bytes, off);
        let name_off = u32_le(self.bytes, off + 4) as usize;
        let name_len = usize::from(u16_le(self.bytes, off + 8));
        let name_start = self.arena_off.checked_add(name_off).ok_or(GitError {
            file: GitFile::MerkleTree,
            at: off as u64,
            kind: ErrorKind::Malformed,
        })?;
        let name_end = name_start.checked_add(name_len).ok_or(GitError {
            file: GitFile::MerkleTree,
            at: off as u64,
            kind: ErrorKind::Malformed,
        })?;
        if name_end > self.bytes.len() {
            return Err(GitError {
                file: GitFile::MerkleTree,
                at: off as u64,
                kind: ErrorKind::Malformed,
            });
        }
        let mut child_b3 = B3Id::ZERO;
        child_b3.0.copy_from_slice(&self.bytes[off + 12..off + 44]);
        let mut child_sha1 = ZERO_OID;
        child_sha1.0.copy_from_slice(&self.bytes[off + 44..off + 64]);
        Ok(B3TreeEntry { mode, name: &self.bytes[name_start..name_end], child_b3, child_sha1 })
    }

    /// Binary search for `(name, is_dir)` using exact Git tree ordering (`O(log K)`).
    fn binary_search_kind(&self, name: &[u8], is_dir: bool) -> Result<Option<B3TreeEntry<'b>>, GitError> {
        let mut lo = 0u32;
        let mut hi = self.count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let e = self.entry(mid)?;
            match git_tree_name_cmp(e.name, e.is_dir(), name, is_dir) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Ok(Some(e)),
            }
        }
        Ok(None)
    }

    /// O(log K) lookup by exact child name (matches either non-directory or directory entry).
    ///
    /// Because Git sorts directories as `name + "/"` (so `a-b` can sit between file `a` and dir
    /// `a`), this searches non-dir first and dir second — strictly `<= 2 * ceil(log2(K))` probes.
    pub fn lookup(&self, name: &[u8]) -> Result<Option<B3TreeEntry<'b>>, GitError> {
        if let Some(e) = self.binary_search_kind(name, false)? {
            return Ok(Some(e));
        }
        self.binary_search_kind(name, true)
    }

    /// Reconstructs the exact canonical Git tree body (`<octal-mode> <name>\0<20-byte-sha1>`) into
    /// `out` (cleared first) directly from this `B3TreeView`'s sorted entries — zero sorting and
    /// zero child reads!
    pub fn encode_git_tree(&self, out: &mut CapVec<u8>) -> Result<(), GitError> using alloc: Alloc<'_> {
        encode_git_tree_from_b3(self, out)
    }

    /// Computes this tree's exact Git SHA-1 [`Oid`] in streaming fashion with zero heap allocation.
    pub fn git_tree_sha1(&self) -> Result<Oid, GitError> {
        let mut octal_buf = [0u8; 11];
        let mut git_len = 0usize;
        for i in 0..self.count {
            let e = self.entry(i)?;
            let mode_b = format_octal_mode(e.mode, &mut octal_buf);
            git_len = git_len
                .checked_add(mode_b.len() + 1 + e.name.len() + 1 + 20)
                .ok_or(GitError {
                    file: GitFile::MerkleTree,
                    at: u64::from(i),
                    kind: ErrorKind::BudgetExceeded,
                })?;
        }
        let mut h = Sha1::new();
        let mut dec_buf = [0u8; 20];
        h.update(b"tree ");
        h.update(format_usize_dec(git_len, &mut dec_buf));
        h.update(&[0u8]);
        for i in 0..self.count {
            let e = self.entry(i)?;
            let mode_b = format_octal_mode(e.mode, &mut octal_buf);
            h.update(mode_b);
            h.update(b" ");
            h.update(e.name);
            h.update(&[0u8]);
            h.update(&e.child_sha1.0);
        }
        Ok(Oid(h.finish()))
    }

    /// Recomputes this tree's canonical BLAKE3 [`B3Id`].
    pub fn compute_b3(&self) -> Result<B3Id, GitError> {
        let mut h = blaze_blake3::Hasher::new_derive_key(TREE_DOMAIN);
        for i in 0..self.count {
            let e = self.entry(i)?;
            let name_len = u16::try_from(e.name.len()).map_err(|_| GitError {
                file: GitFile::MerkleTree,
                at: u64::from(i),
                kind: ErrorKind::Malformed,
            })?;
            h.update(&e.mode.to_le_bytes());
            h.update(&name_len.to_le_bytes());
            h.update(e.name);
            h.update(&e.child_b3.0);
        }
        Ok(B3Id(h.finalize()))
    }
}

/// Reconstructs exact Git tree object bytes from an already-sorted [`B3TreeView`].
pub fn encode_git_tree_from_b3(
    view: &B3TreeView<'_>,
    out: &mut CapVec<u8>,
) -> Result<(), GitError> using alloc: Alloc<'_> {
    out.clear();
    let mut octal_buf = [0u8; 11];
    for i in 0..view.len() {
        let e = view.entry(i)?;
        out.extend_from_slice(format_octal_mode(e.mode, &mut octal_buf));
        out.push(b' ');
        out.extend_from_slice(e.name);
        out.push(0);
        out.extend_from_slice(&e.child_sha1.0);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Canonical `B3Commit` and `B3Tag` verbatim-metadata binary formats
// ---------------------------------------------------------------------------

/// Fixed header prefix size of `B3Commit`: `tree_b3[32] | parent_count u16 | flags u16`.
pub const B3_COMMIT_PREFIX_LEN: usize = 36;
/// Fixed header prefix size of `B3Tag`: `target_b3[32]`.
pub const B3_TAG_PREFIX_LEN: usize = 32;

/// Input for writing a canonical `B3Commit` object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct B3CommitInput<'b> {
    pub tree_b3: B3Id,
    pub parent_b3s: &'b [B3Id],
    /// Verbatim raw Git commit body (preserves `gpgsig`, `encoding`, `mergetag`, custom headers).
    pub raw_git_commit: &'b [u8],
}

/// Returns the slice of `raw_git_commit` after the leading `tree ` and `parent ` header lines,
/// keeping `author`, `committer`, `encoding`, `gpgsig`, `mergetag`, custom headers, and message
/// verbatim.
fn commit_metadata_suffix(raw_git_commit: &[u8]) -> &[u8] {
    let mut pos = 0usize;
    while pos < raw_git_commit.len() {
        let nl = memchr(b'\n', &raw_git_commit[pos..]).map_or(raw_git_commit.len(), |i| pos + i);
        let line = &raw_git_commit[pos..nl];
        if line.starts_with(b"tree ") || line.starts_with(b"parent ") {
            pos = if nl < raw_git_commit.len() { nl + 1 } else { nl };
        } else {
            break;
        }
    }
    &raw_git_commit[pos..]
}

/// Strips non-standard commit headers (only invoked when `GitEnginePlant::DropCommitExtraHeaders`
/// is active in a DST planted-bug control!).
fn strip_extra_commit_headers<'a>(raw: &[u8]) -> Scratch<'a, u8> using alloc: Alloc<'a> {
    let mut out = Scratch::with_capacity(raw.len());
    let mut pos = 0usize;
    let mut skipping_continuation = false;
    while pos < raw.len() {
        let nl = memchr(b'\n', &raw[pos..]).map_or(raw.len(), |i| pos + i);
        let line = &raw[pos..nl];
        let next = if nl < raw.len() { nl + 1 } else { nl };
        if line.is_empty() {
            out.extend_from_slice(&raw[pos..]);
            break;
        }
        if line[0] == b' ' {
            if !skipping_continuation {
                out.extend_from_slice(&raw[pos..next]);
            }
        } else if line.starts_with(b"tree ")
            || line.starts_with(b"parent ")
            || line.starts_with(b"author ")
            || line.starts_with(b"committer ")
        {
            skipping_continuation = false;
            out.extend_from_slice(&raw[pos..next]);
        } else {
            skipping_continuation = true;
        }
        pos = next;
    }
    out
}

/// Encodes a `B3Commit` canonical record into `out` (cleared first) and returns its [`DualId`].
pub fn encode_b3_commit(
    input: &B3CommitInput<'_>,
    out: &mut CapVec<u8>,
) -> Result<DualId, GitError> using alloc: Alloc<'_> {
    encode_b3_commit_planted(input, out, NoPlant)
}

/// Encodes a `B3Commit` canonical record with an optional planted bug control.
pub fn encode_b3_commit_planted<P: Planted<GitEnginePlant>>(
    input: &B3CommitInput<'_>,
    out: &mut CapVec<u8>,
    plant: P,
) -> Result<DualId, GitError> using alloc: Alloc<'_> {
    let parent_count = u16::try_from(input.parent_b3s.len()).map_err(|_| GitError {
        file: GitFile::CommitObject(ZERO_OID),
        at: 0,
        kind: ErrorKind::BudgetExceeded,
    })?;

    if input.raw_git_commit.len() > MAX_OBJECT_BYTES {
        return Err(GitError { file: GitFile::CommitObject(ZERO_OID), at: 0, kind: ErrorKind::BudgetExceeded });
    }
    let stripped_opt = if plant.has(GitEnginePlant::DropCommitExtraHeaders) {
        Some(strip_extra_commit_headers(input.raw_git_commit))
    } else {
        None
    };
    let git_body = stripped_opt.as_ref().map_or(input.raw_git_commit, |buf| buf.as_slice());

    let total = git_body.len().checked_add(B3_COMMIT_PREFIX_LEN + input.parent_b3s.len() * 32)
        .filter(|&n| n <= MAX_OBJECT_BYTES)
        .ok_or(GitError { file: GitFile::CommitObject(ZERO_OID), at: 0, kind: ErrorKind::BudgetExceeded })?;
    out.clear();
    out.reserve(total);
    out.extend_from_slice(&input.tree_b3.0);
    out.extend_from_slice(&parent_count.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    for p in input.parent_b3s {
        out.extend_from_slice(&p.0);
    }
    out.extend_from_slice(git_body);
    canonical_id(ObjectKind::Commit, out.as_slice())
}

pub(crate) fn check_commit_size(
    parent_count: usize,
    author: Signature<'_>,
    committer: Signature<'_>,
    message: &str,
) -> Result<(), GitError> {
    let limit = GitError { file: GitFile::CommitObject(ZERO_OID), at: 0, kind: ErrorKind::BudgetExceeded };
    if parent_count > usize::from(u16::MAX) {
        return Err(limit);
    }
    // Tree line, blank line, and one native ID plus Git parent line per parent.
    let mut total = B3_COMMIT_PREFIX_LEN + 46 + 1 + parent_count * (32 + 48);
    for (prefix, sig) in [("author ", author), ("committer ", committer)] {
        // Six separator bytes and at most twenty bytes for a signed i64 timestamp.
        total = total.saturating_add(prefix.len() + 6 + 20)
            .saturating_add(sig.name.len())
            .saturating_add(sig.email.len())
            .saturating_add(sig.tz.len());
    }
    if total.saturating_add(message.len()) > MAX_OBJECT_BYTES {
        return Err(limit);
    }
    Ok(())
}

/// Helper building a fresh `B3Commit` from structured fields into `out` and returning its [`DualId`].
pub fn build_b3_commit(
    tree: DualId,
    parents: &[DualId],
    author: Signature<'_>,
    committer: Signature<'_>,
    message: &str,
    out: &mut CapVec<u8>,
) -> Result<DualId, GitError> using alloc: Alloc<'_> {
    check_commit_size(parents.len(), author, committer, message)?;
    let mut parent_sha1s = Scratch::with_capacity(parents.len());
    let mut parent_b3s = Scratch::with_capacity(parents.len());
    parent_sha1s.extend_from_iter(parents.iter().map(|p| p.sha1));
    parent_b3s.extend_from_iter(parents.iter().map(|p| p.b3));
    let mut raw_commit = Scratch::new();
    encode_commit_into(tree.sha1, &parent_sha1s, author, committer, message, &mut raw_commit);
    encode_b3_commit(
        &B3CommitInput {
            tree_b3: tree.b3,
            parent_b3s: &parent_b3s,
            raw_git_commit: &raw_commit,
        },
        out,
    )
}

/// Zero-copy view over a canonical `B3Commit` binary record.
#[derive(Clone, Copy, Debug)]
pub struct B3CommitView<'b> {
    bytes: &'b [u8],
    parent_count: usize,
    git_body_off: usize,
}

impl<'b> B3CommitView<'b> {
    pub fn parse(bytes: &'b [u8]) -> Result<B3CommitView<'b>, GitError> {
        if bytes.len() > MAX_OBJECT_BYTES {
            return Err(GitError { file: GitFile::CommitObject(ZERO_OID), at: 0, kind: ErrorKind::BudgetExceeded });
        }
        if bytes.len() < B3_COMMIT_PREFIX_LEN {
            return Err(GitError {
                file: GitFile::CommitObject(ZERO_OID),
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
        let parent_count = usize::from(u16_le(bytes, 32));
        let git_body_off = B3_COMMIT_PREFIX_LEN + parent_count * 32;
        if git_body_off > bytes.len() || u16_le(bytes, 34) != 0 {
            return Err(GitError {
                file: GitFile::CommitObject(ZERO_OID),
                at: git_body_off as u64,
                kind: ErrorKind::Malformed,
            });
        }
        let parsed = crate::objects::parse_commit_body(ZERO_OID, &bytes[git_body_off..])?;
        if bytes[..32] == [0u8; 32] || parsed.parents().count() != parent_count
            || bytes[B3_COMMIT_PREFIX_LEN..git_body_off].chunks_exact(32).any(|p| p == &[0u8; 32])
        {
            return Err(GitError { file: GitFile::CommitObject(ZERO_OID), at: 0, kind: ErrorKind::Malformed });
        }
        Ok(B3CommitView { bytes, parent_count, git_body_off })
    }

    #[inline]
    pub fn tree_b3(&self) -> B3Id {
        let mut tree = B3Id::ZERO;
        tree.0.copy_from_slice(&self.bytes[..32]);
        tree
    }

    #[inline]
    pub const fn parent_count(&self) -> usize {
        self.parent_count
    }

    #[inline]
    pub fn parent_b3(&self, idx: usize) -> Option<B3Id> {
        if idx >= self.parent_count {
            return None;
        }
        let off = B3_COMMIT_PREFIX_LEN + idx * 32;
        let mut parent = B3Id::ZERO;
        parent.0.copy_from_slice(&self.bytes[off..off + 32]);
        Some(parent)
    }

    #[inline]
    pub fn raw_git_commit(&self) -> &'b [u8] {
        &self.bytes[self.git_body_off..]
    }
}

/// Input for writing a canonical `B3Tag` object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct B3TagInput<'b> {
    pub target_b3: B3Id,
    /// Verbatim raw Git annotated tag bytes (preserves PGP/SSH tag signatures).
    pub raw_git_tag: &'b [u8],
}

/// Encodes a canonical `B3Tag` record into `out` (cleared first) and returns its [`DualId`].
/// If the record exceeds the object size limit, leaves `out` empty and returns [`DualId::ZERO`].
pub fn encode_b3_tag(input: &B3TagInput<'_>, out: &mut CapVec<u8>) -> DualId using alloc: Alloc<'_> {
    out.clear();
    if input.raw_git_tag.len() > MAX_OBJECT_BYTES - B3_TAG_PREFIX_LEN {
        return DualId::ZERO;
    }
    let mut b3_h = blaze_blake3::Hasher::new_derive_key(TAG_DOMAIN);
    b3_h.update(&input.target_b3.0);
    b3_h.update(input.raw_git_tag);
    let b3 = B3Id(b3_h.finalize());
    let sha1 = oid_of(ObjectKind::Tag, input.raw_git_tag);

    out.reserve(B3_TAG_PREFIX_LEN + input.raw_git_tag.len());
    out.extend_from_slice(&input.target_b3.0);
    out.extend_from_slice(input.raw_git_tag);
    DualId { b3, sha1 }
}

/// Zero-copy view over a canonical `B3Tag` binary record.
#[derive(Clone, Copy, Debug)]
pub struct B3TagView<'b> {
    bytes: &'b [u8],
}

impl<'b> B3TagView<'b> {
    pub fn parse(bytes: &'b [u8]) -> Result<B3TagView<'b>, GitError> {
        if bytes.len() > MAX_OBJECT_BYTES {
            return Err(GitError { file: GitFile::TagObject(ZERO_OID), at: 0, kind: ErrorKind::BudgetExceeded });
        }
        if bytes.len() < B3_TAG_PREFIX_LEN || bytes[..B3_TAG_PREFIX_LEN] == [0u8; 32] {
            return Err(GitError {
                file: GitFile::TagObject(ZERO_OID),
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
        let raw = &bytes[B3_TAG_PREFIX_LEN..];
        crate::storage::parse_tag_body(ZERO_OID, raw)?;
        Ok(B3TagView { bytes })
    }

    #[inline]
    pub fn target_b3(&self) -> B3Id {
        let mut target = B3Id::ZERO;
        target.0.copy_from_slice(&self.bytes[..32]);
        target
    }

    #[inline]
    pub fn raw_git_tag(&self) -> &'b [u8] {
        &self.bytes[B3_TAG_PREFIX_LEN..]
    }
}

/// Rebuild both identities from the canonical record, preserving the v1 DAG hash format.
/// Git SHA-1 covers the verbatim body, including the references replaced by native IDs in BLAKE3.
pub(crate) fn canonical_id(kind: ObjectKind, body: &[u8]) -> Result<DualId, GitError> {
    if body.len() > MAX_OBJECT_BYTES {
        return Err(GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::BudgetExceeded });
    }
    match kind {
        ObjectKind::Blob => Ok(blob_dual_id(body)),
        ObjectKind::Tree => {
            let tree = B3TreeView::parse(body)?;
            Ok(DualId { b3: tree.compute_b3()?, sha1: tree.git_tree_sha1()? })
        }
        ObjectKind::Commit => {
            let commit = B3CommitView::parse(body)?;
            let mut h = blaze_blake3::Hasher::new_derive_key(COMMIT_DOMAIN);
            h.update(&body[..32]);
            h.update(&u32::from(u16_le(body, 32)).to_le_bytes());
            h.update(&body[B3_COMMIT_PREFIX_LEN..commit.git_body_off]);
            h.update(commit_metadata_suffix(commit.raw_git_commit()));
            Ok(DualId { b3: B3Id(h.finalize()), sha1: oid_of(kind, commit.raw_git_commit()) })
        }
        ObjectKind::Tag => {
            let tag = B3TagView::parse(body)?;
            Ok(DualId {
                b3: B3Id(blaze_blake3::derive_key(TAG_DOMAIN, body)),
                sha1: oid_of(kind, tag.raw_git_tag()),
            })
        }
    }
}

// ---------------------------------------------------------------------------
// `DualObjectStore` trait + `DualAsGitStore` adapter + `SimDualStore`
// ---------------------------------------------------------------------------

/// Pluggable sans-IO dual-hash object store keyed by BOTH native BLAKE3 [`B3Id`] and Git SHA-1
/// [`Oid`].
///
/// Implemented by `SimDualStore` (in-memory, for DSTs/tests) and `BgitVfsDiskStore` (mmap `BGOB`
/// v2 slabs + `BGIX` v2 dual-key index + `BGWL` v1 append-only WAL).
pub trait DualObjectStore<'a> {
    fn has_b3(&self, id: &B3Id) -> bool;
    fn has_sha1(&self, oid: &Oid) -> bool;
    fn b3_to_sha1(&self, id: &B3Id) -> Option<Oid>;
    fn sha1_to_b3(&self, oid: &Oid) -> Option<B3Id>;

    /// Reads the canonical record bytes for `id`:
    /// - `Blob` -> raw file bytes
    /// - `Tree` -> canonical `B3Tree` binary record
    /// - `Commit` -> canonical `B3Commit` binary record
    /// - `Tag` -> canonical `B3Tag` binary record
    ///
    /// Returns [`SlabPayload::Borrowed`] zero-copy when stored `Raw` in memory/mmap, or writes
    /// decompressed bytes into `out` and returns [`SlabPayload::InOut`].
    fn read_b3_cap<'s>(
        &'s self,
        id: &B3Id,
        out: &mut CapVec<u8>,
    ) -> Result<Option<(ObjectKind, SlabPayload<'s>)>, GitError> using alloc: Alloc<'a>;

    /// Reads a canonical tree view using a capability-backed scratch buffer.
    fn read_tree_b3_into<'s>(
        &'s self,
        id: &B3Id,
        out: &'s mut CapVec<u8>,
    ) -> Result<Option<B3TreeView<'s>>, GitError> using alloc: Alloc<'a> {
        let Some((kind, payload)) = read_verified_b3(self, id, out)? else {
            return Ok(None);
        };
        let slice = match payload {
            SlabPayload::Borrowed(bytes) => bytes,
            SlabPayload::InOut => out.as_slice(),
        };
        decode_tree_record(kind, slice)
    }

    /// Copies any borrowed canonical record bytes into the provided output.
    fn read_canonical_into(
        &self,
        id: &B3Id,
        out: &mut CapVec<u8>,
    ) -> Result<Option<ObjectKind>, GitError> using alloc: Alloc<'a> {
        let Some((kind, payload)) = read_verified_b3(self, id, out)? else {
            return Ok(None);
        };
        if let SlabPayload::Borrowed(bytes) = payload {
            out.clear();
            out.extend_from_slice(bytes);
        }
        Ok(Some(kind))
    }

    /// Reconstructs a Git wire body from the canonical record.
    fn read_git_body_by_b3(
        &self,
        id: &B3Id,
        out: &mut CapVec<u8>,
    ) -> Result<Option<ObjectKind>, GitError> using alloc: Alloc<'a> {
        out.clear();
        let mut scratch = Scratch::new();
        let Some((kind, payload)) = read_verified_b3(self, id, &mut scratch)? else {
            return Ok(None);
        };
        let canonical = match payload {
            SlabPayload::Borrowed(bytes) => bytes,
            SlabPayload::InOut => scratch.as_slice(),
        };
        match kind {
            ObjectKind::Blob => out.extend_from_slice(canonical),
            ObjectKind::Tree => encode_git_tree_from_b3(&B3TreeView::parse(canonical)?, out)?,
            ObjectKind::Commit => out.extend_from_slice(B3CommitView::parse(canonical)?.raw_git_commit()),
            ObjectKind::Tag => out.extend_from_slice(B3TagView::parse(canonical)?.raw_git_tag()),
        }
        Ok(Some(kind))
    }

    /// Returns uncompressed byte length of blob `id` in O(log N) without reading payload bytes.
    fn blob_len_b3(&self, id: &B3Id) -> Option<u64>;

    /// Stores a pre-encoded canonical dual-hashed record. Idempotent if `id.b3` already exists.
    fn write_raw_dual(
        &mut self,
        id: DualId,
        kind: ObjectKind,
        canonical_body: &[u8],
    ) -> Result<(), GitError>;

    /// Stores a raw blob payload, computing both `file_b3(raw)` and Git SHA-1.
    fn write_blob(&mut self, raw: &[u8]) -> Result<DualId, GitError> {
        let id = canonical_id(ObjectKind::Blob, raw)?;
        if !already_stored(self, id)? {
            self.write_raw_dual(id, ObjectKind::Blob, raw)?;
        }
        Ok(id)
    }

    /// Encodes and stores a canonical `B3Tree` from `entries`.
    fn write_tree(
        &mut self,
        entries: &[B3TreeBuildEntry<'_>],
        alloc: Alloc<'a>,
    ) -> Result<DualId, GitError> {
        with alloc = alloc {
            let mut buf = Scratch::new();
            let id = encode_b3_tree_into_planted(entries, &mut buf, NoPlant)?;
            if !already_stored(self, id)? {
                self.write_raw_dual(id, ObjectKind::Tree, &buf)?;
            }
            Ok(id)
        }
    }

    /// Encodes and stores a canonical `B3Tree` with a planted bug control (for DSTs).
    fn write_tree_planted<P: Planted<GitEnginePlant>>(
        &mut self,
        entries: &[B3TreeBuildEntry<'_>],
        alloc: Alloc<'a>,
        plant: P,
    ) -> Result<DualId, GitError> {
        with alloc = alloc {
            let mut buf = Scratch::new();
            let id = encode_b3_tree_into_planted(entries, &mut buf, plant)?;
            if !already_stored(self, id)? {
                self.write_raw_dual(id, ObjectKind::Tree, &buf)?;
            }
            Ok(id)
        }
    }

    /// Encodes and stores a canonical `B3Commit`.
    fn write_commit(
        &mut self,
        commit: &B3CommitInput<'_>,
        alloc: Alloc<'a>,
    ) -> Result<DualId, GitError> {
        with alloc = alloc {
            let mut buf = Scratch::new();
            let id = encode_b3_commit(commit, &mut buf)?;
            if !already_stored(self, id)? {
                self.write_raw_dual(id, ObjectKind::Commit, &buf)?;
            }
            Ok(id)
        }
    }

    /// Encodes and stores a canonical `B3Commit` with a planted bug control (for DSTs).
    fn write_commit_planted<P: Planted<GitEnginePlant>>(
        &mut self,
        commit: &B3CommitInput<'_>,
        alloc: Alloc<'a>,
        plant: P,
    ) -> Result<DualId, GitError> {
        with alloc = alloc {
            let mut buf = Scratch::new();
            let id = encode_b3_commit_planted(commit, &mut buf, plant)?;
            if !already_stored(self, id)? {
                self.write_raw_dual(id, ObjectKind::Commit, &buf)?;
            }
            Ok(id)
        }
    }

    /// Encodes and stores a canonical `B3Tag`.
    fn write_tag(&mut self, tag: &B3TagInput<'_>, alloc: Alloc<'a>) -> Result<DualId, GitError> {
        if tag.raw_git_tag.len() > MAX_OBJECT_BYTES - B3_TAG_PREFIX_LEN {
            return Err(GitError { file: GitFile::TagObject(ZERO_OID), at: 0, kind: ErrorKind::BudgetExceeded });
        }
        if tag.target_b3.is_zero() {
            return Err(GitError { file: GitFile::TagObject(ZERO_OID), at: 0, kind: ErrorKind::Malformed });
        }
        crate::storage::parse_tag_body(ZERO_OID, tag.raw_git_tag)?;
        with alloc = alloc {
            let mut buf = Scratch::new();
            let id = encode_b3_tag(tag, &mut buf);
            if !already_stored(self, id)? {
                self.write_raw_dual(id, ObjectKind::Tag, &buf)?;
            }
            Ok(id)
        }
    }

    /// Appends all stored [`DualId`]s into `out` in deterministic order.
    fn list_dual_ids(&self, out: &mut CapVec<DualId>) -> Result<(), GitError> using alloc: Alloc<'a>;
}

/// Bind the borrowed or decompressed payload to the requested key before exposing it.
pub(crate) fn read_verified_b3<'s, 'a, S: DualObjectStore<'a> + ?Sized>(
    store: &'s S,
    id: &B3Id,
    out: &mut CapVec<u8>,
) -> Result<Option<(ObjectKind, SlabPayload<'s>)>, GitError> using alloc: Alloc<'a> {
    out.clear();
    let (kind, payload) = match store.read_b3_cap(id, out) {
        Ok(Some(record)) => record,
        Ok(None) => {
            out.clear();
            return Ok(None);
        }
        Err(error) => {
            out.clear();
            return Err(error);
        }
    };
    let bytes = match &payload {
        SlabPayload::Borrowed(bytes) => *bytes,
        SlabPayload::InOut => out.as_slice(),
    };
    let verified = canonical_id(kind, bytes).and_then(|actual| {
        if actual.b3 != *id || !already_stored(store, actual)? {
            return Err(GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::ChecksumMismatch });
        }
        Ok(())
    });
    if let Err(error) = verified {
        out.clear();
        return Err(error);
    }
    Ok(Some((kind, payload)))
}

pub(crate) fn already_stored<'a, S: DualObjectStore<'a> + ?Sized>(store: &S, id: DualId) -> Result<bool, GitError> {
    let sha1 = store.b3_to_sha1(&id.b3);
    let b3 = store.sha1_to_b3(&id.sha1);
    if sha1.is_none() && b3.is_none() {
        return Ok(false);
    }
    if sha1 == Some(id.sha1) && b3 == Some(id.b3) {
        return Ok(true);
    }
    Err(GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::ChecksumMismatch })
}

fn decode_tree_record(kind: ObjectKind, bytes: &[u8]) -> Result<Option<B3TreeView<'_>>, GitError> {
    if kind != ObjectKind::Tree {
        return Err(GitError {
            file: GitFile::MerkleTree,
            at: 0,
            kind: ErrorKind::WrongObjectKind { want: ObjectKind::Tree, got: kind },
        });
    }
    Ok(Some(B3TreeView::parse(bytes)?))
}

/// Read-only [`ObjectStore`] view over any [`DualObjectStore`] for verified Git PACK v2
/// export and Git wire protocol serving (`push`, `serve`, `disinfect`).
pub struct DualAsGitStore<'s, S: ?Sized> {
    store: &'s S,
}

impl<'s, S: ?Sized> DualAsGitStore<'s, S> {
    #[inline]
    pub const fn new(store: &'s S) -> Self {
        Self { store }
    }
}

impl<'a, S: DualObjectStore<'a> + ?Sized> ObjectStore<'a> for DualAsGitStore<'_, S> {
    fn has_object(&self, oid: &Oid) -> bool {
        self.store.has_sha1(oid)
    }

    fn read_object_into(&self, oid: &Oid, out: &mut CapVec<u8>) -> Result<Option<ObjectKind>, GitError>
    using alloc: Alloc<'a> {
        let Some(b3) = self.store.sha1_to_b3(oid) else {
            out.clear();
            return Ok(None);
        };
        let kind = self.store.read_git_body_by_b3(&b3, out)?;
        if let Some(actual) = kind {
            if oid_of(actual, out.as_slice()) != *oid {
                out.clear();
                return Err(GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::ChecksumMismatch });
            }
        }
        Ok(kind)
    }

    fn write_object(&mut self, _kind: ObjectKind, _body: &[u8]) -> Result<Oid, GitError> {
        Err(GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::UnexpectedReply })
    }

    fn list_oids_into(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a> {
        let mut duals = Scratch::new();
        self.store.list_dual_ids(&mut duals)?;
        let start = out.len();
        for d in &duals {
            out.push(d.sha1);
        }
        out[start..].sort_unstable();
        Ok(())
    }
}

struct StoredDual<'a> {
    sha1: Oid,
    kind: ObjectKind,
    body: Scratch<'a, u8>,
}

/// Pure sans-IO in-memory [`DualObjectStore`] in the caller's [`Alloc`] (for DSTs & unit tests).
pub struct SimDualStore<'a> {
    alloc: Alloc<'a>,
    by_b3: Guarded<'a, Map<B3Id, StoredDual<'a>, BuildKeyHasher>>,
    sha1_index: Guarded<'a, Map<Oid, B3Id, BuildKeyHasher>>,
}

impl<'a> SimDualStore<'a> {
    pub fn new(alloc: Alloc<'a>) -> SimDualStore<'a> {
        let mut store = SimDualStore {
            alloc,
            by_b3: guard(Map::with_hasher(BuildKeyHasher::default()), alloc),
            sha1_index: guard(Map::with_hasher(BuildKeyHasher::default()), alloc),
        };
        // Seed canonical empty tree so empty roots always resolve cleanly.
        with alloc = alloc {
            let id = empty_tree_dual();
            let body = Scratch::from_slice_in(&[0u8; B3_TREE_HEADER_LEN], alloc);
            store.by_b3.0.insert(id.b3, StoredDual { sha1: id.sha1, kind: ObjectKind::Tree, body });
            store.sha1_index.0.insert(id.sha1, id.b3);
        }
        store
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.by_b3.0.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.by_b3.0.is_empty()
    }
}

impl<'a> DualObjectStore<'a> for SimDualStore<'a> {
    fn has_b3(&self, id: &B3Id) -> bool {
        self.by_b3.0.contains_key(id)
    }

    fn has_sha1(&self, oid: &Oid) -> bool {
        self.sha1_index.0.contains_key(oid)
    }

    fn b3_to_sha1(&self, id: &B3Id) -> Option<Oid> {
        self.by_b3.0.get(id).map(|obj| obj.sha1)
    }

    fn sha1_to_b3(&self, oid: &Oid) -> Option<B3Id> {
        self.sha1_index.0.get(oid).copied()
    }

    fn read_b3_cap<'s>(
        &'s self,
        id: &B3Id,
        _out: &mut CapVec<u8>,
    ) -> Result<Option<(ObjectKind, SlabPayload<'s>)>, GitError> using alloc: Alloc<'a> {
        let _ = alloc;
        Ok(self.by_b3.0.get(id).map(|obj| (obj.kind, SlabPayload::Borrowed(obj.body.as_slice()))))
    }

    fn blob_len_b3(&self, id: &B3Id) -> Option<u64> {
        self.by_b3.0.get(id).filter(|obj| obj.kind == ObjectKind::Blob).map(|obj| obj.body.len() as u64)
    }

    fn write_raw_dual(
        &mut self,
        id: DualId,
        kind: ObjectKind,
        canonical_body: &[u8],
    ) -> Result<(), GitError> {
        let mismatch = GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::ChecksumMismatch };
        if canonical_id(kind, canonical_body)? != id {
            return Err(mismatch);
        }
        if let Some(stored) = self.by_b3.0.get(&id.b3) {
            if stored.sha1 != id.sha1 || stored.kind != kind || stored.body.as_slice() != canonical_body {
                return Err(mismatch);
            }
            return Ok(());
        }
        if self.sha1_index.0.contains_key(&id.sha1) {
            return Err(mismatch);
        }
        with alloc = self.alloc {
            let mut copy = Scratch::with_capacity(canonical_body.len());
            copy.extend_from_slice(canonical_body);
            self.by_b3.0.insert(id.b3, StoredDual { sha1: id.sha1, kind, body: copy });
            self.sha1_index.0.insert(id.sha1, id.b3);
        }
        Ok(())
    }

    fn list_dual_ids(&self, out: &mut CapVec<DualId>) -> Result<(), GitError> using alloc: Alloc<'a> {
        let start = out.len();
        for (&b3, obj) in self.by_b3.0.iter() {
            out.push(DualId { b3, sha1: obj.sha1 });
        }
        out[start..].sort_unstable();
        Ok(())
    }
}
