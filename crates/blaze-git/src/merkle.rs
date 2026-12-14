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
    AVec, Alloc, Vec,
    cap::Vec as CapVec,
    planted::{NoPlant, Planted},
};
use blaze_sha1::Sha1;

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Guarded, Scratch, guard},
    plant::GitEnginePlant,
    slab::SlabPayload,
    storage::{ObjectStore, Signature, ZERO_OID, encode_commit_into, git_tree_name_cmp},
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
        let s = core::str::from_utf8(&hex).expect("ascii hex");
        f.write_str(s)
    }
}

impl fmt::Debug for B3Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let hex = self.hex();
        let s = core::str::from_utf8(&hex[..16]).expect("ascii hex");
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

#[inline]
fn u16_le(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([b[at], b[at + 1]])
}

#[inline]
fn u32_le(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

#[inline]
fn u64_le(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes([
        b[at],
        b[at + 1],
        b[at + 2],
        b[at + 3],
        b[at + 4],
        b[at + 5],
        b[at + 6],
        b[at + 7],
    ])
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

#[inline]
fn format_usize_dec(mut v: usize, buf: &mut [u8; 20]) -> &[u8] {
    let mut pos = buf.len();
    loop {
        pos -= 1;
        buf[pos] = b'0' + (v % 10) as u8;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    &buf[pos..]
}

/// Validates a single tree entry name component (non-empty, no `/`, no NUL, not `.` or `..`).
pub fn tree_name_valid(name: &[u8]) -> bool {
    if name.is_empty() || name.len() > usize::from(u16::MAX) || name == b"." || name == b".." {
        return false;
    }
    memchr(b'/', name).is_none() && memchr(0, name).is_none()
}

/// Encodes `entries` into the canonical `B3Tree` binary format into `out` (cleared first) and
/// returns its exact [`DualId`] (`(tree_b3, tree_sha1)`).
pub fn encode_b3_tree<'a>(
    entries: &[B3TreeBuildEntry<'_>],
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
) -> Result<DualId, GitError> {
    encode_b3_tree_planted(entries, alloc, out, NoPlant)
}

/// Encodes `entries` into canonical `B3Tree` binary format with an optional planted bug control.
pub fn encode_b3_tree_planted<'a, P: Planted<GitEnginePlant>>(
    entries: &[B3TreeBuildEntry<'_>],
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
    plant: P,
) -> Result<DualId, GitError> {
    with alloc = alloc {
        encode_b3_tree_impl(entries, &mut EncodedBytes::Legacy(out), plant)
    }
}

pub(crate) fn encode_b3_tree_into_planted<P: Planted<GitEnginePlant>>(
    entries: &[B3TreeBuildEntry<'_>],
    out: &mut CapVec<u8>,
    plant: P,
) -> Result<DualId, GitError> using alloc: Alloc<'_> {
    encode_b3_tree_impl(entries, &mut EncodedBytes::Cap(out), plant)
}

enum EncodedBytes<'s, 'a> {
    Legacy(&'s mut AVec<'a, u8>),
    Cap(&'s mut CapVec<u8>),
}

impl EncodedBytes<'_, '_> {
    fn reset(&mut self, capacity: usize) using alloc: Alloc<'_> {
        match self {
            Self::Legacy(out) => {
                out.clear();
                out.reserve(capacity);
            }
            Self::Cap(out) => {
                out.clear();
                out.reserve(capacity);
            }
        }
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) using alloc: Alloc<'_> {
        match self {
            Self::Legacy(out) => out.extend_from_slice(bytes),
            Self::Cap(out) => out.extend_from_slice(bytes),
        }
    }
}

fn encode_b3_tree_impl<P: Planted<GitEnginePlant>>(
    entries: &[B3TreeBuildEntry<'_>],
    out: &mut EncodedBytes<'_, '_>,
    plant: P,
) -> Result<DualId, GitError> using alloc: Alloc<'_> {
    let count = u32::try_from(entries.len()).map_err(|_| GitError {
        file: GitFile::MerkleTree,
        at: 0,
        kind: ErrorKind::BudgetExceeded,
    })?;
    for (i, e) in entries.iter().enumerate() {
        if !tree_name_valid(e.name) {
            return Err(GitError {
                file: GitFile::MerkleTree,
                at: i as u64,
                kind: ErrorKind::Malformed,
            });
        }
    }

    let mut order = Scratch::with_capacity(entries.len());
    order.extend_from_iter(0..entries.len());
    if plant.has(GitEnginePlant::WrongTreeSortOrder) {
        order.sort_unstable_by(|&a, &b| entries[a].name.cmp(entries[b].name));
    } else {
        order.sort_unstable_by(|&a, &b| {
            let ea = entries[a];
            let eb = entries[b];
            git_tree_name_cmp(ea.name, ea.is_dir(), eb.name, eb.is_dir())
        });
    }

    // Check for duplicate names after sorting (note: in Git ordering a file and dir with the same
    // name might not be adjacent if `name-x` lies between them, so also verify adjacent and quick
    // check when names match).
    let mut subtree_files = 0u32;
    let mut subtree_bytes = 0u64;
    let mut names_total = 0usize;
    let mut git_body_len = 0usize;
    let mut octal_buf = [0u8; 11];

    for (pos, &idx) in order.iter().enumerate() {
        let e = entries[idx];
        if pos > 0 && entries[order[pos - 1]].name == e.name {
            return Err(GitError {
                file: GitFile::MerkleTree,
                at: pos as u64,
                kind: ErrorKind::Malformed,
            });
        }
        subtree_files = subtree_files.saturating_add(e.subtree_files);
        subtree_bytes = subtree_bytes.saturating_add(e.subtree_bytes);
        names_total = names_total.checked_add(e.name.len()).ok_or(GitError {
            file: GitFile::MerkleTree,
            at: pos as u64,
            kind: ErrorKind::BudgetExceeded,
        })?;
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
    let total_bytes = B3_TREE_HEADER_LEN + entries.len() * B3_TREE_ENTRY_LEN + names_total;
    out.reset(total_bytes);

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
    /// Parses a `B3Tree` header in O(1) without allocating or scanning all entries.
    pub fn parse(bytes: &'b [u8]) -> Result<B3TreeView<'b>, GitError> {
        if bytes.len() < B3_TREE_HEADER_LEN {
            return Err(GitError {
                file: GitFile::MerkleTree,
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
        let count = u32_le(bytes, 0);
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
        Ok(B3TreeView { bytes, count, subtree_files, subtree_bytes, arena_off })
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
        let child_b3 = B3Id(self.bytes[off + 12..off + 44].try_into().expect("32 bytes"));
        let child_sha1 = Oid(self.bytes[off + 44..off + 64].try_into().expect("20 bytes"));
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
    pub fn encode_git_tree<'a>(&self, out: &mut AVec<'a, u8>) -> Result<(), GitError> {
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
pub fn encode_git_tree_from_b3<'a>(
    view: &B3TreeView<'_>,
    out: &mut AVec<'a, u8>,
) -> Result<(), GitError> {
    out.clear();
    let mut octal_buf = [0u8; 11];
    for i in 0..view.len() {
        let e = view.entry(i)?;
        let mode_b = format_octal_mode(e.mode, &mut octal_buf);
        out.extend_from_slice(mode_b);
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

    let stripped_opt = if plant.has(GitEnginePlant::DropCommitExtraHeaders) {
        Some(strip_extra_commit_headers(input.raw_git_commit))
    } else {
        None
    };
    let git_body = stripped_opt.as_ref().map_or(input.raw_git_commit, |buf| buf.as_slice());

    let mut b3_h = blaze_blake3::Hasher::new_derive_key(COMMIT_DOMAIN);
    b3_h.update(&input.tree_b3.0);
    b3_h.update(&(input.parent_b3s.len() as u32).to_le_bytes());
    for p in input.parent_b3s {
        b3_h.update(&p.0);
    }
    b3_h.update(commit_metadata_suffix(git_body));
    let b3 = B3Id(b3_h.finalize());
    let sha1 = oid_of(ObjectKind::Commit, git_body);

    out.clear();
    out.reserve(B3_COMMIT_PREFIX_LEN + input.parent_b3s.len() * 32 + git_body.len());
    out.extend_from_slice(&input.tree_b3.0);
    out.extend_from_slice(&parent_count.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    for p in input.parent_b3s {
        out.extend_from_slice(&p.0);
    }
    out.extend_from_slice(git_body);
    Ok(DualId { b3, sha1 })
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
        if bytes.len() < B3_COMMIT_PREFIX_LEN {
            return Err(GitError {
                file: GitFile::CommitObject(ZERO_OID),
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
        let parent_count = usize::from(u16_le(bytes, 32));
        let git_body_off = B3_COMMIT_PREFIX_LEN + parent_count * 32;
        if git_body_off > bytes.len() {
            return Err(GitError {
                file: GitFile::CommitObject(ZERO_OID),
                at: git_body_off as u64,
                kind: ErrorKind::Malformed,
            });
        }
        Ok(B3CommitView { bytes, parent_count, git_body_off })
    }

    #[inline]
    pub fn tree_b3(&self) -> B3Id {
        B3Id(self.bytes[0..32].try_into().expect("32 bytes"))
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
        Some(B3Id(self.bytes[off..off + 32].try_into().expect("32 bytes")))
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
pub fn encode_b3_tag(input: &B3TagInput<'_>, out: &mut CapVec<u8>) -> DualId using alloc: Alloc<'_> {
    let mut b3_h = blaze_blake3::Hasher::new_derive_key(TAG_DOMAIN);
    b3_h.update(&input.target_b3.0);
    b3_h.update(input.raw_git_tag);
    let b3 = B3Id(b3_h.finalize());
    let sha1 = oid_of(ObjectKind::Tag, input.raw_git_tag);

    out.clear();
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
        if bytes.len() < B3_TAG_PREFIX_LEN {
            return Err(GitError {
                file: GitFile::TagObject(ZERO_OID),
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
        Ok(B3TagView { bytes })
    }

    #[inline]
    pub fn target_b3(&self) -> B3Id {
        B3Id(self.bytes[0..32].try_into().expect("32 bytes"))
    }

    #[inline]
    pub fn raw_git_tag(&self) -> &'b [u8] {
        &self.bytes[B3_TAG_PREFIX_LEN..]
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
    fn read_b3<'s>(
        &'s self,
        id: &B3Id,
        out: &mut AVec<'a, u8>,
    ) -> Result<Option<(ObjectKind, SlabPayload<'s>)>, GitError>;

    /// Reads a canonical record into a capability-backed scratch buffer.
    fn read_b3_cap<'s>(
        &'s self,
        id: &B3Id,
        out: &mut CapVec<u8>,
    ) -> Result<Option<(ObjectKind, SlabPayload<'s>)>, GitError> using alloc: Alloc<'a> {
        let mut legacy = Vec::new_in(alloc);
        let record = self.read_b3(id, &mut legacy)?;
        if matches!(record, Some((_, SlabPayload::InOut))) {
            out.clear();
            out.extend_from_slice(&legacy);
        }
        Ok(record)
    }

    /// Reads a canonical tree view using a capability-backed scratch buffer.
    fn read_tree_b3_into<'s>(
        &'s self,
        id: &B3Id,
        out: &'s mut CapVec<u8>,
    ) -> Result<Option<B3TreeView<'s>>, GitError> using alloc: Alloc<'a> {
        let Some((kind, payload)) = self.read_b3_cap(id, out)? else {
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
        let Some((kind, payload)) = self.read_b3_cap(id, out)? else {
            return Ok(None);
        };
        if let SlabPayload::Borrowed(bytes) = payload {
            out.clear();
            out.extend_from_slice(bytes);
        }
        Ok(Some(kind))
    }

    /// Reads a canonical `B3Tree` directly as a zero-copy [`B3TreeView`].
    fn read_tree_b3<'s>(
        &'s self,
        id: &B3Id,
        out: &'s mut AVec<'a, u8>,
    ) -> Result<Option<B3TreeView<'s>>, GitError> {
        let Some((kind, payload)) = self.read_b3(id, out)? else {
            return Ok(None);
        };
        let slice: &'s [u8] = match payload {
            SlabPayload::Borrowed(s) => s,
            SlabPayload::InOut => out.as_slice(),
        };
        decode_tree_record(kind, slice)
    }

    /// Reads canonical record bytes for `id` directly into `out` (always populated).
    fn read_b3_into(
        &self,
        id: &B3Id,
        out: &mut AVec<'a, u8>,
    ) -> Result<Option<ObjectKind>, GitError> {
        let Some((kind, payload)) = self.read_b3(id, out)? else {
            return Ok(None);
        };
        if let SlabPayload::Borrowed(slice) = payload {
            out.clear();
            out.extend_from_slice(slice);
        }
        Ok(Some(kind))
    }

    /// Reads the exact Git wire body for `id` into `out` (zero re-hashing of blobs; on-the-fly Git
    /// tree encoding from `B3TreeView`; verbatim Git commit/tag bytes).
    fn read_git_body_by_b3(
        &self,
        id: &B3Id,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, u8>,
    ) -> Result<Option<ObjectKind>, GitError> {
        let mut scratch = Vec::new_in(alloc);
        let Some((kind, payload)) = self.read_b3(id, &mut scratch)? else {
            return Ok(None);
        };
        let canonical: &[u8] = match payload {
            SlabPayload::Borrowed(s) => s,
            SlabPayload::InOut => scratch.as_slice(),
        };
        out.clear();
        match kind {
            ObjectKind::Blob => out.extend_from_slice(canonical),
            ObjectKind::Tree => {
                let view = B3TreeView::parse(canonical)?;
                encode_git_tree_from_b3(&view, out)?;
            }
            ObjectKind::Commit => {
                let view = B3CommitView::parse(canonical)?;
                out.extend_from_slice(view.raw_git_commit());
            }
            ObjectKind::Tag => {
                let view = B3TagView::parse(canonical)?;
                out.extend_from_slice(view.raw_git_tag());
            }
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
        let id = blob_dual_id(raw);
        if !self.has_b3(&id.b3) {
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
            if !self.has_b3(&id.b3) {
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
            if !self.has_b3(&id.b3) {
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
            if !self.has_b3(&id.b3) {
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
            if !self.has_b3(&id.b3) {
                self.write_raw_dual(id, ObjectKind::Commit, &buf)?;
            }
            Ok(id)
        }
    }

    /// Encodes and stores a canonical `B3Tag`.
    fn write_tag(&mut self, tag: &B3TagInput<'_>, alloc: Alloc<'a>) -> Result<DualId, GitError> {
        with alloc = alloc {
            let mut buf = Scratch::new();
            let id = encode_b3_tag(tag, &mut buf);
            if !self.has_b3(&id.b3) {
                self.write_raw_dual(id, ObjectKind::Tag, &buf)?;
            }
            Ok(id)
        }
    }

    /// Appends all stored [`DualId`]s into `out` in deterministic order.
    fn list_dual_ids(&self, out: &mut AVec<'a, DualId>) -> Result<(), GitError>;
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

/// Read-only [`ObjectStore`] view over any [`DualObjectStore`] for zero-rehash Git PACK v2
/// export and Git wire protocol serving (`push`, `serve`, `disinfect`).
pub struct DualAsGitStore<'s, 'a, S: DualObjectStore<'a> + ?Sized> {
    store: &'s S,
    alloc: Alloc<'a>,
}

impl<'s, 'a, S: DualObjectStore<'a> + ?Sized> DualAsGitStore<'s, 'a, S> {
    #[inline]
    pub const fn new(store: &'s S, alloc: Alloc<'a>) -> DualAsGitStore<'s, 'a, S> {
        DualAsGitStore { store, alloc }
    }
}

impl<'a, S: DualObjectStore<'a> + ?Sized> ObjectStore<'a> for DualAsGitStore<'_, 'a, S> {
    fn has_object(&self, oid: &Oid) -> bool {
        self.store.has_sha1(oid)
    }

    fn read_object(&self, oid: &Oid, out: &mut AVec<'a, u8>) -> Result<Option<ObjectKind>, GitError> {
        let Some(b3) = self.store.sha1_to_b3(oid) else {
            out.clear();
            return Ok(None);
        };
        self.store.read_git_body_by_b3(&b3, self.alloc, out)
    }

    fn write_object(&mut self, _kind: ObjectKind, _body: &[u8]) -> Result<Oid, GitError> {
        Err(GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::UnexpectedReply })
    }

    fn list_oids(&self, out: &mut AVec<'a, Oid>) -> Result<(), GitError> {
        let mut duals = Vec::new_in(self.alloc);
        self.store.list_dual_ids(&mut duals)?;
        for d in duals {
            out.push(d.sha1);
        }
        out.sort_unstable();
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
            let mut empty_buf = Scratch::new();
            let empty_id = encode_b3_tree_into_planted(&[], &mut empty_buf, NoPlant).expect("empty tree");
            let _ = store.write_raw_dual(empty_id, ObjectKind::Tree, &empty_buf);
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

    fn read_b3<'s>(
        &'s self,
        id: &B3Id,
        _out: &mut AVec<'a, u8>,
    ) -> Result<Option<(ObjectKind, SlabPayload<'s>)>, GitError> {
        let Some(obj) = self.by_b3.0.get(id) else {
            return Ok(None);
        };
        Ok(Some((obj.kind, SlabPayload::Borrowed(obj.body.as_slice()))))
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
        self.by_b3.0.get(id).map(|obj| obj.body.len() as u64)
    }

    fn write_raw_dual(
        &mut self,
        id: DualId,
        kind: ObjectKind,
        canonical_body: &[u8],
    ) -> Result<(), GitError> {
        if self.by_b3.0.contains_key(&id.b3) {
            return Ok(());
        }
        with alloc = self.alloc {
            let mut copy = Scratch::with_capacity(canonical_body.len());
            copy.extend_from_slice(canonical_body);
            self.by_b3.0.insert(id.b3, StoredDual { sha1: id.sha1, kind, body: copy });
            self.sha1_index.0.insert(id.sha1, id.b3);
        }
        Ok(())
    }

    fn list_dual_ids(&self, out: &mut AVec<'a, DualId>) -> Result<(), GitError> {
        for (&b3, obj) in self.by_b3.0.iter() {
            out.push(DualId { b3, sha1: obj.sha1 });
        }
        out.sort_unstable();
        Ok(())
    }
}
