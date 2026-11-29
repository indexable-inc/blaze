//! Content-addressed `BZMT01` module trees, `O(1)`/`O(N)` diff engine, iterative reverse-edge
//! transitive invalidation (zero recursion), and flat-arena [`MerkleModuleTree`] with **zero
//! stored allocators** (`UnmanagedVec` + `BrandedAlloc` + `DropWith`).
//!
//! # Binary layout of `BZMT01` (`ModuleTreeRecord`, little-endian, 8-byte aligned)
//!
//! | Offset | Size | Field |
//! |---|---|---|
//! | `0..8` | 8 | `magic = b"BZMT01\0\0"` |
//! | `8..12` | 4 | `version: u32 = 1` |
//! | `12..16` | 4 | `entry_count: u32` |
//! | `16..24` | 8 | `total_len: u64` (`88 + entry_count * 128`) |
//! | `24..56` | 32 | `root_digest: [u8; 32]` ([`TreeDigest`]) |
//! | `56..88` | 32 | `record_checksum: [u8; 32]` (BLAKE3 over header prefix + all entries) |
//! | `88..` | `entry_count * 128` | strictly sorted unique [`TreeEntry`] rows (`ItemKey`, `NodeDigest`, `SurfaceDigest`, `BodyDigest`) |

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::iter::FusedIterator;
use core::mem::DropGuard;

use blaze_blake3::Hasher;
use blaze_id::{ContentId, ItemKey};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{BrandedAlloc, DropWith, UnmanagedVec};

use crate::node::{
    BodyDigest, ItemNodeInput, MerkleError, NodeDigest, SurfaceDigest, VerifiedItemNode,
    dedup_sorted_unmanaged, encode_item_node_planted, push_bytes, read_array_32, read_u32_le,
    read_u64_le,
};
use crate::plant::MerklePlant;

/// Magic header for canonical module tree records (`BZMT01`).
pub const TREE_MAGIC: [u8; 8] = *b"BZMT01\0\0";

/// Format version of `BZMT01`.
pub const TREE_VERSION: u32 = 1;

/// Fixed 8-byte-aligned header size of `BZMT01` in bytes (`11 * 8`).
pub const TREE_HEADER_SIZE: usize = 88;

/// Fixed 8-byte-aligned wire size of one [`TreeEntry`] row (`4 * 32 = 128`).
pub const TREE_ENTRY_WIRE_SIZE: usize = 128;

const DOMAIN_TREE_ROOT: &str = "blaze-item-merkle v1 tree-root";
const DOMAIN_TREE_CHECKSUM: &str = "blaze-item-merkle v1 tree-checksum";

/// Content-addressed BLAKE3 root digest of an entire crate/module tree.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct TreeDigest(pub [u8; 32]);

impl TreeDigest {
    /// All-zero sentinel digest.
    pub const EMPTY: TreeDigest = TreeDigest([0u8; 32]);

    /// Constructs a [`TreeDigest`] directly from raw digest bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> TreeDigest {
        TreeDigest(bytes)
    }

    /// Returns the raw 32-byte root digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// One canonical entry inside a `BZMT01` [`ModuleTreeRecord`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TreeEntry {
    pub key: ItemKey,
    pub node_digest: NodeDigest,
    pub surface_digest: SurfaceDigest,
    pub body_digest: BodyDigest,
}

impl TreeEntry {
    /// Builds a [`TreeEntry`] directly from a [`VerifiedItemNode`] and its portable [`ItemKey`].
    #[inline]
    pub const fn from_verified_node(key: ItemKey, node: &VerifiedItemNode<'_>) -> TreeEntry {
        TreeEntry {
            key,
            node_digest: node.node_digest(),
            surface_digest: node.surface_digest(),
            body_digest: node.body_digest(),
        }
    }
}

/// Encoder namespace for contiguous zero-copy `BZMT01` module tree records.
pub struct ModuleTreeRecord;

impl ModuleTreeRecord {
    /// Encodes `entries` into a canonical, 8-byte-aligned `BZMT01` record in `alloc`, sorting by
    /// [`ItemKey`] and rejecting duplicate keys.
    pub fn encode<'id, A: Allocator>(
        entries: &[TreeEntry],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, u8>, MerkleError> {
        ModuleTreeRecord::encode_in(entries, alloc)
    }

    /// Alias of [`ModuleTreeRecord::encode`] taking `&BrandedAlloc<'id, A>`.
    pub fn encode_in<'id, A: Allocator>(
        entries: &[TreeEntry],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, u8>, MerkleError> {
        let mut sorted = DropGuard::new(
            UnmanagedVec::try_with_capacity_in(entries.len(), alloc)
                .map_err(|_| MerkleError::AllocFailure)?,
            move |v: UnmanagedVec<'id, TreeEntry>| v.free(alloc),
        );
        sorted
            .try_extend_from_slice(entries, alloc)
            .map_err(|_| MerkleError::AllocFailure)?;
        sorted.sort_unstable_by(|a, b| a.key.cmp(&b.key));

        let mut prev_key: Option<ItemKey> = None;
        for entry in sorted.as_slice() {
            if prev_key == Some(entry.key) {
                return Err(MerkleError::DuplicateItemKey { key: entry.key });
            }
            prev_key = Some(entry.key);
        }

        let entry_count_u32 =
            u32::try_from(sorted.len()).map_err(|_| MerkleError::LengthOverflow)?;
        let entries_bytes_len = sorted
            .len()
            .checked_mul(TREE_ENTRY_WIRE_SIZE)
            .ok_or(MerkleError::LengthOverflow)?;
        let total_len = TREE_HEADER_SIZE
            .checked_add(entries_bytes_len)
            .ok_or(MerkleError::LengthOverflow)?;
        let total_len_u64 = u64::try_from(total_len).map_err(|_| MerkleError::LengthOverflow)?;

        let mut root_hasher = Hasher::new_derive_key(DOMAIN_TREE_ROOT);
        root_hasher.update(&TREE_MAGIC);
        root_hasher.update(&TREE_VERSION.to_le_bytes());
        root_hasher.update(&entry_count_u32.to_le_bytes());
        for entry in sorted.as_slice() {
            root_hasher.update(&entry.key.0.0);
            root_hasher.update(entry.node_digest.as_bytes());
        }
        let root_digest = TreeDigest(root_hasher.finalize());

        let mut checksum_hasher = Hasher::new_derive_key(DOMAIN_TREE_CHECKSUM);
        checksum_hasher.update(&TREE_MAGIC);
        checksum_hasher.update(&TREE_VERSION.to_le_bytes());
        checksum_hasher.update(&entry_count_u32.to_le_bytes());
        checksum_hasher.update(&total_len_u64.to_le_bytes());
        checksum_hasher.update(root_digest.as_bytes());
        for entry in sorted.as_slice() {
            checksum_hasher.update(&entry.key.0.0);
            checksum_hasher.update(entry.node_digest.as_bytes());
            checksum_hasher.update(entry.surface_digest.as_bytes());
            checksum_hasher.update(entry.body_digest.as_bytes());
        }
        let checksum = checksum_hasher.finalize();

        let mut out = DropGuard::new(
            UnmanagedVec::try_with_capacity_in(total_len, alloc)
                .map_err(|_| MerkleError::AllocFailure)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        push_bytes(&mut out, &TREE_MAGIC, alloc)?;
        push_bytes(&mut out, &TREE_VERSION.to_le_bytes(), alloc)?;
        push_bytes(&mut out, &entry_count_u32.to_le_bytes(), alloc)?;
        push_bytes(&mut out, &total_len_u64.to_le_bytes(), alloc)?;
        push_bytes(&mut out, root_digest.as_bytes(), alloc)?;
        push_bytes(&mut out, &checksum, alloc)?;

        for entry in sorted.as_slice() {
            push_bytes(&mut out, &entry.key.0.0, alloc)?;
            push_bytes(&mut out, entry.node_digest.as_bytes(), alloc)?;
            push_bytes(&mut out, entry.surface_digest.as_bytes(), alloc)?;
            push_bytes(&mut out, entry.body_digest.as_bytes(), alloc)?;
        }

        Ok(DropGuard::dismiss(out))
    }
}

/// Proof-carrying zero-copy handle over a verified `BZMT01` module tree record (Rule 74).
///
/// Opening verifies magic, version, 8-byte alignment, exact bounds, strictly sorted unique
/// [`ItemKey`] rows, Merkle `root_digest`, and whole-record BLAKE3 checksum ONCE with zero
/// allocations and zero copies.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedModuleTree<'b> {
    bytes: &'b [u8],
    root_digest: TreeDigest,
    entry_count: usize,
}

impl<'b> VerifiedModuleTree<'b> {
    /// Verifies `bytes` once as a canonical `BZMT01` module tree and returns a zero-copy view.
    pub fn open(bytes: &'b [u8]) -> Result<VerifiedModuleTree<'b>, MerkleError> {
        if bytes.len() < TREE_HEADER_SIZE {
            return Err(MerkleError::Truncated);
        }
        if !bytes.len().is_multiple_of(8) {
            return Err(MerkleError::UnalignedLength { len: bytes.len() });
        }

        let magic = bytes.get(0..8).ok_or(MerkleError::Truncated)?;
        if magic != TREE_MAGIC {
            return Err(MerkleError::BadMagic);
        }

        let version = read_u32_le(bytes, 8)?;
        if version != TREE_VERSION {
            return Err(MerkleError::UnsupportedVersion { found: version });
        }

        let entry_count_u32 = read_u32_le(bytes, 12)?;
        let entry_count =
            usize::try_from(entry_count_u32).map_err(|_| MerkleError::LengthOverflow)?;
        let declared_total = read_u64_le(bytes, 16)?;
        let actual_total = u64::try_from(bytes.len()).map_err(|_| MerkleError::LengthOverflow)?;
        if declared_total != actual_total {
            return Err(MerkleError::LengthMismatch {
                declared: declared_total,
                actual: bytes.len(),
            });
        }

        let expected_len = entry_count
            .checked_mul(TREE_ENTRY_WIRE_SIZE)
            .and_then(|n| n.checked_add(TREE_HEADER_SIZE))
            .ok_or(MerkleError::LengthOverflow)?;
        if expected_len != bytes.len() {
            return Err(MerkleError::LengthMismatch {
                declared: u64::try_from(expected_len).map_err(|_| MerkleError::LengthOverflow)?,
                actual: bytes.len(),
            });
        }

        let root_digest = TreeDigest(read_array_32(bytes, 24)?);
        let declared_checksum = read_array_32(bytes, 56)?;
        let header_prefix = bytes.get(0..56).ok_or(MerkleError::Truncated)?;
        let entries_bytes = bytes.get(TREE_HEADER_SIZE..).ok_or(MerkleError::Truncated)?;

        let mut root_hasher = Hasher::new_derive_key(DOMAIN_TREE_ROOT);
        root_hasher.update(&TREE_MAGIC);
        root_hasher.update(&TREE_VERSION.to_le_bytes());
        root_hasher.update(&entry_count_u32.to_le_bytes());

        let mut checksum_hasher = Hasher::new_derive_key(DOMAIN_TREE_CHECKSUM);
        checksum_hasher.update(header_prefix);

        let mut prev_key: Option<ItemKey> = None;
        for chunk in entries_bytes.chunks_exact(TREE_ENTRY_WIRE_SIZE) {
            let entry = decode_tree_entry_chunk(chunk)?;
            if let Some(prev) = prev_key
                && prev >= entry.key
            {
                return Err(MerkleError::EntriesNotStrictlySorted);
            }
            prev_key = Some(entry.key);
            root_hasher.update(&entry.key.0.0);
            root_hasher.update(entry.node_digest.as_bytes());
            checksum_hasher.update(chunk);
        }

        if TreeDigest(root_hasher.finalize()) != root_digest {
            return Err(MerkleError::TreeDigestMismatch);
        }
        if checksum_hasher.finalize() != declared_checksum {
            return Err(MerkleError::ChecksumMismatch);
        }

        Ok(VerifiedModuleTree { bytes, root_digest, entry_count })
    }

    /// Root Merkle digest of the module tree.
    #[inline]
    pub const fn root_digest(&self) -> TreeDigest {
        self.root_digest
    }

    /// Number of items in this module tree.
    #[inline]
    pub const fn len(&self) -> usize {
        self.entry_count
    }

    /// Returns `true` when this module tree holds zero items.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.entry_count == 0
    }

    /// Backing verified `BZMT01` byte slice.
    #[inline]
    pub const fn as_bytes(&self) -> &'b [u8] {
        self.bytes
    }

    /// Decodes the `index`-th sorted [`TreeEntry`] in `O(1)` without copying or allocating.
    #[inline]
    pub fn get(&self, index: usize) -> Option<TreeEntry> {
        if index >= self.entry_count {
            return None;
        }
        let offset = index
            .checked_mul(TREE_ENTRY_WIRE_SIZE)?
            .checked_add(TREE_HEADER_SIZE)?;
        let end = offset.checked_add(TREE_ENTRY_WIRE_SIZE)?;
        let chunk = self.bytes.get(offset..end)?;
        decode_tree_entry_chunk(chunk).ok()
    }

    /// Binary-searches for `key` in `O(log N)` returning its dense row index `0..self.len()`.
    pub fn lookup_index(&self, key: ItemKey) -> Option<usize> {
        let mut lo = 0usize;
        let mut hi = self.entry_count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let entry = self.get(mid)?;
            match entry.key.cmp(&key) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Some(mid),
            }
        }
        None
    }

    /// Binary-searches for `key` in `O(log N)` directly over the mmap'd bytes (zero allocation).
    #[inline]
    pub fn lookup(&self, key: ItemKey) -> Option<TreeEntry> {
        let idx = self.lookup_index(key)?;
        self.get(idx)
    }

    /// Zero-copy iterator over all [`TreeEntry`] rows in ascending [`ItemKey`] order.
    #[inline]
    pub fn iter(&self) -> TreeEntriesIter<'b> {
        TreeEntriesIter { tree: *self, front: 0, back: self.entry_count }
    }
}

impl<'b> IntoIterator for VerifiedModuleTree<'b> {
    type Item = TreeEntry;
    type IntoIter = TreeEntriesIter<'b>;

    #[inline]
    fn into_iter(self) -> TreeEntriesIter<'b> {
        self.iter()
    }
}

impl<'b> IntoIterator for &VerifiedModuleTree<'b> {
    type Item = TreeEntry;
    type IntoIter = TreeEntriesIter<'b>;

    #[inline]
    fn into_iter(self) -> TreeEntriesIter<'b> {
        self.iter()
    }
}

/// Zero-copy double-ended iterator over [`VerifiedModuleTree`] rows.
#[derive(Clone, Debug)]
pub struct TreeEntriesIter<'b> {
    tree: VerifiedModuleTree<'b>,
    front: usize,
    back: usize,
}

impl Iterator for TreeEntriesIter<'_> {
    type Item = TreeEntry;

    #[inline]
    fn next(&mut self) -> Option<TreeEntry> {
        if self.front >= self.back {
            return None;
        }
        let entry = self.tree.get(self.front)?;
        self.front += 1;
        Some(entry)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.back.saturating_sub(self.front);
        (rem, Some(rem))
    }
}

impl DoubleEndedIterator for TreeEntriesIter<'_> {
    #[inline]
    fn next_back(&mut self) -> Option<TreeEntry> {
        if self.front >= self.back {
            return None;
        }
        self.back -= 1;
        self.tree.get(self.back)
    }
}

impl ExactSizeIterator for TreeEntriesIter<'_> {}
impl FusedIterator for TreeEntriesIter<'_> {}

/// Minimal structural diff between two [`VerifiedModuleTree`] snapshots.
///
/// Stores **no allocator** (`72` bytes on 64-bit) and tears down via [`MerkleDiff::free`] /
/// [`DropWith`]. Every item list is strictly sorted ascending by [`ItemKey`].
#[blaze::linear]
#[derive(Debug)]
pub struct MerkleDiff<'id> {
    /// Count of items with identical [`NodeDigest`] across `old` and `new`.
    pub unchanged: usize,
    /// Items whose surface (or structural bindings/edges without body-only change) changed:
    /// invalidate along reverse [`crate::MerkleEdge`]s.
    pub surface_changed: UnmanagedVec<'id, ItemKey>,
    /// Items whose `surface_digest` stayed identical while `body_digest` changed:
    /// **0 dependents invalidated**.
    pub body_only_changed: UnmanagedVec<'id, ItemKey>,
    /// Items present only in `new`.
    pub added: UnmanagedVec<'id, ItemKey>,
    /// Items present only in `old`.
    pub removed: UnmanagedVec<'id, ItemKey>,
}

impl<'id> MerkleDiff<'id> {
    /// Returns `true` when zero items changed, were added, or were removed.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.surface_changed.is_empty()
            && self.body_only_changed.is_empty()
            && self.added.is_empty()
            && self.removed.is_empty()
    }

    /// Total number of changed, added, or removed items.
    #[inline]
    pub fn changed_count(&self) -> usize {
        self.surface_changed.len()
            + self.body_only_changed.len()
            + self.added.len()
            + self.removed.len()
    }

    /// Frees all owned buffers in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let MerkleDiff { unchanged: _, surface_changed, body_only_changed, added, removed } = self;
        let _removed_guard = DropGuard::new(removed, move |v| v.free(alloc));
        let _added_guard = DropGuard::new(added, move |v| v.free(alloc));
        let _body_guard = DropGuard::new(body_only_changed, move |v| v.free(alloc));
        surface_changed.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for MerkleDiff<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Computes the diff between `old` and `new` in `O(1)` when `old.root_digest() ==
/// new.root_digest()` and in a single `O(N)` sorted merge-join otherwise.
pub fn diff_trees<'id, A: Allocator>(
    old: &VerifiedModuleTree<'_>,
    new: &VerifiedModuleTree<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<MerkleDiff<'id>, MerkleError> {
    try_diff_trees(old, new, alloc)
}

/// Fallible form of [`diff_trees`] returning [`MerkleError::AllocFailure`] on allocator refusal
/// with zero leaks.
pub fn try_diff_trees<'id, A: Allocator>(
    old: &VerifiedModuleTree<'_>,
    new: &VerifiedModuleTree<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<MerkleDiff<'id>, MerkleError> {
    if old.root_digest() == new.root_digest() {
        return Ok(MerkleDiff {
            unchanged: new.len(),
            surface_changed: UnmanagedVec::new(),
            body_only_changed: UnmanagedVec::new(),
            added: UnmanagedVec::new(),
            removed: UnmanagedVec::new(),
        });
    }

    let mut unchanged = 0usize;
    let mut surface_changed =
        DropGuard::new(UnmanagedVec::new(), move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc));
    let mut body_only_changed =
        DropGuard::new(UnmanagedVec::new(), move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc));
    let mut added =
        DropGuard::new(UnmanagedVec::new(), move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc));
    let mut removed =
        DropGuard::new(UnmanagedVec::new(), move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc));

    let mut i = 0usize;
    let mut j = 0usize;
    while let (Some(a), Some(b)) = (old.get(i), new.get(j)) {
        match a.key.cmp(&b.key) {
            Ordering::Less => {
                removed
                    .try_push(a.key, alloc)
                    .map_err(|_| MerkleError::AllocFailure)?;
                i += 1;
            }
            Ordering::Greater => {
                added
                    .try_push(b.key, alloc)
                    .map_err(|_| MerkleError::AllocFailure)?;
                j += 1;
            }
            Ordering::Equal => {
                if a.node_digest == b.node_digest {
                    unchanged += 1;
                } else if a.surface_digest == b.surface_digest && a.body_digest != b.body_digest {
                    body_only_changed
                        .try_push(b.key, alloc)
                        .map_err(|_| MerkleError::AllocFailure)?;
                } else {
                    surface_changed
                        .try_push(b.key, alloc)
                        .map_err(|_| MerkleError::AllocFailure)?;
                }
                i += 1;
                j += 1;
            }
        }
    }

    while let Some(a) = old.get(i) {
        removed
            .try_push(a.key, alloc)
            .map_err(|_| MerkleError::AllocFailure)?;
        i += 1;
    }
    while let Some(b) = new.get(j) {
        added
            .try_push(b.key, alloc)
            .map_err(|_| MerkleError::AllocFailure)?;
        j += 1;
    }

    Ok(MerkleDiff {
        unchanged,
        surface_changed: DropGuard::dismiss(surface_changed),
        body_only_changed: DropGuard::dismiss(body_only_changed),
        added: DropGuard::dismiss(added),
        removed: DropGuard::dismiss(removed),
    })
}

/// Iterative zero-recursion transitive invalidation closure over reverse [`crate::MerkleEdge`]s.
///
/// Stores **no allocator** (`64` bytes on 64-bit) and tears down via
/// [`TransitiveInvalidation::free`] / [`DropWith`].
#[blaze::linear]
#[derive(Debug)]
pub struct TransitiveInvalidation<'id> {
    /// Items with body-only changes (local re-check/codegen only; zero reverse propagation).
    pub body_only: UnmanagedVec<'id, ItemKey>,
    /// Items whose surface changed or that were newly added.
    pub surface_roots: UnmanagedVec<'id, ItemKey>,
    /// Direct and transitive readers invalidated along reverse [`crate::MerkleEdge`]s (sorted,
    /// unique, excluding removed items and `surface_roots`).
    pub invalidated_dependents: UnmanagedVec<'id, ItemKey>,
    /// Complete sorted, unique set of live items needing work
    /// (`body_only ∪ surface_roots ∪ invalidated_dependents`).
    pub all_dirty: UnmanagedVec<'id, ItemKey>,
}

impl<'id> TransitiveInvalidation<'id> {
    /// Frees all owned buffers in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let TransitiveInvalidation {
            body_only,
            surface_roots,
            invalidated_dependents,
            all_dirty,
        } = self;
        let _all_guard = DropGuard::new(all_dirty, move |v| v.free(alloc));
        let _dep_guard = DropGuard::new(invalidated_dependents, move |v| v.free(alloc));
        let _roots_guard = DropGuard::new(surface_roots, move |v| v.free(alloc));
        body_only.free(alloc);
    }

    /// Computes the exact minimal dirty closure for `diff` over `old_tree` using an iterative
    /// worklist and a dense `N`-bit visited bitset (zero recursion, zero hash tables, zero stored
    /// allocators).
    ///
    /// - When `diff.surface_changed` and `diff.removed` are both empty (no-op, comment/whitespace
    ///   reformat, item move, branch switch back, or body-only edit), `node_for` is never called
    ///   and `invalidated_dependents` is guaranteed empty.
    /// - Otherwise, propagates transitively along reverse [`crate::MerkleEdge`]s in `old_tree`,
    ///   terminating cleanly even in cyclic dependency graphs.
    pub fn compute<'b, A: Allocator>(
        old_tree: &VerifiedModuleTree<'_>,
        diff: &MerkleDiff<'id>,
        node_for: impl FnMut(NodeDigest) -> Option<VerifiedItemNode<'b>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TransitiveInvalidation<'id>, MerkleError> {
        TransitiveInvalidation::compute_planted(old_tree, diff, node_for, alloc, NoPlant)
    }

    /// [`TransitiveInvalidation::compute`] with a typed [`Planted`] seam for DST negative controls.
    pub fn compute_planted<'b, A: Allocator>(
        old_tree: &VerifiedModuleTree<'_>,
        diff: &MerkleDiff<'id>,
        mut node_for: impl FnMut(NodeDigest) -> Option<VerifiedItemNode<'b>>,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<MerklePlant>,
    ) -> Result<TransitiveInvalidation<'id>, MerkleError> {
        let propagate_body = plant.has(MerklePlant::PropagateBodyOnly);

        let mut body_only = DropGuard::new(
            UnmanagedVec::try_with_capacity_in(diff.body_only_changed.len(), alloc)
                .map_err(|_| MerkleError::AllocFailure)?,
            move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
        );
        body_only
            .try_extend_from_slice(diff.body_only_changed.as_slice(), alloc)
            .map_err(|_| MerkleError::AllocFailure)?;

        let mut surface_roots = DropGuard::new(
            UnmanagedVec::try_with_capacity_in(
                diff.surface_changed.len().saturating_add(diff.added.len()),
                alloc,
            )
            .map_err(|_| MerkleError::AllocFailure)?,
            move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
        );
        surface_roots
            .try_extend_from_slice(diff.surface_changed.as_slice(), alloc)
            .map_err(|_| MerkleError::AllocFailure)?;
        surface_roots
            .try_extend_from_slice(diff.added.as_slice(), alloc)
            .map_err(|_| MerkleError::AllocFailure)?;
        surface_roots.sort_unstable();
        dedup_sorted_unmanaged(&mut surface_roots);

        // Fast path: 0 surface edits and 0 removals => 0 reverse propagation!
        let has_propagation_seeds = !diff.surface_changed.is_empty()
            || !diff.removed.is_empty()
            || (propagate_body && !diff.body_only_changed.is_empty());
        if !has_propagation_seeds {
            let all_dirty = merge_sorted_unique_keys(
                body_only.as_slice(),
                surface_roots.as_slice(),
                &[],
                alloc,
            )?;
            return Ok(TransitiveInvalidation {
                body_only: DropGuard::dismiss(body_only),
                surface_roots: DropGuard::dismiss(surface_roots),
                invalidated_dependents: UnmanagedVec::new(),
                all_dirty,
            });
        }

        // Build flat sorted reverse-edge index `(target_node_digest, reader_old_tree_idx)` in one
        // contiguous allocation (cache-friendly, deterministic, zero hash tables).
        let mut rev_pairs = DropGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, (NodeDigest, u32)>| v.free(alloc),
        );
        for (reader_idx, entry) in old_tree.iter().enumerate() {
            let reader_u32 =
                u32::try_from(reader_idx).map_err(|_| MerkleError::LengthOverflow)?;
            let node = node_for(entry.node_digest)
                .ok_or(MerkleError::MissingNode { digest: entry.node_digest })?;
            for edge in node.edges().iter() {
                rev_pairs
                    .try_push((edge.target, reader_u32), alloc)
                    .map_err(|_| MerkleError::AllocFailure)?;
            }
        }
        rev_pairs.sort_unstable();
        dedup_sorted_unmanaged(&mut rev_pairs);

        // Dense 1-bit-per-item visited bitset over `0..old_tree.len()`.
        let bitset_bytes = old_tree.len().div_ceil(8);
        let mut visited = DropGuard::new(
            UnmanagedVec::try_with_capacity_in(bitset_bytes, alloc)
                .map_err(|_| MerkleError::AllocFailure)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let zeros = [0u8; 64];
        let mut rem = bitset_bytes;
        while rem > 0 {
            let step = rem.min(zeros.len());
            let chunk = zeros.get(..step).ok_or(MerkleError::LengthOverflow)?;
            visited
                .try_extend_from_slice(chunk, alloc)
                .map_err(|_| MerkleError::AllocFailure)?;
            rem -= step;
        }

        let initial_seeds = diff
            .surface_changed
            .len()
            .saturating_add(diff.removed.len())
            .saturating_add(if propagate_body { diff.body_only_changed.len() } else { 0 });
        let mut worklist = DropGuard::new(
            UnmanagedVec::try_with_capacity_in(initial_seeds, alloc)
                .map_err(|_| MerkleError::AllocFailure)?,
            move |v: UnmanagedVec<'id, u32>| v.free(alloc),
        );

        seed_worklist(old_tree, diff.surface_changed.as_slice(), &mut visited, &mut worklist, alloc)?;
        seed_worklist(old_tree, diff.removed.as_slice(), &mut visited, &mut worklist, alloc)?;
        if propagate_body {
            seed_worklist(
                old_tree,
                diff.body_only_changed.as_slice(),
                &mut visited,
                &mut worklist,
                alloc,
            )?;
        }

        let mut invalidated_dependents =
            DropGuard::new(UnmanagedVec::new(), move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc));

        // Iterative reverse-edge closure (zero recursion, cycle-safe via dense visited bitset).
        while let Some(dirty_idx_u32) = worklist.pop() {
            let dirty_idx =
                usize::try_from(dirty_idx_u32).map_err(|_| MerkleError::LengthOverflow)?;
            let Some(old_entry) = old_tree.get(dirty_idx) else {
                continue;
            };
            let target_digest = old_entry.node_digest;
            let start = rev_pairs.partition_point(|&(target, _)| target < target_digest);
            let mut idx = start;
            while let Some(&(target, reader_u32)) = rev_pairs.get(idx) {
                if target != target_digest {
                    break;
                }
                idx += 1;
                let reader_idx =
                    usize::try_from(reader_u32).map_err(|_| MerkleError::LengthOverflow)?;
                if !bitset_set(visited.as_mut_slice(), reader_idx) {
                    continue;
                }
                worklist
                    .try_push(reader_u32, alloc)
                    .map_err(|_| MerkleError::AllocFailure)?;
                let Some(reader_entry) = old_tree.get(reader_idx) else {
                    continue;
                };
                let reader_key = reader_entry.key;
                if diff.removed.binary_search(&reader_key).is_err()
                    && surface_roots.binary_search(&reader_key).is_err()
                {
                    invalidated_dependents
                        .try_push(reader_key, alloc)
                        .map_err(|_| MerkleError::AllocFailure)?;
                }
            }
        }

        invalidated_dependents.sort_unstable();
        dedup_sorted_unmanaged(&mut invalidated_dependents);

        let all_dirty = merge_sorted_unique_keys(
            body_only.as_slice(),
            surface_roots.as_slice(),
            invalidated_dependents.as_slice(),
            alloc,
        )?;

        Ok(TransitiveInvalidation {
            body_only: DropGuard::dismiss(body_only),
            surface_roots: DropGuard::dismiss(surface_roots),
            invalidated_dependents: DropGuard::dismiss(invalidated_dependents),
            all_dirty,
        })
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for TransitiveInvalidation<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Sorted index entry mapping one content-addressed [`NodeDigest`] to its byte span inside
/// [`MerkleModuleTree`]'s flat byte arena.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct NodeSpan {
    digest: NodeDigest,
    offset: u32,
    len: u32,
}

/// Content-addressed flat-arena pool of immutable `BZMN01` item nodes paired with `BZMT01`
/// snapshot sealing and reverse-edge invalidation.
///
/// Stores **no allocator** (`32` bytes on 64-bit: one flat byte arena + one sorted `NodeSpan`
/// index, zero per-node inner heap allocations, `O(log N)` lookup) and tears down via
/// [`MerkleModuleTree::free`] / [`DropWith`].
#[blaze::linear]
#[derive(Debug)]
pub struct MerkleModuleTree<'id> {
    arena: UnmanagedVec<'id, u8>,
    index: UnmanagedVec<'id, NodeSpan>,
}

impl<'id> MerkleModuleTree<'id> {
    /// Creates an empty content-addressed item node pool with zero allocations.
    #[inline]
    pub const fn new() -> MerkleModuleTree<'id> {
        MerkleModuleTree { arena: UnmanagedVec::new(), index: UnmanagedVec::new() }
    }

    /// Frees both backing buffers in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let MerkleModuleTree { arena, index } = self;
        let _index_guard = DropGuard::new(index, move |v| v.free(alloc));
        arena.free(alloc);
    }

    /// Number of unique immutable `BZMN01` nodes stored in the pool.
    #[inline]
    pub fn node_count(&self) -> usize {
        self.index.len()
    }

    /// Total immutable node bytes stored in the flat arena.
    #[inline]
    pub fn arena_bytes(&self) -> usize {
        self.arena.len()
    }

    /// Returns `true` if `digest` is already stored in the pool (`O(log N)`).
    #[inline]
    pub fn contains_node(&self, digest: NodeDigest) -> bool {
        self.index.binary_search_by(|span| span.digest.cmp(&digest)).is_ok()
    }

    /// Encodes and stores an immutable `BZMN01` node in `alloc`, deduplicating automatically by
    /// [`NodeDigest`].
    pub fn put_node<A: Allocator>(
        &mut self,
        input: &ItemNodeInput<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NodeDigest, MerkleError> {
        self.put_node_planted(input, alloc, NoPlant)
    }

    /// [`MerkleModuleTree::put_node`] with a typed [`Planted`] seam for DST controls.
    pub fn put_node_planted<A: Allocator>(
        &mut self,
        input: &ItemNodeInput<'_>,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<MerklePlant>,
    ) -> Result<NodeDigest, MerkleError> {
        let bytes = DropGuard::new(
            encode_item_node_planted(input, alloc, plant)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let digest = VerifiedItemNode::open_planted(bytes.as_slice(), plant)?.node_digest();
        match self.index.binary_search_by(|span| span.digest.cmp(&digest)) {
            Ok(_) => Ok(digest),
            Err(pos) => {
                let old_arena_len = self.arena.len();
                let offset =
                    u32::try_from(old_arena_len).map_err(|_| MerkleError::LengthOverflow)?;
                let len = u32::try_from(bytes.len()).map_err(|_| MerkleError::LengthOverflow)?;
                self.arena
                    .try_extend_from_slice(bytes.as_slice(), alloc)
                    .map_err(|_| MerkleError::AllocFailure)?;
                if self.index.try_push(NodeSpan { digest, offset, len }, alloc).is_err() {
                    self.arena.truncate(old_arena_len);
                    return Err(MerkleError::AllocFailure);
                }
                if let Some(tail) = self.index.as_mut_slice().get_mut(pos..) {
                    tail.rotate_right(1);
                }
                Ok(digest)
            }
        }
    }

    /// Raw encoded `BZMN01` bytes for `digest`, if present (`O(log N)`).
    pub fn get_node_bytes(&self, digest: NodeDigest) -> Option<&[u8]> {
        let idx = self.index.binary_search_by(|span| span.digest.cmp(&digest)).ok()?;
        let span = self.index.get(idx)?;
        let start = usize::try_from(span.offset).ok()?;
        let len = usize::try_from(span.len).ok()?;
        let end = start.checked_add(len)?;
        self.arena.as_slice().get(start..end)
    }

    /// Opens and verifies the stored `BZMN01` node for `digest`, if present.
    pub fn open_node(&self, digest: NodeDigest) -> Result<Option<VerifiedItemNode<'_>>, MerkleError> {
        self.open_node_planted(digest, NoPlant)
    }

    /// [`MerkleModuleTree::open_node`] with a typed [`Planted`] seam for DST controls.
    pub fn open_node_planted(
        &self,
        digest: NodeDigest,
        plant: impl Planted<MerklePlant>,
    ) -> Result<Option<VerifiedItemNode<'_>>, MerkleError> {
        match self.get_node_bytes(digest) {
            Some(bytes) => Ok(Some(VerifiedItemNode::open_planted(bytes, plant)?)),
            None => Ok(None),
        }
    }

    /// Seals `entries` into a contiguous zero-copy `BZMT01` module tree record in `alloc`.
    pub fn seal_entries<A: Allocator>(
        &self,
        entries: &[TreeEntry],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, u8>, MerkleError> {
        ModuleTreeRecord::encode(entries, alloc)
    }

    /// Computes exact minimal reverse-edge invalidation over `old_tree` using the nodes in this
    /// pool.
    pub fn invalidate<A: Allocator>(
        &self,
        old_tree: &VerifiedModuleTree<'_>,
        diff: &MerkleDiff<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TransitiveInvalidation<'id>, MerkleError> {
        self.invalidate_planted(old_tree, diff, alloc, NoPlant)
    }

    /// [`MerkleModuleTree::invalidate`] with a typed [`Planted`] seam for DST controls.
    pub fn invalidate_planted<A: Allocator>(
        &self,
        old_tree: &VerifiedModuleTree<'_>,
        diff: &MerkleDiff<'id>,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<MerklePlant>,
    ) -> Result<TransitiveInvalidation<'id>, MerkleError> {
        let mut decode_err: Option<MerkleError> = None;
        let result = TransitiveInvalidation::compute_planted(
            old_tree,
            diff,
            |digest| match self.open_node_planted(digest, plant) {
                Ok(found) => found,
                Err(err) => {
                    if decode_err.is_none() {
                        decode_err = Some(err);
                    }
                    None
                }
            },
            alloc,
            plant,
        );
        if let Some(err) = decode_err {
            result.drop_with(alloc);
            return Err(err);
        }
        result
    }
}

impl Default for MerkleModuleTree<'_> {
    #[inline]
    fn default() -> Self {
        MerkleModuleTree::new()
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for MerkleModuleTree<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

// Compile-time zero-stored-allocator layout proofs on 64-bit targets.
#[cfg(target_pointer_width = "64")]
const _: () = {
    use core::mem::size_of;
    assert!(size_of::<MerkleModuleTree<'_>>() == 32);
    assert!(size_of::<MerkleDiff<'_>>() == 72);
    assert!(size_of::<TransitiveInvalidation<'_>>() == 64);
};

fn decode_tree_entry_chunk(chunk: &[u8]) -> Result<TreeEntry, MerkleError> {
    let key = ItemKey(ContentId(read_array_32(chunk, 0)?));
    let node_digest = NodeDigest(read_array_32(chunk, 32)?);
    let surface_digest = SurfaceDigest(read_array_32(chunk, 64)?);
    let body_digest = BodyDigest(read_array_32(chunk, 96)?);
    Ok(TreeEntry { key, node_digest, surface_digest, body_digest })
}

#[inline]
fn bitset_set(bits: &mut [u8], idx: usize) -> bool {
    let byte_idx = idx / 8;
    let bit_mask = 1u8 << (idx % 8);
    match bits.get_mut(byte_idx) {
        Some(b) => {
            let was_set = (*b & bit_mask) != 0;
            *b |= bit_mask;
            !was_set
        }
        None => false,
    }
}

fn seed_worklist<'id, A: Allocator>(
    old_tree: &VerifiedModuleTree<'_>,
    seeds: &[ItemKey],
    visited: &mut UnmanagedVec<'id, u8>,
    worklist: &mut UnmanagedVec<'id, u32>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), MerkleError> {
    for &key in seeds {
        let Some(idx) = old_tree.lookup_index(key) else {
            continue;
        };
        if bitset_set(visited.as_mut_slice(), idx) {
            let idx_u32 = u32::try_from(idx).map_err(|_| MerkleError::LengthOverflow)?;
            worklist
                .try_push(idx_u32, alloc)
                .map_err(|_| MerkleError::AllocFailure)?;
        }
    }
    Ok(())
}

fn merge_sorted_unique_keys<'id, A: Allocator>(
    a: &[ItemKey],
    b: &[ItemKey],
    c: &[ItemKey],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, ItemKey>, MerkleError> {
    let cap = a.len().saturating_add(b.len()).saturating_add(c.len());
    let mut out = DropGuard::new(
        UnmanagedVec::try_with_capacity_in(cap, alloc).map_err(|_| MerkleError::AllocFailure)?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    out.try_extend_from_slice(a, alloc)
        .map_err(|_| MerkleError::AllocFailure)?;
    out.try_extend_from_slice(b, alloc)
        .map_err(|_| MerkleError::AllocFailure)?;
    out.try_extend_from_slice(c, alloc)
        .map_err(|_| MerkleError::AllocFailure)?;
    out.sort_unstable();
    dedup_sorted_unmanaged(&mut out);
    Ok(DropGuard::dismiss(out))
}
