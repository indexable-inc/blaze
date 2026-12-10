//! Zero-copy `BZMN01` unified immutable item node (`b"BZMN01\0\0"`).
//!
//! Collapses all five front-end item layers (`Outline`, `ScopeRecord`, `ItemsRecord`,
//! `FrozenHead`, `BodyFacts`, and `BZIR01`) for one item into one 8-byte-aligned, mmap'able,
//! content-addressed binary record verified once on open (Rule 74).
//!
//! # Binary layout (little-endian, every section 8-byte aligned, zero-padded)
//!
//! | Offset | Size | Field |
//! |---|---|---|
//! | `0..8` | 8 | `magic = b"BZMN01\0\0"` |
//! | `8..12` | 4 | `version: u32 = 1` |
//! | `12..13` | 1 | `item_kind: u8` ([`ItemKind`]) |
//! | `13..16` | 3 | `reserved = [0; 3]` |
//! | `16..48` | 32 | `node_digest: [u8; 32]` ([`NodeDigest`]) |
//! | `48..80` | 32 | `surface_digest: [u8; 32]` ([`SurfaceDigest`]) |
//! | `80..112` | 32 | `bindings_digest: [u8; 32]` ([`BindingsDigest`]) |
//! | `112..144` | 32 | `body_digest: [u8; 32]` ([`BodyDigest`]) |
//! | `144..148` | 4 | `surface_len: u32` |
//! | `148..152` | 4 | `bindings_len: u32` |
//! | `152..156` | 4 | `bzir01_len: u32` |
//! | `156..160` | 4 | `edge_count: u32` |
//! | `160..168` | 8 | `total_len: u64` (exact record length, multiple of 8) |
//! | `168..` | `align8(surface_len)` | `surface_bytes` + zero padding |
//! | `..` | `align8(bindings_len)` | `bindings_bytes` + zero padding |
//! | `..` | `align8(bzir01_len)` | `bzir01_bytes` + zero padding |
//! | `..` | `edge_count * 40` | strictly sorted unique [`MerkleEdge`] rows |

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;
use core::iter::FusedIterator;

use blaze_blake3::Hasher;
use blaze_id::ItemKey;
use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedVec};

use crate::plant::MerklePlant;

/// Magic header for unified immutable item nodes (`BZMN01`).
pub const NODE_MAGIC: [u8; 8] = *b"BZMN01\0\0";

/// Format version of `BZMN01`.
pub const NODE_VERSION: u32 = 1;

/// Fixed 8-byte-aligned header size of `BZMN01` in bytes (`21 * 8`).
pub const NODE_HEADER_SIZE: usize = 168;

/// Fixed 8-byte-aligned wire size of one [`MerkleEdge`] row (`1 + 7 + 32 = 40`).
pub const EDGE_WIRE_SIZE: usize = 40;

const DOMAIN_SURFACE: &str = "blaze-item-merkle v1 surface";
const DOMAIN_BINDINGS: &str = "blaze-item-merkle v1 bindings";
const DOMAIN_BODY: &str = "blaze-item-merkle v1 body";
const DOMAIN_NODE: &str = "blaze-item-merkle v1 node";

/// Rust item kind carried by a `BZMN01` node.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum ItemKind {
    Fn = 0,
    Struct = 1,
    Enum = 2,
    Trait = 3,
    Impl = 4,
    Const = 5,
    Static = 6,
    TypeAlias = 7,
    Mod = 8,
    Macro = 9,
}

impl ItemKind {
    /// Wire tag for this item kind.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        match self {
            ItemKind::Fn => 0,
            ItemKind::Struct => 1,
            ItemKind::Enum => 2,
            ItemKind::Trait => 3,
            ItemKind::Impl => 4,
            ItemKind::Const => 5,
            ItemKind::Static => 6,
            ItemKind::TypeAlias => 7,
            ItemKind::Mod => 8,
            ItemKind::Macro => 9,
        }
    }

    /// Decodes a wire tag into an [`ItemKind`], returning `None` for unknown tags.
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<ItemKind> {
        match tag {
            0 => Some(ItemKind::Fn),
            1 => Some(ItemKind::Struct),
            2 => Some(ItemKind::Enum),
            3 => Some(ItemKind::Trait),
            4 => Some(ItemKind::Impl),
            5 => Some(ItemKind::Const),
            6 => Some(ItemKind::Static),
            7 => Some(ItemKind::TypeAlias),
            8 => Some(ItemKind::Mod),
            9 => Some(ItemKind::Macro),
            _ => None,
        }
    }
}

/// Kind of outgoing dependency edge from one item node to another.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum EdgeKind {
    /// Reference to a type (struct, enum, type alias, trait) in signature or bindings.
    TypeRef = 0,
    /// Trait bound, supertrait, or trait implemented by an impl block.
    TraitBound = 1,
    /// Direct function or method call dependency.
    Call = 2,
    /// Reference to a constant or static item.
    ConstRef = 3,
    /// Dependency on a macro definition.
    MacroUse = 4,
    /// Structural parent-module to child-item edge.
    ModuleChild = 5,
    /// Inherent or trait impl targeting a self type.
    ImplTarget = 6,
}

impl EdgeKind {
    /// Wire tag for this edge kind.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        match self {
            EdgeKind::TypeRef => 0,
            EdgeKind::TraitBound => 1,
            EdgeKind::Call => 2,
            EdgeKind::ConstRef => 3,
            EdgeKind::MacroUse => 4,
            EdgeKind::ModuleChild => 5,
            EdgeKind::ImplTarget => 6,
        }
    }

    /// Decodes a wire tag into an [`EdgeKind`], returning `None` for unknown tags.
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<EdgeKind> {
        match tag {
            0 => Some(EdgeKind::TypeRef),
            1 => Some(EdgeKind::TraitBound),
            2 => Some(EdgeKind::Call),
            3 => Some(EdgeKind::ConstRef),
            4 => Some(EdgeKind::MacroUse),
            5 => Some(EdgeKind::ModuleChild),
            6 => Some(EdgeKind::ImplTarget),
            _ => None,
        }
    }
}

/// 100% item-relative BLAKE3 digest of an item's surface (signature, visibility, attributes,
/// generics): zero file byte offsets, zero line numbers, zero paths, zero comments/whitespace.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct SurfaceDigest(pub [u8; 32]);

impl SurfaceDigest {
    /// All-zero sentinel digest.
    pub const EMPTY: SurfaceDigest = SurfaceDigest([0u8; 32]);

    /// Constructs a [`SurfaceDigest`] directly from raw digest bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> SurfaceDigest {
        SurfaceDigest(bytes)
    }

    /// Returns the raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Computes the domain-separated BLAKE3 surface digest from canonical item-relative bytes.
    #[inline]
    pub fn from_canonical_bytes(surface_bytes: &[u8]) -> SurfaceDigest {
        SurfaceDigest(blaze_blake3::derive_key(DOMAIN_SURFACE, surface_bytes))
    }
}

/// BLAKE3 digest of an item's canonical sorted outgoing name/type/trait bindings.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct BindingsDigest(pub [u8; 32]);

impl BindingsDigest {
    /// All-zero sentinel digest.
    pub const EMPTY: BindingsDigest = BindingsDigest([0u8; 32]);

    /// Constructs a [`BindingsDigest`] directly from raw digest bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> BindingsDigest {
        BindingsDigest(bytes)
    }

    /// Returns the raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Computes the domain-separated BLAKE3 bindings digest from canonical sorted binding bytes.
    #[inline]
    pub fn from_canonical_bytes(bindings_bytes: &[u8]) -> BindingsDigest {
        BindingsDigest(blaze_blake3::derive_key(DOMAIN_BINDINGS, bindings_bytes))
    }
}

/// BLAKE3 digest of an item's canonical drop-elaborated `BZIR01` body (`[0; 32]` when bodyless).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct BodyDigest(pub [u8; 32]);

impl BodyDigest {
    /// Canonical body digest for bodyless items (structs, traits without default bodies, etc.).
    pub const EMPTY: BodyDigest = BodyDigest([0u8; 32]);

    /// Constructs a [`BodyDigest`] directly from raw digest bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> BodyDigest {
        BodyDigest(bytes)
    }

    /// Returns the raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Returns `true` when this digest is the all-zero bodyless sentinel.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0 == [0u8; 32]
    }

    /// Computes the body digest from `BZIR01` bytes, returning [`BodyDigest::EMPTY`] for empty
    /// (bodyless) items.
    #[inline]
    pub fn from_bzir01_bytes(bzir01_bytes: &[u8]) -> BodyDigest {
        if bzir01_bytes.is_empty() {
            BodyDigest::EMPTY
        } else {
            BodyDigest(blaze_blake3::derive_key(DOMAIN_BODY, bzir01_bytes))
        }
    }
}

/// Content-addressed BLAKE3 identity of a complete `BZMN01` item node.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct NodeDigest(pub [u8; 32]);

impl NodeDigest {
    /// All-zero sentinel digest.
    pub const EMPTY: NodeDigest = NodeDigest([0u8; 32]);

    /// Constructs a [`NodeDigest`] directly from raw digest bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> NodeDigest {
        NodeDigest(bytes)
    }

    /// Returns the raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// One outgoing Merkle dependency edge from an item node to a target [`NodeDigest`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MerkleEdge {
    pub edge_kind: EdgeKind,
    pub target: NodeDigest,
}

/// Unencoded inputs used to build one canonical immutable `BZMN01` item node.
#[derive(Clone, Copy, Debug)]
pub struct ItemNodeInput<'a> {
    pub kind: ItemKind,
    /// 100% item-relative canonical surface bytes (signature, visibility, attrs, generics).
    pub surface_bytes: &'a [u8],
    /// Canonical sorted outgoing name/type/trait binding bytes.
    pub bindings_bytes: &'a [u8],
    /// Canonical drop-elaborated `BZIR01` body bytes (empty slice for bodyless items).
    pub bzir01_bytes: &'a [u8],
    /// Outgoing dependency edges (sorted and deduplicated automatically during encoding).
    pub edges: &'a [MerkleEdge],
}

/// Typed refusal returned by `BZMN01` / `BZMT01` encoding, verification, and invalidation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MerkleError {
    /// Caller's allocator refused memory.
    AllocFailure,
    /// Input byte slice ended before the header or declared sections completed.
    Truncated,
    /// Record byte length is not a multiple of 8 bytes.
    UnalignedLength { len: usize },
    /// Magic header did not match `BZMN01\0\0` or `BZMT01\0\0`.
    BadMagic,
    /// Format version is unsupported.
    UnsupportedVersion { found: u32 },
    /// Wire tag did not name a known [`ItemKind`].
    InvalidItemKind { tag: u8 },
    /// Wire tag did not name a known [`EdgeKind`].
    InvalidEdgeKind { tag: u8 },
    /// Reserved header or edge field contained non-zero bytes.
    NonZeroReserved,
    /// Alignment padding between sections contained non-zero bytes.
    NonZeroPadding,
    /// Section or total byte length exceeded `u32` or `usize` bounds.
    LengthOverflow,
    /// Declared total byte length did not match the actual slice length.
    LengthMismatch { declared: u64, actual: usize },
    /// Edges table was not strictly sorted ascending and unique.
    EdgesNotStrictlySorted,
    /// Module tree entries were not strictly sorted ascending and unique by [`ItemKey`].
    EntriesNotStrictlySorted,
    /// Two entries in one module tree shared the same [`ItemKey`].
    DuplicateItemKey { key: ItemKey },
    /// Recomputed `surface_digest` did not match the node header.
    SurfaceDigestMismatch,
    /// Recomputed `bindings_digest` did not match the node header.
    BindingsDigestMismatch,
    /// Recomputed `body_digest` did not match the node header.
    BodyDigestMismatch,
    /// Recomputed `node_digest` did not match the node header.
    NodeDigestMismatch,
    /// Recomputed `root_digest` did not match the module tree header.
    TreeDigestMismatch,
    /// Whole-record integrity checksum did not match the module tree header.
    ChecksumMismatch,
    /// Invalidation lookup could not find a referenced node digest.
    MissingNode { digest: NodeDigest },
    /// Surface source bytes passed to canonicalization were not valid UTF-8.
    InvalidUtf8,
}

impl fmt::Display for MerkleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MerkleError::AllocFailure => f.write_str("merkle store allocation refused"),
            MerkleError::Truncated => f.write_str("merkle record truncated"),
            MerkleError::UnalignedLength { len } => {
                write!(f, "merkle record length {len} is not 8-byte aligned")
            }
            MerkleError::BadMagic => f.write_str("merkle record magic mismatch"),
            MerkleError::UnsupportedVersion { found } => {
                write!(f, "unsupported merkle record version {found}")
            }
            MerkleError::InvalidItemKind { tag } => write!(f, "invalid item kind tag {tag}"),
            MerkleError::InvalidEdgeKind { tag } => write!(f, "invalid edge kind tag {tag}"),
            MerkleError::NonZeroReserved => f.write_str("non-zero reserved bytes in merkle record"),
            MerkleError::NonZeroPadding => f.write_str("non-zero alignment padding in merkle record"),
            MerkleError::LengthOverflow => f.write_str("merkle record section length overflow"),
            MerkleError::LengthMismatch { declared, actual } => {
                write!(f, "merkle record length mismatch: declared {declared}, actual {actual}")
            }
            MerkleError::EdgesNotStrictlySorted => {
                f.write_str("BZMN01 edges are not strictly sorted and unique")
            }
            MerkleError::EntriesNotStrictlySorted => {
                f.write_str("BZMT01 entries are not strictly sorted and unique by ItemKey")
            }
            MerkleError::DuplicateItemKey { key } => {
                write!(f, "duplicate ItemKey {key:x} in module tree")
            }
            MerkleError::SurfaceDigestMismatch => f.write_str("BZMN01 surface_digest mismatch"),
            MerkleError::BindingsDigestMismatch => f.write_str("BZMN01 bindings_digest mismatch"),
            MerkleError::BodyDigestMismatch => f.write_str("BZMN01 body_digest mismatch"),
            MerkleError::NodeDigestMismatch => f.write_str("BZMN01 node_digest mismatch"),
            MerkleError::TreeDigestMismatch => f.write_str("BZMT01 root_digest mismatch"),
            MerkleError::ChecksumMismatch => f.write_str("BZMT01 record checksum mismatch"),
            MerkleError::MissingNode { digest } => {
                write!(f, "merkle node {digest:?} missing during invalidation")
            }
            MerkleError::InvalidUtf8 => f.write_str("merkle surface source bytes are not valid UTF-8"),
        }
    }
}

impl core::error::Error for MerkleError {}

/// Computes the canonical [`NodeDigest`] over `(magic, version, kind, surface_digest,
/// bindings_digest, body_digest, sorted_edges)`.
pub fn compute_node_digest(
    kind: ItemKind,
    surface_digest: SurfaceDigest,
    bindings_digest: BindingsDigest,
    body_digest: BodyDigest,
    sorted_edges: &[MerkleEdge],
) -> Result<NodeDigest, MerkleError> {
    compute_node_digest_planted(kind, surface_digest, bindings_digest, body_digest, sorted_edges, NoPlant)
}

/// [`compute_node_digest`] with a typed [`Planted`] fault seam for DST negative controls.
pub fn compute_node_digest_planted(
    kind: ItemKind,
    surface_digest: SurfaceDigest,
    bindings_digest: BindingsDigest,
    body_digest: BodyDigest,
    sorted_edges: &[MerkleEdge],
    plant: impl Planted<MerklePlant>,
) -> Result<NodeDigest, MerkleError> {
    let edge_count = u32::try_from(sorted_edges.len()).map_err(|_| MerkleError::LengthOverflow)?;
    let mut hasher = Hasher::new_derive_key(DOMAIN_NODE);
    hasher.update(&NODE_MAGIC);
    hasher.update(&NODE_VERSION.to_le_bytes());
    hasher.update(&[kind.as_u8()]);
    if !plant.has(MerklePlant::OmitSurfaceDigest) {
        hasher.update(surface_digest.as_bytes());
    }
    hasher.update(bindings_digest.as_bytes());
    hasher.update(body_digest.as_bytes());
    hasher.update(&edge_count.to_le_bytes());
    for edge in sorted_edges {
        hasher.update(&[edge.edge_kind.as_u8()]);
        hasher.update(edge.target.as_bytes());
    }
    Ok(NodeDigest(hasher.finalize()))
}

/// Encodes one canonical, 8-byte-aligned `BZMN01` immutable item node in `alloc`, sorting and
/// deduplicating `input.edges` for cross-platform determinism (Rule 25).
pub fn encode_item_node<'id, A: Allocator>(
    input: &ItemNodeInput<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, MerkleError> {
    encode_item_node_planted(input, alloc, NoPlant)
}

/// Alias of [`encode_item_node`] taking a `&BrandedAlloc<'id, A>`.
pub fn encode_item_node_in<'id, A: Allocator>(
    input: &ItemNodeInput<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, MerkleError> {
    encode_item_node_planted(input, alloc, NoPlant)
}

/// [`encode_item_node`] with a typed [`Planted`] fault seam for DST negative controls.
pub fn encode_item_node_planted<'id, A: Allocator>(
    input: &ItemNodeInput<'_>,
    alloc: &BrandedAlloc<'id, A>,
    plant: impl Planted<MerklePlant>,
) -> Result<UnmanagedVec<'id, u8>, MerkleError> {
    let mut edges = LinearGuard::new(
        alloc_vec(alloc, input.edges.len())?,
        move |v: UnmanagedVec<'id, MerkleEdge>| v.free(alloc),
    );
    edges
        .try_extend_from_slice(alloc, input.edges)
        .map_err(|_| MerkleError::AllocFailure)?;
    edges.sort_unstable();
    dedup_sorted_unmanaged(&mut edges);

    let surface_len_u32 =
        u32::try_from(input.surface_bytes.len()).map_err(|_| MerkleError::LengthOverflow)?;
    let bindings_len_u32 =
        u32::try_from(input.bindings_bytes.len()).map_err(|_| MerkleError::LengthOverflow)?;
    let bzir01_len_u32 =
        u32::try_from(input.bzir01_bytes.len()).map_err(|_| MerkleError::LengthOverflow)?;
    let edge_count_u32 = u32::try_from(edges.len()).map_err(|_| MerkleError::LengthOverflow)?;

    let surface_padded = align_up_8(input.surface_bytes.len())?;
    let bindings_padded = align_up_8(input.bindings_bytes.len())?;
    let bzir01_padded = align_up_8(input.bzir01_bytes.len())?;
    let edges_bytes_len = edges
        .len()
        .checked_mul(EDGE_WIRE_SIZE)
        .ok_or(MerkleError::LengthOverflow)?;

    let total_len = NODE_HEADER_SIZE
        .checked_add(surface_padded)
        .and_then(|n| n.checked_add(bindings_padded))
        .and_then(|n| n.checked_add(bzir01_padded))
        .and_then(|n| n.checked_add(edges_bytes_len))
        .ok_or(MerkleError::LengthOverflow)?;
    let total_len_u64 = u64::try_from(total_len).map_err(|_| MerkleError::LengthOverflow)?;

    let surface_digest = SurfaceDigest::from_canonical_bytes(input.surface_bytes);
    let bindings_digest = BindingsDigest::from_canonical_bytes(input.bindings_bytes);
    let body_digest = BodyDigest::from_bzir01_bytes(input.bzir01_bytes);
    let node_digest = compute_node_digest_planted(
        input.kind,
        surface_digest,
        bindings_digest,
        body_digest,
        edges.as_slice(),
        plant,
    )?;

    let mut out = LinearGuard::new(
        alloc_vec(alloc, total_len)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    push_bytes(&mut out, &NODE_MAGIC, alloc)?;
    push_bytes(&mut out, &NODE_VERSION.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &[input.kind.as_u8(), 0, 0, 0], alloc)?;
    push_bytes(&mut out, node_digest.as_bytes(), alloc)?;
    push_bytes(&mut out, surface_digest.as_bytes(), alloc)?;
    push_bytes(&mut out, bindings_digest.as_bytes(), alloc)?;
    push_bytes(&mut out, body_digest.as_bytes(), alloc)?;
    push_bytes(&mut out, &surface_len_u32.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &bindings_len_u32.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &bzir01_len_u32.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &edge_count_u32.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &total_len_u64.to_le_bytes(), alloc)?;

    push_padded_section(&mut out, input.surface_bytes, surface_padded, alloc)?;
    push_padded_section(&mut out, input.bindings_bytes, bindings_padded, alloc)?;
    push_padded_section(&mut out, input.bzir01_bytes, bzir01_padded, alloc)?;

    let edge_reserved = [0u8; 7];
    for edge in edges.as_slice() {
        push_bytes(&mut out, &[edge.edge_kind.as_u8()], alloc)?;
        push_bytes(&mut out, &edge_reserved, alloc)?;
        push_bytes(&mut out, edge.target.as_bytes(), alloc)?;
    }

    Ok(LinearGuard::dismiss(out))
}

/// Zero-copy, zero-allocation borrowed view over the verified, strictly sorted edges table of a
/// [`VerifiedItemNode`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EdgesView<'b> {
    bytes: &'b [u8],
}

impl<'b> EdgesView<'b> {
    /// Number of edges in this view.
    #[inline]
    pub const fn len(&self) -> usize {
        self.bytes.len() / EDGE_WIRE_SIZE
    }

    /// Returns `true` if there are no outgoing edges.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Raw verified wire bytes of the edges table.
    #[inline]
    pub const fn as_bytes(&self) -> &'b [u8] {
        self.bytes
    }

    /// Decodes the `index`-th [`MerkleEdge`] in `O(1)` without copying or allocating.
    #[inline]
    pub fn get(&self, index: usize) -> Option<MerkleEdge> {
        let start = index.checked_mul(EDGE_WIRE_SIZE)?;
        let end = start.checked_add(EDGE_WIRE_SIZE)?;
        let chunk = self.bytes.get(start..end)?;
        decode_edge_chunk(chunk).ok()
    }

    /// Returns `true` if `needle` is present in this sorted edge table (`O(log E)`).
    pub fn contains(&self, needle: &MerkleEdge) -> bool {
        let mut lo = 0usize;
        let mut hi = self.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let Some(edge) = self.get(mid) else {
                return false;
            };
            match edge.cmp(needle) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return true,
            }
        }
        false
    }

    /// Zero-copy iterator over all sorted edges.
    #[inline]
    pub fn iter(&self) -> EdgesIter<'b> {
        EdgesIter { view: *self, front: 0, back: self.len() }
    }
}

impl<'b> IntoIterator for EdgesView<'b> {
    type Item = MerkleEdge;
    type IntoIter = EdgesIter<'b>;

    #[inline]
    fn into_iter(self) -> EdgesIter<'b> {
        self.iter()
    }
}

impl<'b> IntoIterator for &EdgesView<'b> {
    type Item = MerkleEdge;
    type IntoIter = EdgesIter<'b>;

    #[inline]
    fn into_iter(self) -> EdgesIter<'b> {
        self.iter()
    }
}

/// Zero-copy double-ended iterator over [`EdgesView`].
#[derive(Clone, Debug)]
pub struct EdgesIter<'b> {
    view: EdgesView<'b>,
    front: usize,
    back: usize,
}

impl Iterator for EdgesIter<'_> {
    type Item = MerkleEdge;

    #[inline]
    fn next(&mut self) -> Option<MerkleEdge> {
        if self.front >= self.back {
            return None;
        }
        let edge = self.view.get(self.front)?;
        self.front += 1;
        Some(edge)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.back.saturating_sub(self.front);
        (rem, Some(rem))
    }
}

impl DoubleEndedIterator for EdgesIter<'_> {
    #[inline]
    fn next_back(&mut self) -> Option<MerkleEdge> {
        if self.front >= self.back {
            return None;
        }
        self.back -= 1;
        self.view.get(self.back)
    }
}

impl ExactSizeIterator for EdgesIter<'_> {}
impl FusedIterator for EdgesIter<'_> {}

/// Proof-carrying zero-copy handle over a verified `BZMN01` immutable item node (Rule 74).
///
/// Opening verifies magic, version, 8-byte alignment, exact bounds, zero padding/reserved bytes,
/// strictly sorted unique edges, and all four BLAKE3 digests (`surface`, `bindings`, `body`,
/// `node`) ONCE with zero heap allocations and zero copies.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedItemNode<'b> {
    bytes: &'b [u8],
    kind: ItemKind,
    node_digest: NodeDigest,
    surface_digest: SurfaceDigest,
    bindings_digest: BindingsDigest,
    body_digest: BodyDigest,
    surface_bytes: &'b [u8],
    bindings_bytes: &'b [u8],
    bzir01_bytes: &'b [u8],
    edges_bytes: &'b [u8],
}

impl<'b> VerifiedItemNode<'b> {
    /// Verifies `bytes` once as a canonical `BZMN01` item node and returns a zero-copy view.
    pub fn open(bytes: &'b [u8]) -> Result<VerifiedItemNode<'b>, MerkleError> {
        VerifiedItemNode::open_planted(bytes, NoPlant)
    }

    /// [`VerifiedItemNode::open`] with a typed [`Planted`] seam for DST negative controls.
    pub fn open_planted(
        bytes: &'b [u8],
        plant: impl Planted<MerklePlant>,
    ) -> Result<VerifiedItemNode<'b>, MerkleError> {
        if bytes.len() < NODE_HEADER_SIZE {
            return Err(MerkleError::Truncated);
        }
        if !bytes.len().is_multiple_of(8) {
            return Err(MerkleError::UnalignedLength { len: bytes.len() });
        }

        let magic = bytes.get(0..8).ok_or(MerkleError::Truncated)?;
        if magic != NODE_MAGIC {
            return Err(MerkleError::BadMagic);
        }

        let version = read_u32_le(bytes, 8)?;
        if version != NODE_VERSION {
            return Err(MerkleError::UnsupportedVersion { found: version });
        }

        let kind_tag = *bytes.get(12).ok_or(MerkleError::Truncated)?;
        let kind = ItemKind::from_u8(kind_tag).ok_or(MerkleError::InvalidItemKind { tag: kind_tag })?;
        let header_reserved = bytes.get(13..16).ok_or(MerkleError::Truncated)?;
        check_zero_bytes(header_reserved, MerkleError::NonZeroReserved)?;

        let node_digest = NodeDigest(read_array_32(bytes, 16)?);
        let surface_digest = SurfaceDigest(read_array_32(bytes, 48)?);
        let bindings_digest = BindingsDigest(read_array_32(bytes, 80)?);
        let body_digest = BodyDigest(read_array_32(bytes, 112)?);

        let surface_len = usize::try_from(read_u32_le(bytes, 144)?)
            .map_err(|_| MerkleError::LengthOverflow)?;
        let bindings_len = usize::try_from(read_u32_le(bytes, 148)?)
            .map_err(|_| MerkleError::LengthOverflow)?;
        let bzir01_len = usize::try_from(read_u32_le(bytes, 152)?)
            .map_err(|_| MerkleError::LengthOverflow)?;
        let edge_count_u32 = read_u32_le(bytes, 156)?;
        let edge_count =
            usize::try_from(edge_count_u32).map_err(|_| MerkleError::LengthOverflow)?;
        let declared_total = read_u64_le(bytes, 160)?;
        let actual_total = u64::try_from(bytes.len()).map_err(|_| MerkleError::LengthOverflow)?;
        if declared_total != actual_total {
            return Err(MerkleError::LengthMismatch {
                declared: declared_total,
                actual: bytes.len(),
            });
        }

        let surface_start = NODE_HEADER_SIZE;
        let surface_end =
            surface_start.checked_add(surface_len).ok_or(MerkleError::LengthOverflow)?;
        let bindings_start = align_up_8(surface_end)?;
        let bindings_end =
            bindings_start.checked_add(bindings_len).ok_or(MerkleError::LengthOverflow)?;
        let bzir01_start = align_up_8(bindings_end)?;
        let bzir01_end =
            bzir01_start.checked_add(bzir01_len).ok_or(MerkleError::LengthOverflow)?;
        let edges_start = align_up_8(bzir01_end)?;
        let edges_len = edge_count
            .checked_mul(EDGE_WIRE_SIZE)
            .ok_or(MerkleError::LengthOverflow)?;
        let edges_end = edges_start.checked_add(edges_len).ok_or(MerkleError::LengthOverflow)?;

        if edges_end != bytes.len() {
            return Err(MerkleError::LengthMismatch {
                declared: u64::try_from(edges_end).map_err(|_| MerkleError::LengthOverflow)?,
                actual: bytes.len(),
            });
        }

        let surface_bytes = bytes.get(surface_start..surface_end).ok_or(MerkleError::Truncated)?;
        let surface_pad = bytes.get(surface_end..bindings_start).ok_or(MerkleError::Truncated)?;
        check_zero_bytes(surface_pad, MerkleError::NonZeroPadding)?;

        let bindings_bytes =
            bytes.get(bindings_start..bindings_end).ok_or(MerkleError::Truncated)?;
        let bindings_pad = bytes.get(bindings_end..bzir01_start).ok_or(MerkleError::Truncated)?;
        check_zero_bytes(bindings_pad, MerkleError::NonZeroPadding)?;

        let bzir01_bytes = bytes.get(bzir01_start..bzir01_end).ok_or(MerkleError::Truncated)?;
        let bzir01_pad = bytes.get(bzir01_end..edges_start).ok_or(MerkleError::Truncated)?;
        check_zero_bytes(bzir01_pad, MerkleError::NonZeroPadding)?;

        let edges_bytes = bytes.get(edges_start..edges_end).ok_or(MerkleError::Truncated)?;

        // Verify payload digests once on open.
        if SurfaceDigest::from_canonical_bytes(surface_bytes) != surface_digest {
            return Err(MerkleError::SurfaceDigestMismatch);
        }
        if BindingsDigest::from_canonical_bytes(bindings_bytes) != bindings_digest {
            return Err(MerkleError::BindingsDigestMismatch);
        }
        if BodyDigest::from_bzir01_bytes(bzir01_bytes) != body_digest {
            return Err(MerkleError::BodyDigestMismatch);
        }

        // Single streaming pass over edges: validate tags, zero reserved bytes, strict ascending
        // uniqueness, and feed the node digest hasher simultaneously (zero allocations).
        let mut node_hasher = Hasher::new_derive_key(DOMAIN_NODE);
        node_hasher.update(&NODE_MAGIC);
        node_hasher.update(&NODE_VERSION.to_le_bytes());
        node_hasher.update(&[kind.as_u8()]);
        if !plant.has(MerklePlant::OmitSurfaceDigest) {
            node_hasher.update(surface_digest.as_bytes());
        }
        node_hasher.update(bindings_digest.as_bytes());
        node_hasher.update(body_digest.as_bytes());
        node_hasher.update(&edge_count_u32.to_le_bytes());

        let mut prev_edge: Option<MerkleEdge> = None;
        for chunk in edges_bytes.chunks_exact(EDGE_WIRE_SIZE) {
            let edge = decode_edge_chunk(chunk)?;
            if let Some(prev) = prev_edge
                && prev >= edge
            {
                return Err(MerkleError::EdgesNotStrictlySorted);
            }
            prev_edge = Some(edge);
            node_hasher.update(&[edge.edge_kind.as_u8()]);
            node_hasher.update(edge.target.as_bytes());
        }

        if NodeDigest(node_hasher.finalize()) != node_digest {
            return Err(MerkleError::NodeDigestMismatch);
        }

        Ok(VerifiedItemNode {
            bytes,
            kind,
            node_digest,
            surface_digest,
            bindings_digest,
            body_digest,
            surface_bytes,
            bindings_bytes,
            bzir01_bytes,
            edges_bytes,
        })
    }

    /// Item kind of this node.
    #[inline]
    pub const fn kind(&self) -> ItemKind {
        self.kind
    }

    /// Content-addressed identity of this entire node.
    #[inline]
    pub const fn node_digest(&self) -> NodeDigest {
        self.node_digest
    }

    /// Item-relative surface digest (signature, visibility, attrs, generics).
    #[inline]
    pub const fn surface_digest(&self) -> SurfaceDigest {
        self.surface_digest
    }

    /// Canonical sorted outgoing bindings digest.
    #[inline]
    pub const fn bindings_digest(&self) -> BindingsDigest {
        self.bindings_digest
    }

    /// Canonical `BZIR01` body digest (`BodyDigest::EMPTY` for bodyless items).
    #[inline]
    pub const fn body_digest(&self) -> BodyDigest {
        self.body_digest
    }

    /// Zero-copy slice of canonical surface bytes.
    #[inline]
    pub const fn surface_bytes(&self) -> &'b [u8] {
        self.surface_bytes
    }

    /// Zero-copy slice of canonical bindings bytes.
    #[inline]
    pub const fn bindings_bytes(&self) -> &'b [u8] {
        self.bindings_bytes
    }

    /// Zero-copy slice of canonical drop-elaborated `BZIR01` bytes.
    #[inline]
    pub const fn bzir01_bytes(&self) -> &'b [u8] {
        self.bzir01_bytes
    }

    /// Zero-copy view of strictly sorted unique outgoing [`MerkleEdge`]s.
    #[inline]
    pub const fn edges(&self) -> EdgesView<'b> {
        EdgesView { bytes: self.edges_bytes }
    }

    /// Entire backing verified `BZMN01` byte slice.
    #[inline]
    pub const fn as_bytes(&self) -> &'b [u8] {
        self.bytes
    }
}

#[inline]
const fn is_word_like_token(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Ident
            | TokenKind::InvalidIdent
            | TokenKind::RawIdent
            | TokenKind::ForcedKeywordIdent
            | TokenKind::UnknownPrefix
            | TokenKind::UnknownPrefixLifetime
            | TokenKind::RawLifetime
            | TokenKind::GuardedStrPrefix
            | TokenKind::Literal { .. }
            | TokenKind::Lifetime { .. }
    )
}

#[inline]
const fn punct_pair_could_merge(prev: TokenKind, curr: TokenKind) -> bool {
    matches!(
        (prev, curr),
        (TokenKind::Colon, TokenKind::Colon)
            | (TokenKind::Minus, TokenKind::Gt | TokenKind::Eq)
            | (TokenKind::Eq, TokenKind::Gt | TokenKind::Eq)
            | (TokenKind::Bang, TokenKind::Eq)
            | (TokenKind::Lt, TokenKind::Eq | TokenKind::Lt | TokenKind::Minus)
            | (TokenKind::Gt, TokenKind::Eq | TokenKind::Gt)
            | (TokenKind::And, TokenKind::And | TokenKind::Eq)
            | (TokenKind::Or, TokenKind::Or | TokenKind::Eq)
            | (
                TokenKind::Plus | TokenKind::Star | TokenKind::Percent | TokenKind::Caret,
                TokenKind::Eq
            )
            | (TokenKind::Slash, TokenKind::Eq | TokenKind::Slash | TokenKind::Star)
            | (TokenKind::Star, TokenKind::Slash)
            | (TokenKind::Dot, TokenKind::Dot | TokenKind::Eq)
            | (TokenKind::Pound, TokenKind::Bang)
    )
}

#[inline]
const fn token_separator(prev: TokenKind, curr: TokenKind, had_trivia: bool) -> Option<u8> {
    if matches!(prev, TokenKind::LineComment { doc_style: Some(_) }) {
        return Some(b'\n');
    }
    if matches!(prev, TokenKind::BlockComment { doc_style: Some(_), .. })
        || matches!(curr, TokenKind::BlockComment { doc_style: Some(_), .. })
    {
        return Some(b' ');
    }
    if is_word_like_token(prev) && is_word_like_token(curr) {
        return Some(b' ');
    }
    if is_word_like_token(prev) && matches!(curr, TokenKind::Pound) {
        return Some(b' ');
    }
    if matches!(prev, TokenKind::Literal { .. }) && matches!(curr, TokenKind::Dot) && had_trivia {
        return Some(b' ');
    }
    if had_trivia && punct_pair_could_merge(prev, curr) {
        return Some(b' ');
    }
    None
}

/// Canonicalizes Rust item surface text via [`blaze_lex::tokenize`] into a minimal,
/// comment-stripped, whitespace-normalized item-relative byte stream (zero recursion, zero
/// duplicate lexing logic).
///
/// - Drops [`TokenKind::Whitespace`], non-doc `//` line comments, and nested non-doc `/* ... */`
///   block comments.
/// - Preserves doc comments (`///`, `//!`, `/** ... */`, `/*! ... */`), string literals, raw
///   strings (`r#"..."#`), byte/C strings, and char literals (`'/'`) verbatim.
/// - Emits minimal token-merge-preventing spacing (`\n` after line doc comments, `' '` only
///   where adjacent tokens could otherwise merge, e.g. `pub fn`, `r "x"`, `& &`, `a / *ptr`).
pub fn canonicalize_surface_text<'id, A: Allocator>(
    raw: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, MerkleError> {
    let text = core::str::from_utf8(raw).map_err(|_| MerkleError::InvalidUtf8)?;
    let mut out = LinearGuard::new(
        alloc_vec(alloc, raw.len())?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );

    let mut offset = 0usize;
    let mut prev_kind: Option<TokenKind> = None;
    let mut had_trivia = false;

    for tok in tokenize(text, FrontmatterAllowed::No, Cpu::SCALAR) {
        let len = usize::try_from(tok.len).expect("token length fits in usize");
        let start = offset;
        let end = offset.saturating_add(len);
        offset = end;

        match tok.kind {
            TokenKind::Whitespace
            | TokenKind::LineComment { doc_style: None }
            | TokenKind::BlockComment { doc_style: None, .. }
            | TokenKind::Frontmatter { .. }
            | TokenKind::Eof => {
                had_trivia = true;
                continue;
            }
            kind => {
                let mut slice = text.get(start..end).unwrap_or("").as_bytes();
                if matches!(kind, TokenKind::LineComment { doc_style: Some(_) })
                    && slice.last() == Some(&b'\r')
                {
                    slice = &slice[..slice.len() - 1];
                }

                if let Some(prev) = prev_kind
                    && let Some(sep) = token_separator(prev, kind, had_trivia)
                {
                    out.try_push(alloc, sep)
                        .map_err(|_| MerkleError::AllocFailure)?;
                }

                push_bytes(&mut out, slice, alloc)?;
                prev_kind = Some(kind);
                had_trivia = false;
            }
        }
    }

    Ok(LinearGuard::dismiss(out))
}

/// In-place deduplication of a sorted [`UnmanagedVec`] (zero unsafe, zero panicking indexing).
pub(crate) fn dedup_sorted_unmanaged<T: Copy + Eq>(vec: &mut UnmanagedVec<'_, T>) {
    let len = vec.len();
    if len <= 1 {
        return;
    }
    let slice = vec.as_mut_slice();
    let mut write = 1usize;
    let mut read = 1usize;
    while read < len {
        let cur = match slice.get(read) {
            Some(&v) => v,
            None => break,
        };
        let prev = match slice.get(write - 1) {
            Some(&v) => v,
            None => break,
        };
        if cur != prev {
            if write != read
                && let Some(slot) = slice.get_mut(write)
            {
                *slot = cur;
            }
            write += 1;
        }
        read += 1;
    }
    vec.truncate(write);
}

#[inline]
fn align_up_8(n: usize) -> Result<usize, MerkleError> {
    n.checked_next_multiple_of(8).ok_or(MerkleError::LengthOverflow)
}

#[inline]
pub(crate) fn alloc_vec<'id, T, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    cap: usize,
) -> Result<UnmanagedVec<'id, T>, MerkleError> {
    match UnmanagedVec::try_with_capacity_in(alloc, cap) {
        Ok(vec) => Ok(vec),
        Err(_) => Err(MerkleError::AllocFailure),
    }
}

#[inline]
pub(crate) fn push_bytes<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), MerkleError> {
    out.try_extend_from_slice(alloc, bytes)
        .map_err(|_| MerkleError::AllocFailure)
}

fn push_padded_section<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    section: &[u8],
    padded_len: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), MerkleError> {
    push_bytes(out, section, alloc)?;
    let pad = padded_len.saturating_sub(section.len());
    if pad > 0 {
        let zeros = [0u8; 8];
        let pad_slice = zeros.get(..pad).ok_or(MerkleError::LengthOverflow)?;
        push_bytes(out, pad_slice, alloc)?;
    }
    Ok(())
}

#[inline]
pub(crate) fn read_u32_le(bytes: &[u8], offset: usize) -> Result<u32, MerkleError> {
    let end = offset.checked_add(4).ok_or(MerkleError::Truncated)?;
    let slice = bytes.get(offset..end).ok_or(MerkleError::Truncated)?;
    let arr = <[u8; 4]>::try_from(slice).map_err(|_| MerkleError::Truncated)?;
    Ok(u32::from_le_bytes(arr))
}

#[inline]
pub(crate) fn read_u64_le(bytes: &[u8], offset: usize) -> Result<u64, MerkleError> {
    let end = offset.checked_add(8).ok_or(MerkleError::Truncated)?;
    let slice = bytes.get(offset..end).ok_or(MerkleError::Truncated)?;
    let arr = <[u8; 8]>::try_from(slice).map_err(|_| MerkleError::Truncated)?;
    Ok(u64::from_le_bytes(arr))
}

#[inline]
pub(crate) fn read_array_32(bytes: &[u8], offset: usize) -> Result<[u8; 32], MerkleError> {
    let end = offset.checked_add(32).ok_or(MerkleError::Truncated)?;
    let slice = bytes.get(offset..end).ok_or(MerkleError::Truncated)?;
    <[u8; 32]>::try_from(slice).map_err(|_| MerkleError::Truncated)
}

#[inline]
fn check_zero_bytes(bytes: &[u8], err: MerkleError) -> Result<(), MerkleError> {
    if bytes.iter().all(|&b| b == 0) {
        Ok(())
    } else {
        Err(err)
    }
}

#[inline]
fn decode_edge_chunk(chunk: &[u8]) -> Result<MerkleEdge, MerkleError> {
    let tag = *chunk.first().ok_or(MerkleError::Truncated)?;
    let edge_kind = EdgeKind::from_u8(tag).ok_or(MerkleError::InvalidEdgeKind { tag })?;
    let reserved = chunk.get(1..8).ok_or(MerkleError::Truncated)?;
    check_zero_bytes(reserved, MerkleError::NonZeroReserved)?;
    let target = NodeDigest(read_array_32(chunk, 8)?);
    Ok(MerkleEdge { edge_kind, target })
}
