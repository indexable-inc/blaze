//! Minimal 5-Kind Content-Addressed SoA Graph (`KernelGraph`).
//!
//! Stores every node of Blaze's public narrow-waist IR in a single-slab, alignment-sorted
//! Struct-of-Arrays ([`Soa`]) paired with flat CSR adjacency/payload buffers
//! ([`UnmanagedLists`]) and an O(1) SwissTable interner keyed by BLAKE3 [`DefHash`].
//!
//! - Zero stored allocators: every mutating method takes `&BrandedAlloc<'id, A>` and teardown runs
//!   through [`DropWith`] / [`KernelGraph::free`].
//! - Branded indices ([`NodeIdx<'id>`]): 4-byte invariant-branded handles that statically prevent
//!   cross-graph indexing.
//! - Deterministic content-addressing (Rule 25): a node's [`DefHash`] is computed purely from its
//!   kind, [`Qty`], opcode tag, aux metadata, payload bytes, and **children's [`DefHash`]es** —
//!   never from insertion-order indices or machine state.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::hash::{Hash, Hasher as CoreHasher};

use blaze_blake3::{Engine, Hasher as Blake3Hasher, Mode};
use blaze_hash::{BuildKeyHasher, UnmanagedMap};
use blaze_own::{AllocFailure, Brand, BrandedAlloc, DropWith, Erased, UnmanagedLists, cap::Soa};
use blaze_qtt::Qty;

/// Domain tag for node content hashes.
const DOMAIN_NODE: &[u8] = b"blaze-kernel.v1.node";
/// Domain tag for hash combinations.
const DOMAIN_COMBINE_SEP: &[u8] = b"\0";

/// 32-byte BLAKE3 content-addressed identity for any node, proof, or certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
#[repr(transparent)]
pub struct DefHash(pub [u8; 32]);

impl Hash for DefHash {
    #[inline]
    fn hash<H: CoreHasher>(&self, state: &mut H) {
        state.write(&self.0);
    }
}

impl DefHash {
    /// All-zero sentinel hash (never produced by valid domain-separated hashing in practice).
    pub const ZERO: Self = Self([0u8; 32]);

    /// Constructs a [`DefHash`] directly from raw 32 bytes.
    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Returns the underlying 32-byte digest.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Computes a deterministic domain-separated BLAKE3 digest using the pure scalar sans-IO
    /// engine (zero CPU-feature static access, identical across all architectures).
    #[must_use]
    pub fn hash_domain(domain: &[u8], payload: &[u8]) -> Self {
        let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
        let dom_len = u64::try_from(domain.len()).unwrap_or(u64::MAX);
        h.update(&dom_len.to_le_bytes());
        h.update(domain);
        let pay_len = u64::try_from(payload.len()).unwrap_or(u64::MAX);
        h.update(&pay_len.to_le_bytes());
        h.update(payload);
        Self(h.finalize())
    }

    /// Combines an ordered sequence of [`DefHash`] digests under `domain`.
    #[must_use]
    pub fn combine(domain: &[u8], parts: &[DefHash]) -> Self {
        let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
        let dom_len = u64::try_from(domain.len()).unwrap_or(u64::MAX);
        h.update(&dom_len.to_le_bytes());
        h.update(domain);
        h.update(DOMAIN_COMBINE_SEP);
        let count = u64::try_from(parts.len()).unwrap_or(u64::MAX);
        h.update(&count.to_le_bytes());
        for part in parts {
            h.update(part.as_bytes());
        }
        Self(h.finalize())
    }
}

/// The 5 canonical node kinds of Blaze's public narrow-waist IR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum NodeKind {
    /// Type, algebraic layout, or ABI descriptor.
    Data = 0,
    /// Pure or effectful computation DAG node.
    Term = 1,
    /// Invariant, precondition, postcondition, or safety proposition.
    Spec = 2,
    /// Horn clause / egglog inference or rewrite rule.
    Rule = 3,
    /// Verified target lowering witness.
    Lowering = 4,
}

impl NodeKind {
    /// Canonical stable wire byte for hashing and serialization.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Data => 0,
            Self::Term => 1,
            Self::Spec => 2,
            Self::Rule => 3,
            Self::Lowering => 4,
        }
    }

    /// Decodes a canonical wire byte back into [`NodeKind`].
    #[inline]
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Data),
            1 => Some(Self::Term),
            2 => Some(Self::Spec),
            3 => Some(Self::Rule),
            4 => Some(Self::Lowering),
            _ => None,
        }
    }
}

/// Canonical stable wire byte for [`Qty`].
#[inline]
#[must_use]
pub(crate) const fn qty_tag(qty: Qty) -> u8 {
    match qty {
        Qty::Zero => 0,
        Qty::One => 1,
        Qty::Many => 2,
    }
}

/// 4-byte invariant-branded node index into a [`KernelGraph<'id>`].
///
/// The invariant [`Brand<'id>`] statically prevents indexing one graph with a handle allocated in
/// another graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeIdx<'id> {
    raw: u32,
    _brand: Brand<'id>,
}

impl<'id> NodeIdx<'id> {
    #[inline]
    pub(crate) const fn new(raw: u32, brand: Brand<'id>) -> Self {
        Self { raw, _brand: brand }
    }

    /// Raw dense 0-based row index inside this graph's SoA table.
    #[inline]
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.raw
    }

    /// Raw dense row index widened to `usize` (checked via `TryFrom`, zero `as` casts).
    #[inline]
    #[must_use]
    pub fn index(self) -> usize {
        usize::try_from(self.raw).unwrap_or(usize::MAX)
    }
}

/// Input descriptor for interning a node into [`KernelGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NodeInput<'a, 'id> {
    /// One of the 5 canonical narrow-waist kinds.
    pub kind: NodeKind,
    /// Quantitative multiplicity (`Zero` erased, `One` linear, `Many` unrestricted).
    pub qty: Qty,
    /// Semantic opcode or sub-kind discriminator within `kind`.
    pub op_tag: u32,
    /// Compact inline metadata (e.g., arity, byte width, or ABI register class).
    pub aux: u32,
    /// Canonical opaque payload bytes (e.g., symbol tag, constant bits, layout descriptor).
    pub payload: &'a [u8],
    /// Ordered child edges pointing to already-interned nodes in the same graph.
    pub children: &'a [NodeIdx<'id>],
}

/// Outcome of [`KernelGraph::intern`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InternResult<'id> {
    /// Branded index of the canonical node in the graph.
    pub idx: NodeIdx<'id>,
    /// BLAKE3 content-addressed hash of the node.
    pub hash: DefHash,
    /// `true` if a new row was inserted; `false` if deduplicated against an existing node.
    pub inserted: bool,
}

/// Borrowed view of a single node stored in [`KernelGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NodeView<'a, 'id> {
    pub idx: NodeIdx<'id>,
    pub hash: DefHash,
    pub kind: NodeKind,
    pub qty: Qty,
    pub op_tag: u32,
    pub aux: u32,
    pub payload: &'a [u8],
    pub children: &'a [NodeIdx<'id>],
}

/// Errors returned by [`KernelGraph`] operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GraphError {
    /// Allocator refused growth or exceeded `u32` capacity.
    AllocFailed,
    /// A supplied child [`NodeIdx`] is out of bounds for this graph.
    InvalidChild { raw: u32, len: u32 },
    /// Graph reached maximum `u32` node count.
    NodeIndexOverflow,
}

impl From<AllocFailure> for GraphError {
    #[inline]
    fn from(_: AllocFailure) -> Self {
        Self::AllocFailed
    }
}

/// SoA row tuple stored inside [`KernelGraph`]:
/// `(DefHash, NodeKind, Qty, op_tag: u32, aux: u32)` packed in one alignment-sorted slab.
pub type NodeColumns = (DefHash, NodeKind, Qty, u32, u32);

/// Cache-line-dense, content-addressed 5-kind SoA graph with O(1) BLAKE3 interning and zero
/// stored allocators.
///
/// Must be explicitly freed via [`KernelGraph::free`] or [`DropWith::drop_with`] using the
/// matching `&BrandedAlloc<'id, A>`.
#[blaze::linear]
pub struct KernelGraph<'id> {
    nodes: Soa<NodeColumns>,
    children: UnmanagedLists<'id, NodeIdx<'id>>,
    payloads: UnmanagedLists<'id, u8>,
    by_hash: UnmanagedMap<'id, DefHash, NodeIdx<'id>, BuildKeyHasher>,
}

impl<'id> KernelGraph<'id> {
    /// Creates an empty graph with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            nodes: Soa::new(),
            children: UnmanagedLists::new(),
            payloads: UnmanagedLists::new(),
            by_hash: UnmanagedMap::with_hasher(BuildKeyHasher::new()),
        }
    }

    /// Number of distinct interned nodes in the graph.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Returns `true` iff zero nodes have been interned.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Contiguous column of all node [`DefHash`]es.
    #[inline]
    #[must_use]
    pub fn hashes(&self) -> &[DefHash] {
        self.nodes.column::<0>()
    }

    /// Contiguous column of all [`NodeKind`]s (1 byte/node).
    #[inline]
    #[must_use]
    pub fn kinds(&self) -> &[NodeKind] {
        self.nodes.column::<1>()
    }

    /// Contiguous column of all [`Qty`] multiplicities (1 byte/node).
    #[inline]
    #[must_use]
    pub fn qtys(&self) -> &[Qty] {
        self.nodes.column::<2>()
    }

    /// Contiguous column of all `op_tag` discriminators (4 bytes/node).
    #[inline]
    #[must_use]
    pub fn op_tags(&self) -> &[u32] {
        self.nodes.column::<3>()
    }

    /// Contiguous column of all `aux` metadata fields (4 bytes/node).
    #[inline]
    #[must_use]
    pub fn aux_col(&self) -> &[u32] {
        self.nodes.column::<4>()
    }

    /// O(1) content-hash lookup.
    #[inline]
    #[must_use]
    pub fn lookup(&self, hash: &DefHash) -> Option<NodeIdx<'id>> {
        self.by_hash.get(hash).copied()
    }

    /// Returns a full borrowed [`NodeView`] for `idx`.
    #[inline]
    #[must_use]
    pub fn get(&self, idx: NodeIdx<'id>) -> Option<NodeView<'_, 'id>> {
        let row = idx.index();
        let hash = *self.hashes().get(row)?;
        let kind = *self.kinds().get(row)?;
        let qty = *self.qtys().get(row)?;
        let op_tag = *self.op_tags().get(row)?;
        let aux = *self.aux_col().get(row)?;
        let payload = self.payloads.get(row)?;
        let children = self.children.get(row)?;
        Some(NodeView { idx, hash, kind, qty, op_tag, aux, payload, children })
    }

    /// Returns the [`DefHash`] of `idx`, if in bounds.
    #[inline]
    #[must_use]
    pub fn hash_of(&self, idx: NodeIdx<'id>) -> Option<DefHash> {
        self.hashes().get(idx.index()).copied()
    }

    /// Returns the [`NodeKind`] of `idx`, if in bounds.
    #[inline]
    #[must_use]
    pub fn kind_of(&self, idx: NodeIdx<'id>) -> Option<NodeKind> {
        self.kinds().get(idx.index()).copied()
    }

    /// Returns the [`Qty`] of `idx`, if in bounds.
    #[inline]
    #[must_use]
    pub fn qty_of(&self, idx: NodeIdx<'id>) -> Option<Qty> {
        self.qtys().get(idx.index()).copied()
    }

    /// Returns the ordered child slice of `idx`, if in bounds.
    #[inline]
    #[must_use]
    pub fn children_of(&self, idx: NodeIdx<'id>) -> Option<&[NodeIdx<'id>]> {
        self.children.get(idx.index())
    }

    /// Returns the payload bytes of `idx`, if in bounds.
    #[inline]
    #[must_use]
    pub fn payload_of(&self, idx: NodeIdx<'id>) -> Option<&[u8]> {
        self.payloads.get(idx.index())
    }

    /// Counts how many interned nodes have the specified [`NodeKind`], scanning only the 1-byte
    /// dense `kinds` column.
    #[must_use]
    pub fn count_by_kind(&self, target: NodeKind) -> usize {
        let mut count = 0usize;
        for &k in self.kinds() {
            if k == target {
                count += 1;
            }
        }
        count
    }

    /// Counts how many interned nodes have `Qty::Zero` (erased at runtime), scanning only the
    /// 1-byte dense `qtys` column.
    #[must_use]
    pub fn count_erased_nodes(&self) -> usize {
        let mut count = 0usize;
        for &q in self.qtys() {
            if q.is_erased() {
                count += 1;
            }
        }
        count
    }

    /// Computes the canonical BLAKE3 [`DefHash`] for `input` without mutating the graph.
    pub fn compute_hash(&self, input: &NodeInput<'_, 'id>) -> Result<DefHash, GraphError> {
        let len_u32 = u32::try_from(self.len()).map_err(|_| GraphError::NodeIndexOverflow)?;
        let hashes = self.hashes();
        let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
        let dom_len = u64::try_from(DOMAIN_NODE.len()).unwrap_or(u64::MAX);
        h.update(&dom_len.to_le_bytes());
        h.update(DOMAIN_NODE);
        h.update(&[input.kind.tag(), qty_tag(input.qty)]);
        h.update(&input.op_tag.to_le_bytes());
        h.update(&input.aux.to_le_bytes());
        let pay_len = u64::try_from(input.payload.len()).unwrap_or(u64::MAX);
        h.update(&pay_len.to_le_bytes());
        h.update(input.payload);
        let child_len = u64::try_from(input.children.len()).unwrap_or(u64::MAX);
        h.update(&child_len.to_le_bytes());
        for &child in input.children {
            let Some(child_hash) = hashes.get(child.index()) else {
                return Err(GraphError::InvalidChild { raw: child.raw(), len: len_u32 });
            };
            h.update(child_hash.as_bytes());
        }
        Ok(DefHash(h.finalize()))
    }

    /// Interns `input` into the graph in O(1) amortized time, deduplicating structurally identical
    /// nodes by BLAKE3 [`DefHash`].
    ///
    /// Atomic on allocation failure: if any backing table refuses growth, no partial row is left
    /// behind.
    pub fn intern<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        input: NodeInput<'_, 'id>,
    ) -> Result<InternResult<'id>, GraphError> {
        let hash = self.compute_hash(&input)?;
        if let Some(&existing) = self.by_hash.get(&hash) {
            return Ok(InternResult { idx: existing, hash, inserted: false });
        }

        let raw_idx = u32::try_from(self.nodes.len()).map_err(|_| GraphError::NodeIndexOverflow)?;
        if raw_idx == u32::MAX {
            return Err(GraphError::NodeIndexOverflow);
        }
        let idx = NodeIdx::new(raw_idx, alloc.brand());

        // Use the graph's branded allocator for the SoA as well as the CSR buffers.
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() { self.nodes.try_reserve(1) }?;
        self.by_hash.try_reserve(alloc, 1)?;

        let prev_len = self.nodes.len();
        if self.children.try_push_slice(alloc, input.children).is_err() {
            return Err(GraphError::AllocFailed);
        }
        if self.payloads.try_push_slice(alloc, input.payload).is_err() {
            let _ = self.children.pop_row();
            return Err(GraphError::AllocFailed);
        }

        let row: NodeColumns = (hash, input.kind, input.qty, input.op_tag, input.aux);
        let pushed = with alloc = erased.handle() { self.nodes.try_push(row) };
        if pushed.is_err() {
            let _ = self.payloads.pop_row();
            let _ = self.children.pop_row();
            return Err(GraphError::AllocFailed);
        }
        if self.by_hash.try_insert(alloc, hash, idx).is_err() {
            self.nodes.truncate(prev_len);
            let _ = self.payloads.pop_row();
            let _ = self.children.pop_row();
            return Err(GraphError::AllocFailed);
        }

        Ok(InternResult { idx, hash, inserted: true })
    }

    /// Frees all backing slabs back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.by_hash.free(alloc);
        self.payloads.free(alloc);
        self.children.free(alloc);
        let erased = Erased::new(alloc.alloc());
        self.nodes.drop_with(erased.handle());
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for KernelGraph<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}
