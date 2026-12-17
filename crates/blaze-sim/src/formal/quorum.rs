//! Quorum intersection & FLP safety/liveness partitioning verifier.
//!
//! - **Strict quorum intersection**: proves every write quorum intersects every write quorum
//!   (`∀ w1, w2 ∈ W: w1 ∩ w2 ≠ ∅`) and every read quorum (`∀ w ∈ W, r ∈ R: w ∩ r ≠ ∅`),
//!   returning a sealed [`QuorumProof`] (`verify-once`, rule 74) or an exact disjoint counterexample.
//! - **Byzantine `f`-fault intersection**: proves every quorum pair overlaps in strictly more than
//!   `f` nodes (`|q1 ∩ q2| > f`), guaranteeing at least one honest witness in every intersection
//!   (Malkhi & Reiter, 1998).
//! - **FLP safety/liveness boundary**: enforces by typed proof ([`FlpPartitionProof`]) that safety
//!   claims depend on zero clock/timeout/synchrony assumptions while liveness claims explicitly
//!   declare their partial-synchrony GST bound or randomization escape (Fischer, Lynch & Paterson,
//!   1985; Dwork, Lynch & Stockmeyer, 1988).

#![blaze::sans_io]

use blaze_own::{Alloc, DropWith, LinearGuard, cap::CompactVec};

/// Maximum number of replica nodes representable in one [`NodeSet`] (`u128` bitmask).
pub const MAX_NODES: u8 = 128;

/// Identifier of one replica/node in `0..MAX_NODES`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct NodeId(pub u8);

/// Compact 128-node bitset with zero heap allocation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct NodeSet(u128);

impl NodeSet {
    /// The empty set of nodes.
    pub const EMPTY: NodeSet = NodeSet(0);

    /// Wraps a raw 128-bit mask where bit `i` represents `NodeId(i)`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn from_bits(bits: u128) -> NodeSet {
        NodeSet(bits)
    }

    /// Underlying 128-bit mask.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn bits(self) -> u128 {
        self.0
    }

    /// Singleton set `{node}`, rejecting `node.0 >= MAX_NODES`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub fn singleton(node: NodeId) -> Result<NodeSet, QuorumError> {
        if node.0 >= MAX_NODES {
            return Err(QuorumError::NodeOutOfRange { node, max: MAX_NODES });
        }
        Ok(NodeSet(1u128.wrapping_shl(u32::from(node.0))))
    }

    /// Set `{0, 1, ..., n - 1}` for `n <= MAX_NODES`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub fn all_first(n: u8) -> Result<NodeSet, QuorumError> {
        if n > MAX_NODES {
            return Err(QuorumError::TooManyNodes { count: n, max: MAX_NODES });
        }
        if n == MAX_NODES {
            return Ok(NodeSet(u128::MAX));
        }
        Ok(NodeSet(1u128.wrapping_shl(u32::from(n)).wrapping_sub(1)))
    }

    /// Builds a [`NodeSet`] from a slice of [`NodeId`]s.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn from_nodes(nodes: &[NodeId]) -> Result<NodeSet, QuorumError> {
        let mut bits = 0u128;
        let mut i = 0usize;
        while let Some(&node) = nodes.get(i) {
            if node.0 >= MAX_NODES {
                return Err(QuorumError::NodeOutOfRange { node, max: MAX_NODES });
            }
            bits |= 1u128.wrapping_shl(u32::from(node.0));
            i = i.wrapping_add(1);
        }
        Ok(NodeSet(bits))
    }

    /// Inserts `node` into this set.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub fn insert(&mut self, node: NodeId) -> Result<(), QuorumError> {
        let bit = NodeSet::singleton(node)?;
        self.0 |= bit.0;
        Ok(())
    }

    /// Returns whether `node` belongs to this set.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub fn contains(self, node: NodeId) -> bool {
        if node.0 >= MAX_NODES {
            return false;
        }
        (self.0 & 1u128.wrapping_shl(u32::from(node.0))) != 0
    }

    /// Set union `self ∪ other`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn union(self, other: NodeSet) -> NodeSet {
        NodeSet(self.0 | other.0)
    }

    /// Set intersection `self ∩ other`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn intersect(self, other: NodeSet) -> NodeSet {
        NodeSet(self.0 & other.0)
    }

    /// Set difference `self \ other`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn difference(self, other: NodeSet) -> NodeSet {
        NodeSet(self.0 & !other.0)
    }

    /// Cardinality `|self|`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn len(self) -> u32 {
        self.0.count_ones()
    }

    /// Whether `self` is empty.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Whether `self ⊆ other`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn is_subset_of(self, other: NodeSet) -> bool {
        (self.0 & !other.0) == 0
    }
}

/// Construction failure when building a [`QuorumSystem`] or [`NodeSet`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum QuorumError {
    /// A node id was `>= MAX_NODES`.
    NodeOutOfRange { node: NodeId, max: u8 },
    /// Requested node count exceeded `MAX_NODES`.
    TooManyNodes { count: u8, max: u8 },
    /// Quorum threshold was `0` or larger than `n`.
    InvalidThreshold { n: u8, threshold: u8 },
    /// Grid dimensions were zero or `rows * cols > MAX_NODES`.
    InvalidGrid { rows: u8, cols: u8 },
    /// Generated quorum table would exceed the caller's explicit cap.
    QuorumLimitExceeded { limit: usize },
    /// Underlying explicit allocator refused growth.
    AllocFailure,
}

/// Sealed proof that a [`QuorumSystem`] satisfies strict Write-Write and Write-Read intersection.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct QuorumProof {
    node_count: u32,
    read_quorums: usize,
    write_quorums: usize,
    min_ww_overlap: u32,
    min_wr_overlap: u32,
}

impl QuorumProof {
    /// Number of nodes in the verified universe.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn node_count(self) -> u32 {
        self.node_count
    }

    /// Number of read quorums verified.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn read_quorums(self) -> usize {
        self.read_quorums
    }

    /// Number of write quorums verified.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn write_quorums(self) -> usize {
        self.write_quorums
    }

    /// Minimum `|w1 ∩ w2|` across all write-quorum pairs (`>= 1`).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn min_write_write_overlap(self) -> u32 {
        self.min_ww_overlap
    }

    /// Minimum `|w ∩ r|` across all write-read quorum pairs (`>= 1`).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn min_write_read_overlap(self) -> u32 {
        self.min_wr_overlap
    }
}

/// Counterexample proving a [`QuorumSystem`] fails strict intersection or well-formedness.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum QuorumViolation {
    /// The read or write quorum collection is empty.
    EmptyQuorumSet { is_write: bool },
    /// A quorum entry is the empty node set.
    EmptyQuorum { is_write: bool, index: usize },
    /// A quorum contains nodes outside the system's declared universe.
    UnknownNodes { is_write: bool, index: usize, unknown: NodeSet },
    /// Two write quorums are disjoint (`w1 ∩ w2 == ∅`), allowing split-brain writes.
    DisjointWriteWrite { w1_index: usize, w2_index: usize, w1: NodeSet, w2: NodeSet },
    /// A write quorum and a read quorum are disjoint (`w ∩ r == ∅`), allowing stale reads.
    DisjointWriteRead { w_index: usize, r_index: usize, w: NodeSet, r: NodeSet },
}

/// Sealed proof that every write-write and write-read pair overlaps in strictly more than `f`
/// Byzantine nodes (`|q1 ∩ q2| > f`), guaranteeing at least one honest intersection witness.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ByzantineQuorumProof {
    max_byzantine: u32,
    min_ww_overlap: u32,
    min_wr_overlap: u32,
}

impl ByzantineQuorumProof {
    /// Maximum tolerated Byzantine faults `f`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn max_byzantine(self) -> u32 {
        self.max_byzantine
    }

    /// Minimum write-write intersection size (`>= f + 1`).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn min_write_write_overlap(self) -> u32 {
        self.min_ww_overlap
    }

    /// Minimum write-read intersection size (`>= f + 1`).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn min_write_read_overlap(self) -> u32 {
        self.min_wr_overlap
    }
}

/// Counterexample proving a [`QuorumSystem`] fails Byzantine `f`-fault intersection.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ByzantineQuorumViolation {
    /// Failed basic well-formedness or non-empty intersection first.
    Base(QuorumViolation),
    /// Two write quorums overlap in `overlap <= f` nodes (Byzantine equivocation possible).
    InsufficientWriteWriteOverlap {
        w1_index: usize,
        w2_index: usize,
        w1: NodeSet,
        w2: NodeSet,
        overlap: u32,
        required: u32,
    },
    /// A write quorum and read quorum overlap in `overlap <= f` nodes (Byzantine stale read possible).
    InsufficientWriteReadOverlap {
        w_index: usize,
        r_index: usize,
        w: NodeSet,
        r: NodeSet,
        overlap: u32,
        required: u32,
    },
}

/// Zero-stored-allocator quorum system `(ReadQuorums, WriteQuorums)` over a node universe.
#[blaze::linear]
pub struct QuorumSystem {
    nodes: NodeSet,
    read_quorums: CompactVec<NodeSet>,
    write_quorums: CompactVec<NodeSet>,
}

impl QuorumSystem {
    /// Creates an empty quorum system over `nodes` with zero allocations.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn new(nodes: NodeSet) -> QuorumSystem {
        QuorumSystem {
            nodes,
            read_quorums: CompactVec::new(),
            write_quorums: CompactVec::new(),
        }
    }

    /// Constructs a quorum system from explicit read and write quorum slices.
    pub fn from_slices(
        nodes: NodeSet,
        read: &[NodeSet],
        write: &[NodeSet],
    ) -> Result<QuorumSystem, QuorumError> using alloc: Alloc<'_> {
        let r_vec = LinearGuard::new(
            CompactVec::try_from_slice(read).map_err(|_| QuorumError::AllocFailure)?,
            move |v: CompactVec<NodeSet>| v.drop_with(alloc),
        );
        let w_vec = LinearGuard::new(
            CompactVec::try_from_slice(write).map_err(|_| QuorumError::AllocFailure)?,
            move |v: CompactVec<NodeSet>| v.drop_with(alloc),
        );
        Ok(QuorumSystem {
            nodes,
            read_quorums: LinearGuard::dismiss(r_vec),
            write_quorums: LinearGuard::dismiss(w_vec),
        })
    }

    /// Builds a threshold read/write quorum system over `n` nodes where read quorums are all
    /// `r`-subsets and write quorums are all `w`-subsets, bounded by `max_quorums` per side.
    pub fn read_write_threshold(
        n: u8,
        r: u8,
        w: u8,
        max_quorums: usize,
    ) -> Result<QuorumSystem, QuorumError> using alloc: Alloc<'_> {
        let nodes = NodeSet::all_first(n)?;
        if r == 0 || r > n {
            return Err(QuorumError::InvalidThreshold { n, threshold: r });
        }
        if w == 0 || w > n {
            return Err(QuorumError::InvalidThreshold { n, threshold: w });
        }
        // Check both sides before allocating either. Even usize::MAX cannot
        // bound C(128, 64) tightly enough to prevent exhausting the heap.
        let exceeded = QuorumError::QuorumLimitExceeded { limit: max_quorums };
        for k in [r, w] {
            let mut count = 1u128;
            for i in 1..=k.min(n - k) {
                // Counts increase up to n/2. Even after division by i <= 64,
                // an overflowing numerator would exceed any usize cap.
                count = count.checked_mul(u128::from(n - i + 1)).ok_or(exceeded)?
                    / u128::from(i);
            }
            if usize::try_from(count).map_err(|_| exceeded)? > max_quorums {
                return Err(exceeded);
            }
            // CompactVec indexes with u32.
            if count > u128::from(u32::MAX) {
                return Err(QuorumError::AllocFailure);
            }
        }
        let mut read_quorums = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<NodeSet>| v.drop_with(alloc),
        );
        generate_k_subsets(n, r, &mut read_quorums)?;
        let mut write_quorums = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<NodeSet>| v.drop_with(alloc),
        );
        generate_k_subsets(n, w, &mut write_quorums)?;
        Ok(QuorumSystem {
            nodes,
            read_quorums: LinearGuard::dismiss(read_quorums),
            write_quorums: LinearGuard::dismiss(write_quorums),
        })
    }

    /// Builds a strict majority quorum system (`r = w = floor(n/2) + 1`) over `n` nodes.
    pub fn majority(
        n: u8,
        max_quorums: usize,
    ) -> Result<QuorumSystem, QuorumError> using alloc: Alloc<'_> {
        if n == 0 {
            return Err(QuorumError::InvalidThreshold { n: 0, threshold: 1 });
        }
        let maj = (n / 2) + 1;
        QuorumSystem::read_write_threshold(n, maj, maj, max_quorums)
    }

    /// Builds a classic `rows x cols` grid quorum system:
    /// - Write quorums: every `(row r) ∪ (col c)` (`rows * cols` quorums)
    /// - Read quorums: every full column `col c` (`cols` quorums)
    ///
    /// Every two writes intersect in at least 2 cells `(r1, c2)` and `(r2, c1)`, and every read
    /// column intersects every write row at `(r, c')`.
    pub fn grid(
        rows: u8,
        cols: u8,
    ) -> Result<QuorumSystem, QuorumError> using alloc: Alloc<'_> {
        let total = match rows.checked_mul(cols) {
            Some(t) if rows > 0 && cols > 0 && t <= MAX_NODES => t,
            Some(_) | None => return Err(QuorumError::InvalidGrid { rows, cols }),
        };
        let nodes = NodeSet::all_first(total)?;
        let mut read_quorums = LinearGuard::new(
            CompactVec::try_with_capacity(usize::from(cols))
                .map_err(|_| QuorumError::AllocFailure)?,
            move |v: CompactVec<NodeSet>| v.drop_with(alloc),
        );
        let mut write_quorums = LinearGuard::new(
            CompactVec::try_with_capacity(usize::from(total))
                .map_err(|_| QuorumError::AllocFailure)?,
            move |v: CompactVec<NodeSet>| v.drop_with(alloc),
        );

        let mut c = 0u8;
        while c < cols {
            let col_mask = grid_col_mask(rows, cols, c);
            read_quorums
                .try_push(col_mask)
                .map_err(|_| QuorumError::AllocFailure)?;
            c += 1;
        }

        let mut r = 0u8;
        while r < rows {
            let row_mask = grid_row_mask(cols, r);
            let mut c2 = 0u8;
            while c2 < cols {
                let col_mask = grid_col_mask(rows, cols, c2);
                write_quorums
                    .try_push(row_mask.union(col_mask))
                    .map_err(|_| QuorumError::AllocFailure)?;
                c2 += 1;
            }
            r += 1;
        }

        Ok(QuorumSystem {
            nodes,
            read_quorums: LinearGuard::dismiss(read_quorums),
            write_quorums: LinearGuard::dismiss(write_quorums),
        })
    }

    /// Builds a Malkhi-Reiter Byzantine dissemination quorum system of size `q = n - f` over `n`
    /// nodes. Satisfies `|q1 ∩ q2| > f` iff `n >= 3f + 1`.
    pub fn byzantine(
        n: u8,
        f: u8,
        max_quorums: usize,
    ) -> Result<QuorumSystem, QuorumError> using alloc: Alloc<'_> {
        if f >= n {
            return Err(QuorumError::InvalidThreshold { n, threshold: 0 });
        }
        let q = n - f;
        QuorumSystem::read_write_threshold(n, q, q, max_quorums)
    }

    /// Adds one read quorum.
    pub fn push_read(
        &mut self,
        quorum: NodeSet,
    ) -> Result<(), QuorumError> using alloc: Alloc<'_> {
        self.read_quorums
            .try_push(quorum)
            .map_err(|_| QuorumError::AllocFailure)
    }

    /// Adds one write quorum.
    pub fn push_write(
        &mut self,
        quorum: NodeSet,
    ) -> Result<(), QuorumError> using alloc: Alloc<'_> {
        self.write_quorums
            .try_push(quorum)
            .map_err(|_| QuorumError::AllocFailure)
    }

    /// Declared node universe.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn nodes(&self) -> NodeSet {
        self.nodes
    }

    /// Slice of read quorums.
    #[inline]
    pub fn read_quorums(&self) -> &[NodeSet] {
        self.read_quorums.as_slice()
    }

    /// Slice of write quorums.
    #[inline]
    pub fn write_quorums(&self) -> &[NodeSet] {
        self.write_quorums.as_slice()
    }

    /// Verifies strict Write-Write and Write-Read quorum intersection.
    pub fn verify_intersection(&self) -> Result<QuorumProof, QuorumViolation> {
        let reads = self.read_quorums.as_slice();
        let writes = self.write_quorums.as_slice();

        if writes.is_empty() {
            return Err(QuorumViolation::EmptyQuorumSet { is_write: true });
        }
        if reads.is_empty() {
            return Err(QuorumViolation::EmptyQuorumSet { is_write: false });
        }

        let mut i = 0usize;
        while i < writes.len() {
            let w = writes[i];
            if w.is_empty() {
                return Err(QuorumViolation::EmptyQuorum { is_write: true, index: i });
            }
            let unknown = w.difference(self.nodes);
            if !unknown.is_empty() {
                return Err(QuorumViolation::UnknownNodes { is_write: true, index: i, unknown });
            }
            i += 1;
        }

        let mut j = 0usize;
        while j < reads.len() {
            let r = reads[j];
            if r.is_empty() {
                return Err(QuorumViolation::EmptyQuorum { is_write: false, index: j });
            }
            let unknown = r.difference(self.nodes);
            if !unknown.is_empty() {
                return Err(QuorumViolation::UnknownNodes { is_write: false, index: j, unknown });
            }
            j += 1;
        }

        let mut min_ww = u32::MAX;
        let mut wi = 0usize;
        while wi < writes.len() {
            let w1 = writes[wi];
            let mut wj = wi;
            while wj < writes.len() {
                let w2 = writes[wj];
                let overlap = w1.intersect(w2).len();
                if overlap == 0 {
                    return Err(QuorumViolation::DisjointWriteWrite {
                        w1_index: wi,
                        w2_index: wj,
                        w1,
                        w2,
                    });
                }
                if overlap < min_ww {
                    min_ww = overlap;
                }
                wj += 1;
            }
            wi += 1;
        }

        let mut min_wr = u32::MAX;
        let mut wi2 = 0usize;
        while wi2 < writes.len() {
            let w = writes[wi2];
            let mut ri = 0usize;
            while ri < reads.len() {
                let r = reads[ri];
                let overlap = w.intersect(r).len();
                if overlap == 0 {
                    return Err(QuorumViolation::DisjointWriteRead {
                        w_index: wi2,
                        r_index: ri,
                        w,
                        r,
                    });
                }
                if overlap < min_wr {
                    min_wr = overlap;
                }
                ri += 1;
            }
            wi2 += 1;
        }

        Ok(QuorumProof {
            node_count: self.nodes.len(),
            read_quorums: reads.len(),
            write_quorums: writes.len(),
            min_ww_overlap: min_ww,
            min_wr_overlap: min_wr,
        })
    }

    /// Verifies Byzantine `f`-fault intersection: `|w1 ∩ w2| > f` and `|w ∩ r| > f` for every
    /// pair of quorums.
    pub fn verify_byzantine(
        &self,
        max_byzantine: u32,
    ) -> Result<ByzantineQuorumProof, ByzantineQuorumViolation> {
        let base = self
            .verify_intersection()
            .map_err(ByzantineQuorumViolation::Base)?;
        let required = max_byzantine.saturating_add(1);

        let writes = self.write_quorums.as_slice();
        let reads = self.read_quorums.as_slice();

        let mut wi = 0usize;
        while wi < writes.len() {
            let w1 = writes[wi];
            let mut wj = wi;
            while wj < writes.len() {
                let w2 = writes[wj];
                let overlap = w1.intersect(w2).len();
                if overlap <= max_byzantine {
                    return Err(ByzantineQuorumViolation::InsufficientWriteWriteOverlap {
                        w1_index: wi,
                        w2_index: wj,
                        w1,
                        w2,
                        overlap,
                        required,
                    });
                }
                wj += 1;
            }
            wi += 1;
        }

        let mut wi2 = 0usize;
        while wi2 < writes.len() {
            let w = writes[wi2];
            let mut ri = 0usize;
            while ri < reads.len() {
                let r = reads[ri];
                let overlap = w.intersect(r).len();
                if overlap <= max_byzantine {
                    return Err(ByzantineQuorumViolation::InsufficientWriteReadOverlap {
                        w_index: wi2,
                        r_index: ri,
                        w,
                        r,
                        overlap,
                        required,
                    });
                }
                ri += 1;
            }
            wi2 += 1;
        }

        Ok(ByzantineQuorumProof {
            max_byzantine,
            min_ww_overlap: base.min_ww_overlap,
            min_wr_overlap: base.min_wr_overlap,
        })
    }
}

impl<'a> DropWith<Alloc<'a>> for QuorumSystem {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let QuorumSystem { nodes: _, read_quorums, write_quorums } = self;
        let _w_guard = LinearGuard::new(write_quorums, move |v| v.drop_with(alloc));
        read_quorums.drop_with(alloc);
    }
}

#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn grid_row_mask(cols: u8, row: u8) -> NodeSet {
    let mut bits = 0u128;
    let base = row.wrapping_mul(cols);
    let mut c = 0u8;
    while c < cols {
        bits |= 1u128.wrapping_shl(u32::from(base.wrapping_add(c)));
        c = c.wrapping_add(1);
    }
    NodeSet(bits)
}

#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn grid_col_mask(rows: u8, cols: u8, col: u8) -> NodeSet {
    let mut bits = 0u128;
    let mut r = 0u8;
    while r < rows {
        bits |= 1u128.wrapping_shl(u32::from(r.wrapping_mul(cols).wrapping_add(col)));
        r = r.wrapping_add(1);
    }
    NodeSet(bits)
}

/// Generates the preflighted `k`-element subsets of `0..n` iteratively.
fn generate_k_subsets(
    n: u8,
    k: u8,
    out: &mut CompactVec<NodeSet>,
) -> Result<(), QuorumError> using alloc: Alloc<'_> {
    let k_usize = usize::from(k);
    let mut combo = [0u8; 128];
    let mut i = 0u8;
    while i < k {
        combo[usize::from(i)] = i;
        i += 1;
    }

    loop {
        let mut bits = 0u128;
        let mut j = 0usize;
        while j < k_usize {
            bits |= 1u128 << combo[j];
            j += 1;
        }
        out.try_push(NodeSet(bits))
            .map_err(|_| QuorumError::AllocFailure)?;

        // Advance lexicographically to the next `k`-combination of `0..n`.
        let mut pos = k_usize;
        let mut found = false;
        while pos > 0 {
            pos -= 1;
            let limit = usize::from(n - k) + pos;
            if usize::from(combo[pos]) < limit {
                combo[pos] += 1;
                let mut fill = pos + 1;
                while fill < k_usize {
                    combo[fill] = combo[fill - 1] + 1;
                    fill += 1;
                }
                found = true;
                break;
            }
        }
        if !found {
            break;
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// FLP Safety / Liveness Partitioning (#29)
// ---------------------------------------------------------------------------

/// Bitmask of network/timing assumptions declared by a protocol claim.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct AssumptionMask(u16);

impl AssumptionMask {
    /// No assumptions declared.
    pub const NONE: AssumptionMask = AssumptionMask(0);
    /// Pure asynchronous message-passing network (arbitrary delays, reordering, no clocks).
    pub const ASYNC_NETWORK: AssumptionMask = AssumptionMask(1 << 0);
    /// Quorum intersection property (`QuorumProof` / `ByzantineQuorumProof`).
    pub const QUORUM_INTERSECTION: AssumptionMask = AssumptionMask(1 << 1);
    /// Local wall-clock or virtual timeout trigger (forbidden for FLP-pure safety).
    pub const CLOCK_TIMEOUT: AssumptionMask = AssumptionMask(1 << 2);
    /// Known synchronous upper bound `Δ` on message delivery (forbidden for FLP-pure safety).
    pub const SYNCHRONY_DELTA: AssumptionMask = AssumptionMask(1 << 3);
    /// Partial synchrony: unknown Global Stabilization Time (`GST`) after which delay `<= Δ`.
    pub const GST_PARTIAL_SYNCHRONY: AssumptionMask = AssumptionMask(1 << 4);
    /// Randomized coin / probabilistic failure detector (FLP escape for randomized consensus).
    pub const RANDOMIZED_ORACLE: AssumptionMask = AssumptionMask(1 << 5);

    /// Union of all timing/synchrony assumptions that safety MUST NOT depend on.
    pub const TIMING_MASK: AssumptionMask = AssumptionMask(
        Self::CLOCK_TIMEOUT.0 | Self::SYNCHRONY_DELTA.0 | Self::GST_PARTIAL_SYNCHRONY.0,
    );

    /// Assumptions that legitimately circumvent FLP impossibility for liveness.
    pub const LIVENESS_ESCAPE_MASK: AssumptionMask = AssumptionMask(
        Self::SYNCHRONY_DELTA.0 | Self::GST_PARTIAL_SYNCHRONY.0 | Self::RANDOMIZED_ORACLE.0,
    );

    /// Union `self | other`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn union(self, other: AssumptionMask) -> AssumptionMask {
        AssumptionMask(self.0 | other.0)
    }

    /// Intersection `self & other`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn intersect(self, other: AssumptionMask) -> AssumptionMask {
        AssumptionMask(self.0 & other.0)
    }

    /// Whether `self` contains all bits of `other`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn contains(self, other: AssumptionMask) -> bool {
        (self.0 & other.0) == other.0
    }

    /// Whether no assumption bits are set.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Underlying bitmask value.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn bits(self) -> u16 {
        self.0
    }
}

/// Partial-synchrony Global Stabilization Time (GST) declaration: after virtual tick `gst_ticks`,
/// messages between correct nodes arrive within `max_message_delay_ticks` (`Δ >= 1`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct GstBound {
    /// Virtual tick at which the network stabilizes.
    pub gst_ticks: u64,
    /// Post-GST upper bound `Δ` on message delivery delay (must be `>= 1`).
    pub max_message_delay_ticks: u64,
}

impl GstBound {
    /// Constructs a validated [`GstBound`], returning `None` if `max_message_delay_ticks == 0`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn new(gst_ticks: u64, max_message_delay_ticks: u64) -> Option<GstBound> {
        if max_message_delay_ticks == 0 {
            return None;
        }
        Some(GstBound { gst_ticks, max_message_delay_ticks })
    }
}

/// A declared safety invariant of a distributed protocol.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SafetyClaim {
    /// Stable identifier of the safety invariant.
    pub id: u32,
    /// Assumptions relied on to preserve this safety invariant.
    pub assumptions: AssumptionMask,
}

/// A declared liveness property of a distributed protocol.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LivenessClaim {
    /// Stable identifier of the liveness property.
    pub id: u32,
    /// Assumptions relied on to achieve this liveness property.
    pub assumptions: AssumptionMask,
    /// Explicit partial-synchrony GST bound when [`AssumptionMask::GST_PARTIAL_SYNCHRONY`] is set.
    pub gst: Option<GstBound>,
}

/// Violation of the FLP safety/liveness boundary.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FlpViolation {
    /// A safety invariant depended on clocks, timeouts, or synchrony bounds.
    SafetyDependsOnTiming { claim_id: u32, timing_assumptions: AssumptionMask },
    /// A liveness claim asserted deterministic termination in pure asynchrony (impossible by FLP).
    LivenessViolatesFlp { claim_id: u32 },
    /// A liveness claim declared `GST_PARTIAL_SYNCHRONY` without supplying a [`GstBound`].
    MissingGstBound { claim_id: u32 },
    /// A liveness claim supplied a [`GstBound`] with `max_message_delay_ticks == 0`.
    InvalidGstBound { claim_id: u32 },
    /// A liveness claim supplied a [`GstBound`] without setting `GST_PARTIAL_SYNCHRONY`.
    GstBoundWithoutAssumption { claim_id: u32 },
}

/// Sealed proof that all safety claims are purely asynchronous (zero timing assumptions) and all
/// liveness claims honestly declare their FLP escape (valid GST bound, synchrony, or randomization).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FlpPartitionProof {
    safety_count: usize,
    liveness_count: usize,
    max_gst_ticks: u64,
    max_delta_ticks: u64,
}

impl FlpPartitionProof {
    /// Number of purely asynchronous safety claims verified.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn safety_count(self) -> usize {
        self.safety_count
    }

    /// Number of FLP-honest liveness claims verified.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn liveness_count(self) -> usize {
        self.liveness_count
    }

    /// Largest declared `gst_ticks` across partial-synchrony liveness claims (`0` if none).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn max_gst_ticks(self) -> u64 {
        self.max_gst_ticks
    }

    /// Largest declared post-GST delay bound `Δ` across partial-synchrony liveness claims (`0` if none).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn max_delta_ticks(self) -> u64 {
        self.max_delta_ticks
    }
}

/// Verifies the FLP safety/liveness partition across a protocol's safety and liveness claims.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn verify_flp_partition(
    safety_claims: &[SafetyClaim],
    liveness_claims: &[LivenessClaim],
) -> Result<FlpPartitionProof, FlpViolation> {
    let mut i = 0usize;
    while let Some(&claim) = safety_claims.get(i) {
        let timing = claim.assumptions.intersect(AssumptionMask::TIMING_MASK);
        if !timing.is_empty() {
            return Err(FlpViolation::SafetyDependsOnTiming {
                claim_id: claim.id,
                timing_assumptions: timing,
            });
        }
        i = i.wrapping_add(1);
    }

    let mut max_gst_ticks = 0u64;
    let mut max_delta_ticks = 0u64;
    let mut j = 0usize;
    while let Some(&claim) = liveness_claims.get(j) {
        let escapes = claim.assumptions.intersect(AssumptionMask::LIVENESS_ESCAPE_MASK);
        if escapes.is_empty() {
            return Err(FlpViolation::LivenessViolatesFlp { claim_id: claim.id });
        }
        let declares_gst = claim.assumptions.contains(AssumptionMask::GST_PARTIAL_SYNCHRONY);
        match (declares_gst, claim.gst) {
            (true, None) => return Err(FlpViolation::MissingGstBound { claim_id: claim.id }),
            (false, Some(_)) => {
                return Err(FlpViolation::GstBoundWithoutAssumption { claim_id: claim.id });
            }
            (true, Some(bound)) => {
                if bound.max_message_delay_ticks == 0 {
                    return Err(FlpViolation::InvalidGstBound { claim_id: claim.id });
                }
                if bound.gst_ticks > max_gst_ticks {
                    max_gst_ticks = bound.gst_ticks;
                }
                if bound.max_message_delay_ticks > max_delta_ticks {
                    max_delta_ticks = bound.max_message_delay_ticks;
                }
            }
            (false, None) => {}
        }
        j = j.wrapping_add(1);
    }

    Ok(FlpPartitionProof {
        safety_count: safety_claims.len(),
        liveness_count: liveness_claims.len(),
        max_gst_ticks,
        max_delta_ticks,
    })
}

/// Typed purely-asynchronous safety witness: holds a [`QuorumProof`] and exposes **no clock or
/// timeout capability**, enforcing at the type level that safety checks never consult time.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AsyncSafetyWitness {
    quorum: QuorumProof,
}

impl AsyncSafetyWitness {
    /// Constructs a safety witness from a verified [`QuorumProof`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn new(quorum: QuorumProof) -> AsyncSafetyWitness {
        AsyncSafetyWitness { quorum }
    }

    /// Underlying verified quorum intersection proof.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn quorum(self) -> QuorumProof {
        self.quorum
    }
}

/// Typed partial-synchrony liveness witness: pairs a [`QuorumProof`] with a verified
/// [`FlpPartitionProof`] and explicit [`GstBound`] so liveness oracles know exactly when
/// stabilization starts and what delivery bound `Δ` holds after GST.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PartialSyncLivenessWitness {
    quorum: QuorumProof,
    flp: FlpPartitionProof,
    gst: GstBound,
}

impl PartialSyncLivenessWitness {
    /// The witness covers the entire partition, so use its latest stabilization
    /// tick and largest post-stabilization delay. A zero maximum delay means
    /// no claim declared partial synchrony.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn new(
        quorum: QuorumProof,
        flp: FlpPartitionProof,
        gst: GstBound,
    ) -> Option<PartialSyncLivenessWitness> {
        if flp.max_delta_ticks == 0
            || gst.gst_ticks != flp.max_gst_ticks
            || gst.max_message_delay_ticks != flp.max_delta_ticks
        {
            return None;
        }
        Some(PartialSyncLivenessWitness { quorum, flp, gst })
    }

    /// Verified quorum intersection proof.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn quorum(self) -> QuorumProof {
        self.quorum
    }

    /// Verified FLP partition proof.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn flp(self) -> FlpPartitionProof {
        self.flp
    }

    /// Declared partial-synchrony GST bound.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn gst(self) -> GstBound {
        self.gst
    }

    /// Returns whether virtual tick `now_ticks` is past GST (`now_ticks >= gst_ticks`).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn stabilized_at(self, now_ticks: u64) -> bool {
        now_ticks >= self.gst.gst_ticks
    }
}

#[cfg(test)]
#[test]
fn threshold_preflights_both_tables_and_witness_uses_verified_bounds() {
    use blaze_own::{Erased, testing::{FailAt, TestHeap}};

    let heap = FailAt::at(TestHeap, 0);
    let erased = Erased::new(&heap);
    let alloc = erased.handle();
    with alloc = alloc {
        // A large but representable read side must not be materialized before
        // discovering that the write side cannot fit.
        match QuorumSystem::read_write_threshold(128, 5, 64, usize::MAX) {
            Err(err) => assert!(err == QuorumError::QuorumLimitExceeded { limit: usize::MAX }),
            Ok(system) => {
                system.drop_with(alloc);
                panic!("oversized write quorum table accepted");
            }
        }
        assert_eq!(heap.seen(), 0);
        heap.fail_at(usize::MAX);
        let system = QuorumSystem::read_write_threshold(128, 128, 128, 1)
            .unwrap_or_else(|_| panic!("one full quorum fits"));
        let system = LinearGuard::new(system, move |v| v.drop_with(alloc));
        let quorum = system.verify_intersection().unwrap_or_else(|_| panic!("full overlap"));
        let gst = GstBound { gst_ticks: 100, max_message_delay_ticks: 10 };
        let claim = LivenessClaim {
            id: 1,
            assumptions: AssumptionMask::GST_PARTIAL_SYNCHRONY,
            gst: Some(gst),
        };
        let proof = verify_flp_partition(&[], &[claim]).unwrap_or_else(|_| panic!("valid GST"));
        let empty = verify_flp_partition(&[], &[]).unwrap_or_else(|_| panic!("empty partition"));
        assert!(PartialSyncLivenessWitness::new(quorum, empty, gst).is_none());
        assert!(PartialSyncLivenessWitness::new(quorum, proof, gst).is_some());
        let early = GstBound { gst_ticks: 0, ..gst };
        let short = GstBound { max_message_delay_ticks: 1, ..gst };
        assert!(PartialSyncLivenessWitness::new(quorum, proof, early).is_none());
        assert!(PartialSyncLivenessWitness::new(quorum, proof, short).is_none());
    }
}
