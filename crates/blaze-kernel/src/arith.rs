//! Interval & Difference-Logic Arithmetic Oracle (`ArithOracle`).
//!
//! Discharges bounds (`0 <= i < len`), non-overlapping byte-slice intervals
//! (`[a_base, a_base + a_len) ∩ [b_base, b_base + b_len) = ∅`), slice-split partitions, and
//! transitive difference constraints (`x - y <= c`) that pure Datalog cannot express.
//!
//! Pure `#![blaze::sans_io]`, exact checked `i128` arithmetic (zero overflow, zero heap
//! allocation), emitting [`ArithProof`] witnesses via [`ProofProducer`]. Nonempty difference
//! chains require [`crate::ProofKernel::verify_arith_with_edges`] with independently trusted
//! constraints. [`crate::ProofKernel::verify_arith`] assumes no external edges.

#![blaze::sans_io]

use blaze_own::{Alloc, FixedVec};

use crate::kernel::{
    ArithClaim, ArithProof, DiffEdgeWitness, KernelProof, MAX_DIFF_CHAIN, ProofProducer,
    compute_arith_proof_digest, spans_overlap,
};

/// Maximum variables tracked in one [`ArithOracle`].
pub const MAX_ARITH_VARS: usize = 32;
/// Maximum difference constraints `x - y <= c` tracked in one [`ArithOracle`].
pub const MAX_ARITH_EDGES: usize = 64;

/// Closed exact `i128` interval `[lo, hi]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lo: i128,
    pub hi: i128,
}

impl Interval {
    /// Creates a closed interval `[lo, hi]`, returning `None` if `lo > hi`.
    #[inline]
    #[must_use]
    pub const fn new(lo: i128, hi: i128) -> Option<Self> {
        if lo <= hi { Some(Self { lo, hi }) } else { None }
    }

    /// Singleton constant interval `[v, v]`.
    #[inline]
    #[must_use]
    pub const fn const_val(v: i128) -> Self {
        Self { lo: v, hi: v }
    }

    /// Checked interval addition `[a.lo + b.lo, a.hi + b.hi]`.
    #[inline]
    #[must_use]
    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        Some(Self { lo: self.lo.checked_add(rhs.lo)?, hi: self.hi.checked_add(rhs.hi)? })
    }

    /// Checked interval subtraction `[a.lo - b.hi, a.hi - b.lo]`.
    #[inline]
    #[must_use]
    pub fn checked_sub(self, rhs: Self) -> Option<Self> {
        Some(Self { lo: self.lo.checked_sub(rhs.hi)?, hi: self.hi.checked_sub(rhs.lo)? })
    }

    /// Interval intersection; `None` if empty.
    #[inline]
    #[must_use]
    pub fn intersect(self, rhs: Self) -> Option<Self> {
        let lo = if self.lo >= rhs.lo { self.lo } else { rhs.lo };
        let hi = if self.hi <= rhs.hi { self.hi } else { rhs.hi };
        Self::new(lo, hi)
    }
}

/// Errors emitted by [`ArithOracle`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArithError {
    CapacityExceeded,
    EdgeLimit { capacity: usize },
    InvalidInterval,
    UnknownVar(u16),
    ArithmeticOverflow,
    NotProvable,
    NegativeCycle,
}

impl From<blaze_own::Full<DiffEdgeWitness>> for ArithError {
    fn from(full: blaze_own::Full<DiffEdgeWitness>) -> Self {
        Self::EdgeLimit { capacity: full.cap }
    }
}

/// Query passed to [`ArithOracle`]'s [`ProofProducer`] implementation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArithQuery {
    /// Prove `0 <= var(idx) < var(len)` from recorded variable intervals.
    InBounds { idx_var: u16, len_var: u16 },
    /// Prove half-open byte slices `[a_base, a_base + a_len)` and `[b_base, b_base + b_len)` do
    /// not overlap.
    DisjointSlices {
        a_base_var: u16,
        a_len_var: u16,
        b_base_var: u16,
        b_len_var: u16,
    },
    /// Prove concrete slice partition `[base, base + len)` split at `mid`.
    SlicePartition { base: i128, len: i128, mid: i128 },
    /// Prove `start_var - end_var <= required_max` via shortest-path difference chain.
    DifferenceBound { start_var: u16, end_var: u16, required_max: i128 },
}

/// Zero-allocation interval & difference-logic oracle (`#![blaze::sans_io]`).
#[derive(Clone, Debug)]
pub struct ArithOracle {
    bounds: [Option<Interval>; MAX_ARITH_VARS],
    edges: FixedVec<DiffEdgeWitness, MAX_ARITH_EDGES>,
}

impl ArithOracle {
    /// Creates an empty oracle with no assumed bounds or constraints.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { bounds: [None; MAX_ARITH_VARS], edges: FixedVec::new() }
    }

    /// Constrains `var` to lie within `interval` (intersecting with any existing bound).
    pub fn set_bound(&mut self, var: u16, interval: Interval) -> Result<(), ArithError> {
        if interval.lo > interval.hi {
            return Err(ArithError::InvalidInterval);
        }
        let idx = usize::from(var);
        let Some(slot) = self.bounds.get_mut(idx) else {
            return Err(ArithError::CapacityExceeded);
        };
        match *slot {
            None => *slot = Some(interval),
            Some(prev) => {
                let narrowed = prev.intersect(interval).ok_or(ArithError::InvalidInterval)?;
                *slot = Some(narrowed);
            }
        }
        Ok(())
    }

    /// Returns all trusted difference-logic edges registered in this oracle.
    #[inline]
    #[must_use]
    pub fn edges(&self) -> &[DiffEdgeWitness] {
        self.edges.as_slice()
    }

    /// Adds a difference constraint `from_var - to_var <= weight`.
    pub fn add_diff(&mut self, from_var: u16, to_var: u16, weight: i128) -> Result<(), ArithError> {
        if usize::from(from_var) >= MAX_ARITH_VARS || usize::from(to_var) >= MAX_ARITH_VARS {
            return Err(ArithError::CapacityExceeded);
        }
        self.edges
            .push(DiffEdgeWitness { from_var, to_var, weight })
            .map_err(ArithError::from)
    }

    /// Proves `0 <= idx_var < len_var` and emits a checkable [`ArithProof`].
    pub fn prove_in_bounds(&self, idx_var: u16, len_var: u16) -> Result<ArithProof, ArithError> {
        let idx_iv = self.get_bound(idx_var)?;
        let len_iv = self.get_bound(len_var)?;
        if idx_iv.lo < 0 || idx_iv.hi >= len_iv.lo {
            return Err(ArithError::NotProvable);
        }
        let claim = ArithClaim::InBounds {
            idx_lo: idx_iv.lo,
            idx_hi: idx_iv.hi,
            len_lo: len_iv.lo,
            len_hi: len_iv.hi,
        };
        let chain = FixedVec::new();
        let digest = compute_arith_proof_digest(claim, chain.as_slice());
        Ok(ArithProof { claim, diff_chain: chain, digest })
    }

    /// Proves `[a_base, a_base + a_len)` and `[b_base, b_base + b_len)` are disjoint for ALL
    /// values in their intervals, emitting a checkable [`ArithProof`].
    pub fn prove_disjoint_slices(
        &self,
        a_base_var: u16,
        a_len_var: u16,
        b_base_var: u16,
        b_len_var: u16,
    ) -> Result<ArithProof, ArithError> {
        let a_base = self.get_bound(a_base_var)?;
        let a_len = self.get_bound(a_len_var)?;
        let b_base = self.get_bound(b_base_var)?;
        let b_len = self.get_bound(b_len_var)?;
        if a_len.lo < 0 || b_len.lo < 0 {
            return Err(ArithError::InvalidInterval);
        }
        let a_end = a_base.checked_add(a_len).ok_or(ArithError::ArithmeticOverflow)?;
        let b_end = b_base.checked_add(b_len).ok_or(ArithError::ArithmeticOverflow)?;

        // Over-approximated half-open envelopes `[a_base.lo, a_end.hi)` and `[b_base.lo, b_end.hi)`.
        let a_lo = a_base.lo;
        let a_hi = a_end.hi;
        let b_lo = b_base.lo;
        let b_hi = b_end.hi;
        if spans_overlap(a_lo, a_hi, b_lo, b_hi) {
            return Err(ArithError::NotProvable);
        }
        let claim = ArithClaim::DisjointByteRanges { a_lo, a_hi, b_lo, b_hi };
        let chain = FixedVec::new();
        let digest = compute_arith_proof_digest(claim, chain.as_slice());
        Ok(ArithProof { claim, diff_chain: chain, digest })
    }

    /// Proves `[base, base + len)` partitions cleanly at `mid` with zero overflow.
    pub fn prove_slice_partition(
        base: i128,
        len: i128,
        mid: i128,
    ) -> Result<ArithProof, ArithError> {
        if len < 0 || mid < 0 || mid > len {
            return Err(ArithError::NotProvable);
        }
        let _ = base.checked_add(mid).ok_or(ArithError::ArithmeticOverflow)?;
        let _ = base.checked_add(len).ok_or(ArithError::ArithmeticOverflow)?;
        let claim = ArithClaim::SlicePartition { base, len, mid };
        let chain = FixedVec::new();
        let digest = compute_arith_proof_digest(claim, chain.as_slice());
        Ok(ArithProof { claim, diff_chain: chain, digest })
    }

    /// Runs bounded Bellman-Ford over recorded difference edges to prove
    /// `start_var - end_var <= required_max` and reconstruct the minimal telescoping edge chain.
    pub fn prove_difference_bound(
        &self,
        start_var: u16,
        end_var: u16,
        required_max: i128,
    ) -> Result<ArithProof, ArithError> {
        let start = usize::from(start_var);
        let end = usize::from(end_var);
        if start >= MAX_ARITH_VARS || end >= MAX_ARITH_VARS {
            return Err(ArithError::CapacityExceeded);
        }
        if start == end {
            if 0 > required_max {
                return Err(ArithError::NotProvable);
            }
            let claim = ArithClaim::DifferenceBound { start_var, end_var, required_max };
            let chain = FixedVec::new();
            let digest = compute_arith_proof_digest(claim, chain.as_slice());
            return Ok(ArithProof { claim, diff_chain: chain, digest });
        }

        let mut dist = [None::<i128>; MAX_ARITH_VARS];
        let mut pred_edge = [None::<usize>; MAX_ARITH_VARS];
        *dist.get_mut(start).ok_or(ArithError::CapacityExceeded)? = Some(0);

        let edges = self.edges.as_slice();
        for round in 1..=MAX_ARITH_VARS {
            let mut changed = false;
            for (e_idx, edge) in edges.iter().enumerate() {
                let u = usize::from(edge.from_var);
                let v = usize::from(edge.to_var);
                if let Some(du) = *dist.get(u).ok_or(ArithError::CapacityExceeded)? {
                    let cand = du.checked_add(edge.weight).ok_or(ArithError::ArithmeticOverflow)?;
                    let target = dist.get_mut(v).ok_or(ArithError::CapacityExceeded)?;
                    let better = match *target {
                        None => true,
                        Some(dv) => cand < dv,
                    };
                    if better {
                        if round == MAX_ARITH_VARS {
                            return Err(ArithError::NegativeCycle);
                        }
                        *target = Some(cand);
                        *pred_edge.get_mut(v).ok_or(ArithError::CapacityExceeded)? = Some(e_idx);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let best = dist.get(end).copied().flatten().ok_or(ArithError::NotProvable)?;
        if best > required_max {
            return Err(ArithError::NotProvable);
        }

        // Reconstruct path in reverse, then flip into forward `start -> ... -> end` order.
        let mut rev = FixedVec::<DiffEdgeWitness, MAX_DIFF_CHAIN>::new();
        let mut cur = end;
        while cur != start {
            let e_idx = pred_edge.get(cur).copied().flatten().ok_or(ArithError::NotProvable)?;
            let edge = *edges.get(e_idx).ok_or(ArithError::NotProvable)?;
            rev.push(edge)?;
            cur = usize::from(edge.from_var);
        }
        let mut chain = FixedVec::<DiffEdgeWitness, MAX_DIFF_CHAIN>::new();
        for &edge in rev.as_slice().iter().rev() {
            chain.push(edge)?;
        }

        let claim = ArithClaim::DifferenceBound { start_var, end_var, required_max };
        let digest = compute_arith_proof_digest(claim, chain.as_slice());
        Ok(ArithProof { claim, diff_chain: chain, digest })
    }

    fn get_bound(&self, var: u16) -> Result<Interval, ArithError> {
        let idx = usize::from(var);
        self.bounds
            .get(idx)
            .and_then(|b| *b)
            .ok_or(ArithError::UnknownVar(var))
    }
}

impl ProofProducer for ArithOracle {
    type Query = ArithQuery;
    type Error = ArithError;

    fn produce(
        &mut self,
        query: &Self::Query,
    ) -> Result<KernelProof, Self::Error> using alloc: Alloc<'_> {
        let proof = match *query {
            ArithQuery::InBounds { idx_var, len_var } => self.prove_in_bounds(idx_var, len_var)?,
            ArithQuery::DisjointSlices { a_base_var, a_len_var, b_base_var, b_len_var } => {
                self.prove_disjoint_slices(a_base_var, a_len_var, b_base_var, b_len_var)?
            }
            ArithQuery::SlicePartition { base, len, mid } => {
                Self::prove_slice_partition(base, len, mid)?
            }
            ArithQuery::DifferenceBound { start_var, end_var, required_max } => {
                self.prove_difference_bound(start_var, end_var, required_max)?
            }
        };
        Ok(KernelProof::Arithmetic(proof))
    }
}
