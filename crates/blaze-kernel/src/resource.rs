//! Non-Monotonic Linear Resource & Frame (`P * Q`) Solver (`ResourceSolver`).
//!
//! Monotonic Horn clauses alone cannot directly model non-monotonic resource consumption,
//! loan acquisition/release, lexical arena teardown, or separating-conjunction frame splitting
//! (`whole -> left * right`) without awkward state-passing blowup.
//!
//! `ResourceSolver` maintains exact live resource & loan state as operations execute, rejects
//! violations immediately with structured diagnostics, and emits a compact, checkable
//! [`ResourceProof`] verified in `O(|ops|)` by [`ProofKernel::verify_resource`].
//! Implements [`ProofProducer`] so it plugs cleanly into the universal narrow waist.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith, FixedVec, cap::CompactVec};
use blaze_qtt::Qty;

use crate::kernel::{
    AccessMode, BoundaryContract, DisjointClass, KernelProof, LoanId, MAX_TRACKED_LOANS,
    MAX_TRACKED_RESOURCES, ProofProducer, ResourceId, ResourceOp, ResourceProof, ResourceSlot,
    ScopeId, compute_resource_proof_digest, conflicting_slot, spans_overlap,
};

/// Typed diagnostic emitted by [`ResourceSolver`] on linear / aliasing / frame / scope violations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceError {
    AllocFailed,
    CapacityExceeded,
    DuplicateResource(ResourceId),
    UnknownResource(ResourceId),
    AlreadyConsumed(ResourceId),
    AliasConflict { res: ResourceId },
    MutableBorrowOfShared(ResourceId),
    DuplicateLoan(LoanId),
    UnknownLoan(LoanId),
    InvalidRange { lo: i128, hi: i128 },
    OverlappingFrame { res: ResourceId, other: ResourceId },
    InvalidFrameSplit { whole: ResourceId, split_at: i128 },
    InvalidFrameJoin { left: ResourceId, right: ResourceId },
    LoanEscapesScope { loan: LoanId, scope: ScopeId },
    ScopeAlreadyClosed(ScopeId),
    LinearResourceLeaked { res: ResourceId, scope: ScopeId },
    UnclosedLoan(LoanId),
    BoundaryMismatch(ResourceId),
}

impl From<AllocFailure> for ResourceError {
    #[inline]
    fn from(_: AllocFailure) -> Self {
        Self::AllocFailed
    }
}

#[derive(Clone, Copy, Debug)]
struct TrackedResource {
    id: ResourceId,
    mode: AccessMode,
    qty: Qty,
    scope: ScopeId,
    group: DisjointClass,
    byte_lo: i128,
    byte_hi: i128,
    live: bool,
    consumed: bool,
    active_shared: u32,
    active_mut: bool,
}

#[derive(Clone, Copy, Debug)]
struct TrackedLoan {
    loan: LoanId,
    src_idx: usize,
    scope: ScopeId,
    is_mut: bool,
    active: bool,
}

/// Query passed to [`ResourceSolver`]'s [`ProofProducer`] implementation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceQuery {
    /// Expected exported boundary contract; any live `Qty::One` resource not in `boundary`
    /// causes sealing to fail with [`ResourceError::LinearResourceLeaked`].
    pub boundary: BoundaryContract,
}

/// Untrusted non-monotonic linear resource & `P * Q` frame solver with zero stored allocators.
#[blaze::linear]
pub struct ResourceSolver {
    resources: FixedVec<TrackedResource, MAX_TRACKED_RESOURCES>,
    loans: FixedVec<TrackedLoan, MAX_TRACKED_LOANS>,
    closed_scopes: FixedVec<ScopeId, MAX_TRACKED_RESOURCES>,
    trace: CompactVec<ResourceOp>,
}

impl ResourceSolver {
    /// Creates an empty solver with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            resources: FixedVec::new(),
            loans: FixedVec::new(),
            closed_scopes: FixedVec::new(),
            trace: CompactVec::new(),
        }
    }

    /// Number of recorded transition operations so far.
    #[inline]
    #[must_use]
    pub fn op_count(&self) -> usize {
        self.trace.len()
    }

    /// Allocates a new resource in `scope` covering `[byte_lo, byte_hi)`.
    pub fn alloc_resource(
        &mut self,
        res: ResourceId,
        mode: AccessMode,
        qty: Qty,
        scope: ScopeId,
        disjoint_group: DisjointClass,
        byte_lo: i128,
        byte_hi: i128,
    ) -> Result<(), ResourceError> using alloc: Alloc<'_> {
        if byte_lo > byte_hi {
            return Err(ResourceError::InvalidRange { lo: byte_lo, hi: byte_hi });
        }
        if self.closed_scopes.as_slice().contains(&scope) {
            return Err(ResourceError::ScopeAlreadyClosed(scope));
        }
        if self.resources.len() >= MAX_TRACKED_RESOURCES {
            return Err(ResourceError::CapacityExceeded);
        }
        for existing in self.resources.as_slice() {
            if existing.live {
                if existing.id == res {
                    return Err(ResourceError::DuplicateResource(res));
                }
                if spans_overlap(byte_lo, byte_hi, existing.byte_lo, existing.byte_hi)
                    && (mode.is_exclusive() || existing.mode.is_exclusive()
                        || existing.group != disjoint_group)
                {
                    return Err(ResourceError::OverlappingFrame { res, other: existing.id });
                }
            }
        }
        self.trace
            .try_push(
                ResourceOp::Alloc { res, mode, qty, scope, disjoint_group, byte_lo, byte_hi },
            )
            .map_err(|_| ResourceError::AllocFailed)?;
        self.resources.push(TrackedResource {
            id: res,
            mode,
            qty,
            scope,
            group: disjoint_group,
            byte_lo,
            byte_hi,
            live: true,
            consumed: false,
            active_shared: 0,
            active_mut: false,
        }).map_err(|_| ResourceError::CapacityExceeded)?;
        Ok(())
    }

    /// Acquires a shared read borrow (`&src`).
    pub fn borrow_shared(
        &mut self,
        src: ResourceId,
        loan: LoanId,
        scope: ScopeId,
    ) -> Result<(), ResourceError> using alloc: Alloc<'_> {
        if self.closed_scopes.as_slice().contains(&scope) {
            return Err(ResourceError::ScopeAlreadyClosed(scope));
        }
        if self.loans.len() >= MAX_TRACKED_LOANS {
            return Err(ResourceError::CapacityExceeded);
        }
        let idx = self.find_live_res(src).ok_or(ResourceError::UnknownResource(src))?;
        let duplicate = self.find_active_loan(loan).is_some();
        let r = self.resources.as_mut_slice().get_mut(idx).ok_or(ResourceError::UnknownResource(src))?;
        if r.consumed {
            return Err(ResourceError::AlreadyConsumed(src));
        }
        // Erased witnesses have no runtime storage to lend.
        if r.qty == Qty::Zero {
            return Err(ResourceError::UnknownResource(src));
        }
        if r.active_mut {
            return Err(ResourceError::AliasConflict { res: src });
        }
        if duplicate {
            return Err(ResourceError::DuplicateLoan(loan));
        }
        let shared = r.active_shared.checked_add(1).ok_or(ResourceError::CapacityExceeded)?;
        self.trace
            .try_push(ResourceOp::BorrowShared { src, loan, scope })
            .map_err(|_| ResourceError::AllocFailed)?;
        self.loans
            .push(TrackedLoan { loan, src_idx: idx, scope, is_mut: false, active: true })
            .map_err(|_| ResourceError::CapacityExceeded)?;
        r.active_shared = shared;
        Ok(())
    }

    /// Acquires an exclusive mutable borrow (`&mut src`).
    pub fn borrow_mut(
        &mut self,
        src: ResourceId,
        loan: LoanId,
        scope: ScopeId,
    ) -> Result<(), ResourceError> using alloc: Alloc<'_> {
        if self.closed_scopes.as_slice().contains(&scope) {
            return Err(ResourceError::ScopeAlreadyClosed(scope));
        }
        if self.loans.len() >= MAX_TRACKED_LOANS {
            return Err(ResourceError::CapacityExceeded);
        }
        let idx = self.find_live_res(src).ok_or(ResourceError::UnknownResource(src))?;
        let duplicate = self.find_active_loan(loan).is_some();
        let r = self.resources.as_mut_slice().get_mut(idx).ok_or(ResourceError::UnknownResource(src))?;
        if r.consumed {
            return Err(ResourceError::AlreadyConsumed(src));
        }
        if r.qty == Qty::Zero {
            return Err(ResourceError::UnknownResource(src));
        }
        if !r.mode.is_exclusive() {
            return Err(ResourceError::MutableBorrowOfShared(src));
        }
        if r.active_mut || r.active_shared > 0 {
            return Err(ResourceError::AliasConflict { res: src });
        }
        if duplicate {
            return Err(ResourceError::DuplicateLoan(loan));
        }
        self.trace
            .try_push(ResourceOp::BorrowMut { src, loan, scope })
            .map_err(|_| ResourceError::AllocFailed)?;
        self.loans
            .push(TrackedLoan { loan, src_idx: idx, scope, is_mut: true, active: true })
            .map_err(|_| ResourceError::CapacityExceeded)?;
        r.active_mut = true;
        Ok(())
    }

    /// Non-monotonically releases an active borrow loan, restoring access to its source.
    pub fn release_loan(
        &mut self,
        loan: LoanId,
    ) -> Result<(), ResourceError> using alloc: Alloc<'_> {
        let l_idx = self.find_active_loan(loan).ok_or(ResourceError::UnknownLoan(loan))?;
        let entry = self.loans.as_mut_slice().get_mut(l_idx).ok_or(ResourceError::UnknownLoan(loan))?;
        let slot = self.resources.as_mut_slice().get_mut(entry.src_idx)
            .ok_or(ResourceError::UnknownLoan(loan))?;
        let shared = if entry.is_mut {
            slot.active_shared
        } else {
            slot.active_shared.checked_sub(1).ok_or(ResourceError::UnknownLoan(loan))?
        };
        self.trace
            .try_push(ResourceOp::ReleaseLoan { loan })
            .map_err(|_| ResourceError::AllocFailed)?;
        entry.active = false;
        if entry.is_mut {
            slot.active_mut = false;
        } else {
            slot.active_shared = shared;
        }
        Ok(())
    }

    /// Separating-conjunction frame split (`whole -> left * right` at `split_at`): linearly
    /// consumes `whole` and produces two disjoint sub-frames `[byte_lo, split_at)` and
    /// `[split_at, byte_hi)`.
    pub fn split_frame(
        &mut self,
        whole: ResourceId,
        left: ResourceId,
        right: ResourceId,
        left_group: DisjointClass,
        right_group: DisjointClass,
        split_at: i128,
    ) -> Result<(), ResourceError> using alloc: Alloc<'_> {
        if left == right || left_group == right_group {
            return Err(ResourceError::InvalidFrameSplit { whole, split_at });
        }
        let w_idx = self.find_live_res(whole).ok_or(ResourceError::UnknownResource(whole))?;
        let w = *self.resources.as_slice().get(w_idx).ok_or(ResourceError::UnknownResource(whole))?;
        if w.consumed {
            return Err(ResourceError::AlreadyConsumed(whole));
        }
        if !w.mode.is_exclusive() {
            return Err(ResourceError::MutableBorrowOfShared(whole));
        }
        if w.active_mut || w.active_shared > 0 {
            return Err(ResourceError::AliasConflict { res: whole });
        }
        if split_at < w.byte_lo || split_at > w.byte_hi {
            return Err(ResourceError::InvalidFrameSplit { whole, split_at });
        }
        if self.find_live_res(left).is_some() {
            return Err(ResourceError::DuplicateResource(left));
        }
        if self.find_live_res(right).is_some() {
            return Err(ResourceError::DuplicateResource(right));
        }
        if self.resources.len() > MAX_TRACKED_RESOURCES - 2 {
            return Err(ResourceError::CapacityExceeded);
        }

        let source = self.resources.as_mut_slice().get_mut(w_idx)
            .ok_or(ResourceError::UnknownResource(whole))?;
        self.trace
            .try_push(ResourceOp::SplitFrame {
                whole, left, right, left_group, right_group, split_at,
            })
            .map_err(|_| ResourceError::AllocFailed)?;
        source.live = false;
        source.consumed = true;
        self.resources.push(TrackedResource {
            id: left,
            mode: w.mode,
            qty: w.qty,
            scope: w.scope,
            group: left_group,
            byte_lo: w.byte_lo,
            byte_hi: split_at,
            live: true,
            consumed: false,
            active_shared: 0,
            active_mut: false,
        }).map_err(|_| ResourceError::CapacityExceeded)?;
        self.resources.push(TrackedResource {
            id: right,
            mode: w.mode,
            qty: w.qty,
            scope: w.scope,
            group: right_group,
            byte_lo: split_at,
            byte_hi: w.byte_hi,
            live: true,
            consumed: false,
            active_shared: 0,
            active_mut: false,
        }).map_err(|_| ResourceError::CapacityExceeded)?;

        Ok(())
    }

    /// Recombines two contiguous disjoint frames `left * right` back into `whole`.
    pub fn join_frame(
        &mut self,
        left: ResourceId,
        right: ResourceId,
        whole: ResourceId,
        whole_group: DisjointClass,
    ) -> Result<(), ResourceError> using alloc: Alloc<'_> {
        if left == right {
            return Err(ResourceError::InvalidFrameJoin { left, right });
        }
        let l_idx = self.find_live_res(left).ok_or(ResourceError::UnknownResource(left))?;
        let r_idx = self.find_live_res(right).ok_or(ResourceError::UnknownResource(right))?;
        let l = *self.resources.as_slice().get(l_idx).ok_or(ResourceError::UnknownResource(left))?;
        let r = *self.resources.as_slice().get(r_idx).ok_or(ResourceError::UnknownResource(right))?;
        if l.consumed
            || r.consumed
            || l.active_mut
            || r.active_mut
            || l.active_shared > 0
            || r.active_shared > 0
            || l.mode != r.mode
            || l.qty != r.qty
            || l.byte_hi != r.byte_lo
            || l.scope != r.scope
            || l.group == r.group
            || self.find_live_res(whole).is_some()
        {
            return Err(ResourceError::InvalidFrameJoin { left, right });
        }
        if self.resources.len() >= MAX_TRACKED_RESOURCES {
            return Err(ResourceError::CapacityExceeded);
        }
        // A shared frame may still have aliases outside the join. Relabeling
        // their bytes with a distinct class would assert false disjointness.
        for other in self.resources.as_slice() {
            if other.live && other.id != left && other.id != right
                && other.group != whole_group
                && spans_overlap(l.byte_lo, r.byte_hi, other.byte_lo, other.byte_hi)
            {
                return Err(ResourceError::OverlappingFrame { res: whole, other: other.id });
            }
        }
        let invalid = ResourceError::InvalidFrameJoin { left, right };
        let (second, before) = self.resources.as_mut_slice()
            .get_mut(..=l_idx.max(r_idx)).ok_or(invalid)?
            .split_last_mut().ok_or(invalid)?;
        let first = before.get_mut(l_idx.min(r_idx)).ok_or(invalid)?;
        self.trace
            .try_push(ResourceOp::JoinFrame { left, right, whole, whole_group })
            .map_err(|_| ResourceError::AllocFailed)?;
        first.live = false;
        first.consumed = true;
        second.live = false;
        second.consumed = true;
        self.resources.push(TrackedResource {
            id: whole,
            mode: l.mode,
            qty: l.qty,
            scope: l.scope,
            group: whole_group,
            byte_lo: l.byte_lo,
            byte_hi: r.byte_hi,
            live: true,
            consumed: false,
            active_shared: 0,
            active_mut: false,
        }).map_err(|_| ResourceError::CapacityExceeded)?;
        Ok(())
    }

    /// Linearly consumes `res` once (refuses double-consume or consume-while-borrowed).
    pub fn consume(&mut self, res: ResourceId) -> Result<(), ResourceError> using alloc: Alloc<'_> {
        let idx = self.find_live_res(res).ok_or(ResourceError::UnknownResource(res))?;
        let r = self.resources.as_mut_slice().get_mut(idx).ok_or(ResourceError::UnknownResource(res))?;
        if r.consumed {
            return Err(ResourceError::AlreadyConsumed(res));
        }
        if r.active_mut || r.active_shared > 0 {
            return Err(ResourceError::AliasConflict { res });
        }
        self.trace
            .try_push(ResourceOp::Consume { res })
            .map_err(|_| ResourceError::AllocFailed)?;
        r.live = false;
        r.consumed = true;
        Ok(())
    }

    /// Ends lexical region `scope`, rejecting any escaping loan or unconsumed `Qty::One` local.
    pub fn end_scope(
        &mut self,
        scope: ScopeId,
    ) -> Result<(), ResourceError> using alloc: Alloc<'_> {
        for loan in self.loans.as_slice() {
            if loan.active {
                let src = self.resources.as_slice().get(loan.src_idx)
                    .ok_or(ResourceError::UnknownLoan(loan.loan))?;
                if loan.scope == scope || src.scope == scope {
                    return Err(ResourceError::LoanEscapesScope { loan: loan.loan, scope });
                }
            }
        }
        // Validate all resources in `scope` BEFORE mutating any state.
        for r in self.resources.as_slice() {
            if r.live && r.scope == scope && r.qty == Qty::One && !r.consumed {
                return Err(ResourceError::LinearResourceLeaked { res: r.id, scope });
            }
        }
        if !self.closed_scopes.as_slice().contains(&scope)
            && self.closed_scopes.len() >= MAX_TRACKED_RESOURCES
        {
            return Err(ResourceError::CapacityExceeded);
        }
        self.trace
            .try_push(ResourceOp::EndScope { scope })
            .map_err(|_| ResourceError::AllocFailed)?;
        for r in self.resources.as_mut_slice() {
            if r.live && r.scope == scope {
                r.live = false;
            }
        }
        if !self.closed_scopes.as_slice().contains(&scope) {
            self.closed_scopes.push(scope).map_err(|_| ResourceError::CapacityExceeded)?;
        }
        Ok(())
    }

    /// Builds a [`BoundaryContract`] containing all currently live resources.
    pub fn current_boundary(&self) -> Result<BoundaryContract, ResourceError> {
        let mut contract = BoundaryContract::new();
        for r in self.resources.as_slice() {
            if r.live {
                contract
                    .slots
                    .push(ResourceSlot {
                        res: r.id,
                        mode: r.mode,
                        qty: r.qty,
                        scope: r.scope,
                        disjoint_group: r.group,
                    })
                    .map_err(|_| ResourceError::CapacityExceeded)?;
            }
        }
        if let Some(id) = conflicting_slot(&contract) {
            return Err(ResourceError::BoundaryMismatch(id));
        }
        Ok(contract)
    }

    /// Emits a self-contained [`ResourceProof`] checked by [`ProofKernel::verify_resource`].
    pub fn emit_proof(
        &self,
        boundary: &BoundaryContract,
    ) -> Result<ResourceProof, ResourceError> using alloc: Alloc<'_> {
        for loan in self.loans.as_slice() {
            if loan.active {
                return Err(ResourceError::UnclosedLoan(loan.loan));
            }
        }
        if let Some(id) = conflicting_slot(boundary) {
            return Err(ResourceError::BoundaryMismatch(id));
        }
        for slot in boundary.slots.as_slice() {
            let r = self.find_live_res(slot.res)
                .and_then(|idx| self.resources.as_slice().get(idx))
                .ok_or(ResourceError::BoundaryMismatch(slot.res))?;
            if r.mode != slot.mode || r.qty != slot.qty || r.scope != slot.scope
                || r.group != slot.disjoint_group
            {
                return Err(ResourceError::BoundaryMismatch(slot.res));
            }
        }
        for r in self.resources.as_slice() {
            if r.live && r.qty == Qty::One && !r.consumed {
                let exported = boundary.slots.as_slice().iter().any(|s| s.res == r.id);
                if !exported {
                    return Err(ResourceError::LinearResourceLeaked { res: r.id, scope: r.scope });
                }
            }
        }

        let ops = CompactVec::try_from_slice(self.trace.as_slice())?;
        let digest = compute_resource_proof_digest(ops.as_slice());
        Ok(ResourceProof { ops, digest })
    }

    fn find_live_res(&self, id: ResourceId) -> Option<usize> {
        self.resources.as_slice().iter().position(|r| r.live && r.id == id)
    }

    fn find_active_loan(&self, loan: LoanId) -> Option<usize> {
        self.loans.as_slice().iter().position(|l| l.active && l.loan == loan)
    }

    /// Frees the trace buffer back to `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.trace.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ResourceSolver {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

impl ProofProducer for ResourceSolver {
    type Query = ResourceQuery;
    type Error = ResourceError;

    fn produce(
        &mut self,
        query: &Self::Query,
    ) -> Result<KernelProof, Self::Error> using alloc: Alloc<'_> {
        let proof = self.emit_proof(&query.boundary)?;
        Ok(KernelProof::Resource(proof))
    }
}
