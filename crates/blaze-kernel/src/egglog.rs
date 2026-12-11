//! Egglog Core: E-Graph (Union-Find + Hashcons + Congruence Closure + Explanation) fused with
//! a Seminaive Horn-Clause Engine using `O(|delta|)` Indexed Hash Joins.
//!
//! Solves the classic Chalk & Polonius limitations of plain monotonic Datalog:
//! - Associated-type normalization & congruence closure (`<T as Iter>::Item = u32` automatically
//!   implies `Vec<<T as Iter>::Item> == Vec<u32>`) in near-`O(n α(n))`.
//! - Every derived equality exports a checkable [`EqualityProof`] (`Refl`/`Sym`/`Trans`/`Cong`/`Axiom`).
//! - Every derived relational fact exports a topologically ordered [`ProofTree`].
//! - Completely untrusted: every emitted certificate is checked in linear time by [`ProofKernel`].

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_hash::{FixedState, UnmanagedMap};
use blaze_own::{AllocFailure, BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

use crate::graph::DefHash;
use crate::kernel::{
    ArgPattern, Atom, DeclaredEqAxiom, EClassId, EqStep, EqTermNode, EqualityProof, Fact,
    HornClause, KernelProof, MAX_ARITY, MAX_BODY_ATOMS, MAX_ENODE_ARITY, MAX_NEQ_CONSTRAINTS,
    MAX_RULE_VARS, ProofProducer, ProofStep, ProofTree, RelationId, RuleId, StepDerivation,
    TermOp, compute_eq_proof_digest, compute_proof_tree_digest, hash_eq_term, instantiate_atom,
    unify_atom,
};

const SENTINEL: u32 = u32::MAX;
const MAX_EXPLAIN_DEPTH: usize = 64;

/// Deterministic fuel limits preventing runaway saturation or non-termination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FuelBudget {
    pub max_iterations: u32,
    pub max_facts: u32,
    pub max_merges: u32,
    pub max_join_steps: u64,
}

impl FuelBudget {
    /// Generous deterministic default budget suitable for unit & compiler-sized queries.
    pub const DEFAULT: Self = Self {
        max_iterations: 256,
        max_facts: 16_384,
        max_merges: 8_192,
        max_join_steps: 500_000,
    };
}

/// Statistics returned after running [`EgglogEngine::saturate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SaturationStats {
    pub iterations: u32,
    pub facts_total: u32,
    pub facts_derived: u32,
    pub egraph_merges: u32,
    pub join_steps: u64,
}

/// Typed error returned by [`EGraph`] and [`EgglogEngine`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EgglogError {
    AllocFailed,
    InvalidNode(u32),
    InvalidArity(u8),
    FuelExhausted {
        iterations: u32,
        facts: u32,
        merges: u32,
        join_steps: u64,
    },
    ExplanationDepthExceeded,
    NotProvable,
}

impl From<AllocFailure> for EgglogError {
    #[inline]
    fn from(_: AllocFailure) -> Self {
        Self::AllocFailed
    }
}

/// Canonical e-node keyed by representative [`EClassId`]s inside the hashcons table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct CanonicalENode {
    op: TermOp,
    arity: u8,
    args: [u32; MAX_ENODE_ARITY],
}

/// Concrete term recorded at insertion time (never overwritten by union-find merges).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ConcreteNode {
    op: TermOp,
    arity: u8,
    args: [u32; MAX_ENODE_ARITY],
    hash: DefHash,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProofReason {
    Axiom { rule_id: RuleId, lhs: u32, rhs: u32 },
    Congruence { lhs: u32, rhs: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ProofEdge {
    parent: u32,
    reason: ProofReason,
}

/// E-Graph with union-find, hashconsing, worklist congruence closure, and proof-forest
/// explanation generation (zero stored allocators).
#[blaze::linear]
pub struct EGraph<'id> {
    nodes: UnmanagedVec<'id, ConcreteNode>,
    uf_parent: UnmanagedVec<'id, u32>,
    proof_parent: UnmanagedVec<'id, Option<ProofEdge>>,
    hashcons: UnmanagedMap<'id, CanonicalENode, u32, FixedState>,
    /// Intrusive per-class list of parent node IDs that use that e-class as an argument.
    use_head: UnmanagedVec<'id, u32>,
    use_node: UnmanagedVec<'id, u32>,
    use_next: UnmanagedVec<'id, u32>,
    /// Pending canonical class roots / nodes needing congruence rebuild.
    rebuild_worklist: UnmanagedVec<'id, u32>,
    merges: u32,
}

impl<'id> EGraph<'id> {
    /// Creates an empty e-graph with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            nodes: UnmanagedVec::new(),
            uf_parent: UnmanagedVec::new(),
            proof_parent: UnmanagedVec::new(),
            hashcons: UnmanagedMap::new(),
            use_head: UnmanagedVec::new(),
            use_node: UnmanagedVec::new(),
            use_next: UnmanagedVec::new(),
            rebuild_worklist: UnmanagedVec::new(),
            merges: 0,
        }
    }

    /// Number of concrete term nodes interned in this e-graph.
    #[inline]
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Total number of e-class merges performed so far.
    #[inline]
    #[must_use]
    pub const fn merge_count(&self) -> u32 {
        self.merges
    }

    /// Canonical BLAKE3 [`DefHash`] of a concrete term `node_id`.
    #[inline]
    #[must_use]
    pub fn term_hash(&self, node_id: u32) -> Option<DefHash> {
        let idx = usize::try_from(node_id).ok()?;
        self.nodes.as_slice().get(idx).map(|n| n.hash)
    }

    /// Canonical representative e-class ID with path halving (near-`O(α(n))`).
    pub fn find(&mut self, mut id: u32) -> EClassId {
        let parents = self.uf_parent.as_mut_slice();
        loop {
            let idx = usize::try_from(id).unwrap_or(usize::MAX);
            let Some(&p) = parents.get(idx) else {
                return EClassId(id);
            };
            if p == id {
                return EClassId(id);
            }
            let p_idx = usize::try_from(p).unwrap_or(usize::MAX);
            let gp = parents.get(p_idx).copied().unwrap_or(p);
            parents[idx] = gp;
            id = gp;
        }
    }

    /// Read-only canonical representative lookup (no path compression).
    #[must_use]
    pub fn find_const(&self, mut id: u32) -> EClassId {
        let parents = self.uf_parent.as_slice();
        loop {
            let idx = usize::try_from(id).unwrap_or(usize::MAX);
            let Some(&p) = parents.get(idx) else {
                return EClassId(id);
            };
            if p == id {
                return EClassId(id);
            }
            id = p;
        }
    }

    /// Returns `true` iff terms `a` and `b` are currently equivalent in this e-graph.
    #[must_use]
    pub fn are_equal(&self, a: u32, b: u32) -> bool {
        self.find_const(a) == self.find_const(b)
    }

    /// Adds a concrete term `op(args[..])` to the e-graph, deduplicating identical concrete
    /// terms and automatically recording congruence if a distinct concrete term hashes to an
    /// already-canonicalized e-node.
    pub fn add_term<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        op: TermOp,
        args: &[u32],
    ) -> Result<u32, EgglogError> {
        let arity = u8::try_from(args.len()).map_err(|_| EgglogError::InvalidArity(u8::MAX))?;
        if args.len() > MAX_ENODE_ARITY {
            return Err(EgglogError::InvalidArity(arity));
        }

        let mut concrete_args = [0u32; MAX_ENODE_ARITY];
        let mut canon_args = [0u32; MAX_ENODE_ARITY];
        let mut child_hashes = [DefHash::ZERO; MAX_ENODE_ARITY];
        let mut i = 0usize;
        while i < args.len() {
            let arg = args[i];
            let arg_idx = usize::try_from(arg).map_err(|_| EgglogError::InvalidNode(arg))?;
            let Some(child) = self.nodes.as_slice().get(arg_idx) else {
                return Err(EgglogError::InvalidNode(arg));
            };
            concrete_args[i] = arg;
            child_hashes[i] = child.hash;
            canon_args[i] = self.find(arg).0;
            i += 1;
        }

        let term_hash = hash_eq_term(op, &child_hashes[..args.len()]);
        let canon = CanonicalENode { op, arity, args: canon_args };

        // Exact concrete dedup check: if an already-interned node has the exact same hash and
        // concrete args, return it directly without allocating a duplicate node.
        if let Some(&rep) = self.hashcons.get(&canon) {
            let rep_idx = usize::try_from(rep).unwrap_or(usize::MAX);
            if let Some(existing) = self.nodes.as_slice().get(rep_idx)
                && existing.hash == term_hash
            {
                return Ok(rep);
            }
        }

        let node_id = u32::try_from(self.nodes.len()).map_err(|_| EgglogError::AllocFailed)?;
        self.nodes
            .try_push(alloc, ConcreteNode { op, arity, args: concrete_args, hash: term_hash })
            .map_err(|_| EgglogError::AllocFailed)?;
        self.uf_parent
            .try_push(alloc, node_id)
            .map_err(|_| EgglogError::AllocFailed)?;
        self.proof_parent
            .try_push(alloc, None)
            .map_err(|_| EgglogError::AllocFailed)?;
        self.use_head
            .try_push(alloc, SENTINEL)
            .map_err(|_| EgglogError::AllocFailed)?;

        // Register parent-use links on each child's canonical class for O(|affected|) rebuild.
        let mut j = 0usize;
        while j < args.len() {
            let c_class = usize::try_from(canon_args[j]).unwrap_or(0);
            let edge_id = u32::try_from(self.use_node.len()).map_err(|_| EgglogError::AllocFailed)?;
            let prev_head = self.use_head.as_slice()[c_class];
            self.use_node
                .try_push(alloc, node_id)
                .map_err(|_| EgglogError::AllocFailed)?;
            self.use_next
                .try_push(alloc, prev_head)
                .map_err(|_| EgglogError::AllocFailed)?;
            self.use_head.as_mut_slice()[c_class] = edge_id;
            j += 1;
        }

        if let Some(&rep) = self.hashcons.get(&canon) {
            // Distinct concrete term whose canonical children already match `rep`: merge by
            // congruence immediately so `are_equal(node_id, rep)` holds!
            self.union_internal(
                alloc,
                rep,
                node_id,
                ProofReason::Congruence { lhs: rep, rhs: node_id },
            )?;
        } else {
            self.hashcons
                .try_insert(alloc, canon, node_id)
                .map_err(|_| EgglogError::AllocFailed)?;
        }

        Ok(node_id)
    }

    /// Merges two terms `lhs` and `rhs` using a declared rewrite axiom `rule_id` and records the
    /// exact [`DeclaredEqAxiom`] needed by [`ProofKernel::verify_equality`].
    pub fn union_axiom<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        lhs: u32,
        rhs: u32,
        rule_id: RuleId,
    ) -> Result<DeclaredEqAxiom, EgglogError> {
        let l_hash = self.term_hash(lhs).ok_or(EgglogError::InvalidNode(lhs))?;
        let r_hash = self.term_hash(rhs).ok_or(EgglogError::InvalidNode(rhs))?;
        let axiom = DeclaredEqAxiom { rule_id, lhs_hash: l_hash, rhs_hash: r_hash };
        self.union_internal(alloc, lhs, rhs, ProofReason::Axiom { rule_id, lhs, rhs })?;
        Ok(axiom)
    }

    fn union_internal<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        a: u32,
        b: u32,
        reason: ProofReason,
    ) -> Result<bool, EgglogError> {
        let ra = self.find(a).0;
        let rb = self.find(b).0;
        if ra == rb {
            return Ok(false);
        }

        // Attach `b`'s proof spanning tree onto `a` by reversing `b`'s path to its proof root.
        self.reroot_proof_tree(b);
        let b_idx = usize::try_from(b).map_err(|_| EgglogError::InvalidNode(b))?;
        self.proof_parent.as_mut_slice()[b_idx] = Some(ProofEdge { parent: a, reason });

        // Union `rb` into `ra` and enqueue all parent e-nodes using `rb` for congruence rebuild.
        let rb_idx = usize::try_from(rb).map_err(|_| EgglogError::InvalidNode(rb))?;
        let ra_idx = usize::try_from(ra).map_err(|_| EgglogError::InvalidNode(ra))?;
        self.uf_parent.as_mut_slice()[rb_idx] = ra;

        // Enqueue parent uses of `rb` and splice them onto `ra` so subsequent merges propagate.
        let mut cursor = self.use_head.as_slice()[rb_idx];
        while cursor != SENTINEL {
            let c_idx = usize::try_from(cursor).unwrap_or(0);
            let parent_node = self.use_node.as_slice()[c_idx];
            let next = self.use_next.as_slice()[c_idx];
            self.rebuild_worklist
                .try_push(alloc, parent_node)
                .map_err(|_| EgglogError::AllocFailed)?;
            // Splice edge onto `ra`'s use list.
            let ra_head = self.use_head.as_slice()[ra_idx];
            self.use_next.as_mut_slice()[c_idx] = ra_head;
            self.use_head.as_mut_slice()[ra_idx] = cursor;
            cursor = next;
        }
        self.use_head.as_mut_slice()[rb_idx] = SENTINEL;
        self.merges += 1;
        Ok(true)
    }

    /// Re-roots the proof spanning tree containing `start` so `start` becomes its root.
    fn reroot_proof_tree(&mut self, start: u32) {
        let parents = self.proof_parent.as_mut_slice();
        let mut prev_node = start;
        let mut prev_edge = parents[usize::try_from(start).unwrap_or(0)].take();
        while let Some(edge) = prev_edge {
            let next_node = edge.parent;
            let next_idx = usize::try_from(next_node).unwrap_or(0);
            let next_edge = parents[next_idx];
            parents[next_idx] = Some(ProofEdge { parent: prev_node, reason: edge.reason });
            prev_node = next_node;
            prev_edge = next_edge;
        }
    }

    /// Restores the congruence-closure invariant across all affected parent e-nodes up to
    /// `max_merges`.
    pub fn rebuild<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        max_merges: u32,
    ) -> Result<u32, EgglogError> {
        let start_merges = self.merges;
        while !self.rebuild_worklist.is_empty() {
            if self.merges >= max_merges {
                return Err(EgglogError::FuelExhausted {
                    iterations: 0,
                    facts: 0,
                    merges: self.merges,
                    join_steps: 0,
                });
            }
            let Some(node_id) = self.rebuild_worklist.pop() else {
                break;
            };
            let idx = usize::try_from(node_id).map_err(|_| EgglogError::InvalidNode(node_id))?;
            let node = self.nodes.as_slice()[idx];
            let arity = usize::from(node.arity).min(MAX_ENODE_ARITY);
            let mut canon_args = [0u32; MAX_ENODE_ARITY];
            let mut i = 0usize;
            while i < arity {
                canon_args[i] = self.find(node.args[i]).0;
                i += 1;
            }
            let canon = CanonicalENode { op: node.op, arity: node.arity, args: canon_args };
            if let Some(&existing) = self.hashcons.get(&canon) {
                if self.find(existing) != self.find(node_id) {
                    self.union_internal(
                        alloc,
                        existing,
                        node_id,
                        ProofReason::Congruence { lhs: existing, rhs: node_id },
                    )?;
                }
            } else {
                self.hashcons
                    .try_insert(alloc, canon, node_id)
                    .map_err(|_| EgglogError::AllocFailed)?;
            }
        }
        Ok(self.merges - start_merges)
    }

    /// Extracts a self-contained, linear-time checkable [`EqualityProof`] witnessing `lhs == rhs`,
    /// or `Ok(None)` if `lhs` and `rhs` are not in the same e-class.
    pub fn explain_eq<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        lhs: u32,
        rhs: u32,
    ) -> Result<Option<EqualityProof<'id>>, EgglogError> {
        let total = self.nodes.len();
        if usize::try_from(lhs).unwrap_or(usize::MAX) >= total
            || usize::try_from(rhs).unwrap_or(usize::MAX) >= total
        {
            return Err(EgglogError::InvalidNode(lhs));
        }
        if !self.are_equal(lhs, rhs) {
            return Ok(None);
        }

        // Export the term DAG prefix in topological order (since concrete node children always
        // have smaller IDs than their parents, `0..total` is already topologically sorted!).
        let mut terms = LinearGuard::new(
            UnmanagedVec::<EqTermNode>::try_with_capacity_in(alloc, total)?,
            |v| v.free(alloc),
        );
        for node in self.nodes.as_slice() {
            terms
                .try_push(alloc, EqTermNode { op: node.op, arity: node.arity, args: node.args })
                .map_err(|_| EgglogError::AllocFailed)?;
        }

        let mut steps = LinearGuard::new(UnmanagedVec::<EqStep>::new(), |v| v.free(alloc));
        let _root_step = self.emit_eq_path(alloc, lhs, rhs, 0, &mut steps)?;

        let digest = compute_eq_proof_digest(lhs, rhs, terms.as_slice(), steps.as_slice());
        Ok(Some(EqualityProof {
            lhs_term: lhs,
            rhs_term: rhs,
            terms: LinearGuard::dismiss(terms),
            steps: LinearGuard::dismiss(steps),
            digest,
        }))
    }

    fn emit_eq_path<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        from: u32,
        to: u32,
        depth: usize,
        steps: &mut LinearGuard<UnmanagedVec<'id, EqStep>, impl FnOnce(UnmanagedVec<'id, EqStep>)>,
    ) -> Result<u32, EgglogError> {
        if depth > MAX_EXPLAIN_DEPTH {
            return Err(EgglogError::ExplanationDepthExceeded);
        }
        if from == to {
            let idx = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
            steps
                .try_push(alloc, EqStep::Refl { term: from })
                .map_err(|_| EgglogError::AllocFailed)?;
            return Ok(idx);
        }

        // Collect ancestor chains of `from` and `to` in the proof spanning tree to locate LCA.
        let mut path_a = LinearGuard::new(UnmanagedVec::<(u32, ProofEdge)>::new(), |v| v.free(alloc));
        let mut cur = from;
        let mut hops = 0usize;
        while let Some(edge) = self.proof_parent.as_slice()[usize::try_from(cur).unwrap_or(0)] {
            if hops > self.nodes.len() {
                return Err(EgglogError::ExplanationDepthExceeded);
            }
            path_a
                .try_push(alloc, (cur, edge))
                .map_err(|_| EgglogError::AllocFailed)?;
            cur = edge.parent;
            hops += 1;
        }
        let root_a = cur;

        let mut path_b = LinearGuard::new(UnmanagedVec::<(u32, ProofEdge)>::new(), |v| v.free(alloc));
        cur = to;
        hops = 0;
        while let Some(edge) = self.proof_parent.as_slice()[usize::try_from(cur).unwrap_or(0)] {
            if hops > self.nodes.len() {
                return Err(EgglogError::ExplanationDepthExceeded);
            }
            path_b
                .try_push(alloc, (cur, edge))
                .map_err(|_| EgglogError::AllocFailed)?;
            cur = edge.parent;
            hops += 1;
        }
        if cur != root_a {
            return Err(EgglogError::NotProvable);
        }

        // Trim common suffix down to the lowest common ancestor.
        let mut len_a = path_a.len();
        let mut len_b = path_b.len();
        while len_a > 0 && len_b > 0 {
            let (na, _) = path_a.as_slice()[len_a - 1];
            let (nb, _) = path_b.as_slice()[len_b - 1];
            if na == nb {
                len_a -= 1;
                len_b -= 1;
            } else {
                break;
            }
        }

        // Emit forward steps `from -> lca` then reverse steps `lca -> to`.
        let mut acc_step: Option<u32> = None;

        let mut i = 0usize;
        while i < len_a {
            let (node, edge) = path_a.as_slice()[i];
            let s = self.emit_single_edge(alloc, node, edge.parent, edge.reason, depth, steps)?;
            acc_step = Some(Self::chain_trans(alloc, acc_step, s, steps)?);
            i += 1;
        }

        let mut j = len_b;
        while j > 0 {
            j -= 1;
            let (node, edge) = path_b.as_slice()[j];
            let s = self.emit_single_edge(alloc, edge.parent, node, edge.reason, depth, steps)?;
            acc_step = Some(Self::chain_trans(alloc, acc_step, s, steps)?);
        }

        match acc_step {
            Some(s) => Ok(s),
            None => {
                let idx = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                steps
                    .try_push(alloc, EqStep::Refl { term: from })
                    .map_err(|_| EgglogError::AllocFailed)?;
                Ok(idx)
            }
        }
    }

    fn emit_single_edge<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        want_lhs: u32,
        want_rhs: u32,
        reason: ProofReason,
        depth: usize,
        steps: &mut LinearGuard<UnmanagedVec<'id, EqStep>, impl FnOnce(UnmanagedVec<'id, EqStep>)>,
    ) -> Result<u32, EgglogError> {
        match reason {
            ProofReason::Axiom { rule_id, lhs, rhs } => {
                let ax_step = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                steps
                    .try_push(alloc, EqStep::Axiom { rule_id, lhs, rhs })
                    .map_err(|_| EgglogError::AllocFailed)?;
                if lhs == want_lhs && rhs == want_rhs {
                    Ok(ax_step)
                } else {
                    let sym = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                    steps
                        .try_push(alloc, EqStep::Sym { step: ax_step })
                        .map_err(|_| EgglogError::AllocFailed)?;
                    Ok(sym)
                }
            }
            ProofReason::Congruence { lhs, rhs } => {
                let (actual_l, actual_r) =
                    if lhs == want_lhs && rhs == want_rhs { (lhs, rhs) } else { (rhs, lhs) };
                let ln = self.nodes.as_slice()[usize::try_from(actual_l).unwrap_or(0)];
                let rn = self.nodes.as_slice()[usize::try_from(actual_r).unwrap_or(0)];
                let arity = usize::from(ln.arity).min(MAX_ENODE_ARITY);
                let mut arg_steps = [0u32; MAX_ENODE_ARITY];
                let mut a = 0usize;
                while a < arity {
                    arg_steps[a] =
                        self.emit_eq_path(alloc, ln.args[a], rn.args[a], depth + 1, steps)?;
                    a += 1;
                }
                let cong_step = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                steps
                    .try_push(
                        alloc,
                        EqStep::Cong {
                            lhs: actual_l,
                            rhs: actual_r,
                            arity: ln.arity,
                            arg_steps,
                        },
                    )
                    .map_err(|_| EgglogError::AllocFailed)?;
                Ok(cong_step)
            }
        }
    }

    fn chain_trans<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        acc: Option<u32>,
        next: u32,
        steps: &mut LinearGuard<UnmanagedVec<'id, EqStep>, impl FnOnce(UnmanagedVec<'id, EqStep>)>,
    ) -> Result<u32, EgglogError> {
        match acc {
            None => Ok(next),
            Some(prev) => {
                let idx = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                steps
                    .try_push(alloc, EqStep::Trans { left: prev, right: next })
                    .map_err(|_| EgglogError::AllocFailed)?;
                Ok(idx)
            }
        }
    }

    /// Frees all e-graph buffers back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.rebuild_worklist.free(alloc);
        self.use_next.free(alloc);
        self.use_node.free(alloc);
        self.use_head.free(alloc);
        self.hashcons.free(alloc);
        self.proof_parent.free(alloc);
        self.uf_parent.free(alloc);
        self.nodes.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for EGraph<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

// ---------------------------------------------------------------------------
// Seminaive Indexed Hash-Join Horn-Clause Engine fused with EGraph
// ---------------------------------------------------------------------------

/// Optional equality action attached to a Horn-clause body: when the body matches, union the
/// e-graph nodes bound to `(lhs_var, rhs_var)` under `rule_id`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EqUnionRule {
    pub id: RuleId,
    pub body_len: u8,
    pub body: [Atom; MAX_BODY_ATOMS],
    pub lhs_var: u16,
    pub rhs_var: u16,
}

#[derive(Clone, Copy)]
struct JoinCfg {
    delta_pos: usize,
    delta_min_id: u32,
    budget: FuelBudget,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FactDeriv {
    Base,
    Derived {
        rule: RuleId,
        premise_len: u8,
        premises: [u32; MAX_BODY_ATOMS],
    },
}

/// Query passed to [`EgglogEngine`]'s [`ProofProducer`] implementation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EgglogQuery {
    /// Extract a checkable Horn-clause [`ProofTree`] for `Fact`.
    Fact(Fact),
    /// Extract a checkable congruence [`EqualityProof`] for `lhs == rhs`.
    Equality { lhs: u32, rhs: u32 },
}

/// Fused Egglog engine combining [`EGraph`] congruence closure with a seminaive indexed
/// hash-join Horn-clause evaluator (`O(|delta|)` per iteration, zero stored allocators).
#[blaze::linear]
pub struct EgglogEngine<'id> {
    egraph: EGraph<'id>,
    facts: UnmanagedVec<'id, Fact>,
    derivs: UnmanagedVec<'id, FactDeriv>,
    fact_map: UnmanagedMap<'id, Fact, u32, FixedState>,
    /// Relation-level intrusive index: `rel -> head fact_id`.
    rel_head: UnmanagedMap<'id, RelationId, u32, FixedState>,
    rel_next: UnmanagedVec<'id, u32>,
    /// Column-level hash index: `(rel, col, val) -> head fact_id`.
    col_head: UnmanagedMap<'id, (RelationId, u8, u32), u32, FixedState>,
    col_next_0: UnmanagedVec<'id, u32>,
    col_next_1: UnmanagedVec<'id, u32>,
    col_next_2: UnmanagedVec<'id, u32>,
    col_next_3: UnmanagedVec<'id, u32>,
    /// Horn-clause rules and e-graph equality-action rules.
    rules: UnmanagedVec<'id, HornClause>,
    eq_rules: UnmanagedVec<'id, EqUnionRule>,
    /// Newly inserted fact IDs waiting to drive the next seminaive iteration.
    delta: UnmanagedVec<'id, u32>,
    /// Ground axioms emitted by `union_axiom` / `eq_rules` (passed to kernel verification).
    axioms: UnmanagedVec<'id, DeclaredEqAxiom>,
}

impl<'id> EgglogEngine<'id> {
    /// Creates an empty engine with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            egraph: EGraph::new(),
            facts: UnmanagedVec::new(),
            derivs: UnmanagedVec::new(),
            fact_map: UnmanagedMap::new(),
            rel_head: UnmanagedMap::new(),
            rel_next: UnmanagedVec::new(),
            col_head: UnmanagedMap::new(),
            col_next_0: UnmanagedVec::new(),
            col_next_1: UnmanagedVec::new(),
            col_next_2: UnmanagedVec::new(),
            col_next_3: UnmanagedVec::new(),
            rules: UnmanagedVec::new(),
            eq_rules: UnmanagedVec::new(),
            delta: UnmanagedVec::new(),
            axioms: UnmanagedVec::new(),
        }
    }

    /// Mutable access to the fused [`EGraph`].
    #[inline]
    pub fn egraph_mut(&mut self) -> &mut EGraph<'id> {
        &mut self.egraph
    }

    /// Read-only access to the fused [`EGraph`].
    #[inline]
    #[must_use]
    pub fn egraph(&self) -> &EGraph<'id> {
        &self.egraph
    }

    /// Returns all ground axioms recorded in the fused e-graph.
    #[inline]
    #[must_use]
    pub fn declared_axioms(&self) -> &[DeclaredEqAxiom] {
        self.axioms.as_slice()
    }

    /// Returns all Horn-clause rules registered in this engine.
    #[inline]
    #[must_use]
    pub fn rules(&self) -> &[HornClause] {
        self.rules.as_slice()
    }

    /// Returns all facts (base + derived) currently known to the engine.
    #[inline]
    #[must_use]
    pub fn facts(&self) -> &[Fact] {
        self.facts.as_slice()
    }

    /// Returns `true` iff `fact` is present in the engine.
    #[inline]
    #[must_use]
    pub fn contains_fact(&self, fact: &Fact) -> bool {
        self.fact_map.contains_key(fact)
    }

    /// Returns `true` iff any fact belonging to relation `rel` has been derived.
    #[inline]
    #[must_use]
    pub fn has_any_in_relation(&self, rel: RelationId) -> bool {
        self.rel_head.contains_key(&rel)
    }

    /// Registers a Horn-clause inference rule.
    pub fn add_rule<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        rule: HornClause,
    ) -> Result<(), EgglogError> {
        self.rules
            .try_push(alloc, rule)
            .map_err(|_| EgglogError::AllocFailed)
    }

    /// Registers an equality-action rule that unions e-graph nodes upon Horn-body match.
    pub fn add_eq_rule<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        rule: EqUnionRule,
    ) -> Result<(), EgglogError> {
        self.eq_rules
            .try_push(alloc, rule)
            .map_err(|_| EgglogError::AllocFailed)
    }

    /// Adds a ground e-graph equality axiom directly and records it for kernel verification.
    pub fn add_eq_axiom<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        lhs: u32,
        rhs: u32,
        rule_id: RuleId,
    ) -> Result<DeclaredEqAxiom, EgglogError> {
        let ax = self.egraph.union_axiom(alloc, lhs, rhs, rule_id)?;
        self.axioms
            .try_push(alloc, ax)
            .map_err(|_| EgglogError::AllocFailed)?;
        Ok(ax)
    }

    /// Inserts a trusted EDB base fact (deduplicated in `O(1)`).
    pub fn add_base_fact<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        fact: Fact,
    ) -> Result<bool, EgglogError> {
        self.insert_fact(alloc, fact, FactDeriv::Base)
    }

    fn insert_fact<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        fact: Fact,
        deriv: FactDeriv,
    ) -> Result<bool, EgglogError> {
        if self.fact_map.contains_key(&fact) {
            return Ok(false);
        }
        let id = u32::try_from(self.facts.len()).map_err(|_| EgglogError::AllocFailed)?;
        self.facts
            .try_push(alloc, fact)
            .map_err(|_| EgglogError::AllocFailed)?;
        self.derivs
            .try_push(alloc, deriv)
            .map_err(|_| EgglogError::AllocFailed)?;
        self.fact_map
            .try_insert(alloc, fact, id)
            .map_err(|_| EgglogError::AllocFailed)?;

        let prev_rel = self.rel_head.get(&fact.rel).copied().unwrap_or(SENTINEL);
        self.rel_next
            .try_push(alloc, prev_rel)
            .map_err(|_| EgglogError::AllocFailed)?;
        self.rel_head
            .try_insert(alloc, fact.rel, id)
            .map_err(|_| EgglogError::AllocFailed)?;

        // Update column hash indices for all active columns (`0..arity`).
        let arity = usize::from(fact.arity).min(MAX_ARITY);
        let mut nexts = [SENTINEL; MAX_ARITY];
        let mut c = 0usize;
        while c < arity {
            let c_u8 = u8::try_from(c).unwrap_or(0);
            let key = (fact.rel, c_u8, fact.args[c]);
            nexts[c] = self.col_head.get(&key).copied().unwrap_or(SENTINEL);
            self.col_head
                .try_insert(alloc, key, id)
                .map_err(|_| EgglogError::AllocFailed)?;
            c += 1;
        }
        self.col_next_0.try_push(alloc, nexts[0]).map_err(|_| EgglogError::AllocFailed)?;
        self.col_next_1.try_push(alloc, nexts[1]).map_err(|_| EgglogError::AllocFailed)?;
        self.col_next_2.try_push(alloc, nexts[2]).map_err(|_| EgglogError::AllocFailed)?;
        self.col_next_3.try_push(alloc, nexts[3]).map_err(|_| EgglogError::AllocFailed)?;

        self.delta
            .try_push(alloc, id)
            .map_err(|_| EgglogError::AllocFailed)?;
        Ok(true)
    }

    #[inline]
    fn col_next_slice(&self, col: usize) -> &[u32] {
        match col {
            0 => self.col_next_0.as_slice(),
            1 => self.col_next_1.as_slice(),
            2 => self.col_next_2.as_slice(),
            _ => self.col_next_3.as_slice(),
        }
    }

    /// Runs bounded seminaive fixpoint saturation fused with e-graph congruence closure.
    ///
    /// Each iteration joins ONLY the new `delta` facts against indexed columns (`O(|delta|)`),
    /// fires any matched equality-action rules into [`EGraph`], and rebuilds congruence closure.
    pub fn saturate<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        budget: FuelBudget,
    ) -> Result<SaturationStats, EgglogError> {
        let initial_facts = u32::try_from(self.facts.len()).unwrap_or(u32::MAX);
        let mut iterations = 0u32;
        let mut join_steps = 0u64;

        // First rebuild any eagerly added e-graph unions.
        let _ = self.egraph.rebuild(alloc, budget.max_merges)?;

        while !self.delta.is_empty() {
            if iterations >= budget.max_iterations {
                return Err(EgglogError::FuelExhausted {
                    iterations,
                    facts: u32::try_from(self.facts.len()).unwrap_or(u32::MAX),
                    merges: self.egraph.merge_count(),
                    join_steps,
                });
            }
            iterations += 1;

            // Snapshot current delta and index it by RelationId in O(|delta|).
            let delta_count = self.delta.len();
            let mut cur_delta = LinearGuard::new(
                UnmanagedVec::<u32>::try_with_capacity_in(alloc, delta_count)?,
                |v| v.free(alloc),
            );
            cur_delta
                .try_extend_from_slice(alloc, self.delta.as_slice())
                .map_err(|_| EgglogError::AllocFailed)?;
            self.delta.clear();

            let delta_min_id = cur_delta.as_slice()[0];

            let mut delta_rel_head =
                LinearGuard::new(UnmanagedMap::<RelationId, u32, FixedState>::new(), |m| m.free(alloc));
            let mut delta_rel_next = LinearGuard::new(
                UnmanagedVec::<u32>::try_with_capacity_in(alloc, delta_count)?,
                |v| v.free(alloc),
            );
            for (pos, &fid) in cur_delta.as_slice().iter().enumerate() {
                let rel = self.facts.as_slice()[usize::try_from(fid).unwrap_or(0)].rel;
                let prev = delta_rel_head.get(&rel).copied().unwrap_or(SENTINEL);
                delta_rel_next
                    .try_push(alloc, prev)
                    .map_err(|_| EgglogError::AllocFailed)?;
                let pos_u32 = u32::try_from(pos).map_err(|_| EgglogError::AllocFailed)?;
                delta_rel_head
                    .try_insert(alloc, rel, pos_u32)
                    .map_err(|_| EgglogError::AllocFailed)?;
            }

            // Collect newly derived facts & equality merges before mutating indices.
            let mut pending_facts =
                LinearGuard::new(UnmanagedVec::<(Fact, FactDeriv)>::new(), |v| v.free(alloc));
            let mut pending_eqs =
                LinearGuard::new(UnmanagedVec::<(u32, u32, RuleId)>::new(), |v| v.free(alloc));

            // 1. Evaluate Horn clauses semi-naively over `delta_rel_head`.
            for &clause in self.rules.as_slice() {
                let body_n = usize::from(clause.body_len).min(MAX_BODY_ATOMS);
                let mut d_pos = 0usize;
                while d_pos < body_n {
                    let delta_atom = clause.body[d_pos];
                    let mut d_cursor =
                        delta_rel_head.get(&delta_atom.rel).copied().unwrap_or(SENTINEL);
                    while d_cursor != SENTINEL {
                        let d_idx = usize::try_from(d_cursor).unwrap_or(0);
                        let delta_fid = cur_delta.as_slice()[d_idx];
                        d_cursor = delta_rel_next.as_slice()[d_idx];

                        let mut env = [None::<u32>; MAX_RULE_VARS];
                        let fact = self.facts.as_slice()[usize::try_from(delta_fid).unwrap_or(0)];
                        if !unify_atom(&delta_atom, &fact, &mut env) {
                            continue;
                        }
                        let mut premises = [0u32; MAX_BODY_ATOMS];
                        premises[d_pos] = delta_fid;
                        let cfg = JoinCfg { delta_pos: d_pos, delta_min_id, budget };

                        self.eval_body_rest(
                            alloc,
                            &clause,
                            &cfg,
                            0,
                            &env,
                            &mut premises,
                            &mut join_steps,
                            &mut pending_facts,
                        )?;
                    }
                    d_pos += 1;
                }
            }

            // 2. Evaluate equality-action rules semi-naively over `delta_rel_head`.
            for &eq_rule in self.eq_rules.as_slice() {
                let body_n = usize::from(eq_rule.body_len).min(MAX_BODY_ATOMS);
                let mut d_pos = 0usize;
                while d_pos < body_n {
                    let delta_atom = eq_rule.body[d_pos];
                    let mut d_cursor =
                        delta_rel_head.get(&delta_atom.rel).copied().unwrap_or(SENTINEL);
                    while d_cursor != SENTINEL {
                        let d_idx = usize::try_from(d_cursor).unwrap_or(0);
                        let delta_fid = cur_delta.as_slice()[d_idx];
                        d_cursor = delta_rel_next.as_slice()[d_idx];

                        let mut env = [None::<u32>; MAX_RULE_VARS];
                        let fact = self.facts.as_slice()[usize::try_from(delta_fid).unwrap_or(0)];
                        if !unify_atom(&delta_atom, &fact, &mut env) {
                            continue;
                        }
                        let cfg = JoinCfg { delta_pos: d_pos, delta_min_id, budget };
                        self.eval_eq_body_rest(
                            alloc,
                            &eq_rule,
                            &cfg,
                            0,
                            &env,
                            &mut join_steps,
                            &mut pending_eqs,
                        )?;
                    }
                    d_pos += 1;
                }
            }

            // Commit derived facts into full tables & next iteration's `delta`.
            for &(fact, deriv) in pending_facts.as_slice() {
                if u32::try_from(self.facts.len()).unwrap_or(u32::MAX) >= budget.max_facts {
                    return Err(EgglogError::FuelExhausted {
                        iterations,
                        facts: u32::try_from(self.facts.len()).unwrap_or(u32::MAX),
                        merges: self.egraph.merge_count(),
                        join_steps,
                    });
                }
                let _ = self.insert_fact(alloc, fact, deriv)?;
            }

            // Commit derived equalities into EGraph and run congruence closure rebuild.
            for &(lhs, rhs, rule_id) in pending_eqs.as_slice() {
                if self.egraph.term_hash(lhs).is_some() && self.egraph.term_hash(rhs).is_some() {
                    let ax = self.egraph.union_axiom(alloc, lhs, rhs, rule_id)?;
                    self.axioms
                        .try_push(alloc, ax)
                        .map_err(|_| EgglogError::AllocFailed)?;
                }
            }
            let _ = self.egraph.rebuild(alloc, budget.max_merges)?;
        }

        let facts_total = u32::try_from(self.facts.len()).unwrap_or(u32::MAX);
        Ok(SaturationStats {
            iterations,
            facts_total,
            facts_derived: facts_total.saturating_sub(initial_facts),
            egraph_merges: self.egraph.merge_count(),
            join_steps,
        })
    }

    fn eval_body_rest<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        clause: &HornClause,
        cfg: &JoinCfg,
        atom_idx: usize,
        env: &[Option<u32>; MAX_RULE_VARS],
        premises: &mut [u32; MAX_BODY_ATOMS],
        join_steps: &mut u64,
        out: &mut LinearGuard<
            UnmanagedVec<'id, (Fact, FactDeriv)>,
            impl FnOnce(UnmanagedVec<'id, (Fact, FactDeriv)>),
        >,
    ) -> Result<(), EgglogError> {
        let body_n = usize::from(clause.body_len).min(MAX_BODY_ATOMS);
        if atom_idx == body_n {
            // Check inequality guards `neq`.
            let neq_n = usize::from(clause.neq_len).min(MAX_NEQ_CONSTRAINTS);
            let mut g = 0usize;
            while g < neq_n {
                let (va, vb) = clause.neq[g];
                let a_val = env.get(usize::from(va)).and_then(|v| *v);
                let b_val = env.get(usize::from(vb)).and_then(|v| *v);
                match (a_val, b_val) {
                    (Some(x), Some(y)) if x != y => {}
                    _ => return Ok(()),
                }
                g += 1;
            }
            if let Some(head_fact) = instantiate_atom(&clause.head, env)
                && !self.fact_map.contains_key(&head_fact)
            {
                out.try_push(
                    alloc,
                    (
                        head_fact,
                        FactDeriv::Derived {
                            rule: clause.id,
                            premise_len: clause.body_len,
                            premises: *premises,
                        },
                    ),
                )
                .map_err(|_| EgglogError::AllocFailed)?;
            }
            return Ok(());
        }

        if atom_idx == cfg.delta_pos {
            return self.eval_body_rest(
                alloc,
                clause,
                cfg,
                atom_idx + 1,
                env,
                premises,
                join_steps,
                out,
            );
        }

        let atom = clause.body[atom_idx];
        let (mut cursor, next_col) = self.select_index(&atom, env);

        while cursor != SENTINEL {
            *join_steps += 1;
            if *join_steps > cfg.budget.max_join_steps {
                return Err(EgglogError::FuelExhausted {
                    iterations: 0,
                    facts: u32::try_from(self.facts.len()).unwrap_or(u32::MAX),
                    merges: self.egraph.merge_count(),
                    join_steps: *join_steps,
                });
            }
            let fid = cursor;
            cursor = match next_col {
                Some(col) => self.col_next_slice(col)[usize::try_from(fid).unwrap_or(0)],
                None => self.rel_next.as_slice()[usize::try_from(fid).unwrap_or(0)],
            };
            // Standard seminaive deduplication: atoms before `delta_pos` match only pre-delta
            // facts so no tuple combination is visited twice across delta positions.
            if atom_idx < cfg.delta_pos && fid >= cfg.delta_min_id {
                continue;
            }
            let fact = self.facts.as_slice()[usize::try_from(fid).unwrap_or(0)];
            let mut next_env = *env;
            if unify_atom(&atom, &fact, &mut next_env) {
                premises[atom_idx] = fid;
                self.eval_body_rest(
                    alloc,
                    clause,
                    cfg,
                    atom_idx + 1,
                    &next_env,
                    premises,
                    join_steps,
                    out,
                )?;
            }
        }
        Ok(())
    }

    fn eval_eq_body_rest<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        rule: &EqUnionRule,
        cfg: &JoinCfg,
        atom_idx: usize,
        env: &[Option<u32>; MAX_RULE_VARS],
        join_steps: &mut u64,
        out: &mut LinearGuard<
            UnmanagedVec<'id, (u32, u32, RuleId)>,
            impl FnOnce(UnmanagedVec<'id, (u32, u32, RuleId)>),
        >,
    ) -> Result<(), EgglogError> {
        let body_n = usize::from(rule.body_len).min(MAX_BODY_ATOMS);
        if atom_idx == body_n {
            if let (Some(l), Some(r)) = (
                env.get(usize::from(rule.lhs_var)).and_then(|v| *v),
                env.get(usize::from(rule.rhs_var)).and_then(|v| *v),
            ) && !self.egraph.are_equal(l, r)
            {
                out.try_push(alloc, (l, r, rule.id))
                    .map_err(|_| EgglogError::AllocFailed)?;
            }
            return Ok(());
        }
        if atom_idx == cfg.delta_pos {
            return self.eval_eq_body_rest(
                alloc,
                rule,
                cfg,
                atom_idx + 1,
                env,
                join_steps,
                out,
            );
        }

        let atom = rule.body[atom_idx];
        let (mut cursor, next_col) = self.select_index(&atom, env);
        while cursor != SENTINEL {
            *join_steps += 1;
            if *join_steps > cfg.budget.max_join_steps {
                return Err(EgglogError::FuelExhausted {
                    iterations: 0,
                    facts: u32::try_from(self.facts.len()).unwrap_or(u32::MAX),
                    merges: self.egraph.merge_count(),
                    join_steps: *join_steps,
                });
            }
            let fid = cursor;
            cursor = match next_col {
                Some(col) => self.col_next_slice(col)[usize::try_from(fid).unwrap_or(0)],
                None => self.rel_next.as_slice()[usize::try_from(fid).unwrap_or(0)],
            };
            if atom_idx < cfg.delta_pos && fid >= cfg.delta_min_id {
                continue;
            }
            let fact = self.facts.as_slice()[usize::try_from(fid).unwrap_or(0)];
            let mut next_env = *env;
            if unify_atom(&atom, &fact, &mut next_env) {
                self.eval_eq_body_rest(
                    alloc,
                    rule,
                    cfg,
                    atom_idx + 1,
                    &next_env,
                    join_steps,
                    out,
                )?;
            }
        }
        Ok(())
    }

    /// Selects the tightest O(1) hash-indexed chain for `atom`: prefers any bound column
    /// (`Const` or already-bound `Var`) before falling back to the relation-only chain.
    fn select_index(
        &self,
        atom: &Atom,
        env: &[Option<u32>; MAX_RULE_VARS],
    ) -> (u32, Option<usize>) {
        let arity = usize::from(atom.arity).min(MAX_ARITY);
        let mut c = 0usize;
        while c < arity {
            let bound = match atom.args[c] {
                ArgPattern::Const(v) => Some(v),
                ArgPattern::Var(var) => env.get(usize::from(var)).and_then(|v| *v),
            };
            if let Some(val) = bound {
                let c_u8 = u8::try_from(c).unwrap_or(0);
                let head = self
                    .col_head
                    .get(&(atom.rel, c_u8, val))
                    .copied()
                    .unwrap_or(SENTINEL);
                return (head, Some(c));
            }
            c += 1;
        }
        let head = self.rel_head.get(&atom.rel).copied().unwrap_or(SENTINEL);
        (head, None)
    }

    /// Extracts a self-contained, topologically ordered [`ProofTree`] for `target` using an
    /// iterative post-order DFS (zero recursion, DAG-deduplicated).
    pub fn extract_proof<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        target: Fact,
    ) -> Result<Option<ProofTree<'id>>, EgglogError> {
        let Some(&root_fid) = self.fact_map.get(&target) else {
            return Ok(None);
        };

        let mut steps = LinearGuard::new(UnmanagedVec::<ProofStep>::new(), |v| v.free(alloc));
        let mut emitted =
            LinearGuard::new(UnmanagedMap::<u32, u32, FixedState>::new(), |m| m.free(alloc));
        let mut stack = LinearGuard::new(UnmanagedVec::<(u32, bool)>::new(), |v| v.free(alloc));
        stack
            .try_push(alloc, (root_fid, false))
            .map_err(|_| EgglogError::AllocFailed)?;

        while let Some((fid, expanded)) = stack.pop() {
            if emitted.contains_key(&fid) {
                continue;
            }
            let f_idx = usize::try_from(fid).unwrap_or(0);
            let deriv = self.derivs.as_slice()[f_idx];
            if !expanded {
                stack
                    .try_push(alloc, (fid, true))
                    .map_err(|_| EgglogError::AllocFailed)?;
                if let FactDeriv::Derived { premise_len, premises, .. } = deriv {
                    let n = usize::from(premise_len).min(MAX_BODY_ATOMS);
                    let mut i = n;
                    while i > 0 {
                        i -= 1;
                        let p = premises[i];
                        if !emitted.contains_key(&p) {
                            stack
                                .try_push(alloc, (p, false))
                                .map_err(|_| EgglogError::AllocFailed)?;
                        }
                    }
                }
            } else {
                let fact = self.facts.as_slice()[f_idx];
                let step_deriv = match deriv {
                    FactDeriv::Base => StepDerivation::Base,
                    FactDeriv::Derived { rule, premise_len, premises } => {
                        let mut mapped = [0u32; MAX_BODY_ATOMS];
                        let n = usize::from(premise_len).min(MAX_BODY_ATOMS);
                        let mut i = 0usize;
                        while i < n {
                            let Some(&step_idx) = emitted.get(&premises[i]) else {
                                return Err(EgglogError::NotProvable);
                            };
                            mapped[i] = step_idx;
                            i += 1;
                        }
                        StepDerivation::Derived { rule, premise_len, premises: mapped }
                    }
                };
                let step_idx = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                steps
                    .try_push(alloc, ProofStep { fact, derivation: step_deriv })
                    .map_err(|_| EgglogError::AllocFailed)?;
                emitted
                    .try_insert(alloc, fid, step_idx)
                    .map_err(|_| EgglogError::AllocFailed)?;
            }
        }

        let digest = compute_proof_tree_digest(target, steps.as_slice());
        Ok(Some(ProofTree {
            goal: target,
            steps: LinearGuard::dismiss(steps),
            digest,
        }))
    }

    /// Frees all engine buffers back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.axioms.free(alloc);
        self.delta.free(alloc);
        self.eq_rules.free(alloc);
        self.rules.free(alloc);
        self.col_next_3.free(alloc);
        self.col_next_2.free(alloc);
        self.col_next_1.free(alloc);
        self.col_next_0.free(alloc);
        self.col_head.free(alloc);
        self.rel_next.free(alloc);
        self.rel_head.free(alloc);
        self.fact_map.free(alloc);
        self.derivs.free(alloc);
        self.facts.free(alloc);
        self.egraph.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for EgglogEngine<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

impl<'id> ProofProducer<'id> for EgglogEngine<'id> {
    type Query = EgglogQuery;
    type Error = EgglogError;

    fn produce<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        query: &Self::Query,
    ) -> Result<KernelProof<'id>, Self::Error> {
        match *query {
            EgglogQuery::Fact(fact) => match self.extract_proof(alloc, fact)? {
                Some(tree) => Ok(KernelProof::Derivation(tree)),
                None => Err(EgglogError::NotProvable),
            },
            EgglogQuery::Equality { lhs, rhs } => match self.egraph.explain_eq(alloc, lhs, rhs)? {
                Some(eq_proof) => Ok(KernelProof::Equality(eq_proof)),
                None => Err(EgglogError::NotProvable),
            },
        }
    }
}
