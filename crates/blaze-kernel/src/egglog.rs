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

use blaze_hash::cap::Map;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::CompactVec};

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
pub struct EGraph {
    nodes: CompactVec<ConcreteNode>,
    uf_parent: CompactVec<u32>,
    class_size: CompactVec<u32>,
    concrete: Map<CanonicalENode, u32>,
    proof_parent: CompactVec<Option<ProofEdge>>,
    hashcons: Map<CanonicalENode, u32>,
    /// Intrusive per-class list of parent node IDs that use that e-class as an argument.
    use_head: CompactVec<u32>,
    use_node: CompactVec<u32>,
    use_next: CompactVec<u32>,
    /// Pending canonical class roots / nodes needing congruence rebuild.
    rebuild_worklist: CompactVec<u32>,
    merges: u32,
}

impl EGraph {
    /// Creates an empty e-graph with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            nodes: CompactVec::new(),
            uf_parent: CompactVec::new(),
            class_size: CompactVec::new(),
            concrete: Map::new(),
            proof_parent: CompactVec::new(),
            hashcons: Map::new(),
            use_head: CompactVec::new(),
            use_node: CompactVec::new(),
            use_next: CompactVec::new(),
            rebuild_worklist: CompactVec::new(),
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
            let Some(parent) = parents.get_mut(idx) else {
                return EClassId(id);
            };
            *parent = gp;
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
        self.term_hash(a).is_some() && self.term_hash(b).is_some()
            && self.find_const(a) == self.find_const(b)
    }

    /// Adds a concrete term `op(args[..])` to the e-graph, deduplicating identical concrete
    /// terms and automatically recording congruence if a distinct concrete term hashes to an
    /// already-canonicalized e-node.
    pub fn add_term(
        &mut self,
        op: TermOp,
        args: &[u32],
    ) -> Result<u32, EgglogError> using alloc: Alloc<'_> {
        let arity = u8::try_from(args.len()).map_err(|_| EgglogError::InvalidArity(u8::MAX))?;
        if args.len() > MAX_ENODE_ARITY {
            return Err(EgglogError::InvalidArity(arity));
        }

        let mut concrete_args = [0u32; MAX_ENODE_ARITY];
        let mut canon_args = [0u32; MAX_ENODE_ARITY];
        let mut child_hashes = [DefHash::ZERO; MAX_ENODE_ARITY];
        let hashes = child_hashes.get_mut(..args.len()).ok_or(EgglogError::InvalidArity(arity))?;
        for (((&arg, concrete), hash), canonical) in args.iter()
            .zip(concrete_args.iter_mut())
            .zip(hashes.iter_mut())
            .zip(canon_args.iter_mut())
        {
            let arg_idx = usize::try_from(arg).map_err(|_| EgglogError::InvalidNode(arg))?;
            let Some(child) = self.nodes.as_slice().get(arg_idx) else {
                return Err(EgglogError::InvalidNode(arg));
            };
            *concrete = arg;
            *hash = child.hash;
            *canonical = self.find(arg).0;
        }

        let term_hash = hash_eq_term(op, hashes);
        let canon = CanonicalENode { op, arity, args: canon_args };

        // The canonical representative need not be the requested concrete term.
        let key = CanonicalENode { op, arity, args: concrete_args };
        if let Some(&existing) = self.concrete.get(&key) {
            return Ok(existing);
        }

        // Reserve every parallel column and index before publishing the node.
        let node_id = u32::try_from(self.nodes.len()).map_err(|_| EgglogError::AllocFailed)?;
        // Class sizes and merge counts must fit u32, and no use edge may
        // receive SENTINEL. Check the entire batch before publishing a node.
        let edge_end = self.use_node.len().checked_add(args.len()).ok_or(EgglogError::AllocFailed)?;
        if node_id == SENTINEL || u32::try_from(edge_end).is_err() {
            return Err(EgglogError::AllocFailed);
        }
        self.nodes.try_reserve(1)?;
        self.uf_parent.try_reserve(1)?;
        self.class_size.try_reserve(1)?;
        self.proof_parent.try_reserve(1)?;
        self.use_head.try_reserve(1)?;
        self.use_node.try_reserve(args.len())?;
        self.use_next.try_reserve(args.len())?;
        self.hashcons.try_reserve(1)?;
        self.concrete.try_reserve(1)?;
        self.concrete.try_insert(key, node_id).map_err(|_| EgglogError::AllocFailed)?;
        self.class_size.push(1);
        self.nodes
            .try_push(ConcreteNode { op, arity, args: concrete_args, hash: term_hash })
            .map_err(|_| EgglogError::AllocFailed)?;
        self.uf_parent
            .try_push(node_id)
            .map_err(|_| EgglogError::AllocFailed)?;
        self.proof_parent
            .try_push(None)
            .map_err(|_| EgglogError::AllocFailed)?;
        self.use_head
            .try_push(SENTINEL)
            .map_err(|_| EgglogError::AllocFailed)?;

        // Register parent-use links on each child's canonical class for O(|affected|) rebuild.
        for &class in canon_args.iter().take(args.len()) {
            let c_class = usize::try_from(class).map_err(|_| EgglogError::InvalidNode(class))?;
            let edge_id = u32::try_from(self.use_node.len()).map_err(|_| EgglogError::AllocFailed)?;
            let head = self.use_head.as_mut_slice().get_mut(c_class)
                .ok_or(EgglogError::InvalidNode(class))?;
            self.use_node
                .try_push(node_id)
                .map_err(|_| EgglogError::AllocFailed)?;
            self.use_next
                .try_push(*head)
                .map_err(|_| EgglogError::AllocFailed)?;
            *head = edge_id;
        }

        if let Some(&rep) = self.hashcons.get(&canon) {
            // Distinct concrete term whose canonical children already match `rep`: merge by
            // congruence immediately so `are_equal(node_id, rep)` holds!
            self.union_internal(
                rep,
                node_id,
                ProofReason::Congruence { lhs: rep, rhs: node_id },
            )?;
        } else {
            self.hashcons
                .try_insert(canon, node_id)
                .map_err(|_| EgglogError::AllocFailed)?;
        }

        Ok(node_id)
    }

    /// Merges two terms `lhs` and `rhs` using a declared rewrite axiom `rule_id` and records the
    /// exact [`DeclaredEqAxiom`] needed by [`ProofKernel::verify_equality`].
    pub fn union_axiom(
        &mut self,
        lhs: u32,
        rhs: u32,
        rule_id: RuleId,
    ) -> Result<DeclaredEqAxiom, EgglogError> using alloc: Alloc<'_> {
        let l_hash = self.term_hash(lhs).ok_or(EgglogError::InvalidNode(lhs))?;
        let r_hash = self.term_hash(rhs).ok_or(EgglogError::InvalidNode(rhs))?;
        let axiom = DeclaredEqAxiom { rule_id, lhs_hash: l_hash, rhs_hash: r_hash };
        self.union_internal(lhs, rhs, ProofReason::Axiom { rule_id, lhs, rhs })?;
        Ok(axiom)
    }

    fn union_internal(
        &mut self,
        a: u32,
        b: u32,
        reason: ProofReason,
    ) -> Result<bool, EgglogError> using alloc: Alloc<'_> {
        let ra = self.find(a).0;
        let rb = self.find(b).0;
        if ra == rb {
            return Ok(false);
        }

        // Move only the smaller tree. Each node and parent-use link then moves
        // at most log2(node_count) times, regardless of axiom orientation.
        let a_root = usize::try_from(ra).map_err(|_| EgglogError::InvalidNode(ra))?;
        let b_root = usize::try_from(rb).map_err(|_| EgglogError::InvalidNode(rb))?;
        let a_size = *self.class_size.as_slice().get(a_root).ok_or(EgglogError::InvalidNode(ra))?;
        let b_size = *self.class_size.as_slice().get(b_root).ok_or(EgglogError::InvalidNode(rb))?;
        let merged_size = a_size.checked_add(b_size).ok_or(EgglogError::AllocFailed)?;
        let merges = self.merges.checked_add(1).ok_or(EgglogError::AllocFailed)?;
        let (a, b, ra, ra_idx, rb_idx) =
            if a_size < b_size {
                (b, a, rb, b_root, a_root)
            } else {
                (a, b, ra, a_root, b_root)
            };
        // Reserve before changing either forest or splicing any use edges.
        let mut count = 0usize;
        let first = *self.use_head.as_slice().get(rb_idx).ok_or(EgglogError::InvalidNode(b))?;
        let mut edge = first;
        while edge != SENTINEL {
            let idx = usize::try_from(edge).map_err(|_| EgglogError::NotProvable)?;
            edge = *self.use_next.as_slice().get(idx).ok_or(EgglogError::NotProvable)?;
            count = count.checked_add(1).ok_or(EgglogError::AllocFailed)?;
        }
        self.rebuild_worklist.try_reserve(count)?;

        // Attach `b`'s proof spanning tree onto `a` by reversing `b`'s path to its proof root.
        self.reroot_proof_tree(b)?;
        let b_idx = usize::try_from(b).map_err(|_| EgglogError::InvalidNode(b))?;
        *self.proof_parent.as_mut_slice().get_mut(b_idx).ok_or(EgglogError::InvalidNode(b))? =
            Some(ProofEdge { parent: a, reason });

        // Union `rb` into `ra` and enqueue all parent e-nodes using `rb` for congruence rebuild.
        *self.class_size.as_mut_slice().get_mut(ra_idx).ok_or(EgglogError::InvalidNode(ra))? = merged_size;
        *self.uf_parent.as_mut_slice().get_mut(rb_idx).ok_or(EgglogError::InvalidNode(b))? = ra;

        // Enqueue parent uses of `rb` and splice them onto `ra` so subsequent merges propagate.
        let mut cursor = first;
        let heads = self.use_head.as_mut_slice();
        let ra_head = heads.get_mut(ra_idx).ok_or(EgglogError::InvalidNode(ra))?;
        while cursor != SENTINEL {
            let c_idx = usize::try_from(cursor).map_err(|_| EgglogError::NotProvable)?;
            let parent_node = *self.use_node.as_slice().get(c_idx).ok_or(EgglogError::NotProvable)?;
            let link = self.use_next.as_mut_slice().get_mut(c_idx).ok_or(EgglogError::NotProvable)?;
            self.rebuild_worklist
                .try_push(parent_node)
                .map_err(|_| EgglogError::AllocFailed)?;
            // Splice edge onto `ra`'s use list.
            let next = core::mem::replace(link, *ra_head);
            *ra_head = cursor;
            cursor = next;
        }
        *heads.get_mut(rb_idx).ok_or(EgglogError::InvalidNode(b))? = SENTINEL;
        self.merges = merges;
        Ok(true)
    }

    /// Re-roots the proof spanning tree containing `start` so `start` becomes its root.
    fn reroot_proof_tree(&mut self, start: u32) -> Result<(), EgglogError> {
        let parents = self.proof_parent.as_mut_slice();
        let mut prev_node = start;
        let idx = usize::try_from(start).map_err(|_| EgglogError::InvalidNode(start))?;
        let mut prev_edge = parents.get_mut(idx).ok_or(EgglogError::InvalidNode(start))?.take();
        while let Some(edge) = prev_edge {
            let next_node = edge.parent;
            let next_idx = usize::try_from(next_node).map_err(|_| EgglogError::InvalidNode(next_node))?;
            let parent = parents.get_mut(next_idx).ok_or(EgglogError::InvalidNode(next_node))?;
            let next_edge = parent.replace(ProofEdge { parent: prev_node, reason: edge.reason });
            prev_node = next_node;
            prev_edge = next_edge;
        }
        Ok(())
    }

    /// Restores the congruence-closure invariant across all affected parent e-nodes up to
    /// `max_merges`.
    pub fn rebuild(&mut self, max_merges: u32) -> Result<u32, EgglogError> using alloc: Alloc<'_> {
        let start_merges = self.merges;
        while let Some(&node_id) = self.rebuild_worklist.as_slice().last() {
            let idx = usize::try_from(node_id).map_err(|_| EgglogError::InvalidNode(node_id))?;
            let node = *self.nodes.as_slice().get(idx).ok_or(EgglogError::InvalidNode(node_id))?;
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
                    if self.merges >= max_merges {
                        return Err(EgglogError::FuelExhausted {
                            iterations: 0,
                            facts: 0,
                            merges: self.merges,
                            join_steps: 0,
                        });
                    }
                    // Keep the current entry until the merge commits. It may
                    // append more work, so remove it by index afterwards.
                    let current = self.rebuild_worklist.len() - 1;
                    self.union_internal(
                        existing,
                        node_id,
                        ProofReason::Congruence { lhs: existing, rhs: node_id },
                    )?;
                    let last = self.rebuild_worklist.len() - 1;
                    self.rebuild_worklist.as_mut_slice().swap(current, last);
                }
            } else {
                self.hashcons
                    .try_insert(canon, node_id)
                    .map_err(|_| EgglogError::AllocFailed)?;
            }
            let _ = self.rebuild_worklist.pop();
        }
        Ok(self.merges - start_merges)
    }

    /// Extracts a self-contained, linear-time checkable [`EqualityProof`] witnessing `lhs == rhs`,
    /// or `Ok(None)` if `lhs` and `rhs` are not in the same e-class.
    pub fn explain_eq(
        &self,
        lhs: u32,
        rhs: u32,
    ) -> Result<Option<EqualityProof>, EgglogError> using alloc: Alloc<'_> {
        let total = self.nodes.len();
        self.term_hash(lhs).ok_or(EgglogError::InvalidNode(lhs))?;
        self.term_hash(rhs).ok_or(EgglogError::InvalidNode(rhs))?;
        if !self.are_equal(lhs, rhs) {
            return Ok(None);
        }

        // Export the term DAG prefix in topological order (since concrete node children always
        // have smaller IDs than their parents, `0..total` is already topologically sorted!).
        let mut terms = LinearGuard::new(
            CompactVec::<EqTermNode>::try_with_capacity(total)?,
            |v| v.drop_with(alloc),
        );
        for node in self.nodes.as_slice() {
            terms
                .try_push(EqTermNode { op: node.op, arity: node.arity, args: node.args })
                .map_err(|_| EgglogError::AllocFailed)?;
        }

        let mut steps = LinearGuard::new(CompactVec::<EqStep>::new(), |v| v.drop_with(alloc));
        let mut memo = LinearGuard::new(Map::<(u32, u32), u32>::new(), |m| m.drop_with(alloc));
        let _root_step = self.emit_eq_path(lhs, rhs, 0, &mut steps, &mut memo)?;

        let digest = compute_eq_proof_digest(lhs, rhs, terms.as_slice(), steps.as_slice());
        Ok(Some(EqualityProof {
            lhs_term: lhs,
            rhs_term: rhs,
            terms: LinearGuard::dismiss(terms),
            steps: LinearGuard::dismiss(steps),
            digest,
        }))
    }

    fn emit_eq_path(
        &self,
        from: u32,
        to: u32,
        depth: usize,
        steps: &mut LinearGuard<CompactVec<EqStep>, impl FnOnce(CompactVec<EqStep>)>,
        memo: &mut Map<(u32, u32), u32>,
    ) -> Result<u32, EgglogError> using alloc: Alloc<'_> {
        if depth > MAX_EXPLAIN_DEPTH {
            return Err(EgglogError::ExplanationDepthExceeded);
        }
        if from == to {
            let idx = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
            steps
                .try_push(EqStep::Refl { term: from })
                .map_err(|_| EgglogError::AllocFailed)?;
            return Ok(idx);
        }

        // Collect ancestor chains of `from` and `to` in the proof spanning tree to locate LCA.
        let mut path_a =
            LinearGuard::new(CompactVec::<(u32, ProofEdge)>::new(), |v| v.drop_with(alloc));
        let mut cur = from;
        let mut hops = 0usize;
        loop {
            let idx = usize::try_from(cur).map_err(|_| EgglogError::InvalidNode(cur))?;
            let Some(edge) = *self.proof_parent.as_slice().get(idx).ok_or(EgglogError::InvalidNode(cur))? else {
                break;
            };
            if hops > self.nodes.len() {
                return Err(EgglogError::ExplanationDepthExceeded);
            }
            path_a
                .try_push((cur, edge))
                .map_err(|_| EgglogError::AllocFailed)?;
            cur = edge.parent;
            hops += 1;
        }
        let root_a = cur;

        let mut path_b =
            LinearGuard::new(CompactVec::<(u32, ProofEdge)>::new(), |v| v.drop_with(alloc));
        cur = to;
        hops = 0;
        loop {
            let idx = usize::try_from(cur).map_err(|_| EgglogError::InvalidNode(cur))?;
            let Some(edge) = *self.proof_parent.as_slice().get(idx).ok_or(EgglogError::InvalidNode(cur))? else {
                break;
            };
            if hops > self.nodes.len() {
                return Err(EgglogError::ExplanationDepthExceeded);
            }
            path_b
                .try_push((cur, edge))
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
            let s = self.emit_single_edge(node, edge.parent, edge.reason, depth, steps, memo)?;
            acc_step = Some(Self::chain_trans(acc_step, s, steps)?);
            i += 1;
        }

        let mut j = len_b;
        while j > 0 {
            j -= 1;
            let (node, edge) = path_b.as_slice()[j];
            let s = self.emit_single_edge(edge.parent, node, edge.reason, depth, steps, memo)?;
            acc_step = Some(Self::chain_trans(acc_step, s, steps)?);
        }

        match acc_step {
            Some(s) => Ok(s),
            None => {
                let idx = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                steps
                    .try_push(EqStep::Refl { term: from })
                    .map_err(|_| EgglogError::AllocFailed)?;
                Ok(idx)
            }
        }
    }

    fn emit_single_edge(
        &self,
        want_lhs: u32,
        want_rhs: u32,
        reason: ProofReason,
        depth: usize,
        steps: &mut LinearGuard<CompactVec<EqStep>, impl FnOnce(CompactVec<EqStep>)>,
        memo: &mut Map<(u32, u32), u32>,
    ) -> Result<u32, EgglogError> using alloc: Alloc<'_> {
        match reason {
            ProofReason::Axiom { rule_id, lhs, rhs } => {
                let ax_step = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                steps
                    .try_push(EqStep::Axiom { rule_id, lhs, rhs })
                    .map_err(|_| EgglogError::AllocFailed)?;
                if lhs == want_lhs && rhs == want_rhs {
                    Ok(ax_step)
                } else {
                    let sym = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                    steps
                        .try_push(EqStep::Sym { step: ax_step })
                        .map_err(|_| EgglogError::AllocFailed)?;
                    Ok(sym)
                }
            }
            ProofReason::Congruence { lhs, rhs } => {
                let (actual_l, actual_r) =
                    if lhs == want_lhs && rhs == want_rhs { (lhs, rhs) } else { (rhs, lhs) };
                let l = usize::try_from(actual_l).map_err(|_| EgglogError::InvalidNode(actual_l))?;
                let r = usize::try_from(actual_r).map_err(|_| EgglogError::InvalidNode(actual_r))?;
                let ln = self.nodes.as_slice().get(l).ok_or(EgglogError::InvalidNode(actual_l))?;
                let rn = self.nodes.as_slice().get(r).ok_or(EgglogError::InvalidNode(actual_r))?;
                let arity = usize::from(ln.arity).min(MAX_ENODE_ARITY);
                let mut arg_steps = [0u32; MAX_ENODE_ARITY];
                let mut a = 0usize;
                while a < arity {
                    // Shared subterms must share proof steps too. Recursive
                    // expansion of f(x,x) would otherwise double at each level.
                    let pair = (ln.args[a], rn.args[a]);
                    arg_steps[a] = match memo.get(&pair).copied() {
                        Some(step) => step,
                        None => {
                            let step = self.emit_eq_path(pair.0, pair.1, depth + 1, steps, memo)?;
                            memo.try_insert(pair, step).map_err(|_| EgglogError::AllocFailed)?;
                            step
                        }
                    };
                    a += 1;
                }
                let cong_step = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                steps
                    .try_push(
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

    fn chain_trans(
        acc: Option<u32>,
        next: u32,
        steps: &mut LinearGuard<CompactVec<EqStep>, impl FnOnce(CompactVec<EqStep>)>,
    ) -> Result<u32, EgglogError> using alloc: Alloc<'_> {
        match acc {
            None => Ok(next),
            Some(prev) => {
                let idx = u32::try_from(steps.len()).map_err(|_| EgglogError::AllocFailed)?;
                steps
                    .try_push(EqStep::Trans { left: prev, right: next })
                    .map_err(|_| EgglogError::AllocFailed)?;
                Ok(idx)
            }
        }
    }

    /// Frees all e-graph buffers back to `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.rebuild_worklist.free();
        self.use_next.free();
        self.use_node.free();
        self.use_head.free();
        self.hashcons.free();
        self.proof_parent.free();
        self.concrete.free();
        self.class_size.free();
        self.uf_parent.free();
        self.nodes.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for EGraph {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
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
pub struct EgglogEngine {
    egraph: EGraph,
    facts: CompactVec<Fact>,
    derivs: CompactVec<FactDeriv>,
    fact_map: Map<Fact, u32>,
    /// Relation-level intrusive index: `rel -> head fact_id`.
    rel_head: Map<RelationId, u32>,
    rel_next: CompactVec<u32>,
    /// Column-level hash index: `(rel, col, val) -> (head fact_id, chain length)`.
    col_head: Map<(RelationId, u8, u32), (u32, u32)>,
    col_next_0: CompactVec<u32>,
    col_next_1: CompactVec<u32>,
    col_next_2: CompactVec<u32>,
    col_next_3: CompactVec<u32>,
    /// Horn-clause rules and e-graph equality-action rules.
    rules: CompactVec<HornClause>,
    eq_rules: CompactVec<EqUnionRule>,
    /// Facts are append-only. Advance this cursor only after committing a round.
    delta_start: usize,
    rule_ids: Map<RuleId, ()>,
    /// Ground axioms emitted by `union_axiom` / `eq_rules` (passed to kernel verification).
    axioms: CompactVec<DeclaredEqAxiom>,
}

impl EgglogEngine {
    /// Creates an empty engine with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            egraph: EGraph::new(),
            facts: CompactVec::new(),
            derivs: CompactVec::new(),
            fact_map: Map::new(),
            rel_head: Map::new(),
            rel_next: CompactVec::new(),
            col_head: Map::new(),
            col_next_0: CompactVec::new(),
            col_next_1: CompactVec::new(),
            col_next_2: CompactVec::new(),
            col_next_3: CompactVec::new(),
            rules: CompactVec::new(),
            eq_rules: CompactVec::new(),
            delta_start: 0,
            rule_ids: Map::new(),
            axioms: CompactVec::new(),
        }
    }

    /// Mutable access to the fused [`EGraph`].
    #[inline]
    pub fn egraph_mut(&mut self) -> &mut EGraph {
        &mut self.egraph
    }

    /// Read-only access to the fused [`EGraph`].
    #[inline]
    #[must_use]
    pub fn egraph(&self) -> &EGraph {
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

    fn body_bindings(
        body: &[Atom; MAX_BODY_ATOMS],
        len: u8,
    ) -> Result<[Option<u32>; MAX_RULE_VARS], EgglogError> {
        let atoms = body.get(..usize::from(len)).ok_or(EgglogError::InvalidArity(len))?;
        let mut bound = [None; MAX_RULE_VARS];
        for atom in atoms {
            let args = atom.args.get(..usize::from(atom.arity))
                .ok_or(EgglogError::InvalidArity(atom.arity))?;
            for &arg in args {
                if let ArgPattern::Var(var) = arg {
                    *bound.get_mut(usize::from(var)).ok_or(EgglogError::NotProvable)? = Some(0);
                }
            }
        }
        Ok(bound)
    }

    /// Registers a Horn-clause inference rule.
    pub fn add_rule(&mut self, rule: HornClause) -> Result<(), EgglogError> using alloc: Alloc<'_> {
        let bound = Self::body_bindings(&rule.body, rule.body_len)?;
        if usize::from(rule.head.arity) > MAX_ARITY {
            return Err(EgglogError::InvalidArity(rule.head.arity));
        }
        let guards = rule.neq.get(..usize::from(rule.neq_len))
            .ok_or(EgglogError::InvalidArity(rule.neq_len))?;
        for &(a, b) in guards {
            if bound.get(usize::from(a)).copied().flatten().is_none()
                || bound.get(usize::from(b)).copied().flatten().is_none()
            {
                return Err(EgglogError::NotProvable);
            }
        }
        if instantiate_atom(&rule.head, &bound).is_none() || self.rule_ids.contains_key(&rule.id) {
            return Err(EgglogError::NotProvable);
        }
        self.rules.try_reserve(1)?;
        self.rule_ids.try_insert(rule.id, ()).map_err(|_| EgglogError::AllocFailed)?;
        self.rules.push(rule);
        self.delta_start = 0;
        Ok(())
    }

    /// Registers an equality-action rule that unions e-graph nodes upon Horn-body match.
    pub fn add_eq_rule(
        &mut self,
        rule: EqUnionRule,
    ) -> Result<(), EgglogError> using alloc: Alloc<'_> {
        let bound = Self::body_bindings(&rule.body, rule.body_len)?;
        if bound.get(usize::from(rule.lhs_var)).copied().flatten().is_none()
            || bound.get(usize::from(rule.rhs_var)).copied().flatten().is_none()
        {
            return Err(EgglogError::NotProvable);
        }
        self.eq_rules.try_push(rule).map_err(|_| EgglogError::AllocFailed)?;
        self.delta_start = 0;
        Ok(())
    }

    /// Adds a ground e-graph equality axiom directly and records it for kernel verification.
    pub fn add_eq_axiom(
        &mut self,
        lhs: u32,
        rhs: u32,
        rule_id: RuleId,
    ) -> Result<DeclaredEqAxiom, EgglogError> using alloc: Alloc<'_> {
        self.axioms.try_reserve(1)?;
        let ax = self.egraph.union_axiom(lhs, rhs, rule_id)?;
        self.axioms
            .try_push(ax)
            .map_err(|_| EgglogError::AllocFailed)?;
        Ok(ax)
    }

    /// Inserts a trusted EDB base fact (deduplicated in `O(1)`).
    pub fn add_base_fact(
        &mut self,
        fact: Fact,
    ) -> Result<bool, EgglogError> using alloc: Alloc<'_> {
        self.insert_fact(fact, FactDeriv::Base)
    }

    fn insert_fact(
        &mut self,
        fact: Fact,
        deriv: FactDeriv,
    ) -> Result<bool, EgglogError> using alloc: Alloc<'_> {
        if !fact.is_canonical() {
            return Err(EgglogError::InvalidArity(fact.arity));
        }
        if self.fact_map.contains_key(&fact) {
            return Ok(false);
        }
        let id = u32::try_from(self.facts.len()).map_err(|_| EgglogError::AllocFailed)?;
        // Keep linked fact IDs distinct from the terminator. This bounds
        // every column count and delta offset by u32::MAX as well.
        if id == SENTINEL {
            return Err(EgglogError::AllocFailed);
        }
        // No partial relation, provenance or column links on allocation failure.
        self.facts.try_reserve(1)?;
        self.derivs.try_reserve(1)?;
        self.fact_map.try_reserve(1)?;
        self.rel_next.try_reserve(1)?;
        self.rel_head.try_reserve(1)?;
        self.col_head.try_reserve(usize::from(fact.arity))?;
        self.col_next_0.try_reserve(1)?;
        self.col_next_1.try_reserve(1)?;
        self.col_next_2.try_reserve(1)?;
        self.col_next_3.try_reserve(1)?;
        self.facts
            .try_push(fact)
            .map_err(|_| EgglogError::AllocFailed)?;
        self.derivs
            .try_push(deriv)
            .map_err(|_| EgglogError::AllocFailed)?;
        self.fact_map
            .try_insert(fact, id)
            .map_err(|_| EgglogError::AllocFailed)?;

        let prev_rel = self.rel_head.get(&fact.rel).copied().unwrap_or(SENTINEL);
        self.rel_next
            .try_push(prev_rel)
            .map_err(|_| EgglogError::AllocFailed)?;
        self.rel_head
            .try_insert(fact.rel, id)
            .map_err(|_| EgglogError::AllocFailed)?;

        // Update column hash indices for all active columns (`0..arity`).
        let arity = usize::from(fact.arity).min(MAX_ARITY);
        let mut nexts = [SENTINEL; MAX_ARITY];
        let mut c = 0usize;
        while c < arity {
            let c_u8 = u8::try_from(c).unwrap_or(0);
            let key = (fact.rel, c_u8, fact.args[c]);
            let (head, count) = self.col_head.get(&key).copied().unwrap_or((SENTINEL, 0));
            nexts[c] = head;
            // A chain contains at most one entry per previously inserted fact.
            self.col_head
                .try_insert(key, (id, count + 1))
                .map_err(|_| EgglogError::AllocFailed)?;
            c += 1;
        }
        self.col_next_0.try_push(nexts[0]).map_err(|_| EgglogError::AllocFailed)?;
        self.col_next_1.try_push(nexts[1]).map_err(|_| EgglogError::AllocFailed)?;
        self.col_next_2.try_push(nexts[2]).map_err(|_| EgglogError::AllocFailed)?;
        self.col_next_3.try_push(nexts[3]).map_err(|_| EgglogError::AllocFailed)?;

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
    pub fn saturate(
        &mut self,
        budget: FuelBudget,
    ) -> Result<SaturationStats, EgglogError> using alloc: Alloc<'_> {
        let initial_facts = u32::try_from(self.facts.len()).unwrap_or(u32::MAX);
        let mut iterations = 0u32;
        let mut join_steps = 0u64;

        // First rebuild any eagerly added e-graph unions.
        let _ = self.egraph.rebuild(budget.max_merges)?;

        // A ground clause has no delta atom. Seed it even on an empty database.
        for i in 0..self.rules.len() {
            let rule = self.rules.as_slice()[i];
            if rule.body_len == 0 {
                let fact = instantiate_atom(&rule.head, &[None; MAX_RULE_VARS])
                    .ok_or(EgglogError::NotProvable)?;
                if !self.contains_fact(&fact) {
                    if self.facts.len() >= usize::try_from(budget.max_facts).unwrap_or(usize::MAX) {
                        return Err(EgglogError::FuelExhausted {
                            iterations,
                            facts: u32::try_from(self.facts.len()).unwrap_or(u32::MAX),
                            merges: self.egraph.merge_count(),
                            join_steps,
                        });
                    }
                    self.insert_fact(fact, FactDeriv::Derived {
                        rule: rule.id, premise_len: 0, premises: [0; MAX_BODY_ATOMS],
                    })?;
                }
            }
        }

        while self.delta_start < self.facts.len() {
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
            let delta_end = self.facts.len();
            let delta = self.facts.as_slice().get(self.delta_start..delta_end)
                .ok_or(EgglogError::NotProvable)?;
            let delta_min_id = u32::try_from(self.delta_start)
                .map_err(|_| EgglogError::AllocFailed)?;

            let mut delta_rel_head =
                LinearGuard::new(Map::<RelationId, u32>::new(), |m| m.drop_with(alloc));
            let mut delta_rel_next = LinearGuard::new(
                CompactVec::<u32>::try_with_capacity(delta.len())?,
                |v| v.drop_with(alloc),
            );
            for (pos, fact) in delta.iter().enumerate() {
                let rel = fact.rel;
                let prev = delta_rel_head.get(&rel).copied().unwrap_or(SENTINEL);
                delta_rel_next
                    .try_push(prev)
                    .map_err(|_| EgglogError::AllocFailed)?;
                let pos_u32 = u32::try_from(pos).map_err(|_| EgglogError::AllocFailed)?;
                delta_rel_head
                    .try_insert(rel, pos_u32)
                    .map_err(|_| EgglogError::AllocFailed)?;
            }

            // Collect newly derived facts & equality merges before mutating indices.
            let mut pending_facts =
                LinearGuard::new(CompactVec::<(Fact, FactDeriv)>::new(), |v| v.drop_with(alloc));
            let mut pending_eqs =
                LinearGuard::new(CompactVec::<(u32, u32, RuleId)>::new(), |v| v.drop_with(alloc));

            // 1. Evaluate Horn clauses semi-naively over `delta_rel_head`.
            for &clause in self.rules.as_slice() {
                let body_n = usize::from(clause.body_len).min(MAX_BODY_ATOMS);
                let mut d_pos = 0usize;
                while d_pos < body_n {
                    let delta_atom = clause.body[d_pos];
                    let mut d_cursor =
                        delta_rel_head.get(&delta_atom.rel).copied().unwrap_or(SENTINEL);
                    while d_cursor != SENTINEL {
                        self.charge_join(&mut join_steps, budget)?;
                        let d_idx = usize::try_from(d_cursor).map_err(|_| EgglogError::NotProvable)?;
                        let delta_fid = delta_min_id.checked_add(d_cursor)
                            .ok_or(EgglogError::AllocFailed)?;
                        d_cursor = *delta_rel_next.as_slice().get(d_idx).ok_or(EgglogError::NotProvable)?;

                        let mut env = [None::<u32>; MAX_RULE_VARS];
                        let fact = delta.get(d_idx).ok_or(EgglogError::NotProvable)?;
                        if !unify_atom(&delta_atom, fact, &mut env) {
                            continue;
                        }
                        let mut premises = [0u32; MAX_BODY_ATOMS];
                        premises[d_pos] = delta_fid;
                        let cfg = JoinCfg { delta_pos: d_pos, delta_min_id, budget };

                        self.eval_body_rest(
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
                        self.charge_join(&mut join_steps, budget)?;
                        let d_idx = usize::try_from(d_cursor).map_err(|_| EgglogError::NotProvable)?;
                        d_cursor = *delta_rel_next.as_slice().get(d_idx).ok_or(EgglogError::NotProvable)?;

                        let mut env = [None::<u32>; MAX_RULE_VARS];
                        let fact = delta.get(d_idx).ok_or(EgglogError::NotProvable)?;
                        if !unify_atom(&delta_atom, fact, &mut env) {
                            continue;
                        }
                        let cfg = JoinCfg { delta_pos: d_pos, delta_min_id, budget };
                        self.eval_eq_body_rest(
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
                if self.contains_fact(&fact) {
                    continue;
                }
                if u32::try_from(self.facts.len()).unwrap_or(u32::MAX) >= budget.max_facts {
                    return Err(EgglogError::FuelExhausted {
                        iterations,
                        facts: u32::try_from(self.facts.len()).unwrap_or(u32::MAX),
                        merges: self.egraph.merge_count(),
                        join_steps,
                    });
                }
                let _ = self.insert_fact(fact, deriv)?;
            }

            // Commit derived equalities into EGraph and run congruence closure rebuild.
            for &(lhs, rhs, rule_id) in pending_eqs.as_slice() {
                if !self.egraph.are_equal(lhs, rhs) {
                    if self.egraph.merge_count() >= budget.max_merges {
                        return Err(EgglogError::FuelExhausted {
                            iterations,
                            facts: u32::try_from(self.facts.len()).unwrap_or(u32::MAX),
                            merges: self.egraph.merge_count(),
                            join_steps,
                        });
                    }
                    self.add_eq_axiom(lhs, rhs, rule_id)?;
                }
            }
            let _ = self.egraph.rebuild(budget.max_merges)?;
            self.delta_start = delta_end;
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

    fn charge_join(&self, steps: &mut u64, budget: FuelBudget) -> Result<(), EgglogError> {
        if *steps >= budget.max_join_steps {
            return Err(EgglogError::FuelExhausted {
                iterations: 0,
                facts: u32::try_from(self.facts.len()).unwrap_or(u32::MAX),
                merges: self.egraph.merge_count(),
                join_steps: *steps,
            });
        }
        *steps += 1;
        Ok(())
    }

    fn eval_body_rest(
        &self,
        clause: &HornClause,
        cfg: &JoinCfg,
        atom_idx: usize,
        env: &[Option<u32>; MAX_RULE_VARS],
        premises: &mut [u32; MAX_BODY_ATOMS],
        join_steps: &mut u64,
        out: &mut LinearGuard<
            CompactVec<(Fact, FactDeriv)>,
            impl FnOnce(CompactVec<(Fact, FactDeriv)>),
        >,
    ) -> Result<(), EgglogError> using alloc: Alloc<'_> {
        let body_n = usize::from(clause.body_len).min(MAX_BODY_ATOMS);
        if atom_idx == body_n {
            // Check inequality guards `neq`.
            let neq_n = usize::from(clause.neq_len).min(MAX_NEQ_CONSTRAINTS);
            let mut g = 0usize;
            while g < neq_n {
                let (va, vb) = clause.neq[g];
                let a_val = env.get(usize::from(va)).and_then(|v| *v)
                    .ok_or(EgglogError::NotProvable)?;
                let b_val = env.get(usize::from(vb)).and_then(|v| *v)
                    .ok_or(EgglogError::NotProvable)?;
                if a_val == b_val {
                    return Ok(());
                }
                g += 1;
            }
            let head_fact = instantiate_atom(&clause.head, env).ok_or(EgglogError::NotProvable)?;
            if !self.fact_map.contains_key(&head_fact) {
                out.try_push(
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
            self.charge_join(join_steps, cfg.budget)?;
            let fid = cursor;
            let idx = usize::try_from(fid).map_err(|_| EgglogError::NotProvable)?;
            let links = match next_col {
                Some(col) => self.col_next_slice(col),
                None => self.rel_next.as_slice(),
            };
            cursor = *links.get(idx).ok_or(EgglogError::NotProvable)?;
            // Standard seminaive deduplication: atoms before `delta_pos` match only pre-delta
            // facts so no tuple combination is visited twice across delta positions.
            if atom_idx < cfg.delta_pos && fid >= cfg.delta_min_id {
                continue;
            }
            let fact = self.facts.as_slice().get(idx).ok_or(EgglogError::NotProvable)?;
            let mut next_env = *env;
            if unify_atom(&atom, fact, &mut next_env) {
                premises[atom_idx] = fid;
                self.eval_body_rest(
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

    fn eval_eq_body_rest(
        &self,
        rule: &EqUnionRule,
        cfg: &JoinCfg,
        atom_idx: usize,
        env: &[Option<u32>; MAX_RULE_VARS],
        join_steps: &mut u64,
        out: &mut LinearGuard<
            CompactVec<(u32, u32, RuleId)>,
            impl FnOnce(CompactVec<(u32, u32, RuleId)>),
        >,
    ) -> Result<(), EgglogError> using alloc: Alloc<'_> {
        let body_n = usize::from(rule.body_len).min(MAX_BODY_ATOMS);
        if atom_idx == body_n {
            let (Some(l), Some(r)) = (
                env.get(usize::from(rule.lhs_var)).and_then(|v| *v),
                env.get(usize::from(rule.rhs_var)).and_then(|v| *v),
            ) else {
                return Err(EgglogError::NotProvable);
            };
            if !self.egraph.are_equal(l, r) {
                out.try_push((l, r, rule.id))
                    .map_err(|_| EgglogError::AllocFailed)?;
            }
            return Ok(());
        }
        if atom_idx == cfg.delta_pos {
            return self.eval_eq_body_rest(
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
            self.charge_join(join_steps, cfg.budget)?;
            let fid = cursor;
            let idx = usize::try_from(fid).map_err(|_| EgglogError::NotProvable)?;
            let links = match next_col {
                Some(col) => self.col_next_slice(col),
                None => self.rel_next.as_slice(),
            };
            cursor = *links.get(idx).ok_or(EgglogError::NotProvable)?;
            if atom_idx < cfg.delta_pos && fid >= cfg.delta_min_id {
                continue;
            }
            let fact = self.facts.as_slice().get(idx).ok_or(EgglogError::NotProvable)?;
            let mut next_env = *env;
            if unify_atom(&atom, fact, &mut next_env) {
                self.eval_eq_body_rest(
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

    /// Choose the shortest bound chain. A common constant in the first column
    /// must not hide a selective key later in the atom.
    fn select_index(
        &self,
        atom: &Atom,
        env: &[Option<u32>; MAX_RULE_VARS],
    ) -> (u32, Option<usize>) {
        let arity = usize::from(atom.arity).min(MAX_ARITY);
        let mut best = None;
        let mut shortest = u32::MAX;
        let mut c = 0usize;
        while c < arity {
            let bound = match atom.args[c] {
                ArgPattern::Const(v) => Some(v),
                ArgPattern::Var(var) => env.get(usize::from(var)).and_then(|v| *v),
            };
            if let Some(val) = bound {
                let c_u8 = u8::try_from(c).unwrap_or(0);
                let (head, count) = self
                    .col_head
                    .get(&(atom.rel, c_u8, val))
                    .copied()
                    .unwrap_or((SENTINEL, 0));
                if count < shortest {
                    best = Some((head, Some(c)));
                    shortest = count;
                }
            }
            c += 1;
        }
        if let Some(chain) = best {
            return chain;
        }
        let head = self.rel_head.get(&atom.rel).copied().unwrap_or(SENTINEL);
        (head, None)
    }

    /// Extracts a self-contained, topologically ordered [`ProofTree`] for `target` using an
    /// iterative post-order DFS (zero recursion, DAG-deduplicated).
    pub fn extract_proof(
        &self,
        target: Fact,
    ) -> Result<Option<ProofTree>, EgglogError> using alloc: Alloc<'_> {
        let Some(&root_fid) = self.fact_map.get(&target) else {
            return Ok(None);
        };

        let mut steps = LinearGuard::new(CompactVec::<ProofStep>::new(), |v| v.drop_with(alloc));
        let mut emitted = LinearGuard::new(Map::<u32, u32>::new(), |m| m.drop_with(alloc));
        let mut stack = LinearGuard::new(CompactVec::<(u32, bool)>::new(), |v| v.drop_with(alloc));
        stack
            .try_push((root_fid, false))
            .map_err(|_| EgglogError::AllocFailed)?;

        while let Some((fid, expanded)) = stack.pop() {
            if emitted.contains_key(&fid) {
                continue;
            }
            let f_idx = usize::try_from(fid).map_err(|_| EgglogError::NotProvable)?;
            let deriv = *self.derivs.as_slice().get(f_idx).ok_or(EgglogError::NotProvable)?;
            if !expanded {
                stack
                    .try_push((fid, true))
                    .map_err(|_| EgglogError::AllocFailed)?;
                if let FactDeriv::Derived { premise_len, premises, .. } = deriv {
                    let n = usize::from(premise_len).min(MAX_BODY_ATOMS);
                    let mut i = n;
                    while i > 0 {
                        i -= 1;
                        let p = premises[i];
                        if !emitted.contains_key(&p) {
                            stack
                                .try_push((p, false))
                                .map_err(|_| EgglogError::AllocFailed)?;
                        }
                    }
                }
            } else {
                let fact = *self.facts.as_slice().get(f_idx).ok_or(EgglogError::NotProvable)?;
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
                    .try_push(ProofStep { fact, derivation: step_deriv })
                    .map_err(|_| EgglogError::AllocFailed)?;
                emitted
                    .try_insert(fid, step_idx)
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
    pub fn free(self) using alloc: Alloc<'_> {
        self.axioms.free();
        self.rule_ids.free();
        self.eq_rules.free();
        self.rules.free();
        self.col_next_3.free();
        self.col_next_2.free();
        self.col_next_1.free();
        self.col_next_0.free();
        self.col_head.free();
        self.rel_next.free();
        self.rel_head.free();
        self.fact_map.free();
        self.derivs.free();
        self.facts.free();
        self.egraph.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for EgglogEngine {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

impl ProofProducer for EgglogEngine {
    type Query = EgglogQuery;
    type Error = EgglogError;

    fn produce(
        &mut self,
        query: &Self::Query,
    ) -> Result<KernelProof, Self::Error> using alloc: Alloc<'_> {
        match *query {
            EgglogQuery::Fact(fact) => match self.extract_proof(fact)? {
                Some(tree) => Ok(KernelProof::Derivation(tree)),
                None => Err(EgglogError::NotProvable),
            },
            EgglogQuery::Equality { lhs, rhs } => match self.egraph.explain_eq(lhs, rhs)? {
                Some(eq_proof) => Ok(KernelProof::Equality(eq_proof)),
                None => Err(EgglogError::NotProvable),
            },
        }
    }
}
