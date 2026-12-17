//! Bounded E-Graph Equality Saturation simplifier (`EGraph<A>`, `simplify`, `simplify_with`).
//!
//! Represents equivalence classes of expression nodes with a union-find structure, applies
//! sound algebraic/trig/log/exp/power/distributive/factoring rewrites up to a strict node &
//! iteration budget (`bounded-progress`, rule 18), and extracts the minimum-cost DAG back into
//! [`ExprGraph`].

use core::alloc::Allocator;

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{DropWith, Erased, LinearGuard, cap::Vec, replace_linear, swap_linear};

use crate::{
    AlgebraError, ExprGraph, ExprId, Op, VarId, canonical_f64_bits, det_tanh, u32_to_usize,
    usize_to_u32,
};

/// E-class identifier inside an [`EGraph`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub struct EClassId(pub u32);

/// One e-node whose children are [`EClassId`]s rather than concrete [`ExprId`]s.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ENode {
    Const(u64),
    Var(VarId),
    Neg(EClassId),
    Add(EClassId, EClassId),
    Sub(EClassId, EClassId),
    Mul(EClassId, EClassId),
    Div(EClassId, EClassId),
    Pow(EClassId, EClassId),
    Sin(EClassId),
    Cos(EClassId),
    Tan(EClassId),
    Exp(EClassId),
    Ln(EClassId),
    Sqrt(EClassId),
    Tanh(EClassId),
    Abs(EClassId),
    Select(EClassId, EClassId, EClassId),
    Fma(EClassId, EClassId, EClassId),
}

/// Floating-point rewrite soundness policy (`autodiff.md`, "Floating point").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RewriteMode {
    /// Only identities that preserve IEEE-754 bit-exact semantics (`--x`, `x * 1`, `x / 1`,
    /// `x^1`, `x^2 = x*x`, commutativity of `+`/`*`, `select(c, x, x) -> x`, constant folding).
    /// Never applies `x * 0 -> 0`, `x - x -> 0`, `x / x -> 1`, reassociation, or FMA fusion.
    IeeeExact,
    /// Real-algebraic rewrites (factoring, associativity, `x * 0 -> 0`, `x / x -> 1`,
    /// `ln(exp(x)) -> x`, `sin² + cos² -> 1`, and FMA fusion under [`CostModel::CpuFma`] /
    /// [`CostModel::GpuTranscendental`]).
    FastMath,
}

/// Target extraction cost model for e-graph DAG extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostModel {
    /// General CPU cost model (default).
    Balanced,
    /// FMA-preferring CPU model (`a * b + c` fused into `fma(a, b, c)` at cost 4 vs 7).
    CpuFma,
    /// GPU/SPIR-V model heavily penalizing transcendentals (`sin`/`cos`/`exp`/`ln` = 32) and
    /// division (16) while favoring FMA (4).
    GpuTranscendental,
}

impl ENode {
    #[inline]
    fn as_const(self) -> Option<f64> {
        if let Self::Const(b) = self {
            Some(f64::from_bits(b))
        } else {
            None
        }
    }

    #[inline]
    fn op_cost(self, model: CostModel) -> u32 {
        match model {
            CostModel::Balanced => match self {
                Self::Const(_) | Self::Var(_) => 1,
                Self::Neg(_) | Self::Abs(_) => 2,
                Self::Add(_, _) | Self::Sub(_, _) => 3,
                Self::Mul(_, _) => 4,
                Self::Fma(_, _, _) => 5,
                Self::Div(_, _) => 6,
                Self::Select(_, _, _) => 5,
                Self::Sqrt(_) => 8,
                Self::Pow(_, _) => 10,
                Self::Sin(_) | Self::Cos(_) | Self::Tan(_) | Self::Exp(_) | Self::Ln(_) | Self::Tanh(_) => 12,
            },
            CostModel::CpuFma => match self {
                Self::Const(_) | Self::Var(_) => 1,
                Self::Neg(_) | Self::Abs(_) => 2,
                Self::Add(_, _) | Self::Sub(_, _) => 3,
                Self::Mul(_, _) | Self::Fma(_, _, _) => 4,
                Self::Select(_, _, _) => 5,
                Self::Div(_, _) => 8,
                Self::Sqrt(_) => 10,
                Self::Pow(_, _) => 14,
                Self::Sin(_) | Self::Cos(_) | Self::Tan(_) | Self::Exp(_) | Self::Ln(_) | Self::Tanh(_) => 16,
            },
            CostModel::GpuTranscendental => match self {
                Self::Const(_) | Self::Var(_) => 1,
                Self::Neg(_) | Self::Abs(_) => 2,
                Self::Add(_, _) | Self::Sub(_, _) => 3,
                Self::Mul(_, _) | Self::Fma(_, _, _) => 4,
                Self::Select(_, _, _) => 5,
                Self::Sqrt(_) => 12,
                Self::Div(_, _) => 16,
                Self::Pow(_, _) => 24,
                Self::Sin(_) | Self::Cos(_) | Self::Tan(_) | Self::Exp(_) | Self::Ln(_) | Self::Tanh(_) => 32,
            },
        }
    }
}

/// Options bounding e-graph saturation (`options-struct`, rule 83; `bounded-progress`, rule 18).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimplifyOpts {
    pub max_iters: usize,
    pub max_enodes: usize,
    pub mode: RewriteMode,
    pub cost_model: CostModel,
}

impl Default for SimplifyOpts {
    fn default() -> Self {
        Self {
            max_iters: 12,
            max_enodes: 4_096,
            mode: RewriteMode::FastMath,
            cost_model: CostModel::Balanced,
        }
    }
}

/// Statistics returned by [`simplify_with`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimplifyStats {
    pub iterations: usize,
    pub total_enodes: usize,
    pub cost_before: u32,
    pub cost_after: u32,
}

/// Minimal zero-dep e-graph over an explicit allocator `A` with O(1) SwissTable hashconsing.
pub struct EGraph<A: Allocator + Copy> {
    parent: Vec<u32>,
    classes: Vec<Vec<ENode>>,
    /// Canonical e-node -> canonical e-class hashcons table (O(1) lookup & O(E) congruence closure).
    hashcons: Map<ENode, EClassId, FixedState, A>,
    /// Canonical constant value per e-class (if any e-node in the class is `Const`).
    const_val: Vec<Option<f64>>,
    total_enodes: usize,
    alloc: A,
}

impl<A: Allocator + Copy> Drop for EGraph<A> {
    fn drop(&mut self) {
        let storage = &self.alloc;
        // Keep the other buffers and unvisited classes guarded if deallocation unwinds.
        let _constants = LinearGuard::new(replace_linear(&mut self.const_val, Vec::new()), |v| {
            v.drop_with_fn(storage, drop);
        });
        let _parents = LinearGuard::new(replace_linear(&mut self.parent, Vec::new()), |v| {
            v.drop_with_fn(storage, drop);
        });
        let mut classes = LinearGuard::new(replace_linear(&mut self.classes, Vec::new()), |v| {
            v.drop_with_fn(storage, |nodes| nodes.drop_with_fn(storage, drop));
        });
        while let Some(nodes) = classes.pop() {
            nodes.drop_with_fn(storage, drop);
        }
    }
}

impl<A: Allocator + Copy> EGraph<A> {
    pub fn new_in(alloc: A) -> Self {
        Self {
            parent: Vec::new(),
            classes: Vec::new(),
            hashcons: Map::new(MapOpts {
                hasher: FixedState,
                alloc: alloc,
                capacity: None,
            }),
            const_val: Vec::new(),
            total_enodes: 0,
            alloc,
        }
    }

    #[inline]
    fn class_nodes(&self, id: EClassId) -> &[ENode] {
        self.classes.get(u32_to_usize(id.0)).map(Vec::as_slice).unwrap_or(&[])
    }

    #[inline]
    fn class_len(&self, id: EClassId) -> usize {
        self.class_nodes(id).len()
    }

    #[inline]
    fn class_node(&self, id: EClassId, idx: usize) -> Option<ENode> {
        self.class_nodes(id).get(idx).copied()
    }

    #[inline]
    fn is_canonical_cid(&self, cid: usize) -> bool {
        self.parent.get(cid).copied() == Some(usize_to_u32(cid))
    }

    pub fn find(&self, mut id: EClassId) -> EClassId {
        while let Some(&p) = self.parent.get(u32_to_usize(id.0)) {
            if p == id.0 {
                break;
            }
            id = EClassId(p);
        }
        id
    }

    fn find_mut(&mut self, id: EClassId) -> EClassId {
        let root = self.find(id);
        let mut cur = id;
        while let Some(&p) = self.parent.get(u32_to_usize(cur.0)) {
            if p == root.0 {
                break;
            }
            if let Some(slot) = self.parent.get_mut(u32_to_usize(cur.0)) {
                *slot = root.0;
            }
            cur = EClassId(p);
        }
        root
    }

    fn canonicalize(&self, node: ENode) -> ENode {
        match node {
            ENode::Const(b) => ENode::Const(canonical_f64_bits(f64::from_bits(b))),
            ENode::Var(v) => ENode::Var(v),
            ENode::Neg(a) => ENode::Neg(self.find(a)),
            ENode::Add(a, b) => ENode::Add(self.find(a), self.find(b)),
            ENode::Sub(a, b) => ENode::Sub(self.find(a), self.find(b)),
            ENode::Mul(a, b) => ENode::Mul(self.find(a), self.find(b)),
            ENode::Div(a, b) => ENode::Div(self.find(a), self.find(b)),
            ENode::Pow(a, b) => ENode::Pow(self.find(a), self.find(b)),
            ENode::Sin(a) => ENode::Sin(self.find(a)),
            ENode::Cos(a) => ENode::Cos(self.find(a)),
            ENode::Tan(a) => ENode::Tan(self.find(a)),
            ENode::Exp(a) => ENode::Exp(self.find(a)),
            ENode::Ln(a) => ENode::Ln(self.find(a)),
            ENode::Sqrt(a) => ENode::Sqrt(self.find(a)),
            ENode::Tanh(a) => ENode::Tanh(self.find(a)),
            ENode::Abs(a) => ENode::Abs(self.find(a)),
            ENode::Select(c, t, e) => ENode::Select(self.find(c), self.find(t), self.find(e)),
            ENode::Fma(a, b, c) => ENode::Fma(self.find(a), self.find(b), self.find(c)),
        }
    }

    #[inline]
    fn lookup(&self, canon: ENode) -> Option<EClassId> {
        self.hashcons.get(&canon).copied().map(|cid| self.find(cid))
    }

    /// Returns the invalid class `EClassId(u32::MAX)` if no fresh ID remains.
    pub fn add(&mut self, node: ENode) -> EClassId {
        let canon = self.canonicalize(node);
        if let Some(existing) = self.lookup(canon) {
            return existing;
        }
        let cid = EClassId(usize_to_u32(self.parent.len()));
        if cid.0 == u32::MAX {
            return cid;
        }
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() {
            let mut list = crate::scratch(self.alloc);
            list.push(canon);
            self.classes.reserve(1);
            self.parent.push(cid.0);
            self.classes.push(LinearGuard::dismiss(list));
            self.const_val.push(canon.as_const());
        }
        self.hashcons.insert(canon, cid);
        self.total_enodes += 1;
        cid
    }

    pub fn add_const(&mut self, v: f64) -> EClassId {
        self.add(ENode::Const(canonical_f64_bits(v)))
    }

    pub fn union(&mut self, a: EClassId, b: EClassId) -> bool {
        let ra = self.find_mut(a);
        let rb = self.find_mut(b);
        if ra == rb || self.parent.get(u32_to_usize(ra.0)).is_none()
            || self.parent.get(u32_to_usize(rb.0)).is_none()
        {
            return false;
        }
        let (keep, merge) = if ra.0 < rb.0 { (ra, rb) } else { (rb, ra) };
        let keep_idx = u32_to_usize(keep.0);
        let merge_idx = u32_to_usize(merge.0);
        if keep_idx >= merge_idx {
            return false;
        }
        let Some(keep_len) = self.classes.get(keep_idx).map(Vec::len) else { return false };
        let Some(merge_len) = self.classes.get(merge_idx).map(Vec::len) else { return false };
        // Reserve in the eventual destination while both lists still belong to the graph.
        let (grow_idx, add_len) = if keep_len < merge_len {
            (merge_idx, keep_len)
        } else {
            (keep_idx, merge_len)
        };
        let storage = Erased::new(self.alloc);
        let Some(grow) = self.classes.get_mut_at(grow_idx) else { return false };
        with alloc = storage.handle() { grow.reserve(add_len); }
        let Some(parent) = self.parent.get_mut(merge_idx) else { return false };
        *parent = keep.0;
        let merge_const = self.const_val.get(merge_idx).copied().flatten();
        if let Some(keep_c) = self.const_val.get_mut(keep_idx).filter(|slot| slot.is_none()) {
            *keep_c = merge_const;
        }
        // Keep the minimum representative but move only the smaller node list.
        // Hashconsing already guarantees unique raw nodes across classes.
        let Some(slot) = self.classes.get_mut_at(merge_idx) else { return false };
        let mut src = replace_linear(slot, Vec::new());
        let Some(dst) = self.classes.get_mut_at(keep_idx) else {
            src.drop_with(storage.handle());
            return false;
        };
        if dst.len() < src.len() {
            swap_linear(dst, &mut src);
        }
        with alloc = storage.handle() { dst.extend_from_slice(src.as_slice()); }
        src.clear();
        let Some(slot) = self.classes.get_mut_at(merge_idx) else {
            src.drop_with(storage.handle());
            return false;
        };
        let placeholder = replace_linear(slot, src);
        placeholder.drop_with(storage.handle());
        true
    }

    /// Deterministic hashcons congruence closure: re-canonicalizes every live e-class in
    /// class-id order and merges any two classes whose canonicalized e-nodes collide in `hashcons`.
    fn rebuild(&mut self, budget: &mut RewriteBudget) -> Result<(), AlgebraError> {
        let mut changed = true;
        // A merge can invalidate the parent keys built in this pass. Only
        // report success after a pass with no merges, even for deep DAGs.
        while changed {
            changed = false;
            let nclasses = self.classes.len();
            budget.charge(nclasses)?;
            // A batch of unions can form a long chain of decreasing IDs. Compress
            // parents first so each immutable lookup in this pass takes one hop.
            for cid in 0..nclasses {
                self.find_mut(EClassId(usize_to_u32(cid)));
            }
            self.hashcons.clear();
            let storage = Erased::new(self.alloc);
            let mut merges = crate::scratch(self.alloc);

            for cid in 0..nclasses {
                if !self.is_canonical_cid(cid) {
                    continue;
                }
                let root = EClassId(usize_to_u32(cid));
                let mut dedup = crate::scratch(self.alloc);
                let len = self.class_len(root);
                for i in 0..len {
                    let Some(raw) = self.class_node(root, i) else {
                        break;
                    };
                    let c = self.canonicalize(raw);
                    if let Some(&prev) = self.hashcons.get(&c) {
                        let prev_root = self.find(prev);
                        if prev_root != root {
                            with alloc = storage.handle() { merges.push((prev_root, root)) };
                        }
                    } else {
                        self.hashcons.insert(c, root);
                        with alloc = storage.handle() { dedup.push(c) };
                    }
                }
                if let Some(slot) = self.classes.get_mut(cid) {
                    swap_linear(slot, &mut *dedup);
                }
            }
            for &(a, b) in merges.iter() {
                if self.union(a, b) {
                    changed = true;
                }
            }
        }
        Ok(())
    }

    fn is_const(&self, id: EClassId, val: f64) -> bool {
        self.const_of(id).map(canonical_f64_bits) == Some(canonical_f64_bits(val))
    }

    fn const_of(&self, id: EClassId) -> Option<f64> {
        let r = self.find(id);
        self.const_val.get(u32_to_usize(r.0)).copied().flatten()
    }

    // A candidate can add several nodes. Stop before each insertion at the cap
    // so completed rewrites still get merged.
    fn add_bounded(&mut self, node: ENode, limit: usize) -> Option<EClassId> {
        (self.total_enodes < limit).then(|| self.add(node))
    }

    fn add_const_bounded(&mut self, value: f64, limit: usize) -> Option<EClassId> {
        self.add_bounded(ENode::Const(canonical_f64_bits(value)), limit)
    }

    /// Run one equality-saturation rewrite pass over all live e-classes.
    fn saturate_once(
        &mut self,
        opts: SimplifyOpts,
        budget: &mut RewriteBudget,
    ) -> Result<bool, AlgebraError> {
        let SimplifyOpts { max_enodes, mode, cost_model, .. } = opts;
        let fast = mode == RewriteMode::FastMath;
        let fuse_fma = fast && matches!(cost_model, CostModel::CpuFma | CostModel::GpuTranscendental);
        let storage = Erased::new(self.alloc);
        let mut pending_unions = crate::scratch(self.alloc);
        let mut queue = |from, to| {
            with alloc = storage.handle() { pending_unions.push((from, to)) };
        };
        let nclasses = self.classes.len();

        budget.charge(nclasses)?;
        'classes: for cid in 0..nclasses {
            if self.total_enodes >= max_enodes {
                break;
            }
            if !self.is_canonical_cid(cid) {
                continue;
            }
            let me = EClassId(usize_to_u32(cid));
            let nlen = self.class_len(me);
            for i in 0..nlen {
                if self.total_enodes >= max_enodes {
                    break;
                }
                let Some(node) = self.class_node(me, i) else {
                    break;
                };
                match node {
                    ENode::Neg(a) => {
                        if let Some(ca) = self.const_of(a) {
                            let Some(c) = self.add_const_bounded(-ca, max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                        // -(-x) = x (IEEE-754 bit-exact)
                        let ra = self.find(a);
                        let alen = self.class_len(ra);
                        for j in 0..alen {
                            budget.charge(1)?;
                            if let Some(ENode::Neg(x)) = self.class_node(ra, j) {
                                queue(me, x);
                            }
                        }
                    }
                    ENode::Add(a, b) => {
                        if let (Some(ca), Some(cb)) = (self.const_of(a), self.const_of(b)) {
                            let Some(c) = self.add_const_bounded(ca + cb, max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                        // Commutativity: a + b = b + a (IEEE-754 exact for non-NaN payloads)
                        if a != b {
                            let Some(comm) = self.add_bounded(ENode::Add(b, a), max_enodes) else { break 'classes };
                            queue(me, comm);
                        }
                        if fast {
                            // x + 0 = x, 0 + x = x (not IEEE-exact for -0.0)
                            if self.is_const(b, 0.0) {
                                queue(me, a);
                            }
                            if self.is_const(a, 0.0) {
                                queue(me, b);
                            }
                            // x + x = 2 * x
                            if self.find(a) == self.find(b) {
                                let Some(two) = self.add_const_bounded(2.0, max_enodes) else {
                                    break 'classes;
                                };
                                let Some(mul) = self.add_bounded(ENode::Mul(two, a), max_enodes) else {
                                    break 'classes;
                                };
                                queue(me, mul);
                            }
                            // x + (-x) = 0
                            let rb = self.find(b);
                            let blen = self.class_len(rb);
                            for j in 0..blen {
                                budget.charge(1)?;
                                if let Some(ENode::Neg(x)) = self.class_node(rb, j) {
                                    if self.find(x) == self.find(a) {
                                        let Some(z) = self.add_const_bounded(0.0, max_enodes) else {
                                            break 'classes;
                                        };
                                        queue(me, z);
                                    }
                                }
                            }
                            // Factoring: (k * x) + (k * y) = k * (x + y)
                            // FMA fusion: (x * y) + b = fma(x, y, b)
                            // Pythagorean trig identity: sin(u)^2 + cos(u)^2 = 1
                            let ra = self.find(a);
                            let alen = self.class_len(ra);
                            for ai in 0..alen {
                                budget.charge(1)?;
                                let Some(an) = self.class_node(ra, ai) else {
                                    break;
                                };
                                let fma_mul = match an {
                                    ENode::Mul(x, y) if fuse_fma => Some((x, y)),
                                    ENode::Const(_)
                                    | ENode::Var(_)
                                    | ENode::Neg(_)
                                    | ENode::Sin(_)
                                    | ENode::Cos(_)
                                    | ENode::Tan(_)
                                    | ENode::Exp(_)
                                    | ENode::Ln(_)
                                    | ENode::Sqrt(_)
                                    | ENode::Tanh(_)
                                    | ENode::Abs(_)
                                    | ENode::Add(..)
                                    | ENode::Sub(..)
                                    | ENode::Mul(..)
                                    | ENode::Div(..)
                                    | ENode::Pow(..)
                                    | ENode::Select(..)
                                    | ENode::Fma(..) => None,
                                };
                                if let Some((x, y)) = fma_mul {
                                    let Some(f) = self.add_bounded(ENode::Fma(x, y, b), max_enodes) else {
                                        break 'classes;
                                    };
                                    queue(me, f);
                                }
                                for bi in 0..blen {
                                    budget.charge(1)?;
                                    let Some(bn) = self.class_node(rb, bi) else {
                                        break;
                                    };
                                    if let (ENode::Mul(k1, x), ENode::Mul(k2, y)) = (an, bn) {
                                        if self.find(k1) == self.find(k2) {
                                            let Some(sum) = self.add_bounded(ENode::Add(x, y), max_enodes) else {
                                                break 'classes;
                                            };
                                            let Some(fac) = self.add_bounded(ENode::Mul(k1, sum), max_enodes) else {
                                                break 'classes;
                                            };
                                            queue(me, fac);
                                        }
                                        if self.find(k1) == self.find(x)
                                            && self.find(k2) == self.find(y)
                                            && self.is_sin_cos_pair(k1, k2, budget)?
                                        {
                                            let Some(one) = self.add_const_bounded(1.0, max_enodes) else {
                                                break 'classes;
                                            };
                                            queue(me, one);
                                        }
                                    } else if let (ENode::Pow(p1, e1), ENode::Pow(p2, e2)) = (an, bn) {
                                        let is_pythag = self.is_const(e1, 2.0)
                                            && self.is_const(e2, 2.0)
                                            && self.is_sin_cos_pair(p1, p2, budget)?;
                                        if is_pythag {
                                            let Some(one) = self.add_const_bounded(1.0, max_enodes) else {
                                                break 'classes;
                                            };
                                            queue(me, one);
                                        }
                                    }
                                }
                            }
                            // Associativity: (x + y) + z = x + (y + z)
                            for ai in 0..alen {
                                budget.charge(1)?;
                                if let Some(ENode::Add(x, y)) = self.class_node(ra, ai) {
                                    let Some(yz) = self.add_bounded(ENode::Add(y, b), max_enodes) else {
                                        break 'classes;
                                    };
                                    let Some(assoc) = self.add_bounded(ENode::Add(x, yz), max_enodes) else {
                                        break 'classes;
                                    };
                                    queue(me, assoc);
                                }
                            }
                        }
                    }
                    ENode::Sub(a, b) => {
                        if let (Some(ca), Some(cb)) = (self.const_of(a), self.const_of(b)) {
                            let Some(c) = self.add_const_bounded(ca - cb, max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                        if fast {
                            if self.find(a) == self.find(b) {
                                let Some(z) = self.add_const_bounded(0.0, max_enodes) else {
                                    break 'classes;
                                };
                                queue(me, z);
                            }
                            if self.is_const(b, 0.0) {
                                queue(me, a);
                            }
                            if self.is_const(a, 0.0) {
                                let Some(nb) = self.add_bounded(ENode::Neg(b), max_enodes) else { break 'classes };
                                queue(me, nb);
                            }
                            // Factoring: (k * x) - (k * y) = k * (x - y)
                            // FMA fusion: (x * y) - b = fma(x, y, -b)
                            let ra = self.find(a);
                            let rb = self.find(b);
                            let alen = self.class_len(ra);
                            let blen = self.class_len(rb);
                            for ai in 0..alen {
                                budget.charge(1)?;
                                if let Some(ENode::Mul(k1, x)) = self.class_node(ra, ai) {
                                    if fuse_fma {
                                        let Some(nb) = self.add_bounded(ENode::Neg(b), max_enodes) else {
                                            break 'classes;
                                        };
                                        let Some(f) = self.add_bounded(ENode::Fma(k1, x, nb), max_enodes) else {
                                            break 'classes;
                                        };
                                        queue(me, f);
                                    }
                                    for bi in 0..blen {
                                        budget.charge(1)?;
                                        if let Some(ENode::Mul(k2, y)) = self.class_node(rb, bi) {
                                            if self.find(k1) == self.find(k2) {
                                                let Some(diff_xy) = self.add_bounded(ENode::Sub(x, y), max_enodes) else {
                                                    break 'classes;
                                                };
                                                let Some(fac) = self.add_bounded(ENode::Mul(k1, diff_xy), max_enodes) else {
                                                    break 'classes;
                                                };
                                                queue(me, fac);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ENode::Mul(a, b) => {
                        if let (Some(ca), Some(cb)) = (self.const_of(a), self.const_of(b)) {
                            let Some(c) = self.add_const_bounded(ca * cb, max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                        if self.is_const(a, 1.0) {
                            queue(me, b);
                        }
                        if self.is_const(b, 1.0) {
                            queue(me, a);
                        }
                        if a != b {
                            let Some(comm) = self.add_bounded(ENode::Mul(b, a), max_enodes) else { break 'classes };
                            queue(me, comm);
                        }
                        if fast {
                            if self.is_const(a, 0.0) || self.is_const(b, 0.0) {
                                let Some(z) = self.add_const_bounded(0.0, max_enodes) else {
                                    break 'classes;
                                };
                                queue(me, z);
                            }
                            // sqrt(x) * sqrt(x) = x
                            let ra = self.find(a);
                            if ra == self.find(b) {
                                let alen = self.class_len(ra);
                                for ai in 0..alen {
                                    budget.charge(1)?;
                                    if let Some(ENode::Sqrt(x)) = self.class_node(ra, ai) {
                                        queue(me, x);
                                    }
                                }
                            }
                            // Associativity: (x * y) * z = x * (y * z)
                            let alen = self.class_len(ra);
                            for ai in 0..alen {
                                budget.charge(1)?;
                                if let Some(ENode::Mul(x, y)) = self.class_node(ra, ai) {
                                    let Some(yz) = self.add_bounded(ENode::Mul(y, b), max_enodes) else {
                                        break 'classes;
                                    };
                                    let Some(assoc) = self.add_bounded(ENode::Mul(x, yz), max_enodes) else {
                                        break 'classes;
                                    };
                                    queue(me, assoc);
                                }
                            }
                        }
                    }
                    ENode::Div(a, b) => {
                        if let (Some(ca), Some(cb)) = (self.const_of(a), self.const_of(b)) {
                            if cb != 0.0 {
                                let Some(c) = self.add_const_bounded(ca / cb, max_enodes) else {
                                    break 'classes;
                                };
                                queue(me, c);
                            }
                        }
                        if self.is_const(b, 1.0) {
                            queue(me, a);
                        }
                        if fast {
                            if self.is_const(a, 0.0) {
                                let Some(z) = self.add_const_bounded(0.0, max_enodes) else {
                                    break 'classes;
                                };
                                queue(me, z);
                            }
                            if self.find(a) == self.find(b) {
                                let Some(one) = self.add_const_bounded(1.0, max_enodes) else {
                                    break 'classes;
                                };
                                queue(me, one);
                            }
                            // (x * y) / y = x
                            let ra = self.find(a);
                            let rb = self.find(b);
                            let alen = self.class_len(ra);
                            for ai in 0..alen {
                                budget.charge(1)?;
                                if let Some(ENode::Mul(x, y)) = self.class_node(ra, ai) {
                                    if self.find(y) == rb {
                                        queue(me, x);
                                    } else if self.find(x) == rb {
                                        queue(me, y);
                                    }
                                }
                            }
                        }
                    }
                    ENode::Pow(a, b) => {
                        if self.is_const(b, 1.0) {
                            queue(me, a);
                        }
                        if self.is_const(b, 2.0) {
                            let Some(sq) = self.add_bounded(ENode::Mul(a, a), max_enodes) else { break 'classes };
                            queue(me, sq);
                        }
                        if fast && self.is_const(b, 0.0) {
                            let Some(one) = self.add_const_bounded(1.0, max_enodes) else {
                                break 'classes;
                            };
                            queue(me, one);
                        }
                        if let (Some(ca), Some(cb)) = (self.const_of(a), self.const_of(b)) {
                            let Some(c) = self.add_const_bounded(blaze_math::pow(ca, cb), max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                    }
                    ENode::Ln(a) => {
                        if let Some(ca) = self.const_of(a) {
                            if ca > 0.0 {
                                let Some(c) = self.add_const_bounded(blaze_math::ln(ca), max_enodes) else {
                                    break 'classes;
                                };
                                queue(me, c);
                            }
                        }
                        if fast {
                            // ln(exp(x)) = x
                            let ra = self.find(a);
                            let alen = self.class_len(ra);
                            for ai in 0..alen {
                                budget.charge(1)?;
                                if let Some(ENode::Exp(x)) = self.class_node(ra, ai) {
                                    queue(me, x);
                                }
                            }
                        }
                    }
                    ENode::Exp(a) => {
                        if let Some(ca) = self.const_of(a) {
                            let Some(c) = self.add_const_bounded(blaze_math::exp(ca), max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                        if fast {
                            // exp(ln(x)) = x
                            let ra = self.find(a);
                            let alen = self.class_len(ra);
                            for ai in 0..alen {
                                budget.charge(1)?;
                                if let Some(ENode::Ln(x)) = self.class_node(ra, ai) {
                                    queue(me, x);
                                }
                            }
                        }
                    }
                    ENode::Sin(a) => {
                        if let Some(ca) = self.const_of(a) {
                            let Some(c) = self.add_const_bounded(blaze_math::sin(ca), max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                    }
                    ENode::Cos(a) => {
                        if let Some(ca) = self.const_of(a) {
                            let Some(c) = self.add_const_bounded(blaze_math::cos(ca), max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                    }
                    ENode::Tan(a) => {
                        if let Some(ca) = self.const_of(a) {
                            let Some(c) = self.add_const_bounded(blaze_math::tan(ca), max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                    }
                    ENode::Sqrt(a) => {
                        if let Some(ca) = self.const_of(a) {
                            if ca >= 0.0 {
                                let Some(c) = self.add_const_bounded(blaze_math::sqrt(ca), max_enodes) else {
                                    break 'classes;
                                };
                                queue(me, c);
                            }
                        }
                    }
                    ENode::Tanh(a) => {
                        if let Some(ca) = self.const_of(a) {
                            let Some(c) = self.add_const_bounded(det_tanh(ca), max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                    }
                    ENode::Abs(a) => {
                        if let Some(ca) = self.const_of(a) {
                            let Some(c) = self.add_const_bounded(blaze_math::abs(ca), max_enodes) else {
                                break 'classes;
                            };
                            queue(me, c);
                        }
                    }
                    ENode::Select(c, t, e) => {
                        if self.find(t) == self.find(e) {
                            queue(me, t);
                        } else if let Some(cv) = self.const_of(c) {
                            queue(me, if cv > 0.0 { t } else { e });
                        }
                    }
                    ENode::Fma(a, b, c) => {
                        if let (Some(ca), Some(cb), Some(cc)) =
                            (self.const_of(a), self.const_of(b), self.const_of(c))
                        {
                            let Some(v) = self.add_const_bounded(blaze_math::mul_add(ca, cb, cc), max_enodes) else {
                                break 'classes;
                            };
                            queue(me, v);
                        }
                    }
                    ENode::Const(_) | ENode::Var(_) => {}
                }
            }
        }

        let mut any = false;
        for &(a, b) in pending_unions.iter() {
            if self.union(a, b) {
                any = true;
            }
        }
        if any {
            self.rebuild(budget)?;
        }
        Ok(any)
    }

    fn is_sin_cos_pair(
        &self,
        p1: EClassId,
        p2: EClassId,
        budget: &mut RewriteBudget,
    ) -> Result<bool, AlgebraError> {
        let r1 = self.find(p1);
        let r2 = self.find(p2);
        for &n1 in self.class_nodes(r1).iter() {
            for &n2 in self.class_nodes(r2).iter() {
                budget.charge(1)?;
                if let (ENode::Sin(u), ENode::Cos(v)) | (ENode::Cos(u), ENode::Sin(v)) = (n1, n2) {
                    if self.find(u) == self.find(v) {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    /// Compute minimum tree-cost e-node for every live e-class via Bellman-Ford relaxation.
    fn compute_best(&self, model: CostModel, best: &mut [Option<ENode>]) -> Result<(), AlgebraError> {
        let n = self.classes.len();
        let inf = u32::MAX / 4;
        let mut costs = crate::filled_table(n, inf, self.alloc)?;
        let cost_of = |costs: &[u32], id: EClassId| -> u32 {
            costs.get(u32_to_usize(self.find(id).0)).copied().unwrap_or(inf)
        };
        let mut changed = true;
        let mut guard = 0usize;
        while changed && guard < 64 {
            changed = false;
            guard += 1;
            for cid in 0..n {
                if !self.is_canonical_cid(cid) {
                    continue;
                }
                let class_slice = self.classes.get(cid).map(Vec::as_slice).unwrap_or(&[]);
                for &node in class_slice.iter() {
                    let c = node.op_cost(model).saturating_add(match node {
                        ENode::Const(_) | ENode::Var(_) => 0,
                        ENode::Neg(a)
                        | ENode::Sin(a)
                        | ENode::Cos(a)
                        | ENode::Tan(a)
                        | ENode::Exp(a)
                        | ENode::Ln(a)
                        | ENode::Sqrt(a)
                        | ENode::Tanh(a)
                        | ENode::Abs(a) => cost_of(costs.as_slice(), a),
                        ENode::Add(a, b)
                        | ENode::Sub(a, b)
                        | ENode::Mul(a, b)
                        | ENode::Div(a, b)
                        | ENode::Pow(a, b) => cost_of(costs.as_slice(), a)
                            .saturating_add(cost_of(costs.as_slice(), b)),
                        ENode::Select(c, t, e) | ENode::Fma(c, t, e) => cost_of(costs.as_slice(), c)
                            .saturating_add(cost_of(costs.as_slice(), t))
                            .saturating_add(cost_of(costs.as_slice(), e)),
                    });
                    if costs.get(cid).copied().unwrap_or(inf) > c {
                        if let Some(slot) = costs.get_mut(cid) {
                            *slot = c;
                        }
                        if let Some(slot) = best.get_mut(cid) {
                            *slot = Some(node);
                        }
                        changed = true;
                    }
                }
            }
        }
        Ok(())
    }

    fn extract_into(
        &self,
        root: EClassId,
        best: &[Option<ENode>],
        g: &mut ExprGraph<A>,
        memo: &mut [Option<ExprId>],
    ) -> Option<ExprId> {
        enum Frame {
            Enter(EClassId),
            Build { idx: usize, node: ENode },
        }

        let storage = Erased::new(self.alloc);
        let mut frames = crate::scratch(self.alloc);
        let mut vals = crate::scratch(self.alloc);
        with alloc = storage.handle() { frames.push(Frame::Enter(root)) };

        while let Some(frame) = frames.pop() {
            match frame {
                Frame::Enter(id) => {
                    let r = self.find(id);
                    let idx = u32_to_usize(r.0);
                    if let Some(hit) = memo.get(idx).copied().flatten() {
                        with alloc = storage.handle() { vals.push(hit) };
                        continue;
                    }
                    // Positive node costs strictly decrease along every selected edge.
                    // An unpriced class (e.g. saturated tree cost) has no proven acyclic choice.
                    let node = best.get(idx).copied().flatten()?;
                    match node {
                        ENode::Const(b) => {
                            let eid = g.intern(Op::Const(b));
                            if let Some(slot) = memo.get_mut(idx) {
                                *slot = Some(eid);
                            }
                            with alloc = storage.handle() { vals.push(eid) };
                        }
                        ENode::Var(v) => {
                            let eid = g.intern(Op::Var(v));
                            if let Some(slot) = memo.get_mut(idx) {
                                *slot = Some(eid);
                            }
                            with alloc = storage.handle() { vals.push(eid) };
                        }
                        ENode::Neg(a)
                        | ENode::Sin(a)
                        | ENode::Cos(a)
                        | ENode::Tan(a)
                        | ENode::Exp(a)
                        | ENode::Ln(a)
                        | ENode::Sqrt(a)
                        | ENode::Tanh(a)
                        | ENode::Abs(a) => {
                            with alloc = storage.handle() {
                                frames.push(Frame::Build { idx, node });
                                frames.push(Frame::Enter(a));
                            }
                        }
                        ENode::Add(a, b)
                        | ENode::Sub(a, b)
                        | ENode::Mul(a, b)
                        | ENode::Div(a, b)
                        | ENode::Pow(a, b) => {
                            with alloc = storage.handle() {
                                frames.push(Frame::Build { idx, node });
                                frames.push(Frame::Enter(b));
                                frames.push(Frame::Enter(a));
                            }
                        }
                        ENode::Select(a, b, c) | ENode::Fma(a, b, c) => {
                            with alloc = storage.handle() {
                                frames.push(Frame::Build { idx, node });
                                frames.push(Frame::Enter(c));
                                frames.push(Frame::Enter(b));
                                frames.push(Frame::Enter(a));
                            }
                        }
                    }
                }
                Frame::Build { idx, node } => {
                    let eid = match node {
                        ENode::Const(b) => g.intern(Op::Const(b)),
                        ENode::Var(v) => g.intern(Op::Var(v)),
                        ENode::Neg(_) => {
                            let ea = vals.pop()?;
                            g.neg(ea)
                        }
                        ENode::Add(_, _) => {
                            let eb = vals.pop()?;
                            let ea = vals.pop()?;
                            g.add(ea, eb)
                        }
                        ENode::Sub(_, _) => {
                            let eb = vals.pop()?;
                            let ea = vals.pop()?;
                            g.sub(ea, eb)
                        }
                        ENode::Mul(_, _) => {
                            let eb = vals.pop()?;
                            let ea = vals.pop()?;
                            g.mul(ea, eb)
                        }
                        ENode::Div(_, _) => {
                            let eb = vals.pop()?;
                            let ea = vals.pop()?;
                            g.div(ea, eb)
                        }
                        ENode::Pow(_, _) => {
                            let eb = vals.pop()?;
                            let ea = vals.pop()?;
                            g.pow(ea, eb)
                        }
                        ENode::Sin(_) => {
                            let ea = vals.pop()?;
                            g.sin(ea)
                        }
                        ENode::Cos(_) => {
                            let ea = vals.pop()?;
                            g.cos(ea)
                        }
                        ENode::Tan(_) => {
                            let ea = vals.pop()?;
                            g.tan(ea)
                        }
                        ENode::Exp(_) => {
                            let ea = vals.pop()?;
                            g.exp(ea)
                        }
                        ENode::Ln(_) => {
                            let ea = vals.pop()?;
                            g.ln(ea)
                        }
                        ENode::Sqrt(_) => {
                            let ea = vals.pop()?;
                            g.sqrt(ea)
                        }
                        ENode::Tanh(_) => {
                            let ea = vals.pop()?;
                            g.tanh(ea)
                        }
                        ENode::Abs(_) => {
                            let ea = vals.pop()?;
                            g.abs(ea)
                        }
                        ENode::Select(_, _, _) => {
                            let ee = vals.pop()?;
                            let et = vals.pop()?;
                            let ec = vals.pop()?;
                            g.select(ec, et, ee)
                        }
                        ENode::Fma(_, _, _) => {
                            let ec = vals.pop()?;
                            let eb = vals.pop()?;
                            let ea = vals.pop()?;
                            g.fma(ea, eb, ec)
                        }
                    };
                    if let Some(slot) = memo.get_mut(idx) {
                        *slot = Some(eid);
                    }
                    with alloc = storage.handle() { vals.push(eid) };
                }
            }
        }
        vals.pop()
    }
}

/// Compute the tree-weighted operation cost of `root` in `g` under [`CostModel::Balanced`].
pub fn expr_cost<A: Allocator + Copy>(g: &ExprGraph<A>, root: ExprId) -> Result<u32, AlgebraError> {
    expr_cost_with(g, root, CostModel::Balanced)
}

/// Compute the tree-weighted operation cost of `root` in `g` under a specific [`CostModel`].
pub fn expr_cost_with<A: Allocator + Copy>(
    g: &ExprGraph<A>,
    root: ExprId,
    model: CostModel,
) -> Result<u32, AlgebraError> {
    let n = g.root_len(root)?;
    let mut memo = crate::filled_table(n, None, g.alloc())?;
    let dummy = EClassId(0);
    let get_c = |memo: &[Option<u32>], e: ExprId| -> u32 {
        memo.get(u32_to_usize(e.0)).copied().flatten().unwrap_or(0)
    };
    let storage = Erased::new(g.alloc());
    let mut stack = crate::scratch(g.alloc());
    with alloc = storage.handle() { stack.push((root, false)) };
    while let Some((id, ready)) = stack.pop() {
        let idx = u32_to_usize(id.0);
        if memo.get(idx).copied().flatten().is_some() {
            continue;
        }
        let op = g.node(id)?;
        if !ready {
            match op {
                Op::Const(_) | Op::Var(_) => {}
                Op::Neg(a)
                | Op::Sin(a)
                | Op::Cos(a)
                | Op::Tan(a)
                | Op::Exp(a)
                | Op::Ln(a)
                | Op::Sqrt(a)
                | Op::Tanh(a)
                | Op::Abs(a) => {
                    with alloc = storage.handle() {
                        stack.push((id, true));
                        stack.push((a, false));
                    }
                    continue;
                }
                Op::Add(a, b)
                | Op::Sub(a, b)
                | Op::Mul(a, b)
                | Op::Div(a, b)
                | Op::Pow(a, b) => {
                    with alloc = storage.handle() {
                        stack.push((id, true));
                        stack.push((b, false));
                        stack.push((a, false));
                    }
                    continue;
                }
                Op::Select(c, t, e) | Op::Fma(c, t, e) => {
                    with alloc = storage.handle() {
                        stack.push((id, true));
                        stack.push((e, false));
                        stack.push((t, false));
                        stack.push((c, false));
                    }
                    continue;
                }
            }
        }
        let base = match op {
            Op::Const(_) => ENode::Const(0).op_cost(model),
            Op::Var(v) => ENode::Var(v).op_cost(model),
            Op::Neg(_) => ENode::Neg(dummy).op_cost(model),
            Op::Add(_, _) => ENode::Add(dummy, dummy).op_cost(model),
            Op::Sub(_, _) => ENode::Sub(dummy, dummy).op_cost(model),
            Op::Mul(_, _) => ENode::Mul(dummy, dummy).op_cost(model),
            Op::Div(_, _) => ENode::Div(dummy, dummy).op_cost(model),
            Op::Pow(_, _) => ENode::Pow(dummy, dummy).op_cost(model),
            Op::Sin(_) => ENode::Sin(dummy).op_cost(model),
            Op::Cos(_) => ENode::Cos(dummy).op_cost(model),
            Op::Tan(_) => ENode::Tan(dummy).op_cost(model),
            Op::Exp(_) => ENode::Exp(dummy).op_cost(model),
            Op::Ln(_) => ENode::Ln(dummy).op_cost(model),
            Op::Sqrt(_) => ENode::Sqrt(dummy).op_cost(model),
            Op::Tanh(_) => ENode::Tanh(dummy).op_cost(model),
            Op::Abs(_) => ENode::Abs(dummy).op_cost(model),
            Op::Select(_, _, _) => ENode::Select(dummy, dummy, dummy).op_cost(model),
            Op::Fma(_, _, _) => ENode::Fma(dummy, dummy, dummy).op_cost(model),
        };
        let c = match op {
            Op::Const(_) | Op::Var(_) => base,
            Op::Neg(a)
            | Op::Sin(a)
            | Op::Cos(a)
            | Op::Tan(a)
            | Op::Exp(a)
            | Op::Ln(a)
            | Op::Sqrt(a)
            | Op::Tanh(a)
            | Op::Abs(a) => base.saturating_add(get_c(memo.as_slice(), a)),
            Op::Add(a, b)
            | Op::Sub(a, b)
            | Op::Mul(a, b)
            | Op::Div(a, b)
            | Op::Pow(a, b) => base
                .saturating_add(get_c(memo.as_slice(), a))
                .saturating_add(get_c(memo.as_slice(), b)),
            Op::Select(c, t, e) | Op::Fma(c, t, e) => base
                .saturating_add(get_c(memo.as_slice(), c))
                .saturating_add(get_c(memo.as_slice(), t))
                .saturating_add(get_c(memo.as_slice(), e)),
        };
        if let Some(slot) = memo.get_mut(idx) {
            *slot = Some(c);
        }
    }
    Ok(get_c(memo.as_slice(), root))
}

fn insert_expr<A: Allocator + Copy>(
    g: &ExprGraph<A>,
    root: ExprId,
    eg: &mut EGraph<A>,
    memo: &mut Vec<Option<EClassId>>,
) -> Result<EClassId, AlgebraError> {
    let get_cid = |memo: &[Option<EClassId>], e: ExprId| -> EClassId {
        memo.get(u32_to_usize(e.0)).copied().flatten().unwrap_or(EClassId(0))
    };
    let storage = Erased::new(g.alloc());
    let mut stack = crate::scratch(g.alloc());
    with alloc = storage.handle() { stack.push((root, false)) };
    while let Some((id, ready)) = stack.pop() {
        let idx = u32_to_usize(id.0);
        if memo.get(idx).copied().flatten().is_some() {
            continue;
        }
        let op = g.node(id)?;
        if !ready {
            match op {
                Op::Const(_) | Op::Var(_) => {}
                Op::Neg(a)
                | Op::Sin(a)
                | Op::Cos(a)
                | Op::Tan(a)
                | Op::Exp(a)
                | Op::Ln(a)
                | Op::Sqrt(a)
                | Op::Tanh(a)
                | Op::Abs(a) => {
                    with alloc = storage.handle() {
                        stack.push((id, true));
                        stack.push((a, false));
                    }
                    continue;
                }
                Op::Add(a, b)
                | Op::Sub(a, b)
                | Op::Mul(a, b)
                | Op::Div(a, b)
                | Op::Pow(a, b) => {
                    with alloc = storage.handle() {
                        stack.push((id, true));
                        stack.push((b, false));
                        stack.push((a, false));
                    }
                    continue;
                }
                Op::Select(c, t, e) | Op::Fma(c, t, e) => {
                    with alloc = storage.handle() {
                        stack.push((id, true));
                        stack.push((e, false));
                        stack.push((t, false));
                        stack.push((c, false));
                    }
                    continue;
                }
            }
        }
        let cid = match op {
            Op::Const(b) => eg.add(ENode::Const(b)),
            Op::Var(v) => eg.add(ENode::Var(v)),
            Op::Neg(a) => eg.add(ENode::Neg(get_cid(memo.as_slice(), a))),
            Op::Add(a, b) => eg.add(ENode::Add(
                get_cid(memo.as_slice(), a),
                get_cid(memo.as_slice(), b),
            )),
            Op::Sub(a, b) => eg.add(ENode::Sub(
                get_cid(memo.as_slice(), a),
                get_cid(memo.as_slice(), b),
            )),
            Op::Mul(a, b) => eg.add(ENode::Mul(
                get_cid(memo.as_slice(), a),
                get_cid(memo.as_slice(), b),
            )),
            Op::Div(a, b) => eg.add(ENode::Div(
                get_cid(memo.as_slice(), a),
                get_cid(memo.as_slice(), b),
            )),
            Op::Pow(a, b) => eg.add(ENode::Pow(
                get_cid(memo.as_slice(), a),
                get_cid(memo.as_slice(), b),
            )),
            Op::Sin(a) => eg.add(ENode::Sin(get_cid(memo.as_slice(), a))),
            Op::Cos(a) => eg.add(ENode::Cos(get_cid(memo.as_slice(), a))),
            Op::Tan(a) => eg.add(ENode::Tan(get_cid(memo.as_slice(), a))),
            Op::Exp(a) => eg.add(ENode::Exp(get_cid(memo.as_slice(), a))),
            Op::Ln(a) => eg.add(ENode::Ln(get_cid(memo.as_slice(), a))),
            Op::Sqrt(a) => eg.add(ENode::Sqrt(get_cid(memo.as_slice(), a))),
            Op::Tanh(a) => eg.add(ENode::Tanh(get_cid(memo.as_slice(), a))),
            Op::Abs(a) => eg.add(ENode::Abs(get_cid(memo.as_slice(), a))),
            Op::Select(c, t, e) => eg.add(ENode::Select(
                get_cid(memo.as_slice(), c),
                get_cid(memo.as_slice(), t),
                get_cid(memo.as_slice(), e),
            )),
            Op::Fma(a, b, c) => eg.add(ENode::Fma(
                get_cid(memo.as_slice(), a),
                get_cid(memo.as_slice(), b),
                get_cid(memo.as_slice(), c),
            )),
        };
        if let Some(slot) = memo.get_mut(idx) {
            *slot = Some(cid);
        }
    }
    Ok(get_cid(memo.as_slice(), root))
}

/// One node in a flat, `const`-constructible declarative e-graph pattern (`PatNode`).
/// Child indices refer to earlier elements of the pattern slice; the last element is the root.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PatNode {
    /// Pattern wildcard `?0..=?7` binding any e-class (repeated uses enforce equality!).
    Var(u8),
    /// Exact constant bits (`canonical_f64_bits(v)`).
    Const(u64),
    Neg(usize),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Div(usize, usize),
    Pow(usize, usize),
    Sin(usize),
    Cos(usize),
    Tan(usize),
    Exp(usize),
    Ln(usize),
    Sqrt(usize),
    Tanh(usize),
    Abs(usize),
    Fma(usize, usize, usize),
}

impl PatNode {
    pub(crate) fn children(self) -> [Option<usize>; 3] {
        match self {
            Self::Var(_) | Self::Const(_) => [None; 3],
            Self::Neg(a) | Self::Sin(a) | Self::Cos(a) | Self::Tan(a) | Self::Exp(a)
            | Self::Ln(a) | Self::Sqrt(a) | Self::Tanh(a) | Self::Abs(a) => [Some(a), None, None],
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) | Self::Div(a, b)
            | Self::Pow(a, b) => [Some(a), Some(b), None],
            Self::Fma(a, b, c) => [Some(a), Some(b), Some(c)],
        }
    }

    /// Every traversal step must decrease the pattern index, even on cyclic e-classes.
    pub(crate) fn is_postorder(pat: &[Self]) -> bool {
        pat.iter().enumerate().all(|(idx, node)| {
            node.children().into_iter().flatten().all(|child| child < idx)
        })
    }

    #[inline]
    pub const fn lit(v: f64) -> Self {
        Self::Const(canonical_f64_bits(v))
    }
}

/// Declarative, zero-allocation user-extensible e-graph rewrite rule `lhs => rhs`.
/// Both `lhs` and `rhs` are flat slices of [`PatNode`] whose last element is the pattern root.
#[derive(Clone, Copy, Debug)]
pub struct RewriteRule<'r> {
    pub name: &'r str,
    pub lhs: &'r [PatNode],
    pub rhs: &'r [PatNode],
}

/// Maximum number of pattern wildcards (`?0..=?7`) in one [`RewriteRule`].
const MAX_PAT_VARS: usize = 8;
/// Maximum e-matching substitutions collected per rule per e-class (`bounded-progress`).
const MAX_MATCHES_PER_CLASS: usize = 16;

type Subst = [Option<EClassId>; MAX_PAT_VARS];

/// Charge candidate scans and copied goals, including branches that never produce
/// a substitution. The node and match limits alone cannot bound unsuccessful work.
struct RewriteBudget {
    limit: usize,
    remaining: usize,
}

impl RewriteBudget {
    fn new(input_len: usize) -> Self {
        let limit = input_len.max(SimplifyOpts::default().max_enodes).saturating_mul(256);
        Self { limit, remaining: limit }
    }

    fn charge(&mut self, amount: usize) -> Result<(), AlgebraError> {
        self.remaining = self.remaining.checked_sub(amount)
            .ok_or(AlgebraError::SaturationBoundHit { limit: self.limit })?;
        Ok(())
    }
}

impl<A: Allocator + Copy> EGraph<A> {
    fn ematch_node(
        &self,
        pat: &[PatNode],
        pat_idx: usize,
        class_id: EClassId,
        out: &mut Vec<Subst>,
        budget: &mut RewriteBudget,
    ) -> Result<(), AlgebraError> {
        let storage = Erased::new(self.alloc);
        let mut goal_pool = crate::scratch(self.alloc);
        let mut work = crate::scratch(self.alloc);
        let mut scratch = crate::scratch(self.alloc);
        with alloc = storage.handle() {
            goal_pool.push((pat_idx, class_id));
            work.push(([None; MAX_PAT_VARS], 1));
        }

        while let Some((cur_subst, n_goals)) = work.pop() {
            if out.len() >= MAX_MATCHES_PER_CLASS {
                break;
            }
            budget.charge(1)?;
            if n_goals == 0 {
                with alloc = storage.handle() { out.push(cur_subst) };
                continue;
            }
            let Some((p_idx, c_id)) = goal_pool.pop() else {
                continue;
            };
            let rem = n_goals - 1;
            let base = goal_pool.len().saturating_sub(rem);
            let cid = self.find(c_id);
            let Some(&pnode) = pat.get(p_idx) else {
                goal_pool.truncate(base);
                continue;
            };
            match pnode {
                PatNode::Var(v) => {
                    let vi = usize::from(v);
                    let Some(&bound) = cur_subst.get(vi) else {
                        goal_pool.truncate(base);
                        continue;
                    };
                    match bound {
                        Some(prev) if self.find(prev) == cid => {
                            with alloc = storage.handle() { work.push((cur_subst, rem)) };
                        }
                        Some(_) => {
                            goal_pool.truncate(base);
                        }
                        None => {
                            let mut next = cur_subst;
                            if let Some(slot) = next.get_mut(vi) {
                                *slot = Some(cid);
                            }
                            with alloc = storage.handle() { work.push((next, rem)) };
                        }
                    }
                }
                PatNode::Const(bits) => {
                    if self.const_of(cid).map(canonical_f64_bits) == Some(bits) {
                        with alloc = storage.handle() { work.push((cur_subst, rem)) };
                    } else {
                        goal_pool.truncate(base);
                    }
                }
                PatNode::Neg(_) | PatNode::Sin(_) | PatNode::Cos(_) | PatNode::Tan(_)
                | PatNode::Exp(_) | PatNode::Ln(_) | PatNode::Sqrt(_) | PatNode::Tanh(_)
                | PatNode::Abs(_) | PatNode::Add(..) | PatNode::Sub(..) | PatNode::Mul(..)
                | PatNode::Div(..) | PatNode::Pow(..) | PatNode::Fma(..) => {
                    let node_pat = pnode;
                    budget.charge(rem)?;
                    scratch.clear();
                    for j in 0..rem {
                        if let Some(&g) = goal_pool.get(base + j) {
                            with alloc = storage.handle() { scratch.push(g) };
                        }
                    }
                    goal_pool.truncate(base);
                    for &enode in self.class_nodes(cid).iter().rev() {
                        budget.charge(1)?;
                        if let (PatNode::Neg(pa), ENode::Neg(ea))
                            | (PatNode::Sin(pa), ENode::Sin(ea))
                            | (PatNode::Cos(pa), ENode::Cos(ea))
                            | (PatNode::Tan(pa), ENode::Tan(ea))
                            | (PatNode::Exp(pa), ENode::Exp(ea))
                            | (PatNode::Ln(pa), ENode::Ln(ea))
                            | (PatNode::Sqrt(pa), ENode::Sqrt(ea))
                            | (PatNode::Tanh(pa), ENode::Tanh(ea))
                            | (PatNode::Abs(pa), ENode::Abs(ea)) = (node_pat, enode) {
                            budget.charge(rem)?;
                            with alloc = storage.handle() {
                                goal_pool.extend_from_slice(scratch.as_slice());
                                goal_pool.push((pa, ea));
                                work.push((cur_subst, rem + 1));
                            }
                        } else if let (PatNode::Add(pa, pb), ENode::Add(ea, eb))
                            | (PatNode::Sub(pa, pb), ENode::Sub(ea, eb))
                            | (PatNode::Mul(pa, pb), ENode::Mul(ea, eb))
                            | (PatNode::Div(pa, pb), ENode::Div(ea, eb))
                            | (PatNode::Pow(pa, pb), ENode::Pow(ea, eb)) = (node_pat, enode) {
                            budget.charge(rem)?;
                            with alloc = storage.handle() {
                                goal_pool.extend_from_slice(scratch.as_slice());
                                goal_pool.push((pb, eb));
                                goal_pool.push((pa, ea));
                                work.push((cur_subst, rem + 2));
                            }
                        } else if let (PatNode::Fma(pa, pb, pc), ENode::Fma(ea, eb, ec)) = (node_pat, enode) {
                            budget.charge(rem)?;
                            with alloc = storage.handle() {
                                goal_pool.extend_from_slice(scratch.as_slice());
                                goal_pool.push((pc, ec));
                                goal_pool.push((pb, eb));
                                goal_pool.push((pa, ea));
                                work.push((cur_subst, rem + 3));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn instantiate_pat(
        &mut self,
        pat: &[PatNode],
        root: usize,
        subst: &Subst,
        results: &mut [Option<EClassId>],
        max_enodes: usize,
    ) -> Option<EClassId> {
        results.fill(None);
        let storage = Erased::new(self.alloc);
        let mut stack = crate::scratch(self.alloc);
        with alloc = storage.handle() { stack.push((root, false)) };
        while let Some((idx, ready)) = stack.pop() {
            if results.get(idx).copied().flatten().is_some() {
                continue;
            }
            let &node = pat.get(idx)?;
            if !ready {
                with alloc = storage.handle() { stack.push((idx, true)) };
                for child in node.children().into_iter().rev().flatten() {
                    with alloc = storage.handle() { stack.push((child, false)) };
                }
                continue;
            }
            if self.total_enodes >= max_enodes && !matches!(node, PatNode::Var(_)) {
                return None;
            }
            let cid = match node {
                PatNode::Var(v) => subst.get(usize::from(v)).copied().flatten()?,
                PatNode::Const(bits) => self.add(ENode::Const(bits)),
                PatNode::Neg(a) => self.add(ENode::Neg(results.get(a).copied().flatten()?)),
                PatNode::Add(a, b) => self.add(ENode::Add(
                    results.get(a).copied().flatten()?,
                    results.get(b).copied().flatten()?,
                )),
                PatNode::Sub(a, b) => self.add(ENode::Sub(
                    results.get(a).copied().flatten()?,
                    results.get(b).copied().flatten()?,
                )),
                PatNode::Mul(a, b) => self.add(ENode::Mul(
                    results.get(a).copied().flatten()?,
                    results.get(b).copied().flatten()?,
                )),
                PatNode::Div(a, b) => self.add(ENode::Div(
                    results.get(a).copied().flatten()?,
                    results.get(b).copied().flatten()?,
                )),
                PatNode::Pow(a, b) => self.add(ENode::Pow(
                    results.get(a).copied().flatten()?,
                    results.get(b).copied().flatten()?,
                )),
                PatNode::Sin(a) => self.add(ENode::Sin(results.get(a).copied().flatten()?)),
                PatNode::Cos(a) => self.add(ENode::Cos(results.get(a).copied().flatten()?)),
                PatNode::Tan(a) => self.add(ENode::Tan(results.get(a).copied().flatten()?)),
                PatNode::Exp(a) => self.add(ENode::Exp(results.get(a).copied().flatten()?)),
                PatNode::Ln(a) => self.add(ENode::Ln(results.get(a).copied().flatten()?)),
                PatNode::Sqrt(a) => self.add(ENode::Sqrt(results.get(a).copied().flatten()?)),
                PatNode::Tanh(a) => self.add(ENode::Tanh(results.get(a).copied().flatten()?)),
                PatNode::Abs(a) => self.add(ENode::Abs(results.get(a).copied().flatten()?)),
                PatNode::Fma(a, b, c) => self.add(ENode::Fma(
                    results.get(a).copied().flatten()?,
                    results.get(b).copied().flatten()?,
                    results.get(c).copied().flatten()?,
                )),
            };
            if let Some(slot) = results.get_mut(idx) {
                *slot = Some(cid);
            }
        }
        results.get(root).copied().flatten()
    }

    fn apply_custom_rules(
        &mut self,
        rules: &[RewriteRule<'_>],
        max_enodes: usize,
        budget: &mut RewriteBudget,
    ) -> Result<bool, AlgebraError> {
        if rules.is_empty() || self.total_enodes >= max_enodes {
            return Ok(false);
        }
        let storage = Erased::new(self.alloc);
        let mut pending = crate::scratch(self.alloc);
        let nclasses = self.classes.len();
        budget.charge(rules.len())?;
        for rule in rules {
            if self.total_enodes >= max_enodes {
                break;
            }
            budget.charge(rule.lhs.len().saturating_add(rule.rhs.len()))?;
            if rule.lhs.is_empty() || rule.rhs.is_empty()
                || !PatNode::is_postorder(rule.lhs) || !PatNode::is_postorder(rule.rhs)
            {
                continue;
            }
            let lhs_root = rule.lhs.len() - 1;
            let rhs_root = rule.rhs.len() - 1;
            let mut results = crate::filled_table(rule.rhs.len(), None, self.alloc)?;
            let mut matches = crate::scratch(self.alloc);
            budget.charge(nclasses)?;
            for cid in 0..nclasses {
                if self.total_enodes >= max_enodes {
                    break;
                }
                if !self.is_canonical_cid(cid) {
                    continue;
                }
                let me = EClassId(usize_to_u32(cid));
                matches.clear();
                self.ematch_node(rule.lhs, lhs_root, me, &mut matches, budget)?;
                for subst in matches.iter() {
                    if self.total_enodes >= max_enodes {
                        break;
                    }
                    budget.charge(rule.rhs.len())?;
                    if let Some(rhs_cid) = self.instantiate_pat(
                        rule.rhs, rhs_root, subst, results.as_mut_slice(), max_enodes,
                    ) {
                        with alloc = storage.handle() { pending.push((me, rhs_cid)) };
                    }
                }
            }
        }
        let mut any = false;
        for &(a, b) in pending.iter() {
            if self.union(a, b) {
                any = true;
            }
        }
        if any {
            self.rebuild(budget)?;
        }
        Ok(any)
    }
}

/// Simplify `root` using bounded e-graph equality saturation with default options.
pub fn simplify<A: Allocator + Copy>(
    g: &mut ExprGraph<A>,
    root: ExprId,
) -> Result<ExprId, AlgebraError> {
    let (id, _) = simplify_with_rules(g, root, SimplifyOpts::default(), &[])?;
    Ok(id)
}

/// Simplify `root` with explicit [`SimplifyOpts`], returning the simplified [`ExprId`] and stats.
pub fn simplify_with<A: Allocator + Copy>(
    g: &mut ExprGraph<A>,
    root: ExprId,
    opts: SimplifyOpts,
) -> Result<(ExprId, SimplifyStats), AlgebraError> {
    simplify_with_rules(g, root, opts, &[])
}

/// Simplify `root` with explicit [`SimplifyOpts`] and declarative [`RewriteRule`]s.
/// Returns [`AlgebraError::SaturationBoundHit`] if the cumulative search work
/// exceeds 256 times the larger of the initial node count and the default node cap.
/// This also bounds searches that keep generating candidates without new nodes.
pub fn simplify_with_rules<A: Allocator + Copy>(
    g: &mut ExprGraph<A>,
    root: ExprId,
    opts: SimplifyOpts,
    custom_rules: &[RewriteRule<'_>],
) -> Result<(ExprId, SimplifyStats), AlgebraError> {
    let cost_before = expr_cost_with(g, root, opts.cost_model)?;
    let n = g.root_len(root)?;
    let mut eg = EGraph::new_in(g.alloc());
    let mut memo = crate::filled_table(n, None, g.alloc())?;
    let root_cid = insert_expr(g, root, &mut eg, &mut memo)?;

    let mut budget = RewriteBudget::new(eg.total_enodes);
    let mut iterations = 0usize;
    for _ in 0..opts.max_iters {
        iterations += 1;
        let builtin_changed = eg.saturate_once(opts, &mut budget)?;
        let custom_changed = eg.apply_custom_rules(custom_rules, opts.max_enodes, &mut budget)?;
        if !builtin_changed && !custom_changed {
            break;
        }
    }

    // A false equality contaminates every parent through congruence. Keep the original DAG
    // when real-algebra rewrites encounter a known pole, non-finite value or conflicting facts.
    let invalid = eg.classes.iter().enumerate().any(|(idx, nodes)| {
        nodes.iter().any(|&node| match node {
            ENode::Const(bits) => {
                let v = f64::from_bits(bits);
                !v.is_finite() || !eg.is_const(EClassId(usize_to_u32(idx)), v)
            }
            // Both signed zeros are poles, even though they have distinct keys.
            ENode::Div(_, b) => eg.const_of(b) == Some(0.0),
            ENode::Ln(a) => eg.const_of(a).is_some_and(|v| v <= 0.0),
            ENode::Sqrt(a) => eg.const_of(a).is_some_and(|v| v < 0.0),
            ENode::Var(_) | ENode::Neg(_) | ENode::Add(..) | ENode::Sub(..) | ENode::Mul(..)
            | ENode::Pow(..) | ENode::Sin(_) | ENode::Cos(_) | ENode::Tan(_) | ENode::Exp(_)
            | ENode::Tanh(_) | ENode::Abs(_) | ENode::Select(..) | ENode::Fma(..) => false,
        })
    });
    let extracted = if invalid {
        root
    } else {
        let mut best = crate::filled_table(eg.classes.len(), None, eg.alloc)?;
        eg.compute_best(opts.cost_model, best.as_mut_slice())?;
        let mut extracted_ids = crate::filled_table(best.len(), None, g.alloc())?;
        eg.extract_into(root_cid, best.as_slice(), g, extracted_ids.as_mut_slice()).unwrap_or(root)
    };
    let cost_after = expr_cost_with(g, extracted, opts.cost_model)?;
    let chosen = if cost_after <= cost_before { extracted } else { root };
    let final_cost = cost_after.min(cost_before);

    Ok((
        chosen,
        SimplifyStats {
            iterations,
            total_enodes: eg.total_enodes,
            cost_before,
            cost_after: final_cost,
        },
    ))
}
