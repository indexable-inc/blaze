//! Structured algebraic e-graph rewrite & equality-saturation pass over [`ComputeGraph`].
//!
//! Preserves numeric contracts (`NumericPolicy`) as hard admissibility guards:
//! - **Rule 1 (Map-Reduce Fusion):** `Reduce(Map(x, op), monoid)` → `FusedMapReduce(x, op, monoid)`,
//!   eliminating the intermediate HBM buffer while preserving bit-identical evaluation order.
//! - **Rule 2 (Online-Softmax FlashAttention Fusion):**
//!   `MatMul(Softmax([Mask/Scale](MatMul(Q, K^T))), V)` → `FusedFlashAttention(Q, K, V, ...)`
//!   **ONLY IF** every node in the matched chain satisfies [`NumericPolicy::allows_online_fusion`].
//!   Otherwise refuses fusion and records `refused_by_numeric_contract += 1`.
//! - **Rule 3 (Dead Intermediate Elimination):** marks unreachable intermediate nodes dead so
//!   eliminated $O(N^2)$ attention matrices and map temporaries drop out of HBM traffic.

use blaze_own::{AVec, Alloc};

use crate::ir::{ComputeGraph, ComputeNode, ComputeOp, ElemOp, MonoidOp, NodeId, Shape};

/// Hard iteration bound for equality saturation (`bounded-progress`, Rule 18).
pub const MAX_SATURATION_ROUNDS: usize = 16;

/// Equivalence-class identifier inside [`EGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct EClassId(pub u32);

/// Summary statistics returned by [`optimize_graph`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RewriteStats {
    /// Number of `Map -> Reduce` pairs fused into [`ComputeOp::FusedMapReduce`].
    pub map_reduce_fused: u32,
    /// Number of `Map -> Stencil2d` pairs fused into [`ComputeOp::FusedMapStencil`].
    pub map_stencil_fused: u32,
    /// Number of attention chains fused into [`ComputeOp::FusedFlashAttention`].
    pub flash_attention_fused: u32,
    /// Number of candidate online-softmax fusions rejected due to [`crate::ir::NumericPolicy`].
    pub refused_by_numeric_contract: u32,
    /// Total HBM bytes eliminated by fusion + dead intermediate elimination.
    pub hbm_bytes_saved: u64,
}

/// Compact union-find + cost-selected equivalence classes over CIR nodes.
#[derive(Debug)]
pub struct EGraph<'a> {
    parent: AVec<'a, u32>,
    best_node: AVec<'a, ComputeNode>,
    best_cost: AVec<'a, u64>,
}

impl<'a> EGraph<'a> {
    /// Initializes one equivalence class per node in `graph` seeded with its HBM cost.
    pub fn from_graph(graph: &ComputeGraph<'_>, alloc: Alloc<'a>) -> Self {
        let n = graph.nodes().len();
        let mut parent = AVec::with_capacity_in(n, alloc);
        let mut best_node = AVec::with_capacity_in(n, alloc);
        let mut best_cost = AVec::with_capacity_in(n, alloc);

        for (idx, &node) in graph.nodes().iter().enumerate() {
            parent.push(idx as u32);
            best_node.push(node);
            let cost = if graph.is_dead(NodeId(idx as u32)) {
                0
            } else {
                graph.node_hbm_bytes(&node)
            };
            best_cost.push(cost);
        }

        Self { parent, best_node, best_cost }
    }

    /// Finds the canonical [`EClassId`] representative with path compression.
    pub fn find(&mut self, mut id: EClassId) -> EClassId {
        let mut root = id.0;
        while self.parent[root as usize] != root {
            root = self.parent[root as usize];
        }
        while self.parent[id.0 as usize] != root {
            let next = self.parent[id.0 as usize];
            self.parent[id.0 as usize] = root;
            id = EClassId(next);
        }
        EClassId(root)
    }

    /// Unions two equivalence classes, retaining the lower-cost representative.
    pub fn union(&mut self, a: EClassId, b: EClassId) -> EClassId {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return ra;
        }
        if self.best_cost[rb.0 as usize] < self.best_cost[ra.0 as usize] {
            self.best_node[ra.0 as usize] = self.best_node[rb.0 as usize];
            self.best_cost[ra.0 as usize] = self.best_cost[rb.0 as usize];
        }
        self.parent[rb.0 as usize] = ra.0;
        ra
    }

    /// Proposes an algebraically equivalent candidate e-node for class `class` with total HBM cost
    /// `candidate_cost`, replacing the class's extracted representative iff strictly cheaper.
    pub fn offer_equivalent(
        &mut self,
        class: EClassId,
        candidate: ComputeNode,
        candidate_cost: u64,
    ) -> bool {
        let root = self.find(class);
        let idx = root.0 as usize;
        if candidate_cost < self.best_cost[idx] {
            self.best_node[idx] = candidate;
            self.best_cost[idx] = candidate_cost;
            true
        } else {
            false
        }
    }

    /// Returns the lowest-cost extracted [`ComputeNode`] for `class`.
    pub fn best_for(&mut self, class: EClassId) -> ComputeNode {
        let root = self.find(class);
        self.best_node[root.0 as usize]
    }
}

/// Runs bounded algebraic equality saturation, cost-based extraction, and dead intermediate
/// elimination on `graph`.
pub fn optimize_graph(graph: &mut ComputeGraph<'_>) -> RewriteStats {
    let alloc = graph.allocator();
    let hbm_before = graph.estimated_hbm_bytes();
    let n = graph.nodes().len();

    let mut stats = RewriteStats::default();
    if n == 0 {
        return stats;
    }

    let mut egraph = EGraph::from_graph(graph, alloc);
    let mut refused_seen = AVec::from_elem_in(false, n, alloc);

    for _round in 0..MAX_SATURATION_ROUNDS {
        let mut changed = false;

        // Rule 2: Online-Softmax FlashAttention Fusion (checked before map-reduce so optional
        // attention scale/mask maps stay part of the attention chain).
        for idx in 0..n {
            let id = NodeId(idx as u32);
            if graph.is_dead(id) {
                continue;
            }
            match match_flash_attention(graph, id) {
                AttentionMatch::None => {}
                AttentionMatch::RefusedByContract => {
                    if !refused_seen[idx] {
                        refused_seen[idx] = true;
                        stats.refused_by_numeric_contract += 1;
                    }
                }
                AttentionMatch::Candidate { fused, unfused_chain_hbm, fused_hbm } => {
                    // Mirage LAX fast pre-filter on compact graphs before committing the rewrite.
                    let lax_ok = !should_run_inline_lax(graph)
                        || matches!(
                            LaxFieldEval::verify_candidate_node(
                                graph,
                                id,
                                fused,
                                2,
                                0x517c_c1b7_2722_0a95,
                                alloc,
                            ),
                            LaxVerifyResult::Equivalent { .. }
                        );
                    if !lax_ok {
                        continue;
                    }
                    let class = EClassId(id.0);
                    // Record the chain's full unfused HBM cost in the class so extraction compares
                    // the fused kernel against the full materialized attention chain.
                    let root = egraph.find(class);
                    if unfused_chain_hbm > egraph.best_cost[root.0 as usize] {
                        egraph.best_cost[root.0 as usize] = unfused_chain_hbm;
                    }
                    if egraph.offer_equivalent(class, fused, fused_hbm) {
                        let best = egraph.best_for(class);
                        graph.replace_node(id, best);
                        stats.flash_attention_fused += 1;
                        changed = true;
                    }
                }
            }
        }

        // Rule 1: Map-Reduce Fusion.
        for idx in 0..n {
            let id = NodeId(idx as u32);
            if graph.is_dead(id) {
                continue;
            }
            if let Some((fused, unfused_hbm, fused_hbm)) = match_map_reduce(graph, id) {
                let class = EClassId(id.0);
                let root = egraph.find(class);
                if unfused_hbm > egraph.best_cost[root.0 as usize] {
                    egraph.best_cost[root.0 as usize] = unfused_hbm;
                }
                if egraph.offer_equivalent(class, fused, fused_hbm) {
                    let best = egraph.best_for(class);
                    graph.replace_node(id, best);
                    stats.map_reduce_fused += 1;
                    changed = true;
                }
            }
        }

        // Rule 1b: Map-Stencil Fusion (`Stencil2d(Map(x, op)) -> FusedMapStencil(x, op, ...)`).
        for idx in 0..n {
            let id = NodeId(idx as u32);
            if graph.is_dead(id) {
                continue;
            }
            if let Some((fused, unfused_hbm, fused_hbm)) = match_map_stencil(graph, id) {
                let class = EClassId(id.0);
                let root = egraph.find(class);
                if unfused_hbm > egraph.best_cost[root.0 as usize] {
                    egraph.best_cost[root.0 as usize] = unfused_hbm;
                }
                if egraph.offer_equivalent(class, fused, fused_hbm) {
                    let best = egraph.best_for(class);
                    graph.replace_node(id, best);
                    stats.map_stencil_fused += 1;
                    changed = true;
                }
            }
        }

        if !changed {
            break;
        }
    }

    // Rule 3: Dead Intermediate Elimination (backward reachability from graph outputs).
    eliminate_dead_intermediates(graph);

    let hbm_after = graph.estimated_hbm_bytes();
    stats.hbm_bytes_saved = hbm_before.saturating_sub(hbm_after);
    stats
}

enum AttentionMatch {
    None,
    RefusedByContract,
    Candidate { fused: ComputeNode, unfused_chain_hbm: u64, fused_hbm: u64 },
}

/// Matches `MatMul(Softmax([optional NegInfMask / Scale](MatMul(Q, K^T))), V)`.
fn match_flash_attention(graph: &ComputeGraph<'_>, pv_id: NodeId) -> AttentionMatch {
    let nodes = graph.nodes();
    let pv_node = nodes[pv_id.index()];

    let ComputeOp::MatMul {
        lhs: p_id,
        rhs: v_id,
        m: pv_m,
        n: pv_n,
        k: pv_k,
        transpose_rhs: false,
    } = pv_node.op
    else {
        return AttentionMatch::None;
    };

    let Some(p_node) = nodes.get(p_id.index()).copied() else {
        return AttentionMatch::None;
    };
    let ComputeOp::Softmax { input: mut cur_id, axis: 1, rows: sm_rows, cols: sm_cols } = p_node.op
    else {
        return AttentionMatch::None;
    };
    if sm_rows != pv_m || sm_cols != pv_k {
        return AttentionMatch::None;
    }

    let mut all_allow_online =
        pv_node.policy.allows_online_fusion() && p_node.policy.allows_online_fusion();
    let mut unfused_chain_hbm =
        graph.node_hbm_bytes(&pv_node).saturating_add(graph.node_hbm_bytes(&p_node));

    let mut scale_bits = 1.0_f32.to_bits();
    let mut saw_scale = false;
    let mut causal = false;

    // Walk at most 2 optional elementwise pre-softmax modifiers (Scale and/or NegInfMask).
    for _ in 0..2 {
        let Some(cur_node) = nodes.get(cur_id.index()).copied() else {
            return AttentionMatch::None;
        };
        match cur_node.op {
            ComputeOp::Map { inputs: [prev, _], arity: 1, kind: ElemOp::NegInfMask, .. }
                if !causal =>
            {
                // If scaling was applied AFTER masking, fusing scale-before-mask is only sound
                // when scale > 0 (multiplying -inf by <= 0 would produce +inf or NaN).
                if saw_scale {
                    let s = f32::from_bits(scale_bits);
                    if !s.is_finite() || s <= 0.0 {
                        return AttentionMatch::None;
                    }
                }
                causal = true;
                all_allow_online &= cur_node.policy.allows_online_fusion();
                unfused_chain_hbm =
                    unfused_chain_hbm.saturating_add(graph.node_hbm_bytes(&cur_node));
                cur_id = prev;
            }
            ComputeOp::Map { inputs: [prev, _], arity: 1, kind: ElemOp::Scale(bits), .. }
                if !saw_scale =>
            {
                if !f32::from_bits(bits).is_finite() {
                    return AttentionMatch::None;
                }
                scale_bits = bits;
                saw_scale = true;
                all_allow_online &= cur_node.policy.allows_online_fusion();
                unfused_chain_hbm =
                    unfused_chain_hbm.saturating_add(graph.node_hbm_bytes(&cur_node));
                cur_id = prev;
            }
            _ => break,
        }
    }

    let Some(qk_node) = nodes.get(cur_id.index()).copied() else {
        return AttentionMatch::None;
    };
    let ComputeOp::MatMul {
        lhs: q_id,
        rhs: k_id,
        m: qk_m,
        n: qk_n,
        k: qk_k,
        transpose_rhs: true,
    } = qk_node.op
    else {
        return AttentionMatch::None;
    };

    // Self-attention dimension contract: Q, K, V are all [seq_len, head_dim].
    if qk_m == 0 || qk_k == 0 || qk_m != qk_n || qk_m != pv_m || qk_n != pv_k || qk_k != pv_n {
        return AttentionMatch::None;
    }
    let seq_len = qk_m;
    let head_dim = qk_k;
    let expected_qkv = Shape::d2(seq_len, head_dim);
    for dep in [q_id, k_id, v_id] {
        let Some(dn) = nodes.get(dep.index()) else {
            return AttentionMatch::None;
        };
        if dn.shape != expected_qkv || dn.ty != pv_node.ty {
            return AttentionMatch::None;
        }
    }

    all_allow_online &= qk_node.policy.allows_online_fusion();
    if !all_allow_online {
        return AttentionMatch::RefusedByContract;
    }

    unfused_chain_hbm = unfused_chain_hbm.saturating_add(graph.node_hbm_bytes(&qk_node));
    let tile_k = choose_sram_tile_k(seq_len, head_dim);
    let fused = ComputeNode {
        op: ComputeOp::FusedFlashAttention {
            q: q_id,
            k: k_id,
            v: v_id,
            seq_len,
            head_dim,
            causal,
            tile_k,
            scale_bits,
        },
        shape: pv_node.shape,
        ty: pv_node.ty,
        policy: pv_node.policy,
    };
    let fused_hbm = graph.node_hbm_bytes(&fused);

    AttentionMatch::Candidate { fused, unfused_chain_hbm, fused_hbm }
}

/// Chooses an SRAM-resident K/V tile length that fits within a 32 KiB on-chip SRAM tile budget
/// and exercises multi-tile online rescaling whenever `seq_len >= 2`.
#[inline]
fn choose_sram_tile_k(seq_len: u32, head_dim: u32) -> u32 {
    if seq_len <= 1 {
        return 1;
    }
    // K tile + V tile in f32 = 2 * tile_k * head_dim * 4 bytes <= 32 KiB.
    let bytes_per_row = 8u32.saturating_mul(head_dim.max(1));
    let max_sram_tile = (32_768 / bytes_per_row).clamp(1, 64);
    if seq_len <= max_sram_tile {
        (seq_len / 2).max(1)
    } else {
        max_sram_tile
    }
}

/// Matches `Reduce(Map(x, map_op), reduce_op, axis)` for unary or self-binary maps.
fn match_map_reduce(graph: &ComputeGraph<'_>, red_id: NodeId) -> Option<(ComputeNode, u64, u64)> {
    let nodes = graph.nodes();
    let red_node = nodes[red_id.index()];

    let ComputeOp::Reduce { input: map_id, op: reduce_op, axis } = red_node.op else {
        return None;
    };
    let map_node = nodes.get(map_id.index()).copied()?;
    if map_node.ty != red_node.ty {
        return None;
    }

    let ComputeOp::Map { inputs: [x_id, y_id], arity, kind: map_op, .. } = map_node.op else {
        return None;
    };
    let single_source = arity == 1 || (arity == 2 && x_id == y_id);
    if !single_source {
        return None;
    }

    let unfused_hbm = graph
        .node_hbm_bytes(&map_node)
        .saturating_add(graph.node_hbm_bytes(&red_node));
    let fused = ComputeNode {
        op: ComputeOp::FusedMapReduce { input: x_id, map_op, reduce_op, axis },
        shape: red_node.shape,
        ty: red_node.ty,
        policy: red_node.policy,
    };
    let fused_hbm = graph.node_hbm_bytes(&fused);

    Some((fused, unfused_hbm, fused_hbm))
}

/// Matches `Stencil2d(Map(x, map_op), w, h, r, bc)` for unary or self-binary maps,
/// eliminating the intermediate DRAM spill into [`ComputeOp::FusedMapStencil`].
fn match_map_stencil(graph: &ComputeGraph<'_>, st_id: NodeId) -> Option<(ComputeNode, u64, u64)> {
    let nodes = graph.nodes();
    let st_node = nodes[st_id.index()];

    let ComputeOp::Stencil2d { input: map_id, width, height, radius, boundary } = st_node.op else {
        return None;
    };
    let map_node = nodes.get(map_id.index()).copied()?;
    if map_node.ty != st_node.ty {
        return None;
    }

    let ComputeOp::Map { inputs: [x_id, y_id], arity, kind: map_op, .. } = map_node.op else {
        return None;
    };
    let single_source = arity == 1 || (arity == 2 && x_id == y_id);
    if !single_source {
        return None;
    }

    let unfused_hbm = graph
        .node_hbm_bytes(&map_node)
        .saturating_add(graph.node_hbm_bytes(&st_node));
    let fused = ComputeNode {
        op: ComputeOp::FusedMapStencil { input: x_id, map_op, width, height, radius, boundary },
        shape: st_node.shape,
        ty: st_node.ty,
        policy: st_node.policy,
    };
    let fused_hbm = graph.node_hbm_bytes(&fused);

    Some((fused, unfused_hbm, fused_hbm))
}

/// Marks every node not reachable from [`ComputeGraph::outputs`] as dead.
fn eliminate_dead_intermediates(graph: &mut ComputeGraph<'_>) {
    let alloc = graph.allocator();
    let n = graph.nodes().len();
    let mut reachable = AVec::from_elem_in(false, n, alloc);
    let mut stack = AVec::with_capacity_in(n, alloc);

    for &out in graph.outputs() {
        let idx = out.index();
        if idx < n && !reachable[idx] {
            reachable[idx] = true;
            stack.push(out);
        }
    }

    while let Some(id) = stack.pop() {
        let op = graph.nodes()[id.index()].op;
        op.for_each_input(|dep| {
            let idx = dep.index();
            if idx < n && !reachable[idx] {
                reachable[idx] = true;
                stack.push(dep);
            }
        });
    }

    for (idx, &is_live) in reachable.iter().enumerate() {
        graph.set_dead(NodeId(idx as u32), !is_live);
    }
}

/// Returns `true` when `graph` is compact enough to run inline finite-field LAX pre-filtering
/// inside [`optimize_graph`] with sub-millisecond overhead.
fn should_run_inline_lax(graph: &ComputeGraph<'_>) -> bool {
    let mut max_elems = 0u64;
    for (idx, node) in graph.nodes().iter().enumerate() {
        if !graph.is_dead(NodeId(idx as u32)) {
            max_elems = max_elems.max(node.shape.elem_count());
        }
    }
    max_elems > 0 && max_elems <= 1024
}

// ============================================================================
// Mirage Finite-Field LAX Probabilistic Verifier (OSDI '25, Z_227 x Z_113)
// ============================================================================

/// Outer prime field modulus `p = 227` (`p - 1 = 2 * 113`).
pub const LAX_FIELD_P: u16 = 227;
/// Inner exponent-ring prime modulus `q = 113` dividing `p - 1`.
pub const LAX_FIELD_Q: u16 = 113;
/// Primitive `113`-th root of unity in `Z_227^*` (`4 = 2^2`, `4^113 == 1 mod 227`, `4 != 1`).
pub const LAX_OMEGA: u16 = 4;
/// Multiplicative inverse of `2` modulo `227` (`2 * 114 == 228 == 1 mod 227`).
const INV2_P: u16 = 114;
/// Multiplicative inverse of `2` modulo `113` (`2 * 57 == 114 == 1 mod 113`).
const INV2_Q: u16 = 57;
/// Default number of independent deterministic Schwartz-Zippel LAX trials.
pub const DEFAULT_LAX_TRIALS: u32 = 8;

/// Modular exponentiation `base^exp mod modulus` in `u32` (overflow-free for `modulus <= 227`).
#[inline]
pub const fn lax_mod_pow(base: u16, mut exp: u32, modulus: u16) -> u16 {
    let m = modulus as u32;
    if m <= 1 {
        return 0;
    }
    let mut acc: u32 = 1;
    let mut b: u32 = (base as u32) % m;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = (acc * b) % m;
        }
        b = (b * b) % m;
        exp >>= 1;
    }
    acc as u16
}

/// Element of the Mirage LAX dual finite field `Z_227 x Z_113` with an explicit `-inf` mask bit
/// so causal attention (`exp(-inf) == 0`) verifies identically.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LaxVal {
    /// Residue in `Z_227` (carries algebraic + exponential results).
    pub p: u16,
    /// Residue in `Z_113` (exponent ring feeding `exp(x_q) -> omega^{x_q} mod 227`).
    pub q: u16,
    /// `true` when masked to `-inf` (so `exp(-inf) == 0` and `Softmax` skips the entry).
    pub is_neg_inf: bool,
}

impl LaxVal {
    pub const ZERO: Self = Self { p: 0, q: 0, is_neg_inf: false };
    pub const ONE: Self = Self { p: 1, q: 1, is_neg_inf: false };
    pub const NEG_INF: Self = Self { p: 0, q: 0, is_neg_inf: true };

    #[inline]
    pub const fn new(p: u16, q: u16) -> Self {
        Self { p: p % LAX_FIELD_P, q: q % LAX_FIELD_Q, is_neg_inf: false }
    }

    /// Exact dyadic-rational homomorphism `Z[1/2] -> Z_227 x Z_113` for any finite `f32`.
    ///
    /// Because `gcd(2, 227) == gcd(2, 113) == 1`, every binary floating-point scalar
    /// `(-1)^s * sig * 2^exp` maps without rounding drift into `Z_227 x Z_113`.
    #[inline]
    pub const fn from_f32_dyadic(v: f32) -> Self {
        let bits = v.to_bits();
        let sign = (bits >> 31) != 0;
        let exp_bits = ((bits >> 23) & 0xff) as i32;
        let frac = bits & 0x7f_ffff;

        if exp_bits == 0xff {
            return if frac == 0 && sign { Self::NEG_INF } else { Self::ZERO };
        }
        if exp_bits == 0 && frac == 0 {
            return Self::ZERO;
        }

        let (sig, exp2): (u32, i32) = if exp_bits == 0 {
            (frac, -149)
        } else {
            ((1u32 << 23) | frac, exp_bits - 150)
        };

        let sig_p = (sig % (LAX_FIELD_P as u32)) as u16;
        let sig_q = (sig % (LAX_FIELD_Q as u32)) as u16;

        let (pow2_p, pow2_q) = if exp2 >= 0 {
            let e = exp2 as u32;
            (lax_mod_pow(2, e, LAX_FIELD_P), lax_mod_pow(2, e, LAX_FIELD_Q))
        } else {
            let e = (-exp2) as u32;
            (lax_mod_pow(INV2_P, e, LAX_FIELD_P), lax_mod_pow(INV2_Q, e, LAX_FIELD_Q))
        };

        let mut vp = ((sig_p as u32 * pow2_p as u32) % (LAX_FIELD_P as u32)) as u16;
        let mut vq = ((sig_q as u32 * pow2_q as u32) % (LAX_FIELD_Q as u32)) as u16;
        if sign {
            if vp != 0 {
                vp = LAX_FIELD_P - vp;
            }
            if vq != 0 {
                vq = LAX_FIELD_Q - vq;
            }
        }
        Self { p: vp, q: vq, is_neg_inf: false }
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        if self.is_neg_inf || rhs.is_neg_inf {
            return Self::NEG_INF;
        }
        Self {
            p: (self.p + rhs.p) % LAX_FIELD_P,
            q: (self.q + rhs.q) % LAX_FIELD_Q,
            is_neg_inf: false,
        }
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        if self.is_neg_inf || rhs.is_neg_inf {
            return Self::NEG_INF;
        }
        Self {
            p: (self.p + LAX_FIELD_P - rhs.p) % LAX_FIELD_P,
            q: (self.q + LAX_FIELD_Q - rhs.q) % LAX_FIELD_Q,
            is_neg_inf: false,
        }
    }

    #[inline]
    pub const fn mul(self, rhs: Self) -> Self {
        if self.is_neg_inf || rhs.is_neg_inf {
            return Self::NEG_INF;
        }
        Self {
            p: ((self.p as u32 * rhs.p as u32) % (LAX_FIELD_P as u32)) as u16,
            q: ((self.q as u32 * rhs.q as u32) % (LAX_FIELD_Q as u32)) as u16,
            is_neg_inf: false,
        }
    }

    /// Mirage exponential homomorphism `exp((x_p, x_q)) = omega^{x_q} mod 227` (with `exp(-inf) = 0`).
    ///
    /// Satisfies `exp(a + b).p == (exp(a) * exp(b)).p` identically in `Z_227` because `omega = 4`
    /// has exact multiplicative order `q = 113` in `Z_227^*`.
    #[inline]
    pub const fn exp(self) -> Self {
        if self.is_neg_inf {
            return Self::ZERO;
        }
        let ep = lax_mod_pow(LAX_OMEGA, self.q as u32, LAX_FIELD_P);
        Self { p: ep, q: ep % LAX_FIELD_Q, is_neg_inf: false }
    }

    /// Multiplicative inverse in `Z_227` via Fermat's Little Theorem (`p^{225} mod 227`), or `None`
    /// when `self.p == 0`.
    #[inline]
    pub const fn inv_p(self) -> Option<u16> {
        if self.p == 0 {
            None
        } else {
            Some(lax_mod_pow(self.p, (LAX_FIELD_P - 2) as u32, LAX_FIELD_P))
        }
    }

    /// Divides `self.p` by `denom_p` in `Z_227`, returning `None` if `denom_p == 0`.
    #[inline]
    pub const fn div_by_p(self, denom_p: u16) -> Option<Self> {
        if denom_p == 0 {
            return None;
        }
        let inv = lax_mod_pow(denom_p, (LAX_FIELD_P - 2) as u32, LAX_FIELD_P);
        let p = ((self.p as u32 * inv as u32) % (LAX_FIELD_P as u32)) as u16;
        Some(Self { p, q: p % LAX_FIELD_Q, is_neg_inf: false })
    }
}

/// Typed failure from evaluating a graph in [`LaxFieldEval`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LaxEvalError {
    /// Graph failed structural verification or referenced an out-of-bounds input slot.
    InvalidGraph,
    /// A trial encountered a zero denominator mod 227 (e.g. `sum(exp(x)) == 0 mod 227`).
    ZeroDenominator,
}

/// Outcome of Mirage LAX probabilistic equivalence verification over `Z_227 x Z_113`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LaxVerifyResult {
    /// Both graphs agreed across `trials_passed` independent deterministic finite-field trials.
    Equivalent { trials_passed: u32 },
    /// Graphs disagreed on trial `trial`, output `output_idx`, element `elem_idx`.
    NotEquivalent { trial: u32, output_idx: usize, elem_idx: usize, lhs_p: u16, rhs_p: u16 },
    /// Output count or output tensor shapes did not match.
    ShapeMismatch,
    /// Evaluation failed (e.g. invalid graph or all retry seeds hit zero denominator).
    EvalFailed(LaxEvalError),
}

impl LaxVerifyResult {
    #[inline]
    pub const fn is_equivalent(self) -> bool {
        matches!(self, Self::Equivalent { .. })
    }
}

/// Stateless Mirage finite-field LAX evaluator & equivalence verifier over `Z_227 x Z_113`.
pub struct LaxFieldEval;

impl LaxFieldEval {
    /// Deterministically generates one [`LaxVal`] input buffer of length `len` from `seed`.
    pub fn random_input<'a>(len: usize, mut seed: u64, alloc: Alloc<'a>) -> AVec<'a, LaxVal> {
        let mut out = AVec::with_capacity_in(len, alloc);
        for _ in 0..len {
            seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^= z >> 31;
            let p = ((z & 0xffff) as u16) % LAX_FIELD_P;
            let q = (((z >> 16) & 0xffff) as u16) % LAX_FIELD_Q;
            out.push(LaxVal { p, q, is_neg_inf: false });
        }
        out
    }

    /// Evaluates every live node of `graph` in `Z_227 x Z_113` on explicit `inputs` and returns
    /// one output buffer per entry in [`ComputeGraph::outputs`].
    pub fn eval_graph_with_inputs<'a>(
        graph: &ComputeGraph<'_>,
        inputs: &[&[LaxVal]],
        alloc: Alloc<'a>,
    ) -> Result<AVec<'a, AVec<'a, LaxVal>>, LaxEvalError> {
        let nodes = graph.nodes();
        if graph.outputs().is_empty() {
            return Err(LaxEvalError::InvalidGraph);
        }
        let mut values: AVec<'a, AVec<'a, LaxVal>> = AVec::with_capacity_in(nodes.len(), alloc);

        for (idx, node) in nodes.iter().enumerate() {
            let id = NodeId(idx as u32);
            if graph.is_dead(id) {
                values.push(AVec::new_in(alloc));
                continue;
            }
            let buf = eval_lax_node(nodes, &values, node, inputs, alloc)?;
            values.push(buf);
        }

        let mut outs = AVec::with_capacity_in(graph.outputs().len(), alloc);
        for &out_id in graph.outputs() {
            let Some(buf) = values.get(out_id.index()) else {
                return Err(LaxEvalError::InvalidGraph);
            };
            outs.push(AVec::from_slice_in(buf.as_slice(), alloc));
        }
        Ok(outs)
    }

    /// Evaluates `graph` in `Z_227 x Z_113` with deterministic inputs derived from `seed`.
    pub fn eval_graph<'a>(
        graph: &ComputeGraph<'_>,
        seed: u64,
        alloc: Alloc<'a>,
    ) -> Result<AVec<'a, AVec<'a, LaxVal>>, LaxEvalError> {
        let owned = build_seeded_lax_inputs(graph, seed, alloc)?;
        let mut slices: AVec<'_, &[LaxVal]> = AVec::with_capacity_in(owned.len(), alloc);
        for buf in owned.iter() {
            slices.push(buf.as_slice());
        }
        Self::eval_graph_with_inputs(graph, slices.as_slice(), alloc)
    }

    /// Probabilistically verifies algebraic equivalence of `lhs` and `rhs` over `Z_227 x Z_113`
    /// using `trials` independent deterministic seeds (zero false negatives for algebraic +
    /// exponential identities; exponentially vanishing false-positive rate `<= (d / 227)^trials`).
    pub fn verify_equivalent(
        lhs: &ComputeGraph<'_>,
        rhs: &ComputeGraph<'_>,
        trials: u32,
        base_seed: u64,
        alloc: Alloc<'_>,
    ) -> LaxVerifyResult {
        if lhs.outputs().len() != rhs.outputs().len() || lhs.outputs().is_empty() {
            return LaxVerifyResult::ShapeMismatch;
        }
        for (&lo, &ro) in lhs.outputs().iter().zip(rhs.outputs().iter()) {
            let (Some(ln), Some(rn)) = (lhs.node(lo), rhs.node(ro)) else {
                return LaxVerifyResult::EvalFailed(LaxEvalError::InvalidGraph);
            };
            if ln.shape != rn.shape {
                return LaxVerifyResult::ShapeMismatch;
            }
        }

        let target_trials = trials.max(1);
        let max_attempts = target_trials.saturating_mul(4).max(8);
        let mut passed = 0u32;

        for attempt in 0..max_attempts {
            if passed >= target_trials {
                break;
            }
            let trial_seed = base_seed.wrapping_add((attempt as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let Ok(owned_inputs) = build_seeded_lax_inputs_pair(lhs, rhs, trial_seed, alloc) else {
                return LaxVerifyResult::EvalFailed(LaxEvalError::InvalidGraph);
            };
            let mut slices: AVec<'_, &[LaxVal]> = AVec::with_capacity_in(owned_inputs.len(), alloc);
            for buf in owned_inputs.iter() {
                slices.push(buf.as_slice());
            }

            let l_out = match Self::eval_graph_with_inputs(lhs, slices.as_slice(), alloc) {
                Ok(v) => v,
                Err(LaxEvalError::ZeroDenominator) => continue,
                Err(e) => return LaxVerifyResult::EvalFailed(e),
            };
            let r_out = match Self::eval_graph_with_inputs(rhs, slices.as_slice(), alloc) {
                Ok(v) => v,
                Err(LaxEvalError::ZeroDenominator) => continue,
                Err(e) => return LaxVerifyResult::EvalFailed(e),
            };

            for (out_idx, (lb, rb)) in l_out.iter().zip(r_out.iter()).enumerate() {
                if lb.len() != rb.len() {
                    return LaxVerifyResult::ShapeMismatch;
                }
                for (elem_idx, (&lv, &rv)) in lb.iter().zip(rb.iter()).enumerate() {
                    if lv.p != rv.p || lv.is_neg_inf != rv.is_neg_inf {
                        return LaxVerifyResult::NotEquivalent {
                            trial: passed,
                            output_idx: out_idx,
                            elem_idx,
                            lhs_p: lv.p,
                            rhs_p: rv.p,
                        };
                    }
                }
            }
            passed += 1;
        }

        if passed == 0 {
            LaxVerifyResult::EvalFailed(LaxEvalError::ZeroDenominator)
        } else {
            LaxVerifyResult::Equivalent { trials_passed: passed }
        }
    }

    /// Verifies that replacing `target_id` inside `graph` with `candidate` preserves exact
    /// algebraic semantics over `Z_227 x Z_113` on `trials` deterministic seeds.
    pub fn verify_candidate_node(
        graph: &ComputeGraph<'_>,
        target_id: NodeId,
        candidate: ComputeNode,
        trials: u32,
        base_seed: u64,
        alloc: Alloc<'_>,
    ) -> LaxVerifyResult {
        let nodes = graph.nodes();
        let Some(orig_node) = nodes.get(target_id.index()).copied() else {
            return LaxVerifyResult::EvalFailed(LaxEvalError::InvalidGraph);
        };
        if orig_node.shape != candidate.shape {
            return LaxVerifyResult::ShapeMismatch;
        }

        let target_trials = trials.max(1);
        let max_attempts = target_trials.saturating_mul(4).max(8);
        let mut passed = 0u32;

        for attempt in 0..max_attempts {
            if passed >= target_trials {
                break;
            }
            let trial_seed = base_seed.wrapping_add((attempt as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let Ok(owned_inputs) = build_seeded_lax_inputs(graph, trial_seed, alloc) else {
                return LaxVerifyResult::EvalFailed(LaxEvalError::InvalidGraph);
            };
            let mut slices: AVec<'_, &[LaxVal]> = AVec::with_capacity_in(owned_inputs.len(), alloc);
            for buf in owned_inputs.iter() {
                slices.push(buf.as_slice());
            }

            let mut values: AVec<'_, AVec<'_, LaxVal>> = AVec::with_capacity_in(target_id.index() + 1, alloc);
            let mut zero_denom = false;
            for idx in 0..target_id.index() {
                let id = NodeId(idx as u32);
                if graph.is_dead(id) {
                    values.push(AVec::new_in(alloc));
                    continue;
                }
                match eval_lax_node(nodes, &values, &nodes[idx], slices.as_slice(), alloc) {
                    Ok(v) => values.push(v),
                    Err(LaxEvalError::ZeroDenominator) => {
                        zero_denom = true;
                        break;
                    }
                    Err(e) => return LaxVerifyResult::EvalFailed(e),
                }
            }
            if zero_denom {
                continue;
            }

            let orig_val = match eval_lax_node(nodes, &values, &orig_node, slices.as_slice(), alloc) {
                Ok(v) => v,
                Err(LaxEvalError::ZeroDenominator) => continue,
                Err(e) => return LaxVerifyResult::EvalFailed(e),
            };
            let cand_val = match eval_lax_node(nodes, &values, &candidate, slices.as_slice(), alloc) {
                Ok(v) => v,
                Err(LaxEvalError::ZeroDenominator) => continue,
                Err(e) => return LaxVerifyResult::EvalFailed(e),
            };

            if orig_val.len() != cand_val.len() {
                return LaxVerifyResult::ShapeMismatch;
            }
            for (elem_idx, (&lv, &rv)) in orig_val.iter().zip(cand_val.iter()).enumerate() {
                if lv.p != rv.p || lv.is_neg_inf != rv.is_neg_inf {
                    return LaxVerifyResult::NotEquivalent {
                        trial: passed,
                        output_idx: 0,
                        elem_idx,
                        lhs_p: lv.p,
                        rhs_p: rv.p,
                    };
                }
            }
            passed += 1;
        }

        if passed == 0 {
            LaxVerifyResult::EvalFailed(LaxEvalError::ZeroDenominator)
        } else {
            LaxVerifyResult::Equivalent { trials_passed: passed }
        }
    }

    /// Evaluates an [`AbstractExprId`] inside `pool` over `Z_227 x Z_113` given per-slot shapes
    /// and input buffers, returning `(output_shape, output_values)`.
    pub fn eval_abstract_expr<'a>(
        pool: &AbstractExprPool<'_>,
        root: AbstractExprId,
        slot_shapes: &[Shape],
        inputs: &[&[LaxVal]],
        alloc: Alloc<'a>,
    ) -> Result<(Shape, AVec<'a, LaxVal>), LaxEvalError> {
        eval_abstract_expr_depth(pool, root, slot_shapes, inputs, alloc, 0)
    }

    /// Probabilistically verifies algebraic equivalence of two [`AbstractExprId`]s (including
    /// [`AbstractExpr::Concat`] LoRA rewrites, distributive laws, and `exp(a + b) == exp(a) * exp(b)`)
    /// over `Z_227 x Z_113` across `trials` independent deterministic seeds.
    pub fn verify_abstract_equiv(
        pool: &AbstractExprPool<'_>,
        lhs: AbstractExprId,
        rhs: AbstractExprId,
        slot_shapes: &[Shape],
        trials: u32,
        base_seed: u64,
        alloc: Alloc<'_>,
    ) -> LaxVerifyResult {
        let target_trials = trials.max(1);
        let max_attempts = target_trials.saturating_mul(4).max(8);
        let mut passed = 0u32;

        for attempt in 0..max_attempts {
            if passed >= target_trials {
                break;
            }
            let trial_seed = base_seed.wrapping_add((attempt as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let mut owned: AVec<'_, AVec<'_, LaxVal>> =
                AVec::with_capacity_in(slot_shapes.len(), alloc);
            for (slot, &shape) in slot_shapes.iter().enumerate() {
                let len = match usize::try_from(shape.elem_count()) {
                    Ok(v) => v,
                    Err(_) => return LaxVerifyResult::EvalFailed(LaxEvalError::InvalidGraph),
                };
                let s_seed = trial_seed.wrapping_add((slot as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9));
                owned.push(Self::random_input(len, s_seed, alloc));
            }
            let mut slices: AVec<'_, &[LaxVal]> = AVec::with_capacity_in(owned.len(), alloc);
            for buf in owned.iter() {
                slices.push(buf.as_slice());
            }

            let (l_shape, l_vals) =
                match Self::eval_abstract_expr(pool, lhs, slot_shapes, slices.as_slice(), alloc) {
                    Ok(v) => v,
                    Err(LaxEvalError::ZeroDenominator) => continue,
                    Err(e) => return LaxVerifyResult::EvalFailed(e),
                };
            let (r_shape, r_vals) =
                match Self::eval_abstract_expr(pool, rhs, slot_shapes, slices.as_slice(), alloc) {
                    Ok(v) => v,
                    Err(LaxEvalError::ZeroDenominator) => continue,
                    Err(e) => return LaxVerifyResult::EvalFailed(e),
                };

            if l_shape != r_shape || l_vals.len() != r_vals.len() {
                return LaxVerifyResult::ShapeMismatch;
            }
            for (elem_idx, (&lv, &rv)) in l_vals.iter().zip(r_vals.iter()).enumerate() {
                if lv.p != rv.p || lv.is_neg_inf != rv.is_neg_inf {
                    return LaxVerifyResult::NotEquivalent {
                        trial: passed,
                        output_idx: 0,
                        elem_idx,
                        lhs_p: lv.p,
                        rhs_p: rv.p,
                    };
                }
            }
            passed += 1;
        }

        if passed == 0 {
            LaxVerifyResult::EvalFailed(LaxEvalError::ZeroDenominator)
        } else {
            LaxVerifyResult::Equivalent { trials_passed: passed }
        }
    }
}

fn eval_abstract_expr_depth<'a>(
    pool: &AbstractExprPool<'_>,
    id: AbstractExprId,
    slot_shapes: &[Shape],
    inputs: &[&[LaxVal]],
    alloc: Alloc<'a>,
    depth: usize,
) -> Result<(Shape, AVec<'a, LaxVal>), LaxEvalError> {
    if depth >= 64 {
        return Err(LaxEvalError::InvalidGraph);
    }
    let expr = pool.get(id).ok_or(LaxEvalError::InvalidGraph)?;
    match expr {
        AbstractExpr::Var(slot) => {
            let idx = usize::from(slot);
            let shape = *slot_shapes.get(idx).ok_or(LaxEvalError::InvalidGraph)?;
            let slice = *inputs.get(idx).ok_or(LaxEvalError::InvalidGraph)?;
            let expected =
                usize::try_from(shape.elem_count()).map_err(|_| LaxEvalError::InvalidGraph)?;
            if slice.len() < expected {
                return Err(LaxEvalError::InvalidGraph);
            }
            Ok((shape, AVec::from_slice_in(&slice[..expected], alloc)))
        }
        AbstractExpr::Add(a, b) => {
            let (sa, va) = eval_abstract_expr_depth(pool, a, slot_shapes, inputs, alloc, depth + 1)?;
            let (sb, vb) = eval_abstract_expr_depth(pool, b, slot_shapes, inputs, alloc, depth + 1)?;
            if sa != sb || va.len() != vb.len() {
                return Err(LaxEvalError::InvalidGraph);
            }
            let mut out = AVec::with_capacity_in(va.len(), alloc);
            for (&x, &y) in va.iter().zip(vb.iter()) {
                out.push(x.add(y));
            }
            Ok((sa, out))
        }
        AbstractExpr::Sub(a, b) => {
            let (sa, va) = eval_abstract_expr_depth(pool, a, slot_shapes, inputs, alloc, depth + 1)?;
            let (sb, vb) = eval_abstract_expr_depth(pool, b, slot_shapes, inputs, alloc, depth + 1)?;
            if sa != sb || va.len() != vb.len() {
                return Err(LaxEvalError::InvalidGraph);
            }
            let mut out = AVec::with_capacity_in(va.len(), alloc);
            for (&x, &y) in va.iter().zip(vb.iter()) {
                out.push(x.sub(y));
            }
            Ok((sa, out))
        }
        AbstractExpr::Mul(a, b) => {
            let (sa, va) = eval_abstract_expr_depth(pool, a, slot_shapes, inputs, alloc, depth + 1)?;
            let (sb, vb) = eval_abstract_expr_depth(pool, b, slot_shapes, inputs, alloc, depth + 1)?;
            if sa != sb || va.len() != vb.len() {
                return Err(LaxEvalError::InvalidGraph);
            }
            let mut out = AVec::with_capacity_in(va.len(), alloc);
            for (&x, &y) in va.iter().zip(vb.iter()) {
                out.push(x.mul(y));
            }
            Ok((sa, out))
        }
        AbstractExpr::Scale(a, bits) => {
            let (sa, va) = eval_abstract_expr_depth(pool, a, slot_shapes, inputs, alloc, depth + 1)?;
            let factor = f32::from_bits(bits);
            let k = LaxVal::from_f32_dyadic(factor);
            let mut out = AVec::with_capacity_in(va.len(), alloc);
            for &x in va.iter() {
                out.push(if x.is_neg_inf {
                    if factor > 0.0 { LaxVal::NEG_INF } else { LaxVal::ZERO }
                } else {
                    x.mul(k)
                });
            }
            Ok((sa, out))
        }
        AbstractExpr::Exp(a) => {
            let (sa, va) = eval_abstract_expr_depth(pool, a, slot_shapes, inputs, alloc, depth + 1)?;
            let mut out = AVec::with_capacity_in(va.len(), alloc);
            for &x in va.iter() {
                out.push(x.exp());
            }
            Ok((sa, out))
        }
        AbstractExpr::Mask(a) => {
            let (sa, va) = eval_abstract_expr_depth(pool, a, slot_shapes, inputs, alloc, depth + 1)?;
            let cols = (sa.dims[1] as usize).max(1);
            let mut out = AVec::with_capacity_in(va.len(), alloc);
            for (i, &x) in va.iter().enumerate() {
                out.push(if (i % cols) > (i / cols) { LaxVal::NEG_INF } else { x });
            }
            Ok((sa, out))
        }
        AbstractExpr::MatMul { lhs, rhs, transpose_rhs } => {
            let (sl, vl) = eval_abstract_expr_depth(pool, lhs, slot_shapes, inputs, alloc, depth + 1)?;
            let (sr, vr) = eval_abstract_expr_depth(pool, rhs, slot_shapes, inputs, alloc, depth + 1)?;
            if sl.rank != 2 || sr.rank != 2 {
                return Err(LaxEvalError::InvalidGraph);
            }
            let (m, k) = (sl.dims[0] as usize, sl.dims[1] as usize);
            let (n, rk) = if transpose_rhs {
                (sr.dims[0] as usize, sr.dims[1] as usize)
            } else {
                (sr.dims[1] as usize, sr.dims[0] as usize)
            };
            if k != rk {
                return Err(LaxEvalError::InvalidGraph);
            }
            let mut out = AVec::from_elem_in(LaxVal::ZERO, m * n, alloc);
            for i in 0..m {
                for j in 0..n {
                    let mut acc = LaxVal::ZERO;
                    for p in 0..k {
                        let lv = vl[i * k + p];
                        let rv = if transpose_rhs { vr[j * k + p] } else { vr[p * n + j] };
                        acc = acc.add(lv.mul(rv));
                    }
                    out[i * n + j] = acc;
                }
            }
            Ok((Shape::d2(m as u32, n as u32), out))
        }
        AbstractExpr::Softmax { input, axis } => {
            let (si, vi) = eval_abstract_expr_depth(pool, input, slot_shapes, inputs, alloc, depth + 1)?;
            let (rows, cols) = if si.rank == 2 {
                (si.dims[0] as usize, si.dims[1] as usize)
            } else {
                (1usize, si.dims[0] as usize)
            };
            let mut out = AVec::from_elem_in(LaxVal::ZERO, vi.len(), alloc);
            if rows == 1 || axis == 1 {
                for r in 0..rows {
                    let base = r * cols;
                    let mut sum_p: u16 = 0;
                    for c in 0..cols {
                        let w = vi[base + c].exp();
                        out[base + c] = w;
                        sum_p = (sum_p + w.p) % LAX_FIELD_P;
                    }
                    if sum_p == 0 {
                        return Err(LaxEvalError::ZeroDenominator);
                    }
                    for c in 0..cols {
                        out[base + c] =
                            out[base + c].div_by_p(sum_p).ok_or(LaxEvalError::ZeroDenominator)?;
                    }
                }
            } else {
                for c in 0..cols {
                    let mut sum_p: u16 = 0;
                    for r in 0..rows {
                        let w = vi[r * cols + c].exp();
                        out[r * cols + c] = w;
                        sum_p = (sum_p + w.p) % LAX_FIELD_P;
                    }
                    if sum_p == 0 {
                        return Err(LaxEvalError::ZeroDenominator);
                    }
                    for r in 0..rows {
                        out[r * cols + c] =
                            out[r * cols + c].div_by_p(sum_p).ok_or(LaxEvalError::ZeroDenominator)?;
                    }
                }
            }
            Ok((si, out))
        }
        AbstractExpr::Reduce { input, op, axis } => {
            let (si, vi) = eval_abstract_expr_depth(pool, input, slot_shapes, inputs, alloc, depth + 1)?;
            let out_shape = si.reduce_axis(axis).ok_or(LaxEvalError::InvalidGraph)?;
            Ok((out_shape, eval_lax_reduce(vi.as_slice(), si, None, op, axis, alloc)))
        }
        AbstractExpr::Concat { lhs, rhs, axis } => {
            let (sl, vl) = eval_abstract_expr_depth(pool, lhs, slot_shapes, inputs, alloc, depth + 1)?;
            let (sr, vr) = eval_abstract_expr_depth(pool, rhs, slot_shapes, inputs, alloc, depth + 1)?;
            if sl.rank != 2 || sr.rank != 2 {
                return Err(LaxEvalError::InvalidGraph);
            }
            let (r1, c1) = (sl.dims[0] as usize, sl.dims[1] as usize);
            let (r2, c2) = (sr.dims[0] as usize, sr.dims[1] as usize);
            if axis == 0 {
                if c1 != c2 {
                    return Err(LaxEvalError::InvalidGraph);
                }
                let mut out = AVec::with_capacity_in((r1 + r2) * c1, alloc);
                for &x in vl.iter() {
                    out.push(x);
                }
                for &x in vr.iter() {
                    out.push(x);
                }
                Ok((Shape::d2((r1 + r2) as u32, c1 as u32), out))
            } else {
                if r1 != r2 {
                    return Err(LaxEvalError::InvalidGraph);
                }
                let mut out = AVec::with_capacity_in(r1 * (c1 + c2), alloc);
                for i in 0..r1 {
                    for &x in &vl[i * c1..(i + 1) * c1] {
                        out.push(x);
                    }
                    for &x in &vr[i * c2..(i + 1) * c2] {
                        out.push(x);
                    }
                }
                Ok((Shape::d2(r1 as u32, (c1 + c2) as u32), out))
            }
        }
        AbstractExpr::RmsNorm(a) => {
            let (sa, va) = eval_abstract_expr_depth(pool, a, slot_shapes, inputs, alloc, depth + 1)?;
            let (rows, cols) = if sa.rank == 2 {
                (sa.dims[0] as usize, sa.dims[1] as usize)
            } else {
                (1usize, sa.dims[0] as usize)
            };
            let mut out = AVec::from_elem_in(LaxVal::ZERO, va.len(), alloc);
            for r in 0..rows {
                let base = r * cols;
                let mut sum_sq: u16 = 0;
                for c in 0..cols {
                    let sq = va[base + c].mul(va[base + c]);
                    sum_sq = (sum_sq + sq.p) % LAX_FIELD_P;
                }
                if sum_sq == 0 {
                    return Err(LaxEvalError::ZeroDenominator);
                }
                for c in 0..cols {
                    out[base + c] =
                        va[base + c].div_by_p(sum_sq).ok_or(LaxEvalError::ZeroDenominator)?;
                }
            }
            Ok((sa, out))
        }
        AbstractExpr::Silu(a) => {
            let (sa, va) = eval_abstract_expr_depth(pool, a, slot_shapes, inputs, alloc, depth + 1)?;
            let mut out = AVec::with_capacity_in(va.len(), alloc);
            for &x in va.iter() {
                let ex = x.exp();
                let denom = (1 + ex.p) % LAX_FIELD_P;
                if denom == 0 {
                    return Err(LaxEvalError::ZeroDenominator);
                }
                let num = x.mul(ex);
                out.push(num.div_by_p(denom).ok_or(LaxEvalError::ZeroDenominator)?);
            }
            Ok((sa, out))
        }
    }
}

fn build_seeded_lax_inputs<'a>(
    graph: &ComputeGraph<'_>,
    seed: u64,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, AVec<'a, LaxVal>>, LaxEvalError> {
    build_seeded_lax_inputs_pair(graph, graph, seed, alloc)
}

fn build_seeded_lax_inputs_pair<'a>(
    lhs: &ComputeGraph<'_>,
    rhs: &ComputeGraph<'_>,
    seed: u64,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, AVec<'a, LaxVal>>, LaxEvalError> {
    let mut max_slots = 0usize;
    for g in [lhs, rhs] {
        for (idx, node) in g.nodes().iter().enumerate() {
            if !g.is_dead(NodeId(idx as u32))
                && let ComputeOp::Input { slot, .. } = node.op
            {
                max_slots = max_slots.max(usize::from(slot) + 1);
            }
        }
    }
    let mut slot_lens = AVec::from_elem_in(0usize, max_slots, alloc);
    for g in [lhs, rhs] {
        for (idx, node) in g.nodes().iter().enumerate() {
            if !g.is_dead(NodeId(idx as u32))
                && let ComputeOp::Input { slot, shape, .. } = node.op
            {
                let s = usize::from(slot);
                let len = usize::try_from(shape.elem_count()).map_err(|_| LaxEvalError::InvalidGraph)?;
                slot_lens[s] = slot_lens[s].max(len);
            }
        }
    }

    let mut owned: AVec<'a, AVec<'a, LaxVal>> = AVec::with_capacity_in(max_slots, alloc);
    for (slot, &len) in slot_lens.iter().enumerate() {
        let s_seed = seed.wrapping_add((slot as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9));
        owned.push(LaxFieldEval::random_input(len, s_seed, alloc));
    }

    Ok(owned)
}

fn eval_lax_node<'a>(
    nodes: &[ComputeNode],
    values: &[AVec<'_, LaxVal>],
    node: &ComputeNode,
    inputs: &[&[LaxVal]],
    alloc: Alloc<'a>,
) -> Result<AVec<'a, LaxVal>, LaxEvalError> {
    match node.op {
        ComputeOp::Input { slot, shape, .. } => {
            let expected =
                usize::try_from(shape.elem_count()).map_err(|_| LaxEvalError::InvalidGraph)?;
            let slice = inputs.get(usize::from(slot)).ok_or(LaxEvalError::InvalidGraph)?;
            if slice.len() < expected {
                return Err(LaxEvalError::InvalidGraph);
            }
            Ok(AVec::from_slice_in(&slice[..expected], alloc))
        }
        ComputeOp::Map { inputs: [a_id, b_id], arity, kind, .. } => {
            let a = values.get(a_id.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let b = if arity == 2 {
                values.get(b_id.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice()
            } else {
                a
            };
            let cols = (node.shape.dims[1] as usize).max(1);
            let mut out = AVec::with_capacity_in(a.len(), alloc);
            for (i, &x) in a.iter().enumerate() {
                let y = b.get(i).copied().unwrap_or(x);
                out.push(apply_lax_elem(kind, x, y, i / cols, i % cols));
            }
            Ok(out)
        }
        ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
            let la = values.get(lhs.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let rb = values.get(rhs.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let (m, n, k) = (m as usize, n as usize, k as usize);
            let mut out = AVec::from_elem_in(LaxVal::ZERO, m * n, alloc);
            for i in 0..m {
                for j in 0..n {
                    let mut acc = LaxVal::ZERO;
                    for p in 0..k {
                        let lv = la[i * k + p];
                        let rv = if transpose_rhs { rb[j * k + p] } else { rb[p * n + j] };
                        acc = acc.add(lv.mul(rv));
                    }
                    out[i * n + j] = acc;
                }
            }
            Ok(out)
        }
        ComputeOp::Softmax { input, axis, rows, cols } => {
            let src = values.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let (rows, cols) = (rows as usize, cols as usize);
            let mut out = AVec::from_elem_in(LaxVal::ZERO, src.len(), alloc);
            if rows == 1 || axis == 1 {
                for r in 0..rows {
                    let base = r * cols;
                    let mut sum_p: u16 = 0;
                    for c in 0..cols {
                        let w = src[base + c].exp();
                        out[base + c] = w;
                        sum_p = (sum_p + w.p) % LAX_FIELD_P;
                    }
                    if sum_p == 0 {
                        return Err(LaxEvalError::ZeroDenominator);
                    }
                    for c in 0..cols {
                        out[base + c] =
                            out[base + c].div_by_p(sum_p).ok_or(LaxEvalError::ZeroDenominator)?;
                    }
                }
            } else {
                for c in 0..cols {
                    let mut sum_p: u16 = 0;
                    for r in 0..rows {
                        let w = src[r * cols + c].exp();
                        out[r * cols + c] = w;
                        sum_p = (sum_p + w.p) % LAX_FIELD_P;
                    }
                    if sum_p == 0 {
                        return Err(LaxEvalError::ZeroDenominator);
                    }
                    for r in 0..rows {
                        out[r * cols + c] =
                            out[r * cols + c].div_by_p(sum_p).ok_or(LaxEvalError::ZeroDenominator)?;
                    }
                }
            }
            Ok(out)
        }
        ComputeOp::Reduce { input, op, axis } => {
            let in_shape = nodes.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.shape;
            let src = values.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            Ok(eval_lax_reduce(src, in_shape, None, op, axis, alloc))
        }
        ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
            let in_shape = nodes.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.shape;
            let src = values.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            Ok(eval_lax_reduce(src, in_shape, Some(map_op), reduce_op, axis, alloc))
        }
        ComputeOp::FusedFlashAttention {
            q,
            k,
            v,
            seq_len,
            head_dim,
            causal,
            scale_bits,
            ..
        } => {
            let qv = values.get(q.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let kv = values.get(k.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let vv = values.get(v.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let (s, d) = (seq_len as usize, head_dim as usize);
            let scale = LaxVal::from_f32_dyadic(f32::from_bits(scale_bits));
            let mut out = AVec::from_elem_in(LaxVal::ZERO, s * d, alloc);
            let mut weights = AVec::from_elem_in(LaxVal::ZERO, s, alloc);

            for i in 0..s {
                let mut sum_p: u16 = 0;
                for j in 0..s {
                    if causal && j > i {
                        weights[j] = LaxVal::ZERO;
                    } else {
                        let mut dot = LaxVal::ZERO;
                        for dd in 0..d {
                            dot = dot.add(qv[i * d + dd].mul(kv[j * d + dd]));
                        }
                        let w = dot.mul(scale).exp();
                        weights[j] = w;
                        sum_p = (sum_p + w.p) % LAX_FIELD_P;
                    }
                }
                if sum_p == 0 {
                    return Err(LaxEvalError::ZeroDenominator);
                }
                let inv = LaxVal::new(sum_p, 1).inv_p().ok_or(LaxEvalError::ZeroDenominator)?;
                let inv_lax = LaxVal { p: inv, q: inv % LAX_FIELD_Q, is_neg_inf: false };
                for dd in 0..d {
                    let mut acc = LaxVal::ZERO;
                    for j in 0..s {
                        let p_ij = weights[j].mul(inv_lax);
                        acc = acc.add(p_ij.mul(vv[j * d + dd]));
                    }
                    out[i * d + dd] = acc;
                }
            }
            Ok(out)
        }
        ComputeOp::Stencil2d { input, width, height, radius, boundary } => {
            let src = values.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            eval_lax_stencil2d(src, width as usize, height as usize, radius, boundary, None, alloc)
        }
        ComputeOp::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
            let src = values.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            eval_lax_stencil2d(
                src,
                width as usize,
                height as usize,
                radius,
                boundary,
                Some(map_op),
                alloc,
            )
        }
        ComputeOp::Worklist { initial, .. } | ComputeOp::Fft2d { input: initial, .. } => {
            let src = values.get(initial.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            Ok(AVec::from_slice_in(src, alloc))
        }
    }
}

#[inline]
fn apply_lax_elem(kind: ElemOp, x: LaxVal, y: LaxVal, row: usize, col: usize) -> LaxVal {
    match kind {
        ElemOp::Add => x.add(y),
        ElemOp::Sub => x.sub(y),
        ElemOp::Mul => x.mul(y),
        ElemOp::Scale(bits) => {
            let factor = f32::from_bits(bits);
            if x.is_neg_inf {
                if factor > 0.0 { LaxVal::NEG_INF } else { LaxVal::ZERO }
            } else {
                x.mul(LaxVal::from_f32_dyadic(factor))
            }
        }
        ElemOp::Exp => x.exp(),
        ElemOp::NegInfMask => {
            if col > row {
                LaxVal::NEG_INF
            } else {
                x
            }
        }
        ElemOp::Cast => x,
    }
}

fn eval_lax_reduce<'a>(
    src: &[LaxVal],
    in_shape: Shape,
    map_op: Option<ElemOp>,
    reduce_op: MonoidOp,
    axis: u8,
    alloc: Alloc<'a>,
) -> AVec<'a, LaxVal> {
    let rank = (in_shape.rank as usize).min(4);
    let ax = axis as usize;
    let mut outer = 1usize;
    for &d in &in_shape.dims[..ax] {
        outer *= d as usize;
    }
    let axis_len = in_shape.dims[ax] as usize;
    let mut inner = 1usize;
    for &d in &in_shape.dims[(ax + 1)..rank] {
        inner *= d as usize;
    }
    let cols_2d = (in_shape.dims[1] as usize).max(1);
    let mut out = AVec::from_elem_in(LaxVal::ZERO, outer * inner, alloc);

    for o in 0..outer {
        for inn in 0..inner {
            let mut acc = match reduce_op {
                MonoidOp::Add => LaxVal::ZERO,
                MonoidOp::Mul => LaxVal::ONE,
                MonoidOp::Min => LaxVal { p: LAX_FIELD_P - 1, q: LAX_FIELD_Q - 1, is_neg_inf: false },
                MonoidOp::Max => LaxVal::ZERO,
            };
            for a in 0..axis_len {
                let idx = (o * axis_len + a) * inner + inn;
                let raw = src[idx];
                let v = match map_op {
                    Some(op) => apply_lax_elem(op, raw, raw, idx / cols_2d, idx % cols_2d),
                    None => raw,
                };
                acc = match reduce_op {
                    MonoidOp::Add => acc.add(v),
                    MonoidOp::Mul => acc.mul(v),
                    MonoidOp::Min => {
                        if v.p < acc.p { v } else { acc }
                    }
                    MonoidOp::Max => {
                        if v.p > acc.p { v } else { acc }
                    }
                };
            }
            out[o * inner + inn] = acc;
        }
    }
    out
}

fn eval_lax_stencil2d<'a>(
    src: &[LaxVal],
    width: usize,
    height: usize,
    radius: u8,
    boundary: crate::ir::BoundaryMode,
    fused_map: Option<ElemOp>,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, LaxVal>, LaxEvalError> {
    let diam = (2 * usize::from(radius) + 1) as u16;
    let area_p = (diam * diam) % LAX_FIELD_P;
    let inv_area_p = LaxVal::new(area_p, 1).inv_p().ok_or(LaxEvalError::ZeroDenominator)?;
    let inv_area = LaxVal { p: inv_area_p, q: inv_area_p % LAX_FIELD_Q, is_neg_inf: false };
    let r = i32::from(radius);
    let mut out = AVec::from_elem_in(LaxVal::ZERO, width * height, alloc);

    for y in 0..height {
        for x in 0..width {
            let mut acc = LaxVal::ZERO;
            let mut dy = -r;
            while dy <= r {
                let sy = boundary.resolve_index((y as i32) + dy, height as u32);
                let mut dx = -r;
                while dx <= r {
                    let sx = boundary.resolve_index((x as i32) + dx, width as u32);
                    let raw = src[sy * width + sx];
                    let v = match fused_map {
                        Some(op) => apply_lax_elem(op, raw, raw, sy, sx),
                        None => raw,
                    };
                    acc = acc.add(v);
                    dx += 1;
                }
                dy += 1;
            }
            out[y * width + x] = acc.mul(inv_area);
        }
    }
    Ok(out)
}

// ============================================================================
// Mirage Abstract-Expression Prefix Pruner (OSDI '25): Multi-Op Fusion Search
// ============================================================================

/// Dense typed handle into an [`AbstractExprPool`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct AbstractExprId(pub u32);

impl AbstractExprId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Symbolic tensor expression capturing algebraic provenance without concrete values for Mirage
/// prefix pruning and multi-op fusion discovery (LoRA, RMSNorm+MatMul, GatedMLP, FlashAttention).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AbstractExpr {
    /// External tensor input slot.
    Var(u16),
    /// Commutative elementwise addition (operands canonicalized `lhs <= rhs`).
    Add(AbstractExprId, AbstractExprId),
    /// Elementwise subtraction `lhs - rhs`.
    Sub(AbstractExprId, AbstractExprId),
    /// Commutative elementwise multiplication (operands canonicalized `lhs <= rhs`).
    Mul(AbstractExprId, AbstractExprId),
    /// Unary scaling by `f32::from_bits(scale_bits)`.
    Scale(AbstractExprId, u32),
    /// Unary exponential `exp(x)`.
    Exp(AbstractExprId),
    /// Unary 2D causal mask.
    Mask(AbstractExprId),
    /// Matrix multiplication `lhs @ rhs` (or `lhs @ rhs^T` when `transpose_rhs`).
    MatMul { lhs: AbstractExprId, rhs: AbstractExprId, transpose_rhs: bool },
    /// Softmax along `axis`.
    Softmax { input: AbstractExprId, axis: u8 },
    /// Monoid reduction along `axis`.
    Reduce { input: AbstractExprId, op: MonoidOp, axis: u8 },
    /// Tensor concatenation along `axis` (used in LoRA `[W, B] @ [X; A @ X]` rewrites).
    Concat { lhs: AbstractExprId, rhs: AbstractExprId, axis: u8 },
    /// Composite RMSNorm operator `x / rms(x)`.
    RmsNorm(AbstractExprId),
    /// Composite SiLU / Swish activation `x * sigmoid(x)`.
    Silu(AbstractExprId),
}

impl AbstractExpr {
    /// Bitmask identifying the operator family for fast prefix pruning.
    #[inline]
    const fn op_family_bit(self) -> u32 {
        match self {
            Self::Var(_) => 0,
            Self::Add(_, _) => 1 << 0,
            Self::Sub(_, _) => 1 << 1,
            Self::Mul(_, _) => 1 << 2,
            Self::Scale(_, _) => 1 << 3,
            Self::Exp(_) => 1 << 4,
            Self::Mask(_) => 1 << 5,
            Self::MatMul { .. } => 1 << 6,
            Self::Softmax { .. } => 1 << 7,
            Self::Reduce { .. } => 1 << 8,
            Self::Concat { .. } => 1 << 9,
            Self::RmsNorm(_) => 1 << 10,
            Self::Silu(_) => 1 << 11,
        }
    }

    #[inline]
    fn for_each_child(self, mut f: impl FnMut(AbstractExprId)) {
        match self {
            Self::Var(_) => {}
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) | Self::Concat { lhs: a, rhs: b, .. } => {
                f(a);
                f(b);
            }
            Self::MatMul { lhs, rhs, .. } => {
                f(lhs);
                f(rhs);
            }
            Self::Scale(a, _)
            | Self::Exp(a)
            | Self::Mask(a)
            | Self::Softmax { input: a, .. }
            | Self::Reduce { input: a, .. }
            | Self::RmsNorm(a)
            | Self::Silu(a) => {
                f(a);
            }
        }
    }
}

/// High-level multi-op fusion pattern discovered via abstract-expression matching.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FusionPattern {
    /// Low-Rank Adaptation: `W @ X + B @ (A @ X)` (or concatenated `[W, B] @ [X; A @ X]`).
    Lora { w: AbstractExprId, x: AbstractExprId, a: AbstractExprId, b: AbstractExprId },
    /// RMSNorm fused into MatMul: `RmsNorm(X) @ W`.
    RmsNormMatMul { x: AbstractExprId, w: AbstractExprId },
    /// Gated MLP / SwiGLU: `(Silu(X @ W_gate) * (X @ W_up)) @ W_down`.
    GatedMlp {
        x: AbstractExprId,
        w_gate: AbstractExprId,
        w_up: AbstractExprId,
        w_down: AbstractExprId,
    },
    /// Multi-head / FlashAttention: `Softmax(scale * (Q @ K^T)) @ V`.
    FlashAttention { q: AbstractExprId, k: AbstractExprId, v: AbstractExprId },
}

/// Interning arena for canonicalized [`AbstractExpr`] DAGs (`#![no_std]`, explicit [`Alloc`]).
#[derive(Debug)]
pub struct AbstractExprPool<'a> {
    exprs: AVec<'a, AbstractExpr>,
    alloc: Alloc<'a>,
}

impl<'a> AbstractExprPool<'a> {
    #[inline]
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self { exprs: AVec::new_in(alloc), alloc }
    }

    #[inline]
    pub fn get(&self, id: AbstractExprId) -> Option<AbstractExpr> {
        self.exprs.get(id.index()).copied()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.exprs.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.exprs.is_empty()
    }

    /// Interns `expr` with commutativity canonicalization for `Add` and `Mul`.
    pub fn intern(&mut self, expr: AbstractExpr) -> AbstractExprId {
        let canon = match expr {
            AbstractExpr::Add(a, b) if b < a => AbstractExpr::Add(b, a),
            AbstractExpr::Mul(a, b) if b < a => AbstractExpr::Mul(b, a),
            other => other,
        };
        for (idx, &existing) in self.exprs.iter().enumerate() {
            if existing == canon {
                return AbstractExprId(idx as u32);
            }
        }
        let id = AbstractExprId(self.exprs.len() as u32);
        self.exprs.push(canon);
        id
    }

    #[inline]
    pub fn var(&mut self, slot: u16) -> AbstractExprId {
        self.intern(AbstractExpr::Var(slot))
    }

    #[inline]
    pub fn add(&mut self, a: AbstractExprId, b: AbstractExprId) -> AbstractExprId {
        self.intern(AbstractExpr::Add(a, b))
    }

    #[inline]
    pub fn sub(&mut self, a: AbstractExprId, b: AbstractExprId) -> AbstractExprId {
        self.intern(AbstractExpr::Sub(a, b))
    }

    #[inline]
    pub fn mul(&mut self, a: AbstractExprId, b: AbstractExprId) -> AbstractExprId {
        self.intern(AbstractExpr::Mul(a, b))
    }

    #[inline]
    pub fn scale(&mut self, a: AbstractExprId, factor: f32) -> AbstractExprId {
        self.intern(AbstractExpr::Scale(a, factor.to_bits()))
    }

    #[inline]
    pub fn exp(&mut self, a: AbstractExprId) -> AbstractExprId {
        self.intern(AbstractExpr::Exp(a))
    }

    #[inline]
    pub fn matmul(
        &mut self,
        lhs: AbstractExprId,
        rhs: AbstractExprId,
        transpose_rhs: bool,
    ) -> AbstractExprId {
        self.intern(AbstractExpr::MatMul { lhs, rhs, transpose_rhs })
    }

    #[inline]
    pub fn softmax(&mut self, input: AbstractExprId, axis: u8) -> AbstractExprId {
        self.intern(AbstractExpr::Softmax { input, axis })
    }

    #[inline]
    pub fn reduce(&mut self, input: AbstractExprId, op: MonoidOp, axis: u8) -> AbstractExprId {
        self.intern(AbstractExpr::Reduce { input, op, axis })
    }

    #[inline]
    pub fn concat(&mut self, lhs: AbstractExprId, rhs: AbstractExprId, axis: u8) -> AbstractExprId {
        self.intern(AbstractExpr::Concat { lhs, rhs, axis })
    }

    #[inline]
    pub fn rms_norm(&mut self, input: AbstractExprId) -> AbstractExprId {
        self.intern(AbstractExpr::RmsNorm(input))
    }

    #[inline]
    pub fn silu(&mut self, input: AbstractExprId) -> AbstractExprId {
        self.intern(AbstractExpr::Silu(input))
    }

    /// Lowers a [`ComputeGraph`] into an [`AbstractExprPool`], returning the pool and the primary
    /// output's [`AbstractExprId`] (if any).
    pub fn from_compute_graph(
        graph: &ComputeGraph<'_>,
        alloc: Alloc<'a>,
    ) -> (Self, Option<AbstractExprId>) {
        let mut pool = Self::new(alloc);
        let nodes = graph.nodes();
        let mut map: AVec<'a, Option<AbstractExprId>> = AVec::from_elem_in(None, nodes.len(), alloc);

        for (idx, node) in nodes.iter().enumerate() {
            let id = NodeId(idx as u32);
            if graph.is_dead(id) {
                continue;
            }
            let expr_id = match node.op {
                ComputeOp::Input { slot, .. } => Some(pool.var(slot)),
                ComputeOp::Map { inputs: [a, b], arity, kind, .. } => {
                    let ea = map[a.index()];
                    let eb = if arity == 2 { map[b.index()] } else { ea };
                    match (ea, eb) {
                        (Some(la), Some(rb)) => Some(match kind {
                            ElemOp::Add => pool.add(la, rb),
                            ElemOp::Sub => pool.sub(la, rb),
                            ElemOp::Mul => pool.mul(la, rb),
                            ElemOp::Scale(bits) => pool.intern(AbstractExpr::Scale(la, bits)),
                            ElemOp::Exp => pool.exp(la),
                            ElemOp::NegInfMask => pool.intern(AbstractExpr::Mask(la)),
                            ElemOp::Cast => la,
                        }),
                        _ => None,
                    }
                }
                ComputeOp::MatMul { lhs, rhs, transpose_rhs, .. } => {
                    match (map[lhs.index()], map[rhs.index()]) {
                        (Some(la), Some(rb)) => Some(pool.matmul(la, rb, transpose_rhs)),
                        _ => None,
                    }
                }
                ComputeOp::Softmax { input, axis, .. } => {
                    map[input.index()].map(|i| pool.softmax(i, axis))
                }
                ComputeOp::Reduce { input, op, axis } => {
                    map[input.index()].map(|i| pool.reduce(i, op, axis))
                }
                ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
                    map[input.index()].map(|i| {
                        let mapped = match map_op {
                            ElemOp::Add => pool.add(i, i),
                            ElemOp::Sub => pool.sub(i, i),
                            ElemOp::Mul => pool.mul(i, i),
                            ElemOp::Scale(bits) => pool.intern(AbstractExpr::Scale(i, bits)),
                            ElemOp::Exp => pool.exp(i),
                            ElemOp::NegInfMask => pool.intern(AbstractExpr::Mask(i)),
                            ElemOp::Cast => i,
                        };
                        pool.reduce(mapped, reduce_op, axis)
                    })
                }
                ComputeOp::FusedFlashAttention { q, k, v, scale_bits, .. } => {
                    match (map[q.index()], map[k.index()], map[v.index()]) {
                        (Some(eq), Some(ek), Some(ev)) => {
                            let qk = pool.matmul(eq, ek, true);
                            let sc = pool.intern(AbstractExpr::Scale(qk, scale_bits));
                            let sm = pool.softmax(sc, 1);
                            Some(pool.matmul(sm, ev, false))
                        }
                        _ => None,
                    }
                }
                ComputeOp::Worklist { initial, .. }
                | ComputeOp::Fft2d { input: initial, .. }
                | ComputeOp::Stencil2d { input: initial, .. }
                | ComputeOp::FusedMapStencil { input: initial, .. } => map[initial.index()],
            };
            map[idx] = expr_id;
        }

        let root = graph.outputs().first().and_then(|&id| map.get(id.index()).copied().flatten());
        (pool, root)
    }

    /// Returns a 64-bit mask of all `Var(slot)` inputs (`slot < 64`) reachable from `root`.
    pub fn collect_var_mask(&self, root: AbstractExprId) -> u64 {
        let mut mask = 0u64;
        let mut stack = AVec::new_in(self.alloc);
        stack.push(root);
        let mut visited = AVec::from_elem_in(false, self.exprs.len(), self.alloc);
        while let Some(id) = stack.pop() {
            let idx = id.index();
            if idx >= visited.len() || visited[idx] {
                continue;
            }
            visited[idx] = true;
            if let Some(expr) = self.get(id) {
                if let AbstractExpr::Var(slot) = expr
                    && slot < 64
                {
                    mask |= 1u64 << slot;
                }
                expr.for_each_child(|c| stack.push(c));
            }
        }
        mask
    }

    /// Returns a bitmask of all non-`Var` operator families present in `root`.
    pub fn collect_op_mask(&self, root: AbstractExprId) -> u32 {
        let mut mask = 0u32;
        let mut stack = AVec::new_in(self.alloc);
        stack.push(root);
        let mut visited = AVec::from_elem_in(false, self.exprs.len(), self.alloc);
        while let Some(id) = stack.pop() {
            let idx = id.index();
            if idx >= visited.len() || visited[idx] {
                continue;
            }
            visited[idx] = true;
            if let Some(expr) = self.get(id) {
                mask |= expr.op_family_bit();
                expr.for_each_child(|c| stack.push(c));
            }
        }
        mask
    }

    /// Collects all distinct non-`Var` sub-expressions reachable from `root`.
    pub fn collect_non_var_subexprs(&self, root: AbstractExprId) -> AVec<'a, AbstractExprId> {
        let mut out = AVec::new_in(self.alloc);
        let mut stack = AVec::new_in(self.alloc);
        stack.push(root);
        let mut visited = AVec::from_elem_in(false, self.exprs.len(), self.alloc);
        while let Some(id) = stack.pop() {
            let idx = id.index();
            if idx >= visited.len() || visited[idx] {
                continue;
            }
            visited[idx] = true;
            if let Some(expr) = self.get(id) {
                if !matches!(expr, AbstractExpr::Var(_)) {
                    out.push(id);
                }
                expr.for_each_child(|c| stack.push(c));
            }
        }
        out
    }
}

/// Discovers canonical multi-op fusion patterns (`Lora`, `RmsNormMatMul`, `GatedMlp`,
/// `FlashAttention`) from a root [`AbstractExprId`].
pub fn discover_fusion_pattern(
    pool: &AbstractExprPool<'_>,
    root: AbstractExprId,
) -> Option<FusionPattern> {
    let expr = pool.get(root)?;

    // 1. LoRA standard form: `Add(MatMul(W, X), MatMul(B, MatMul(A, X)))`
    //    or concatenated form: `MatMul(Concat(W, B), Concat(X, MatMul(A, X)))`.
    if let AbstractExpr::Add(lhs, rhs) = expr {
        for (m1, m2) in [(lhs, rhs), (rhs, lhs)] {
            if let (
                Some(AbstractExpr::MatMul { lhs: w, rhs: x1, transpose_rhs: false }),
                Some(AbstractExpr::MatMul { lhs: b, rhs: ax, transpose_rhs: false }),
            ) = (pool.get(m1), pool.get(m2))
                && let Some(AbstractExpr::MatMul { lhs: a, rhs: x2, transpose_rhs: false }) =
                    pool.get(ax)
                && x1 == x2
            {
                return Some(FusionPattern::Lora { w, x: x1, a, b });
            }
        }
    }
    if let AbstractExpr::MatMul { lhs, rhs, transpose_rhs: false } = expr
        && let (
            Some(AbstractExpr::Concat { lhs: w, rhs: b, .. }),
            Some(AbstractExpr::Concat { lhs: x1, rhs: ax, .. }),
        ) = (pool.get(lhs), pool.get(rhs))
        && let Some(AbstractExpr::MatMul { lhs: a, rhs: x2, transpose_rhs: false }) = pool.get(ax)
        && x1 == x2
    {
        return Some(FusionPattern::Lora { w, x: x1, a, b });
    }

    // 2. RMSNorm + MatMul: `MatMul(RmsNorm(X), W)`.
    if let AbstractExpr::MatMul { lhs, rhs, .. } = expr
        && let Some(AbstractExpr::RmsNorm(x)) = pool.get(lhs)
    {
        return Some(FusionPattern::RmsNormMatMul { x, w: rhs });
    }

    // 3. GatedMLP / SwiGLU: `MatMul(Mul(Silu(MatMul(X, W_gate)), MatMul(X, W_up)), W_down)`.
    if let AbstractExpr::MatMul { lhs, rhs: w_down, transpose_rhs: false } = expr
        && let Some(AbstractExpr::Mul(m1, m2)) = pool.get(lhs)
    {
        for (s_side, u_side) in [(m1, m2), (m2, m1)] {
            if let (
                Some(AbstractExpr::Silu(gate_mm)),
                Some(AbstractExpr::MatMul { lhs: x_up, rhs: w_up, .. }),
            ) = (pool.get(s_side), pool.get(u_side))
                && let Some(AbstractExpr::MatMul { lhs: x_gate, rhs: w_gate, .. }) =
                    pool.get(gate_mm)
                && x_gate == x_up
            {
                return Some(FusionPattern::GatedMlp { x: x_gate, w_gate, w_up, w_down });
            }
        }
    }

    // 4. FlashAttention: `MatMul(Softmax([Mask/Scale](MatMul(Q, K^T))), V)`.
    if let AbstractExpr::MatMul { lhs, rhs: v, transpose_rhs: false } = expr
        && let Some(AbstractExpr::Softmax { input: mut cur, .. }) = pool.get(lhs)
    {
        for _ in 0..2 {
            match pool.get(cur) {
                Some(AbstractExpr::Scale(inner, _) | AbstractExpr::Mask(inner)) => cur = inner,
                _ => break,
            }
        }
        if let Some(AbstractExpr::MatMul { lhs: q, rhs: k, transpose_rhs: true }) = pool.get(cur) {
            return Some(FusionPattern::FlashAttention { q, k, v });
        }
    }

    None
}

/// Convenience helper extracting a [`FusionPattern`] directly from a [`ComputeGraph`].
pub fn discover_graph_fusion_pattern(
    graph: &ComputeGraph<'_>,
    alloc: Alloc<'_>,
) -> Option<FusionPattern> {
    let (pool, root) = AbstractExprPool::from_compute_graph(graph, alloc);
    discover_fusion_pattern(&pool, root?)
}

/// Reason a candidate search prefix was pruned by [`PrefixPruner`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PruneReason {
    /// One or more input variables required by the target expression are absent from the prefix.
    MissingRequiredInputs { missing_mask: u64 },
    /// Remaining operator budget cannot synthesize the missing required sub-expressions.
    InsufficientOpBudget { min_ops_needed: u8, remaining_ops: u8 },
    /// Prefix introduced an operator family unreachable from the target specification.
    UnreachableOpFamily { extra_op_mask: u32 },
}

/// Decision returned by [`PrefixPruner::check_prefix`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PruneDecision {
    /// Prefix can still reach the target within `remaining_ops`.
    Keep { matched_subexprs: u16, min_ops_needed: u8 },
    /// Prefix is provably unable to reach the target and is pruned immediately.
    Prune(PruneReason),
}

impl PruneDecision {
    #[inline]
    pub const fn is_kept(self) -> bool {
        matches!(self, Self::Keep { .. })
    }

    #[inline]
    pub const fn is_pruned(self) -> bool {
        matches!(self, Self::Prune(_))
    }
}

/// Mirage abstract-expression prefix pruner (OSDI '25) for bounded multi-op fusion search.
#[derive(Debug)]
pub struct PrefixPruner<'a> {
    target: AbstractExprId,
    required_vars: u64,
    allowed_op_mask: u32,
    required_subexprs: AVec<'a, AbstractExprId>,
    pattern: Option<FusionPattern>,
}

impl<'a> PrefixPruner<'a> {
    /// Compiles reachability invariants for `target` inside `pool`.
    pub fn new(pool: &AbstractExprPool<'a>, target: AbstractExprId) -> Self {
        let required_vars = pool.collect_var_mask(target);
        let mut allowed_op_mask = pool.collect_op_mask(target);
        let required_subexprs = pool.collect_non_var_subexprs(target);
        let pattern = discover_fusion_pattern(pool, target);

        // Allow algebraic rewrite operators known to be equivalent for discovered patterns:
        // e.g. LoRA `W*X + B*(A*X)` may be synthesized via `Concat([W,B]) @ Concat([X, A*X])`.
        if matches!(pattern, Some(FusionPattern::Lora { .. })) {
            allowed_op_mask |= AbstractExpr::Concat {
                lhs: AbstractExprId(0),
                rhs: AbstractExprId(0),
                axis: 0,
            }
            .op_family_bit();
        }

        Self { target, required_vars, allowed_op_mask, required_subexprs, pattern }
    }

    /// Discovered multi-op [`FusionPattern`] for the target, if any.
    #[inline]
    pub const fn pattern(&self) -> Option<FusionPattern> {
        self.pattern
    }

    /// Checks whether a partial bottom-up search `prefix` can still construct `self.target` within
    /// `remaining_ops` additional operators.
    pub fn check_prefix(
        &self,
        pool: &AbstractExprPool<'_>,
        prefix: &[AbstractExprId],
        remaining_ops: u8,
    ) -> PruneDecision {
        // 1. Every input variable required by the target must be present in the prefix's inputs.
        let mut prefix_vars = 0u64;
        for &id in prefix {
            prefix_vars |= pool.collect_var_mask(id);
        }
        let missing_vars = self.required_vars & !prefix_vars;
        if missing_vars != 0 {
            return PruneDecision::Prune(PruneReason::MissingRequiredInputs {
                missing_mask: missing_vars,
            });
        }

        // 2. Direct match or algebraically equivalent pattern completion (e.g. LoRA concat form).
        for &id in prefix {
            if id == self.target {
                return PruneDecision::Keep {
                    matched_subexprs: self.required_subexprs.len() as u16,
                    min_ops_needed: 0,
                };
            }
            if let Some(target_pat) = self.pattern
                && discover_fusion_pattern(pool, id) == Some(target_pat)
            {
                return PruneDecision::Keep {
                    matched_subexprs: self.required_subexprs.len() as u16,
                    min_ops_needed: 0,
                };
            }
        }

        // 3. Reject prefixes that introduce an operator family unreachable from the target spec.
        for &id in prefix {
            let op_mask = pool.collect_op_mask(id);
            let extra = op_mask & !self.allowed_op_mask;
            if extra != 0 {
                return PruneDecision::Prune(PruneReason::UnreachableOpFamily {
                    extra_op_mask: extra,
                });
            }
        }

        // 4. Lower-bound remaining operators needed from unmatched required sub-expressions.
        let mut matched: u16 = 0;
        let mut has_lora_concat = false;
        if let Some(FusionPattern::Lora { w, b, x, .. }) = self.pattern {
            for &id in prefix {
                if let Some(AbstractExpr::Concat { lhs, rhs, .. }) = pool.get(id)
                    && ((lhs == w && rhs == b) || lhs == x)
                {
                    has_lora_concat = true;
                }
            }
        }

        for &req in self.required_subexprs.iter() {
            if prefix.contains(&req) {
                matched += 1;
            }
        }

        let raw_missing = self.required_subexprs.len().saturating_sub(usize::from(matched));
        // When synthesizing LoRA via `Concat([W, B]) @ Concat([X, A@X])`, `Add` + `MatMul(W,X)`
        // + `MatMul(B,AX)` collapse into `Concat(X,AX)` + `MatMul`, saving up to 1 op once
        // `Concat(W, B)` is present.
        let min_needed_usize = if has_lora_concat {
            raw_missing.saturating_sub(1).max(1)
        } else {
            raw_missing
        };
        let min_ops_needed = min_needed_usize.min(usize::from(u8::MAX)) as u8;

        if min_ops_needed > remaining_ops {
            PruneDecision::Prune(PruneReason::InsufficientOpBudget {
                min_ops_needed,
                remaining_ops,
            })
        } else {
            PruneDecision::Keep { matched_subexprs: matched, min_ops_needed }
        }
    }
}
