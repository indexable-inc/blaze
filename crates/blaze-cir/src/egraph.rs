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

use crate::ir::{ComputeGraph, ComputeNode, ComputeOp, ElemOp, NodeId, Shape};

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
