//! Structured algebraic e-graph rewrite & equality-saturation pass over [`ComputeGraph`].
//!
//! Preserves numeric contracts (`NumericPolicy`) as hard admissibility guards:
//! - **Rule 1 (Map-Reduce Fusion):** `Reduce(Map(x, op), monoid)` → `FusedMapReduce(x, op, monoid)`,
//!   eliminating the intermediate HBM buffer while preserving bit-identical evaluation order.
//! - **Rule 2 (Online-Softmax FlashAttention Fusion):**
//!   `MatMul(Softmax([Mask/Scale](MatMul(Q, K^T))), V)` → `FusedFlashAttention(Q, K, V, ...)`
//!   **ONLY IF** the matched operations share one policy permitting online fusion.
//!   Otherwise refuses fusion and records `refused_by_numeric_contract += 1`.
//! - **Rule 3 (Dead Intermediate Elimination):** marks unreachable intermediate nodes dead so
//!   eliminated $O(N^2)$ attention matrices and map temporaries drop out of HBM traffic.

use crate::gpu::{
    BoundaryMode, ComputeGraph, ComputeNode, ComputeNodeId, ComputeOp, ElemOp, MonoidOp, Shape,
};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::{BTreeMap, CompactVec, Vec};

/// Hard iteration bound for equality saturation (`bounded-progress`, Rule 18).
pub const MAX_SATURATION_ROUNDS: usize = 16;

/// Equivalence-class identifier inside [`EGraph`].
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq, Hash))]
#[derive(PartialOrd, Ord)]
#[repr(transparent)]
pub struct EClassId(pub u32);

/// Summary statistics returned by [`optimize_graph`].
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq))]
#[derive(Default)]
pub struct RewriteStats {
    /// Number of `Map -> Reduce` pairs fused into [`ComputeOp::FusedMapReduce`].
    pub map_reduce_fused: u32,
    /// Number of `Map -> Stencil2d` pairs fused into [`ComputeOp::FusedMapStencil`].
    pub map_stencil_fused: u32,
    /// Number of attention chains fused into [`ComputeOp::FusedFlashAttention`].
    pub flash_attention_fused: u32,
    /// Number of candidate online-softmax fusions rejected due to [`crate::gpu::NumericPolicy`].
    pub refused_by_numeric_contract: u32,
    /// Total HBM bytes eliminated by fusion + dead intermediate elimination.
    pub hbm_bytes_saved: u64,
}

/// Compact union-find + cost-selected equivalence classes over compute nodes.
#[derive(Debug)]
#[blaze::linear]
pub struct EGraph {
    parent: Vec<u32>,
    best_node: Vec<ComputeNode>,
    best_cost: Vec<u64>,
}

/// Estimates materialized tensor traffic for an e-node, including candidates outside the graph.
impl<'a> DropWith<Alloc<'a>> for EGraph {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.parent.drop_with(alloc);
        self.best_node.drop_with(alloc);
        self.best_cost.drop_with(alloc);
    }
}

impl EGraph {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }

    /// Initializes one equivalence class per node in `graph` seeded with its HBM cost.
    pub fn from_graph(graph: &ComputeGraph) -> Option<Self> using alloc: Alloc<'_> {
        let n = graph.nodes().len();
        if u32::try_from(n).is_err() {
            return None;
        }
        let mut classes = LinearGuard::new(
            Self { parent: Vec::new(), best_node: Vec::new(), best_cost: Vec::new() },
            move |e: Self| e.drop_with(alloc),
        );
        if classes.parent.try_reserve(n).is_err()
            || classes.best_node.try_reserve(n).is_err()
            || classes.best_cost.try_reserve(n).is_err()
        {
            return None;
        }

        for (idx, &node) in graph.nodes().iter().enumerate() {
            let id = crate::numeric::usize_low_u32(idx);
            classes.parent.push(id);
            classes.best_node.push(node);
            let cost = if graph.is_dead(ComputeNodeId(id)) {
                0
            } else {
                graph.node_hbm_bytes(&node)
            };
            classes.best_cost.push(cost);
        }

        Some(LinearGuard::dismiss(classes))
    }

    /// Finds the canonical [`EClassId`] representative with path compression.
    pub fn find(&mut self, mut id: EClassId) -> Option<EClassId> {
        let mut root = id.0;
        loop {
            let next = *self.parent.get(crate::numeric::u32_to_usize(root))?;
            if next == root {
                break;
            }
            root = next;
        }
        while id.0 != root {
            let slot = self.parent.get_mut(crate::numeric::u32_to_usize(id.0))?;
            id = EClassId(core::mem::replace(slot, root));
        }
        Some(EClassId(root))
    }

    /// Unions two equivalence classes, retaining the lower-cost representative.
    pub fn union(&mut self, a: EClassId, b: EClassId) -> Option<EClassId> {
        let ra = self.find(a)?;
        let rb = self.find(b)?;
        if ra == rb {
            return Some(ra);
        }
        let ia = crate::numeric::u32_to_usize(ra.0);
        let ib = crate::numeric::u32_to_usize(rb.0);
        let cost = *self.best_cost.get(ib)?;
        if cost < *self.best_cost.get(ia)? {
            let node = *self.best_node.get(ib)?;
            *self.best_node.get_mut(ia)? = node;
            *self.best_cost.get_mut(ia)? = cost;
        }
        *self.parent.get_mut(ib)? = ra.0;
        Some(ra)
    }

    /// Proposes an algebraically equivalent candidate e-node for a known class.
    pub fn offer_equivalent(
        &mut self,
        class: EClassId,
        candidate: ComputeNode,
        candidate_cost: u64,
    ) -> bool {
        let Some(root) = self.find(class) else { return false };
        let idx = crate::numeric::u32_to_usize(root.0);
        let (Some(cost), Some(node)) = (self.best_cost.get_mut(idx), self.best_node.get_mut(idx))
        else {
            return false;
        };
        if candidate_cost >= *cost {
            return false;
        }
        *node = candidate;
        *cost = candidate_cost;
        true
    }

    /// Returns the lowest-cost extracted node, or None for an unknown class.
    pub fn best_for(&mut self, class: EClassId) -> Option<ComputeNode> {
        let root = self.find(class)?;
        self.best_node.get(crate::numeric::u32_to_usize(root.0)).copied()
    }

    /// Compare a fused node against the full materialized chain it replaces.
    fn offer_chain(&mut self, id: ComputeNodeId, fused: ComputeNode, before: u64, after: u64) -> bool {
        let Some(cost) = self.best_cost.get_mut(id.index()) else { return false };
        *cost = (*cost).max(before);
        self.offer_equivalent(EClassId(id.0), fused, after)
    }
}

/// Runs bounded algebraic equality saturation, cost-based extraction, and dead intermediate
/// elimination on `graph`.
pub fn optimize_graph(graph: &mut ComputeGraph) -> RewriteStats using alloc: Alloc<'_> {
    let hbm_before = graph.estimated_hbm_bytes();
    let n = graph.nodes().len();

    let mut stats = RewriteStats::default();
    if n == 0 {
        return stats;
    }

    let Some(mut egraph) = EGraph::from_graph(graph) else { return stats };
    let Ok(mut refused_seen) = Vec::try_from_elem(false, n) else {
        egraph.free();
        return stats;
    };

    for _round in 0..MAX_SATURATION_ROUNDS {
        let mut changed = false;

        // Rule 2: Online-Softmax FlashAttention Fusion (checked before map-reduce so optional
        // attention scale/mask maps stay part of the attention chain).
        for idx in 0..n {
            let id = ComputeNodeId(crate::numeric::usize_low_u32(idx));
            if graph.is_dead(id) {
                continue;
            }
            match match_flash_attention(graph, id) {
                AttentionMatch::None => {}
                AttentionMatch::RefusedByContract => {
                    let Some(seen) = refused_seen.get_mut(idx) else { continue };
                    if !*seen {
                        *seen = true;
                        stats.refused_by_numeric_contract = stats.refused_by_numeric_contract.strict_add(1);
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
                            ),
                            LaxVerifyResult::Equivalent { .. }
                        );
                    if !lax_ok {
                        continue;
                    }
                    if egraph.offer_chain(id, fused, unfused_chain_hbm, fused_hbm) {
                        graph.replace_node(id, fused);
                        stats.flash_attention_fused = stats.flash_attention_fused.strict_add(1);
                        changed = true;
                    }
                }
            }
        }

        // Rule 1: Map-Reduce Fusion.
        for idx in 0..n {
            let id = ComputeNodeId(crate::numeric::usize_low_u32(idx));
            if graph.is_dead(id) {
                continue;
            }
            if let Some((fused, unfused_hbm, fused_hbm)) = match_map_reduce(graph, id) {
                if egraph.offer_chain(id, fused, unfused_hbm, fused_hbm) {
                    graph.replace_node(id, fused);
                    stats.map_reduce_fused = stats.map_reduce_fused.strict_add(1);
                    changed = true;
                }
            }
        }

        // Rule 1b: Map-Stencil Fusion (`Stencil2d(Map(x, op)) -> FusedMapStencil(x, op, ...)`).
        for idx in 0..n {
            let id = ComputeNodeId(crate::numeric::usize_low_u32(idx));
            if graph.is_dead(id) {
                continue;
            }
            if let Some((fused, unfused_hbm, fused_hbm)) = match_map_stencil(graph, id) {
                if egraph.offer_chain(id, fused, unfused_hbm, fused_hbm) {
                    graph.replace_node(id, fused);
                    stats.map_stencil_fused = stats.map_stencil_fused.strict_add(1);
                    changed = true;
                }
            }
        }

        if !changed {
            break;
        }
    }

    // Rule 3: Dead Intermediate Elimination (backward reachability from graph outputs).
    // Extraction is complete. Reuse its per-node storage for the reachability walk.
    eliminate_dead_intermediates(graph, refused_seen.as_mut_slice(), &mut egraph.parent);
    refused_seen.free();
    egraph.free();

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
fn match_flash_attention(graph: &ComputeGraph, pv_id: ComputeNodeId) -> AttentionMatch {
    let nodes = graph.nodes();
    let Some(&pv_node) = nodes.get(pv_id.index()) else { return AttentionMatch::None };

    let ComputeOp::MatMul { lhs: p_id, rhs: v_id, m: pv_m, n: pv_n, k: pv_k, transpose_rhs: false } =
        pv_node.op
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

    // One fused policy controls every stage, including FMA and the softmax exp budget.
    let mut all_allow_online =
        pv_node.policy.allows_online_fusion() && p_node.policy == pv_node.policy;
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
                all_allow_online &= cur_node.policy == pv_node.policy;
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
                all_allow_online &= cur_node.policy == pv_node.policy;
                unfused_chain_hbm =
                    unfused_chain_hbm.saturating_add(graph.node_hbm_bytes(&cur_node));
                cur_id = prev;
            }
            ComputeOp::Input { .. }
            | ComputeOp::Map { .. }
            | ComputeOp::MatMul { .. }
            | ComputeOp::Softmax { .. }
            | ComputeOp::Reduce { .. }
            | ComputeOp::FusedMapReduce { .. }
            | ComputeOp::FusedFlashAttention { .. }
            | ComputeOp::Worklist { .. }
            | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. }
            | ComputeOp::FusedMapStencil { .. } => break,
        }
    }

    let Some(qk_node) = nodes.get(cur_id.index()).copied() else {
        return AttentionMatch::None;
    };
    let ComputeOp::MatMul { lhs: q_id, rhs: k_id, m: qk_m, n: qk_n, k: qk_k, transpose_rhs: true } =
        qk_node.op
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

    all_allow_online &= qk_node.policy == pv_node.policy;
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
    let max_sram_tile = 4096u32.strict_div(head_dim.max(1)).clamp(1, 64);
    if seq_len <= max_sram_tile { (seq_len / 2).max(1) } else { max_sram_tile }
}

/// Matches `Reduce(Map(x, map_op), reduce_op, axis)` for unary or self-binary maps.
fn match_map_reduce(
    graph: &ComputeGraph,
    red_id: ComputeNodeId,
) -> Option<(ComputeNode, u64, u64)> {
    let nodes = graph.nodes();
    let red_node = *nodes.get(red_id.index())?;

    let ComputeOp::Reduce { input: map_id, op: reduce_op, axis } = red_node.op else {
        return None;
    };
    let map_node = nodes.get(map_id.index()).copied()?;
    if map_node.ty != red_node.ty || map_node.policy != red_node.policy {
        return None;
    }

    let ComputeOp::Map { inputs: [x_id, y_id], arity, kind: map_op, .. } = map_node.op else {
        return None;
    };
    let single_source = arity == map_op.expected_arity() && (arity == 1 || x_id == y_id);
    if !single_source {
        return None;
    }

    let unfused_hbm =
        graph.node_hbm_bytes(&map_node).saturating_add(graph.node_hbm_bytes(&red_node));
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
fn match_map_stencil(
    graph: &ComputeGraph,
    st_id: ComputeNodeId,
) -> Option<(ComputeNode, u64, u64)> {
    let nodes = graph.nodes();
    let st_node = *nodes.get(st_id.index())?;

    let ComputeOp::Stencil2d { input: map_id, width, height, radius, boundary } = st_node.op else {
        return None;
    };
    let map_node = nodes.get(map_id.index()).copied()?;
    if map_node.ty != st_node.ty || map_node.policy != st_node.policy {
        return None;
    }

    let ComputeOp::Map { inputs: [x_id, y_id], arity, kind: map_op, .. } = map_node.op else {
        return None;
    };
    let single_source = arity == map_op.expected_arity() && (arity == 1 || x_id == y_id);
    if !single_source {
        return None;
    }

    let unfused_hbm =
        graph.node_hbm_bytes(&map_node).saturating_add(graph.node_hbm_bytes(&st_node));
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
fn eliminate_dead_intermediates(
    graph: &mut ComputeGraph,
    reachable: &mut [bool],
    stack: &mut Vec<u32>,
) using alloc: Alloc<'_> {
    reachable.fill(false);
    stack.clear();

    for &out in graph.outputs() {
        let idx = out.index();
        if let Some(seen) = reachable.get_mut(idx).filter(|v| !**v) {
            *seen = true;
            stack.push(out.0);
        }
    }

    while let Some(id) = stack.pop() {
        let Some(&node) = graph.nodes().get(ComputeNodeId(id).index()) else { continue };
        let op = node.op;
        op.for_each_input(|dep| {
            let idx = dep.index();
            if let Some(seen) = reachable.get_mut(idx).filter(|v| !**v) {
                *seen = true;
                stack.push(dep.0);
            }
        });
    }

    for (idx, &is_live) in reachable.iter().enumerate() {
        graph.set_dead(ComputeNodeId(crate::numeric::usize_low_u32(idx)), !is_live);
    }
}

/// Returns `true` when `graph` is compact enough to run inline finite-field LAX pre-filtering
/// inside [`optimize_graph`] with sub-millisecond overhead.
fn should_run_inline_lax(graph: &ComputeGraph) -> bool {
    let mut max_elems = 0u64;
    for (idx, node) in graph.nodes().iter().enumerate() {
        let Ok(raw_id) = u32::try_from(idx) else {
            break;
        };
        if !graph.is_dead(ComputeNodeId(raw_id)) {
            max_elems = max_elems.max(node.shape.elem_count());
        }
    }
    max_elems > 0 && max_elems <= 1024
}

// ============================================================================
// Mirage Finite-Field LAX Probabilistic Verifier (OSDI '25, Z_227 x Z_113)
// ============================================================================

#[inline]
const fn u16_to_u32(x: u16) -> u32 {
    let [b0, b1] = x.to_le_bytes();
    u32::from_le_bytes([b0, b1, 0, 0])
}

#[inline]
const fn low_u16_from_u32(x: u32) -> u16 {
    let [b0, b1, ..] = x.to_le_bytes();
    u16::from_le_bytes([b0, b1])
}

#[inline]
const fn low_u16_from_u64(x: u64) -> u16 {
    let [b0, b1, ..] = x.to_le_bytes();
    u16::from_le_bytes([b0, b1])
}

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
    let m = u16_to_u32(modulus);
    if m <= 1 {
        return 0;
    }
    let mut acc: u32 = 1;
    let mut b: u32 = u16_to_u32(base) % m;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = acc.strict_mul(b) % m;
        }
        b = b.strict_mul(b) % m;
        exp >>= 1;
    }
    low_u16_from_u32(acc)
}

/// Element of the Mirage LAX dual finite field `Z_227 x Z_113` with an explicit `-inf` mask bit
/// so causal attention (`exp(-inf) == 0`) verifies identically.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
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
        let exp_raw = (bits >> 23) & 0xff;
        let exp_bits = i32::from_le_bytes(exp_raw.to_le_bytes());
        let frac = bits & 0x7f_ffff;

        if exp_bits == 0xff {
            return if frac == 0 && sign { Self::NEG_INF } else { Self::ZERO };
        }
        if exp_bits == 0 && frac == 0 {
            return Self::ZERO;
        }

        let (sig, exp2): (u32, i32) =
            if exp_bits == 0 { (frac, -149) } else { ((1u32 << 23) | frac, exp_bits.strict_sub(150)) };

        let p_mod = u16_to_u32(LAX_FIELD_P);
        let q_mod = u16_to_u32(LAX_FIELD_Q);
        let sig_p = low_u16_from_u32(sig.strict_rem(p_mod));
        let sig_q = low_u16_from_u32(sig.strict_rem(q_mod));

        let e = exp2.unsigned_abs();
        let (pow2_p, pow2_q) = if exp2 >= 0 {
            (lax_mod_pow(2, e, LAX_FIELD_P), lax_mod_pow(2, e, LAX_FIELD_Q))
        } else {
            (lax_mod_pow(INV2_P, e, LAX_FIELD_P), lax_mod_pow(INV2_Q, e, LAX_FIELD_Q))
        };

        let mut vp = low_u16_from_u32(u16_to_u32(sig_p).strict_mul(u16_to_u32(pow2_p)).strict_rem(p_mod));
        let mut vq = low_u16_from_u32(u16_to_u32(sig_q).strict_mul(u16_to_u32(pow2_q)).strict_rem(q_mod));
        if sign {
            if vp != 0 {
                vp = LAX_FIELD_P.strict_sub(vp);
            }
            if vq != 0 {
                vq = LAX_FIELD_Q.strict_sub(vq);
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
            p: (self.p % LAX_FIELD_P + rhs.p % LAX_FIELD_P) % LAX_FIELD_P,
            q: (self.q % LAX_FIELD_Q + rhs.q % LAX_FIELD_Q) % LAX_FIELD_Q,
            is_neg_inf: false,
        }
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        if self.is_neg_inf || rhs.is_neg_inf {
            return Self::NEG_INF;
        }
        Self {
            p: (self.p % LAX_FIELD_P + LAX_FIELD_P - rhs.p % LAX_FIELD_P) % LAX_FIELD_P,
            q: (self.q % LAX_FIELD_Q + LAX_FIELD_Q - rhs.q % LAX_FIELD_Q) % LAX_FIELD_Q,
            is_neg_inf: false,
        }
    }

    #[inline]
    pub const fn mul(self, rhs: Self) -> Self {
        if self.is_neg_inf || rhs.is_neg_inf {
            return Self::NEG_INF;
        }
        Self {
            p: low_u16_from_u32(u16_to_u32(self.p).strict_mul(u16_to_u32(rhs.p)).strict_rem(u16_to_u32(LAX_FIELD_P))),
            q: low_u16_from_u32(u16_to_u32(self.q).strict_mul(u16_to_u32(rhs.q)).strict_rem(u16_to_u32(LAX_FIELD_Q))),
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
        let ep = lax_mod_pow(LAX_OMEGA, u16_to_u32(self.q), LAX_FIELD_P);
        Self { p: ep, q: ep % LAX_FIELD_Q, is_neg_inf: false }
    }

    /// Multiplicative inverse in `Z_227` via Fermat's Little Theorem (`p^{225} mod 227`), or `None`
    /// when `self.p == 0`.
    #[inline]
    pub const fn inv_p(self) -> Option<u16> {
        if self.p % LAX_FIELD_P == 0 {
            None
        } else {
            Some(lax_mod_pow(self.p, u16_to_u32(LAX_FIELD_P - 2), LAX_FIELD_P))
        }
    }

    /// Divides `self.p` by `denom_p` in `Z_227`, returning `None` if `denom_p == 0`.
    #[inline]
    pub const fn div_by_p(self, denom_p: u16) -> Option<Self> {
        if denom_p % LAX_FIELD_P == 0 {
            return None;
        }
        let inv = lax_mod_pow(denom_p, u16_to_u32(LAX_FIELD_P - 2), LAX_FIELD_P);
        let p = low_u16_from_u32(u16_to_u32(self.p).strict_mul(u16_to_u32(inv)).strict_rem(u16_to_u32(LAX_FIELD_P)));
        Some(Self { p, q: p % LAX_FIELD_Q, is_neg_inf: false })
    }
}

/// Typed failure from evaluating a graph in [`LaxFieldEval`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LaxEvalError {
    /// Graph failed structural verification or referenced an out-of-bounds input slot.
    InvalidGraph,
    /// A graph-sized tensor or scratch buffer could not be allocated.
    Allocation(blaze_own::AllocFailure),
    /// A trial encountered a zero denominator mod 227 (e.g. `sum(exp(x)) == 0 mod 227`).
    ZeroDenominator,
}

/// Outcome of Mirage LAX probabilistic equivalence verification over `Z_227 x Z_113`.
#[derive(Clone, Copy, PartialEq, Eq)]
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
    pub fn random_input(len: usize, mut seed: u64) -> Result<Vec<LaxVal>, LaxEvalError>
    using alloc: Alloc<'_> {
        let mut out =
            Vec::try_with_capacity(check_lax_elems(len)?).map_err(LaxEvalError::Allocation)?;
        for _ in 0..len {
            seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^= z >> 31;
            let p = low_u16_from_u64(z) % LAX_FIELD_P;
            let q = low_u16_from_u64(z >> 16) % LAX_FIELD_Q;
            out.push(LaxVal { p, q, is_neg_inf: false });
        }
        Ok(out)
    }

    /// Evaluates every live node of `graph` in `Z_227 x Z_113` on explicit `inputs` and returns
    /// one output buffer per entry in [`ComputeGraph::outputs`].
    /// Release the returned buffers with `drop_with_alloc_elems(alloc)`.
    pub fn eval_graph_with_inputs(
        graph: &ComputeGraph,
        inputs: &[&[LaxVal]],
    ) -> Result<Vec<Vec<LaxVal>>, LaxEvalError> using alloc: Alloc<'_> {
        let nodes = graph.nodes();
        if graph.outputs().is_empty() {
            return Err(LaxEvalError::InvalidGraph);
        }
        let mut values = LinearGuard::new(
            Vec::try_with_capacity(nodes.len()).map_err(LaxEvalError::Allocation)?,
            move |v: Vec<Vec<LaxVal>>| v.drop_with_alloc_elems(alloc),
        );

        for (idx, node) in nodes.iter().enumerate() {
            let id = ComputeNodeId(usize_to_u32(idx)?);
            if graph.is_dead(id) {
                values.push(Vec::new());
                continue;
            }
            let buf = eval_lax_node(nodes, &values, node, inputs)?;
            values.push(buf);
        }

        let mut outs = LinearGuard::new(
            Vec::try_with_capacity(graph.outputs().len()).map_err(LaxEvalError::Allocation)?,
            move |v: Vec<Vec<LaxVal>>| v.drop_with_alloc_elems(alloc),
        );
        for &out_id in graph.outputs() {
            let Some(buf) = values.get(out_id.index()) else {
                return Err(LaxEvalError::InvalidGraph);
            };
            outs.push(Vec::try_from_slice(buf.as_slice()).map_err(LaxEvalError::Allocation)?);
        }
        Ok(LinearGuard::dismiss(outs))
    }

    /// Evaluates `graph` in `Z_227 x Z_113` with deterministic inputs derived from `seed`.
    /// Release the returned buffers with `drop_with_alloc_elems(alloc)`.
    pub fn eval_graph(
        graph: &ComputeGraph,
        seed: u64,
    ) -> Result<Vec<Vec<LaxVal>>, LaxEvalError> using alloc: Alloc<'_> {
        let owned = LinearGuard::new(
            build_seeded_lax_inputs(graph, seed)?,
            move |v: Vec<Vec<LaxVal>>| v.drop_with_alloc_elems(alloc),
        );
        let mut slices = LinearGuard::new(
            Vec::try_with_capacity(owned.len()).map_err(LaxEvalError::Allocation)?,
            move |v: Vec<&[LaxVal]>| v.drop_with(alloc),
        );
        for buf in owned.iter() {
            slices.push(buf.as_slice());
        }
        Self::eval_graph_with_inputs(graph, slices.as_slice())
    }

    /// Probabilistically verifies algebraic equivalence of `lhs` and `rhs` over `Z_227 x Z_113`
    /// using `trials` independent deterministic seeds (zero false negatives for algebraic +
    /// exponential identities; exponentially vanishing false-positive rate `<= (d / 227)^trials`).
    pub fn verify_equivalent(
        lhs: &ComputeGraph,
        rhs: &ComputeGraph,
        trials: u32,
        base_seed: u64,
    ) -> LaxVerifyResult using alloc: Alloc<'_> {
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
            let trial_seed =
                base_seed.wrapping_add(u64::from(attempt).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let owned_inputs = match build_seeded_lax_inputs_pair(lhs, rhs, trial_seed) {
                Ok(inputs) => inputs,
                Err(error) => return LaxVerifyResult::EvalFailed(error),
            };
            let owned_inputs = LinearGuard::new(
                owned_inputs,
                move |v: Vec<Vec<LaxVal>>| v.drop_with_alloc_elems(alloc),
            );
            let mut slices = LinearGuard::new(
                match Vec::try_with_capacity(owned_inputs.len()) {
                    Ok(buffer) => buffer,
                    Err(error) => return LaxVerifyResult::EvalFailed(LaxEvalError::Allocation(error)),
                },
                move |v: Vec<&[LaxVal]>| v.drop_with(alloc),
            );
            for buf in owned_inputs.iter() {
                slices.push(buf.as_slice());
            }

            let l_out = match Self::eval_graph_with_inputs(lhs, slices.as_slice()) {
                Ok(v) => LinearGuard::new(
                    v,
                    move |v: Vec<Vec<LaxVal>>| v.drop_with_alloc_elems(alloc),
                ),
                Err(LaxEvalError::ZeroDenominator) => continue,
                Err(e) => return LaxVerifyResult::EvalFailed(e),
            };
            let r_out = match Self::eval_graph_with_inputs(rhs, slices.as_slice()) {
                Ok(v) => LinearGuard::new(
                    v,
                    move |v: Vec<Vec<LaxVal>>| v.drop_with_alloc_elems(alloc),
                ),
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
            passed = passed.strict_add(1);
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
        graph: &ComputeGraph,
        target_id: ComputeNodeId,
        candidate: ComputeNode,
        trials: u32,
        base_seed: u64,
    ) -> LaxVerifyResult using alloc: Alloc<'_> {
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
            let trial_seed =
                base_seed.wrapping_add(u64::from(attempt).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let owned_inputs = match build_seeded_lax_inputs(graph, trial_seed) {
                Ok(inputs) => inputs,
                Err(error) => return LaxVerifyResult::EvalFailed(error),
            };
            let owned_inputs = LinearGuard::new(
                owned_inputs,
                move |v: Vec<Vec<LaxVal>>| v.drop_with_alloc_elems(alloc),
            );
            let mut slices = LinearGuard::new(
                match Vec::try_with_capacity(owned_inputs.len()) {
                    Ok(buffer) => buffer,
                    Err(error) => return LaxVerifyResult::EvalFailed(LaxEvalError::Allocation(error)),
                },
                move |v: Vec<&[LaxVal]>| v.drop_with(alloc),
            );
            for buf in owned_inputs.iter() {
                slices.push(buf.as_slice());
            }

            let mut values = LinearGuard::new(
                match Vec::try_with_capacity(target_id.index()) {
                    Ok(buffer) => buffer,
                    Err(error) => return LaxVerifyResult::EvalFailed(LaxEvalError::Allocation(error)),
                },
                move |v: Vec<Vec<LaxVal>>| v.drop_with_alloc_elems(alloc),
            );
            let mut zero_denom = false;
            for (idx, cur_node) in nodes.iter().take(target_id.index()).enumerate() {
                let Ok(raw_id) = u32::try_from(idx) else {
                    return LaxVerifyResult::EvalFailed(LaxEvalError::InvalidGraph);
                };
                let id = ComputeNodeId(raw_id);
                if graph.is_dead(id) {
                    values.push(Vec::new());
                    continue;
                }
                match eval_lax_node(nodes, &values, cur_node, slices.as_slice()) {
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

            let orig_val = match eval_lax_node(nodes, &values, &orig_node, slices.as_slice())
            {
                Ok(v) => LinearGuard::new(v, move |v: Vec<LaxVal>| v.drop_with(alloc)),
                Err(LaxEvalError::ZeroDenominator) => continue,
                Err(e) => return LaxVerifyResult::EvalFailed(e),
            };
            let cand_val = match eval_lax_node(nodes, &values, &candidate, slices.as_slice())
            {
                Ok(v) => LinearGuard::new(v, move |v: Vec<LaxVal>| v.drop_with(alloc)),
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
            passed = passed.strict_add(1);
        }

        if passed == 0 {
            LaxVerifyResult::EvalFailed(LaxEvalError::ZeroDenominator)
        } else {
            LaxVerifyResult::Equivalent { trials_passed: passed }
        }
    }

    /// Evaluates an [`AbstractExprId`] inside `pool` over `Z_227 x Z_113` given per-slot shapes
    /// and input buffers, returning `(output_shape, output_values)`.
    pub fn eval_abstract_expr(
        pool: &AbstractExprPool,
        root: AbstractExprId,
        slot_shapes: &[Shape],
        inputs: &[&[LaxVal]],
    ) -> Result<(Shape, Vec<LaxVal>), LaxEvalError> using alloc: Alloc<'_> {
        eval_abstract_expr_iter(pool, root, slot_shapes, inputs)
    }

    /// Probabilistically verifies algebraic equivalence of two [`AbstractExprId`]s (including
    /// [`AbstractExpr::Concat`] LoRA rewrites, distributive laws, and `exp(a + b) == exp(a) * exp(b)`)
    /// over `Z_227 x Z_113` across `trials` independent deterministic seeds.
    pub fn verify_abstract_equiv(
        pool: &AbstractExprPool,
        lhs: AbstractExprId,
        rhs: AbstractExprId,
        slot_shapes: &[Shape],
        trials: u32,
        base_seed: u64,
    ) -> LaxVerifyResult using alloc: Alloc<'_> {
        let target_trials = trials.max(1);
        let max_attempts = target_trials.saturating_mul(4).max(8);
        let mut passed = 0u32;

        for attempt in 0..max_attempts {
            if passed >= target_trials {
                break;
            }
            let trial_seed =
                base_seed.wrapping_add(u64::from(attempt).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let mut owned = LinearGuard::new(
                match Vec::try_with_capacity(slot_shapes.len()) {
                    Ok(buffer) => buffer,
                    Err(error) => return LaxVerifyResult::EvalFailed(LaxEvalError::Allocation(error)),
                },
                move |v: Vec<Vec<LaxVal>>| v.drop_with_alloc_elems(alloc),
            );
            for (slot, &shape) in slot_shapes.iter().enumerate() {
                let len = match lax_input_len(shape) {
                    Ok(len) => len,
                    Err(error) => return LaxVerifyResult::EvalFailed(error),
                };
                let slot_u64 = crate::numeric::usize_to_u64(slot);
                let s_seed = trial_seed.wrapping_add(slot_u64.wrapping_mul(0xbf58_476d_1ce4_e5b9));
                match Self::random_input(len, s_seed) {
                    Ok(input) => owned.push(input),
                    Err(error) => return LaxVerifyResult::EvalFailed(error),
                }
            }
            let mut slices = LinearGuard::new(
                match Vec::try_with_capacity(owned.len()) {
                    Ok(buffer) => buffer,
                    Err(error) => return LaxVerifyResult::EvalFailed(LaxEvalError::Allocation(error)),
                },
                move |v: Vec<&[LaxVal]>| v.drop_with(alloc),
            );
            for buf in owned.iter() {
                slices.push(buf.as_slice());
            }

            let (l_shape, l_vals) =
                match Self::eval_abstract_expr(pool, lhs, slot_shapes, slices.as_slice()) {
                    Ok((shape, v)) => {
                        (shape, LinearGuard::new(v, move |v: Vec<LaxVal>| v.drop_with(alloc)))
                    }
                    Err(LaxEvalError::ZeroDenominator) => continue,
                    Err(e) => return LaxVerifyResult::EvalFailed(e),
                };
            let (r_shape, r_vals) =
                match Self::eval_abstract_expr(pool, rhs, slot_shapes, slices.as_slice()) {
                    Ok((shape, v)) => {
                        (shape, LinearGuard::new(v, move |v: Vec<LaxVal>| v.drop_with(alloc)))
                    }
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
            passed = passed.strict_add(1);
        }

        if passed == 0 {
            LaxVerifyResult::EvalFailed(LaxEvalError::ZeroDenominator)
        } else {
            LaxVerifyResult::Equivalent { trials_passed: passed }
        }
    }
}

#[inline]
fn lax_index(row: usize, stride: usize, col: usize) -> Result<usize, LaxEvalError> {
    row.checked_mul(stride).and_then(|v| v.checked_add(col)).ok_or(LaxEvalError::InvalidGraph)
}

#[inline]
fn lax_get(slice: &[LaxVal], idx: usize) -> Result<LaxVal, LaxEvalError> {
    slice.get(idx).copied().ok_or(LaxEvalError::InvalidGraph)
}

#[inline]
fn lax_set(slice: &mut [LaxVal], idx: usize, val: LaxVal) -> Result<(), LaxEvalError> {
    let slot = slice.get_mut(idx).ok_or(LaxEvalError::InvalidGraph)?;
    *slot = val;
    Ok(())
}

#[inline]
fn u32_to_usize(v: u32) -> Result<usize, LaxEvalError> {
    let Ok(index) = usize::try_from(v) else { return Err(LaxEvalError::InvalidGraph) };
    Ok(index)
}

#[inline]
fn usize_to_u32(v: usize) -> Result<u32, LaxEvalError> {
    let Ok(index) = u32::try_from(v) else { return Err(LaxEvalError::InvalidGraph) };
    Ok(index)
}

#[inline]
fn lax_input_len(shape: Shape) -> Result<usize, LaxEvalError> {
    let Ok(len) = usize::try_from(shape.elem_count()) else {
        return Err(LaxEvalError::InvalidGraph);
    };
    Ok(len)
}

#[inline]
fn check_lax_elems(count: usize) -> Result<usize, LaxEvalError> {
    if core::alloc::Layout::array::<LaxVal>(count).is_err() {
        return Err(LaxEvalError::InvalidGraph);
    }
    Ok(count)
}

fn eval_lax_softmax(
    src: &[LaxVal],
    rows: usize,
    cols: usize,
    axis: u8,
) -> Result<Vec<LaxVal>, LaxEvalError> using alloc: Alloc<'_> {
    if rows.checked_mul(cols) != Some(src.len()) {
        return Err(LaxEvalError::InvalidGraph);
    }
    let mut out = LinearGuard::new(
        Vec::try_from_elem(LaxVal::ZERO, src.len()).map_err(LaxEvalError::Allocation)?,
        move |v: Vec<LaxVal>| v.drop_with(alloc),
    );
    if rows == 1 || axis == 1 {
        for r in 0..rows {
            let base = r.checked_mul(cols).ok_or(LaxEvalError::InvalidGraph)?;
            let mut sum_p: u16 = 0;
            for c in 0..cols {
                let w = lax_get(src, base.checked_add(c).ok_or(LaxEvalError::InvalidGraph)?)?.exp();
                lax_set(&mut out, base.checked_add(c).ok_or(LaxEvalError::InvalidGraph)?, w)?;
                sum_p = sum_p.strict_add(w.p) % LAX_FIELD_P;
            }
            if sum_p == 0 {
                return Err(LaxEvalError::ZeroDenominator);
            }
            for c in 0..cols {
                let cur = lax_get(&out, base.checked_add(c).ok_or(LaxEvalError::InvalidGraph)?)?;
                let norm = cur.div_by_p(sum_p).ok_or(LaxEvalError::ZeroDenominator)?;
                lax_set(&mut out, base.checked_add(c).ok_or(LaxEvalError::InvalidGraph)?, norm)?;
            }
        }
    } else {
        for c in 0..cols {
            let mut sum_p: u16 = 0;
            for r in 0..rows {
                let idx = r
                    .checked_mul(cols)
                    .and_then(|v| v.checked_add(c))
                    .ok_or(LaxEvalError::InvalidGraph)?;
                let w = lax_get(src, idx)?.exp();
                lax_set(&mut out, idx, w)?;
                sum_p = sum_p.strict_add(w.p) % LAX_FIELD_P;
            }
            if sum_p == 0 {
                return Err(LaxEvalError::ZeroDenominator);
            }
            for r in 0..rows {
                let idx = r
                    .checked_mul(cols)
                    .and_then(|v| v.checked_add(c))
                    .ok_or(LaxEvalError::InvalidGraph)?;
                let cur = lax_get(&out, idx)?;
                let norm = cur.div_by_p(sum_p).ok_or(LaxEvalError::ZeroDenominator)?;
                lax_set(&mut out, idx, norm)?;
            }
        }
    }
    Ok(LinearGuard::dismiss(out))
}

fn eval_lax_matmul(
    vl: &[LaxVal],
    vr: &[LaxVal],
    m: usize,
    n: usize,
    k: usize,
    transpose_rhs: bool,
) -> Result<Vec<LaxVal>, LaxEvalError> using alloc: Alloc<'_> {
    if m.checked_mul(k) != Some(vl.len()) || n.checked_mul(k) != Some(vr.len()) {
        return Err(LaxEvalError::InvalidGraph);
    }
    let total = m.checked_mul(n).ok_or(LaxEvalError::InvalidGraph)?;
    let mut out = LinearGuard::new(
        Vec::try_from_elem(LaxVal::ZERO, total).map_err(LaxEvalError::Allocation)?,
        move |v: Vec<LaxVal>| v.drop_with(alloc),
    );
    for i in 0..m {
        for j in 0..n {
            let mut acc = LaxVal::ZERO;
            for p in 0..k {
                let lv = lax_get(vl, lax_index(i, k, p)?)?;
                let rv =
                    if transpose_rhs { lax_get(vr, lax_index(j, k, p)?)? } else { lax_get(vr, lax_index(p, n, j)?)? };
                acc = acc.add(lv.mul(rv));
            }
            lax_set(&mut out, lax_index(i, n, j)?, acc)?;
        }
    }
    Ok(LinearGuard::dismiss(out))
}

fn eval_abstract_expr_iter(
    pool: &AbstractExprPool,
    root: AbstractExprId,
    slot_shapes: &[Shape],
    inputs: &[&[LaxVal]],
) -> Result<(Shape, Vec<LaxVal>), LaxEvalError> using alloc: Alloc<'_> {
    enum EvalWork {
        Visit { id: AbstractExprId, depth: usize },
        Finish(AbstractExpr),
    }

    // At most two pending entries per ancestor plus the current visit.
    const MAX_DEPTH: usize = 64;
    let mut work = LinearGuard::new(
        Vec::try_with_capacity(2 * MAX_DEPTH + 1).map_err(LaxEvalError::Allocation)?,
        move |v: Vec<EvalWork>| v.drop_with(alloc),
    );
    // A popped operand must still be reclaimed if the next pop or operator fails.
    let guard = |buf: Vec<LaxVal>| LinearGuard::new(buf, move |v: Vec<LaxVal>| v.drop_with(alloc));
    let buffer = |len: usize| Vec::try_with_capacity(len).map(guard).map_err(LaxEvalError::Allocation);
    let mut results = LinearGuard::new(
        Vec::try_with_capacity(MAX_DEPTH).map_err(LaxEvalError::Allocation)?,
        move |v: Vec<_>| v.drop_with(alloc),
    );
    work.push(EvalWork::Visit { id: root, depth: 0 });

    while let Some(step) = work.pop() {
        match step {
            EvalWork::Visit { id, depth } => {
                if depth >= MAX_DEPTH {
                    return Err(LaxEvalError::InvalidGraph);
                }
                let expr = pool.get(id).ok_or(LaxEvalError::InvalidGraph)?;
                match expr {
                    AbstractExpr::Var(slot) => {
                        let idx = usize::from(slot);
                        let shape = *slot_shapes.get(idx).ok_or(LaxEvalError::InvalidGraph)?;
                        let slice = *inputs.get(idx).ok_or(LaxEvalError::InvalidGraph)?;
                        let expected = lax_input_len(shape)?;
                        let head = slice.get(..expected).ok_or(LaxEvalError::InvalidGraph)?;
                        let copy = Vec::try_from_slice(head).map_err(LaxEvalError::Allocation)?;
                        results.push((shape, guard(copy)));
                    }
                    AbstractExpr::Add(a, b)
                    | AbstractExpr::Sub(a, b)
                    | AbstractExpr::Mul(a, b)
                    | AbstractExpr::Concat { lhs: a, rhs: b, .. }
                    | AbstractExpr::MatMul { lhs: a, rhs: b, .. } => {
                        work.push(EvalWork::Finish(expr));
                        work.push(EvalWork::Visit { id: b, depth: depth + 1 });
                        work.push(EvalWork::Visit { id: a, depth: depth + 1 });
                    }
                    AbstractExpr::Scale(a, _)
                    | AbstractExpr::Exp(a)
                    | AbstractExpr::Mask(a)
                    | AbstractExpr::Softmax { input: a, .. }
                    | AbstractExpr::Reduce { input: a, .. }
                    | AbstractExpr::RmsNorm(a)
                    | AbstractExpr::Silu(a) => {
                        work.push(EvalWork::Finish(expr));
                        work.push(EvalWork::Visit { id: a, depth: depth + 1 });
                    }
                }
            }
            EvalWork::Finish(expr) => match expr {
                AbstractExpr::Var(_) => return Err(LaxEvalError::InvalidGraph),
                AbstractExpr::Add(_, _) => {
                    let (sb, vb) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let (sa, va) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    if sa != sb || va.len() != vb.len() {
                        return Err(LaxEvalError::InvalidGraph);
                    }
                    let mut out = buffer(va.len())?;
                    for (&x, &y) in va.iter().zip(vb.iter()) {
                        out.push(x.add(y));
                    }
                    results.push((sa, out));
                }
                AbstractExpr::Sub(_, _) => {
                    let (sb, vb) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let (sa, va) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    if sa != sb || va.len() != vb.len() {
                        return Err(LaxEvalError::InvalidGraph);
                    }
                    let mut out = buffer(va.len())?;
                    for (&x, &y) in va.iter().zip(vb.iter()) {
                        out.push(x.sub(y));
                    }
                    results.push((sa, out));
                }
                AbstractExpr::Mul(_, _) => {
                    let (sb, vb) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let (sa, va) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    if sa != sb || va.len() != vb.len() {
                        return Err(LaxEvalError::InvalidGraph);
                    }
                    let mut out = buffer(va.len())?;
                    for (&x, &y) in va.iter().zip(vb.iter()) {
                        out.push(x.mul(y));
                    }
                    results.push((sa, out));
                }
                AbstractExpr::Scale(_, bits) => {
                    let (sa, va) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let mut out = buffer(va.len())?;
                    for &x in va.iter() {
                        out.push(apply_lax_elem(ElemOp::Scale(bits), x, x, 0, 0)?);
                    }
                    results.push((sa, out));
                }
                AbstractExpr::Exp(_) => {
                    let (sa, va) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let mut out = buffer(va.len())?;
                    for &x in va.iter() {
                        out.push(x.exp());
                    }
                    results.push((sa, out));
                }
                AbstractExpr::Mask(_) => {
                    let (sa, va) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let [_, width, ..] = sa.dims;
                    let cols = u32_to_usize(width)?.max(1);
                    let mut out = buffer(va.len())?;
                    for (i, &x) in va.iter().enumerate() {
                        out.push(if (i.strict_rem(cols)) > (i.strict_div(cols)) { LaxVal::NEG_INF } else { x });
                    }
                    results.push((sa, out));
                }
                AbstractExpr::MatMul { transpose_rhs, .. } => {
                    let (sr, vr) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let (sl, vl) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    if sl.rank != 2 || sr.rank != 2 {
                        return Err(LaxEvalError::InvalidGraph);
                    }
                    let [lhs_rows, lhs_cols, ..] = sl.dims;
                    let [rhs_rows, rhs_cols, ..] = sr.dims;
                    let m = u32_to_usize(lhs_rows)?;
                    let k = u32_to_usize(lhs_cols)?;
                    let (n, rk) = if transpose_rhs {
                        (u32_to_usize(rhs_rows)?, u32_to_usize(rhs_cols)?)
                    } else {
                        (u32_to_usize(rhs_cols)?, u32_to_usize(rhs_rows)?)
                    };
                    if k != rk {
                        return Err(LaxEvalError::InvalidGraph);
                    }
                    let out = guard(eval_lax_matmul(&vl, &vr, m, n, k, transpose_rhs)?);
                    results.push((Shape::d2(usize_to_u32(m)?, usize_to_u32(n)?), out));
                }
                AbstractExpr::Softmax { axis, .. } => {
                    let (si, vi) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let [first, second, ..] = si.dims;
                    let (rows, cols) = if si.rank == 2 {
                        (u32_to_usize(first)?, u32_to_usize(second)?)
                    } else {
                        (1usize, u32_to_usize(first)?)
                    };
                    let out = guard(eval_lax_softmax(&vi, rows, cols, axis)?);
                    results.push((si, out));
                }
                AbstractExpr::Reduce { op, axis, .. } => {
                    let (si, vi) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let out_shape = si.reduce_axis(axis).ok_or(LaxEvalError::InvalidGraph)?;
                    let out = guard(eval_lax_reduce(vi.as_slice(), si, None, op, axis)?);
                    results.push((out_shape, out));
                }
                AbstractExpr::Concat { axis, .. } => {
                    let (sr, vr) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let (sl, vl) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    if sl.rank != 2 || sr.rank != 2 {
                        return Err(LaxEvalError::InvalidGraph);
                    }
                    let [lhs_rows, lhs_cols, ..] = sl.dims;
                    let [rhs_rows, rhs_cols, ..] = sr.dims;
                    let r1 = u32_to_usize(lhs_rows)?;
                    let c1 = u32_to_usize(lhs_cols)?;
                    let r2 = u32_to_usize(rhs_rows)?;
                    let c2 = u32_to_usize(rhs_cols)?;
                    if r1.checked_mul(c1) != Some(vl.len()) || r2.checked_mul(c2) != Some(vr.len()) {
                        return Err(LaxEvalError::InvalidGraph);
                    }
                    let total = check_lax_elems(
                        vl.len().checked_add(vr.len()).ok_or(LaxEvalError::InvalidGraph)?,
                    )?;
                    if axis == 0 {
                        if c1 != c2 {
                            return Err(LaxEvalError::InvalidGraph);
                        }
                        let rows =
                            lhs_rows.checked_add(rhs_rows).ok_or(LaxEvalError::InvalidGraph)?;
                        let mut out = buffer(total)?;
                        for &x in vl.iter() {
                            out.push(x);
                        }
                        for &x in vr.iter() {
                            out.push(x);
                        }
                        results.push((Shape::d2(rows, lhs_cols), out));
                    } else {
                        if r1 != r2 {
                            return Err(LaxEvalError::InvalidGraph);
                        }
                        let cols =
                            lhs_cols.checked_add(rhs_cols).ok_or(LaxEvalError::InvalidGraph)?;
                        let mut out = buffer(total)?;
                        for i in 0..r1 {
                            let l_row =
                                vl.get(lax_index(i, c1, 0)?..lax_index(i, c1, c1)?).ok_or(LaxEvalError::InvalidGraph)?;
                            let r_row =
                                vr.get(lax_index(i, c2, 0)?..lax_index(i, c2, c2)?).ok_or(LaxEvalError::InvalidGraph)?;
                            for &x in l_row {
                                out.push(x);
                            }
                            for &x in r_row {
                                out.push(x);
                            }
                        }
                        results.push((Shape::d2(lhs_rows, cols), out));
                    }
                }
                AbstractExpr::RmsNorm(_) => {
                    let (sa, va) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let [first, second, ..] = sa.dims;
                    let (rows, cols) = if sa.rank == 2 {
                        (u32_to_usize(first)?, u32_to_usize(second)?)
                    } else {
                        (1usize, u32_to_usize(first)?)
                    };
                    if rows.checked_mul(cols) != Some(va.len()) {
                        return Err(LaxEvalError::InvalidGraph);
                    }
                    let mut out = guard(
                        Vec::try_from_elem(LaxVal::ZERO, va.len()).map_err(LaxEvalError::Allocation)?,
                    );
                    for r in 0..rows {
                        let base = r.checked_mul(cols).ok_or(LaxEvalError::InvalidGraph)?;
                        let mut sum_sq: u16 = 0;
                        for c in 0..cols {
                            let v = lax_get(&va, base.checked_add(c).ok_or(LaxEvalError::InvalidGraph)?)?;
                            let sq = v.mul(v);
                            sum_sq = sum_sq.strict_add(sq.p) % LAX_FIELD_P;
                        }
                        if sum_sq == 0 {
                            return Err(LaxEvalError::ZeroDenominator);
                        }
                        for c in 0..cols {
                            let v = lax_get(&va, base.checked_add(c).ok_or(LaxEvalError::InvalidGraph)?)?;
                            let norm = v.div_by_p(sum_sq).ok_or(LaxEvalError::ZeroDenominator)?;
                            lax_set(&mut out, base.checked_add(c).ok_or(LaxEvalError::InvalidGraph)?, norm)?;
                        }
                    }
                    results.push((sa, out));
                }
                AbstractExpr::Silu(_) => {
                    let (sa, va) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
                    let mut out = buffer(va.len())?;
                    for &x in va.iter() {
                        let ex = x.exp();
                        let denom = ex.p.strict_add(1) % LAX_FIELD_P;
                        if denom == 0 {
                            return Err(LaxEvalError::ZeroDenominator);
                        }
                        let num = x.mul(ex);
                        out.push(num.div_by_p(denom).ok_or(LaxEvalError::ZeroDenominator)?);
                    }
                    results.push((sa, out));
                }
            },
        }
    }

    let (shape, result) = results.pop().ok_or(LaxEvalError::InvalidGraph)?;
    Ok((shape, LinearGuard::dismiss(result)))
}

fn build_seeded_lax_inputs(
    graph: &ComputeGraph,
    seed: u64,
) -> Result<Vec<Vec<LaxVal>>, LaxEvalError> using alloc: Alloc<'_> {
    build_seeded_lax_inputs_pair(graph, graph, seed)
}

fn build_seeded_lax_inputs_pair(
    lhs: &ComputeGraph,
    rhs: &ComputeGraph,
    seed: u64,
) -> Result<Vec<Vec<LaxVal>>, LaxEvalError> using alloc: Alloc<'_> {
    let mut max_slots = 0usize;
    for g in [lhs, rhs] {
        for (idx, node) in g.nodes().iter().enumerate() {
            let raw_id = usize_to_u32(idx)?;
            if let (false, ComputeOp::Input { slot, .. }) = (g.is_dead(ComputeNodeId(raw_id)), node.op) {
                max_slots = max_slots.max(usize::from(slot).strict_add(1));
            }
        }
    }
    let mut slot_lens = LinearGuard::new(
        Vec::try_from_elem(0usize, max_slots).map_err(LaxEvalError::Allocation)?,
        move |v: Vec<usize>| v.drop_with(alloc),
    );
    for g in [lhs, rhs] {
        for (idx, node) in g.nodes().iter().enumerate() {
            let raw_id = usize_to_u32(idx)?;
            if let (false, ComputeOp::Input { slot, shape, .. }) = (g.is_dead(ComputeNodeId(raw_id)), node.op) {
                let s = usize::from(slot);
                let len = lax_input_len(shape)?;
                if let Some(cur) = slot_lens.get_mut(s) {
                    *cur = (*cur).max(len);
                }
            }
        }
    }

    let mut owned = LinearGuard::new(
        Vec::try_with_capacity(max_slots).map_err(LaxEvalError::Allocation)?,
        move |v: Vec<Vec<LaxVal>>| v.drop_with_alloc_elems(alloc),
    );
    for (slot, &len) in slot_lens.iter().enumerate() {
        let slot_u64 = crate::numeric::usize_to_u64(slot);
        let s_seed = seed.wrapping_add(slot_u64.wrapping_mul(0xbf58_476d_1ce4_e5b9));
        owned.push(LaxFieldEval::random_input(len, s_seed)?);
    }

    Ok(LinearGuard::dismiss(owned))
}

fn eval_lax_node(
    nodes: &[ComputeNode],
    values: &[Vec<LaxVal>],
    node: &ComputeNode,
    inputs: &[&[LaxVal]],
) -> Result<Vec<LaxVal>, LaxEvalError> using alloc: Alloc<'_> {
    match node.op {
        ComputeOp::Input { slot, shape, .. } => {
            let expected = lax_input_len(shape)?;
            let slice = inputs.get(usize::from(slot)).ok_or(LaxEvalError::InvalidGraph)?;
            let head = slice.get(..expected).ok_or(LaxEvalError::InvalidGraph)?;
            Vec::try_from_slice(head).map_err(LaxEvalError::Allocation)
        }
        ComputeOp::Map { inputs: [a_id, b_id], arity, kind, .. } => {
            if arity != kind.expected_arity() {
                return Err(LaxEvalError::InvalidGraph);
            }
            let a = values.get(a_id.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let b = if arity == 2 {
                values.get(b_id.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice()
            } else {
                a
            };
            if a.len() != b.len() {
                return Err(LaxEvalError::InvalidGraph);
            }
            let [_, width, ..] = node.shape.dims;
            let cols = u32_to_usize(width)?.max(1);
            let mut out = LinearGuard::new(
                Vec::try_with_capacity(a.len()).map_err(LaxEvalError::Allocation)?,
                move |v: Vec<LaxVal>| v.drop_with(alloc),
            );
            for (i, &x) in a.iter().enumerate() {
                let y = lax_get(b, i)?;
                out.push(apply_lax_elem(kind, x, y, i.strict_div(cols), i.strict_rem(cols))?);
            }
            Ok(LinearGuard::dismiss(out))
        }
        ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
            let la = values.get(lhs.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let rb = values.get(rhs.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            eval_lax_matmul(
                la,
                rb,
                u32_to_usize(m)?,
                u32_to_usize(n)?,
                u32_to_usize(k)?,
                transpose_rhs,
            )
        }
        ComputeOp::Softmax { input, axis, rows, cols } => {
            let src = values.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            eval_lax_softmax(src, u32_to_usize(rows)?, u32_to_usize(cols)?, axis)
        }
        ComputeOp::Reduce { input, op, axis } => {
            let in_shape = nodes.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.shape;
            let src = values.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            eval_lax_reduce(src, in_shape, None, op, axis)
        }
        ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
            let in_shape = nodes.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.shape;
            let src = values.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            eval_lax_reduce(src, in_shape, Some(map_op), reduce_op, axis)
        }
        ComputeOp::FusedFlashAttention {
            q, k, v, seq_len, head_dim, causal, scale_bits, ..
        } => {
            let qv = values.get(q.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let kv = values.get(k.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let vv = values.get(v.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            let s = u32_to_usize(seq_len)?;
            let d = u32_to_usize(head_dim)?;
            let total = check_lax_elems(s.checked_mul(d).ok_or(LaxEvalError::InvalidGraph)?)?;
            if d == 0 || qv.len() != total || kv.len() != total || vv.len() != total {
                return Err(LaxEvalError::InvalidGraph);
            }
            if !f32::from_bits(scale_bits).is_finite() {
                return Err(LaxEvalError::InvalidGraph);
            }
            let scale = LaxVal::from_f32_dyadic(f32::from_bits(scale_bits));
            let mut out = LinearGuard::new(
                Vec::try_from_elem(LaxVal::ZERO, total).map_err(LaxEvalError::Allocation)?,
                move |v: Vec<LaxVal>| v.drop_with(alloc),
            );
            let mut weights = LinearGuard::new(
                Vec::try_from_elem(LaxVal::ZERO, s).map_err(LaxEvalError::Allocation)?,
                move |v: Vec<LaxVal>| v.drop_with(alloc),
            );

            for i in 0..s {
                let mut sum_p: u16 = 0;
                for j in 0..s {
                    if causal && j > i {
                        lax_set(&mut weights, j, LaxVal::ZERO)?;
                    } else {
                        let mut dot = LaxVal::ZERO;
                        for dd in 0..d {
                            dot = dot.add(lax_get(qv, lax_index(i, d, dd)?)?.mul(lax_get(kv, lax_index(j, d, dd)?)?));
                        }
                        let w = dot.mul(scale).exp();
                        lax_set(&mut weights, j, w)?;
                        sum_p = sum_p.strict_add(w.p) % LAX_FIELD_P;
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
                        let p_ij = lax_get(&weights, j)?.mul(inv_lax);
                        acc = acc.add(p_ij.mul(lax_get(vv, lax_index(j, d, dd)?)?));
                    }
                    lax_set(&mut out, lax_index(i, d, dd)?, acc)?;
                }
            }
            Ok(LinearGuard::dismiss(out))
        }
        ComputeOp::Stencil2d { input, width, height, radius, boundary } => {
            let src = values.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            eval_lax_stencil2d(
                src,
                u32_to_usize(width)?,
                u32_to_usize(height)?,
                radius,
                boundary,
                None,
            )
        }
        ComputeOp::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
            let src = values.get(input.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            eval_lax_stencil2d(
                src,
                u32_to_usize(width)?,
                u32_to_usize(height)?,
                radius,
                boundary,
                Some(map_op),
            )
        }
        ComputeOp::Worklist { initial, .. } | ComputeOp::Fft2d { input: initial, .. } => {
            let src = values.get(initial.index()).ok_or(LaxEvalError::InvalidGraph)?.as_slice();
            Vec::try_from_slice(src).map_err(LaxEvalError::Allocation)
        }
    }
}

#[inline]
fn apply_lax_elem(
    kind: ElemOp,
    x: LaxVal,
    y: LaxVal,
    row: usize,
    col: usize,
) -> Result<LaxVal, LaxEvalError> {
    Ok(match kind {
        ElemOp::Add => x.add(y),
        ElemOp::Sub => x.sub(y),
        ElemOp::Mul => x.mul(y),
        ElemOp::Scale(bits) => {
            let factor = f32::from_bits(bits);
            // The mask sentinel only represents negative infinity. Neither
            // NaN nor positive infinity has a finite-field image.
            if !factor.is_finite() || (x.is_neg_inf && factor <= 0.0) {
                return Err(LaxEvalError::InvalidGraph);
            }
            if x.is_neg_inf {
                LaxVal::NEG_INF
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
    })
}

fn eval_lax_reduce(
    src: &[LaxVal],
    in_shape: Shape,
    map_op: Option<ElemOp>,
    reduce_op: MonoidOp,
    axis: u8,
) -> Result<Vec<LaxVal>, LaxEvalError> using alloc: Alloc<'_> {
    let rank = usize::from(in_shape.rank);
    let ax = usize::from(axis);
    let outer_dims = in_shape.dims.get(..ax).ok_or(LaxEvalError::InvalidGraph)?;
    let axis_dim = *in_shape.dims.get(ax).ok_or(LaxEvalError::InvalidGraph)?;
    let axis_len = u32_to_usize(axis_dim)?;
    let inner_dims = in_shape.dims.get(ax.strict_add(1)..rank).ok_or(LaxEvalError::InvalidGraph)?;
    // A zero reduction axis still produces one identity per output element.
    if outer_dims.contains(&0) || inner_dims.contains(&0) {
        return Ok(Vec::new());
    }
    let mut outer = 1usize;
    for &d in outer_dims {
        outer = outer.checked_mul(u32_to_usize(d)?).ok_or(LaxEvalError::InvalidGraph)?;
    }
    let mut inner = 1usize;
    for &d in inner_dims {
        inner = inner.checked_mul(u32_to_usize(d)?).ok_or(LaxEvalError::InvalidGraph)?;
    }
    let total = check_lax_elems(outer.checked_mul(inner).ok_or(LaxEvalError::InvalidGraph)?)?;
    if total.checked_mul(axis_len).ok_or(LaxEvalError::InvalidGraph)? > src.len() {
        return Err(LaxEvalError::InvalidGraph);
    }
    let [_, width, ..] = in_shape.dims;
    let cols_2d = u32_to_usize(width)?.max(1);
    let mut out = LinearGuard::new(
        Vec::try_from_elem(LaxVal::ZERO, total).map_err(LaxEvalError::Allocation)?,
        move |v: Vec<LaxVal>| v.drop_with(alloc),
    );

    for o in 0..outer {
        for inn in 0..inner {
            let mut acc = match reduce_op {
                MonoidOp::Add => LaxVal::ZERO,
                MonoidOp::Mul => LaxVal::ONE,
                MonoidOp::Min => {
                    LaxVal { p: LAX_FIELD_P - 1, q: LAX_FIELD_Q - 1, is_neg_inf: false }
                }
                MonoidOp::Max => LaxVal::ZERO,
            };
            for a in 0..axis_len {
                let idx = lax_index(lax_index(o, axis_len, a)?, inner, inn)?;
                let raw = lax_get(src, idx)?;
                let v = match map_op {
                    Some(op) => apply_lax_elem(op, raw, raw, idx.strict_div(cols_2d), idx.strict_rem(cols_2d))?,
                    None => raw,
                };
                acc = match reduce_op {
                    MonoidOp::Add => acc.add(v),
                    MonoidOp::Mul => acc.mul(v),
                    MonoidOp::Min => {
                        if v.p < acc.p {
                            v
                        } else {
                            acc
                        }
                    }
                    MonoidOp::Max => {
                        if v.p > acc.p {
                            v
                        } else {
                            acc
                        }
                    }
                };
            }
            lax_set(&mut out, lax_index(o, inner, inn)?, acc)?;
        }
    }
    Ok(LinearGuard::dismiss(out))
}

fn eval_lax_stencil2d(
    src: &[LaxVal],
    width: usize,
    height: usize,
    radius: u8,
    boundary: BoundaryMode,
    fused_map: Option<ElemOp>,
) -> Result<Vec<LaxVal>, LaxEvalError> using alloc: Alloc<'_> {
    let diam = crate::numeric::stencil_diameter(radius);
    let area_p = low_u16_from_u32(diam.pow(2).strict_rem(u32::from(LAX_FIELD_P)));
    let inv_area_p = LaxVal::new(area_p, 1).inv_p().ok_or(LaxEvalError::ZeroDenominator)?;
    let inv_area = LaxVal { p: inv_area_p, q: inv_area_p % LAX_FIELD_Q, is_neg_inf: false };
    let r = i64::from(radius);
    let w_u32 = usize_to_u32(width)?;
    let h_u32 = usize_to_u32(height)?;
    let total = check_lax_elems(width.checked_mul(height).ok_or(LaxEvalError::InvalidGraph)?)?;
    if src.len() != total {
        return Err(LaxEvalError::InvalidGraph);
    }
    let mut out = LinearGuard::new(
        Vec::try_from_elem(LaxVal::ZERO, total).map_err(LaxEvalError::Allocation)?,
        move |v: Vec<LaxVal>| v.drop_with(alloc),
    );

    for y in 0..height {
        let y_i64 = i64::from(usize_to_u32(y)?);
        for x in 0..width {
            let x_i64 = i64::from(usize_to_u32(x)?);
            let mut acc = LaxVal::ZERO;
            for dy in r.strict_neg()..=r {
                let sy = boundary.resolve_index_wide(y_i64.strict_add(dy), h_u32);
                for dx in r.strict_neg()..=r {
                    let sx = boundary.resolve_index_wide(x_i64.strict_add(dx), w_u32);
                    let raw = lax_get(src, lax_index(sy, width, sx)?)?;
                    let v = match fused_map {
                        Some(op) => apply_lax_elem(op, raw, raw, sy, sx)?,
                        None => raw,
                    };
                    acc = acc.add(v);
                }
            }
            lax_set(&mut out, lax_index(y, width, x)?, acc.mul(inv_area))?;
        }
    }
    Ok(LinearGuard::dismiss(out))
}

// ============================================================================
// Mirage Abstract-Expression Prefix Pruner (OSDI '25): Multi-Op Fusion Search
// ============================================================================

/// Dense typed handle into an [`AbstractExprPool`].
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
#[derive(PartialOrd, Ord)]
#[repr(transparent)]
pub struct AbstractExprId(pub u32);

impl AbstractExprId {
    #[inline]
    pub fn index(self) -> usize {
        if let Ok(v) = usize::try_from(self.0) { v } else { usize::MAX }
    }
}

/// Symbolic tensor expression capturing algebraic provenance without concrete values for Mirage
/// prefix pruning and multi-op fusion discovery (LoRA, RMSNorm+MatMul, GatedMLP, FlashAttention).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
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
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::Concat { lhs: a, rhs: b, .. } => {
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
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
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

/// A reachability result requires a complete traversal of valid expression IDs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExprWalkError {
    InvalidId(u32),
    Allocation(blaze_own::AllocFailure),
}

/// Zero-stored-allocator interning pool for canonicalized [`AbstractExpr`] DAGs.
#[blaze::linear]
pub struct AbstractExprPool {
    exprs: CompactVec<AbstractExpr>,
    ids: BTreeMap<AbstractExpr, AbstractExprId>,
}

impl<'a> DropWith<Alloc<'a>> for AbstractExprPool {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.exprs.drop_with(alloc);
        self.ids.drop_with(alloc);
    }
}

impl Default for AbstractExprPool {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl AbstractExprPool {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }

    #[inline]
    pub const fn new() -> Self {
        Self { exprs: CompactVec::new(), ids: BTreeMap::new() }
    }

    #[inline]
    pub fn get(&self, id: AbstractExprId) -> Option<AbstractExpr> {
        self.exprs.as_slice().get(id.index()).copied()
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
    pub fn intern(
        &mut self,
        expr: AbstractExpr,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        let canon = match expr {
            AbstractExpr::Add(a, b) if b < a => AbstractExpr::Add(b, a),
            AbstractExpr::Mul(a, b) if b < a => AbstractExpr::Mul(b, a),
            AbstractExpr::Var(_)
            | AbstractExpr::Add(_, _)
            | AbstractExpr::Sub(_, _)
            | AbstractExpr::Mul(_, _)
            | AbstractExpr::Scale(_, _)
            | AbstractExpr::Exp(_)
            | AbstractExpr::Mask(_)
            | AbstractExpr::MatMul { .. }
            | AbstractExpr::Softmax { .. }
            | AbstractExpr::Reduce { .. }
            | AbstractExpr::Concat { .. }
            | AbstractExpr::RmsNorm(_)
            | AbstractExpr::Silu(_) => expr,
        };
        if let Some(&id) = self.ids.get(&canon) {
            return Some(id);
        }
        let Ok(raw) = u32::try_from(self.exprs.len()) else { return None };
        let id = AbstractExprId(raw);
        // Reserve first so an allocation failure cannot leave the two tables out of sync.
        if self.exprs.try_reserve(1).is_err() || self.ids.try_insert(canon, id).is_err() {
            return None;
        }
        self.exprs.push(canon);
        Some(id)
    }

    #[inline]
    pub fn var(&mut self, slot: u16) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::Var(slot))
    }

    #[inline]
    pub fn add(
        &mut self,
        a: AbstractExprId,
        b: AbstractExprId,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::Add(a, b))
    }

    #[inline]
    pub fn sub(
        &mut self,
        a: AbstractExprId,
        b: AbstractExprId,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::Sub(a, b))
    }

    #[inline]
    pub fn mul(
        &mut self,
        a: AbstractExprId,
        b: AbstractExprId,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::Mul(a, b))
    }

    #[inline]
    pub fn scale(
        &mut self,
        a: AbstractExprId,
        factor: f32,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::Scale(a, factor.to_bits()))
    }

    #[inline]
    pub fn exp(
        &mut self,
        a: AbstractExprId,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::Exp(a))
    }

    #[inline]
    pub fn matmul(
        &mut self,
        lhs: AbstractExprId,
        rhs: AbstractExprId,
        transpose_rhs: bool,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::MatMul { lhs, rhs, transpose_rhs })
    }

    #[inline]
    pub fn softmax(
        &mut self,
        input: AbstractExprId,
        axis: u8,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::Softmax { input, axis })
    }

    #[inline]
    pub fn reduce(
        &mut self,
        input: AbstractExprId,
        op: MonoidOp,
        axis: u8,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::Reduce { input, op, axis })
    }

    #[inline]
    pub fn concat(
        &mut self,
        lhs: AbstractExprId,
        rhs: AbstractExprId,
        axis: u8,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::Concat { lhs, rhs, axis })
    }

    #[inline]
    pub fn rms_norm(
        &mut self,
        input: AbstractExprId,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::RmsNorm(input))
    }

    #[inline]
    pub fn silu(
        &mut self,
        input: AbstractExprId,
    ) -> Option<AbstractExprId> using alloc: Alloc<'_> {
        self.intern(AbstractExpr::Silu(input))
    }

    /// Lowers a [`ComputeGraph`] into an [`AbstractExprPool`], returning the pool and the primary
    /// output's [`AbstractExprId`] (if any).
    pub fn from_compute_graph(
        graph: &ComputeGraph,
    ) -> (Self, Option<AbstractExprId>) using alloc: Alloc<'_> {
        let mut pool = Self::new();
        let nodes = graph.nodes();
        let mut map: Vec<Option<AbstractExprId>> = Vec::new();
        for _ in 0..nodes.len() {
            map.push(None);
        }

        for (idx, node) in nodes.iter().enumerate() {
            let Ok(raw_id) = u32::try_from(idx) else {
                break;
            };
            let id = ComputeNodeId(raw_id);
            if graph.is_dead(id) {
                continue;
            }
            let get_mapped =
                |nid: ComputeNodeId| map.as_slice().get(nid.index()).copied().flatten();
            let expr_id = match node.op {
                ComputeOp::Input { slot, .. } => pool.var(slot),
                ComputeOp::Map { inputs: [a, b], arity, kind, .. } => {
                    let ea = get_mapped(a);
                    let eb = if arity == 2 { get_mapped(b) } else { ea };
                    match (ea, eb) {
                        (Some(la), Some(rb)) => match kind {
                            ElemOp::Add => pool.add(la, rb),
                            ElemOp::Sub => pool.sub(la, rb),
                            ElemOp::Mul => pool.mul(la, rb),
                            ElemOp::Scale(bits) => {
                                pool.intern(AbstractExpr::Scale(la, bits))
                            }
                            ElemOp::Exp => pool.exp(la),
                            ElemOp::NegInfMask => pool.intern(AbstractExpr::Mask(la)),
                            ElemOp::Cast => Some(la),
                        },
                        (None, _) | (_, None) => None,
                    }
                }
                ComputeOp::MatMul { lhs, rhs, transpose_rhs, .. } => {
                    match (get_mapped(lhs), get_mapped(rhs)) {
                        (Some(la), Some(rb)) => pool.matmul(la, rb, transpose_rhs),
                        (None, _) | (_, None) => None,
                    }
                }
                ComputeOp::Softmax { input, axis, .. } => {
                    get_mapped(input).and_then(|i| pool.softmax(i, axis))
                }
                ComputeOp::Reduce { input, op, axis } => {
                    get_mapped(input).and_then(|i| pool.reduce(i, op, axis))
                }
                ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => get_mapped(input)
                    .and_then(|i| {
                        let mapped = match map_op {
                            ElemOp::Add => pool.add(i, i),
                            ElemOp::Sub => pool.sub(i, i),
                            ElemOp::Mul => pool.mul(i, i),
                            ElemOp::Scale(bits) => pool.intern(AbstractExpr::Scale(i, bits)),
                            ElemOp::Exp => pool.exp(i),
                            ElemOp::NegInfMask => pool.intern(AbstractExpr::Mask(i)),
                            ElemOp::Cast => Some(i),
                        }?;
                        pool.reduce(mapped, reduce_op, axis)
                    }),
                ComputeOp::FusedFlashAttention { q, k, v, scale_bits, causal, .. } => {
                    match (get_mapped(q), get_mapped(k), get_mapped(v)) {
                        (Some(eq), Some(ek), Some(ev)) => {
                            pool.matmul(eq, ek, true)
                                .and_then(|qk| pool.intern(AbstractExpr::Scale(qk, scale_bits)))
                                .and_then(|sc| {
                                    if causal { pool.intern(AbstractExpr::Mask(sc)) } else { Some(sc) }
                                })
                                .and_then(|logits| pool.softmax(logits, 1))
                                .and_then(|sm| pool.matmul(sm, ev, false))
                        }
                        (None, _, _) | (_, None, _) | (_, _, None) => None,
                    }
                }
                ComputeOp::Worklist { initial, .. }
                | ComputeOp::Fft2d { input: initial, .. }
                | ComputeOp::Stencil2d { input: initial, .. }
                | ComputeOp::FusedMapStencil { input: initial, .. } => get_mapped(initial),
            };
            if let Some(slot) = map.as_mut_slice().get_mut(idx) {
                *slot = expr_id;
            }
        }

        let root = graph
            .outputs()
            .first()
            .and_then(|&id| map.as_slice().get(id.index()).copied().flatten());
        map.drop_with(alloc);
        (pool, root)
    }

    /// Traverse shared subgraphs once, in root order. For pruning, retain the first
    /// root's forbidden operators so diagnostics agree with an individual traversal.
    fn summarize(
        &self,
        roots: &[AbstractExprId],
        allowed: u32,
        mut visit: impl FnMut(AbstractExprId) -> Result<(), blaze_own::AllocFailure>,
    ) -> Result<(u64, u32, u32), ExprWalkError> using alloc: Alloc<'_> {
        let mut variables = 0u64;
        let mut operators = 0u32;
        let mut first_extra = 0u32;
        let mut stack = LinearGuard::new(Vec::new(), |v: Vec<AbstractExprId>| v.drop_with(alloc));
        let mut visited = LinearGuard::new(
            CompactVec::try_from_elem(false, self.len()).map_err(ExprWalkError::Allocation)?,
            |v: CompactVec<bool>| v.drop_with(alloc),
        );
        for &root in roots {
            stack.try_push(root).map_err(|r| ExprWalkError::Allocation(r.why))?;
            while let Some(id) = stack.pop() {
                let seen = visited.get_mut(id.index()).ok_or(ExprWalkError::InvalidId(id.0))?;
                if *seen {
                    continue;
                }
                *seen = true;
                let expr = self.get(id).ok_or(ExprWalkError::InvalidId(id.0))?;
                if let AbstractExpr::Var(slot) = expr {
                    if slot < 64 {
                        variables |= 1u64 << slot;
                    }
                } else {
                    visit(id).map_err(ExprWalkError::Allocation)?;
                    operators |= expr.op_family_bit();
                    // Every non-variable expression has one or two children.
                    stack.try_reserve(2).map_err(ExprWalkError::Allocation)?;
                    expr.for_each_child(|child| stack.push(child));
                }
            }
            if first_extra == 0 {
                first_extra = operators & !allowed;
            }
        }
        Ok((variables, operators, first_extra))
    }

    /// Returns a 64-bit mask of all `Var(slot)` inputs (`slot < 64`) reachable from `root`.
    pub fn collect_var_mask(&self, root: AbstractExprId) -> Result<u64, ExprWalkError>
    using alloc: Alloc<'_> {
        Ok(self.summarize(&[root], u32::MAX, |_| Ok(()))?.0)
    }

    /// Returns a bitmask of all non-`Var` operator families present in `root`.
    pub fn collect_op_mask(&self, root: AbstractExprId) -> Result<u32, ExprWalkError>
    using alloc: Alloc<'_> {
        Ok(self.summarize(&[root], u32::MAX, |_| Ok(()))?.1)
    }

    /// Collects all distinct non-`Var` sub-expressions reachable from `root`.
    pub fn collect_non_var_subexprs(
        &self,
        root: AbstractExprId,
    ) -> Result<CompactVec<AbstractExprId>, ExprWalkError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(
            CompactVec::new(),
            |v: CompactVec<AbstractExprId>| v.drop_with(alloc),
        );
        self.summarize(&[root], u32::MAX, |id| out.try_push(id).map_err(|r| r.why))?;
        Ok(LinearGuard::dismiss(out))
    }
}

/// Discovers canonical multi-op fusion patterns (`Lora`, `RmsNormMatMul`, `GatedMlp`,
/// `FlashAttention`) from a root [`AbstractExprId`].
pub fn discover_fusion_pattern(
    pool: &AbstractExprPool,
    root: AbstractExprId,
) -> Option<FusionPattern> {
    let expr = pool.get(root)?;

    // Both LoRA forms share the inner A @ X product.
    let lora = |w, b, x, ax| {
        let AbstractExpr::MatMul { lhs: a, rhs, transpose_rhs: false } = pool.get(ax)? else {
            return None;
        };
        (rhs == x).then_some(FusionPattern::Lora { w, x, a, b })
    };
    if let AbstractExpr::Add(lhs, rhs) = expr {
        for (m1, m2) in [(lhs, rhs), (rhs, lhs)] {
            if let (
                Some(AbstractExpr::MatMul { lhs: w, rhs: x, transpose_rhs: false }),
                Some(AbstractExpr::MatMul { lhs: b, rhs: ax, transpose_rhs: false }),
            ) = (pool.get(m1), pool.get(m2)) {
                if let Some(pattern) = lora(w, b, x, ax) {
                    return Some(pattern);
                }
            }
        }
    }
    let AbstractExpr::MatMul { lhs, rhs, transpose_rhs } = expr else {
        return None;
    };
    let left = pool.get(lhs)?;
    if let AbstractExpr::RmsNorm(x) = left {
        return Some(FusionPattern::RmsNormMatMul { x, w: rhs });
    }
    if transpose_rhs {
        return None;
    }
    if let (
        AbstractExpr::Concat { lhs: w, rhs: b, .. },
        Some(AbstractExpr::Concat { lhs: x, rhs: ax, .. }),
    ) = (left, pool.get(rhs)) {
        return lora(w, b, x, ax);
    }

    // GatedMLP / SwiGLU: MatMul(Mul(Silu(MatMul(X, W_gate)), MatMul(X, W_up)), W_down).
    if let AbstractExpr::Mul(m1, m2) = left {
        for (s_side, u_side) in [(m1, m2), (m2, m1)] {
            let (
                Some(AbstractExpr::Silu(gate_mm)),
                Some(AbstractExpr::MatMul { lhs: x_up, rhs: w_up, .. }),
            ) = (pool.get(s_side), pool.get(u_side)) else {
                continue;
            };
            if let Some(AbstractExpr::MatMul { lhs: x, rhs: w_gate, .. }) = pool.get(gate_mm) {
                if x == x_up {
                    return Some(FusionPattern::GatedMlp { x, w_gate, w_up, w_down: rhs });
                }
            }
        }
    }

    // FlashAttention: MatMul(Softmax([Mask/Scale](MatMul(Q, K^T))), V).
    if let AbstractExpr::Softmax { input: mut cur, .. } = left {
        for _ in 0..2 {
            let Some(AbstractExpr::Scale(inner, _) | AbstractExpr::Mask(inner)) = pool.get(cur)
            else {
                break;
            };
            cur = inner;
        }
        if let Some(AbstractExpr::MatMul { lhs: q, rhs: k, transpose_rhs: true }) = pool.get(cur) {
            return Some(FusionPattern::FlashAttention { q, k, v: rhs });
        }
    }

    None
}

/// Convenience helper extracting a [`FusionPattern`] directly from a [`ComputeGraph`].
pub fn discover_graph_fusion_pattern(
    graph: &ComputeGraph,
) -> Option<FusionPattern> using alloc: Alloc<'_> {
    let (pool, root) = AbstractExprPool::from_compute_graph(graph);
    let found = root.and_then(|r| discover_fusion_pattern(&pool, r));
    pool.drop_with(alloc);
    found
}

/// Reason a candidate search prefix was pruned by [`PrefixPruner`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PruneReason {
    /// One or more input variables required by the target expression are absent from the prefix.
    MissingRequiredInputs { missing_mask: u64 },
    /// Remaining operator budget cannot synthesize the missing required sub-expressions.
    InsufficientOpBudget { min_ops_needed: usize, remaining_ops: u8 },
    /// Prefix introduced an operator family unreachable from the target specification.
    UnreachableOpFamily { extra_op_mask: u32 },
}

/// Decision returned by [`PrefixPruner::check_prefix`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PruneDecision {
    /// Prefix can still reach the target within `remaining_ops`.
    Keep { matched_subexprs: usize, min_ops_needed: usize },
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

/// Zero-stored-allocator Mirage abstract-expression prefix pruner (OSDI '25) for bounded
/// multi-op fusion search.
#[blaze::linear]
pub struct PrefixPruner {
    target: AbstractExprId,
    required_vars: u64,
    allowed_op_mask: u32,
    required_subexprs: CompactVec<AbstractExprId>,
    pattern: Option<FusionPattern>,
}

impl<'a> DropWith<Alloc<'a>> for PrefixPruner {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.required_subexprs.drop_with(alloc);
    }
}

impl PrefixPruner {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }

    /// Compiles reachability invariants for `target` inside `pool`.
    pub fn new(
        pool: &AbstractExprPool,
        target: AbstractExprId,
    ) -> Result<Self, ExprWalkError> using alloc: Alloc<'_> {
        let mut required_subexprs = LinearGuard::new(
            CompactVec::new(),
            |v: CompactVec<AbstractExprId>| v.drop_with(alloc),
        );
        let (required_vars, mut allowed_op_mask, _) = pool.summarize(&[target], u32::MAX, |id| {
            required_subexprs.try_push(id).map_err(|r| r.why)
        })?;
        let pattern = discover_fusion_pattern(pool, target);

        // Allow algebraic rewrite operators known to be equivalent for discovered patterns:
        // e.g. LoRA `W*X + B*(A*X)` may be synthesized via `Concat([W,B]) @ Concat([X, A*X])`.
        if matches!(pattern, Some(FusionPattern::Lora { .. })) {
            allowed_op_mask |=
                AbstractExpr::Concat { lhs: AbstractExprId(0), rhs: AbstractExprId(0), axis: 0 }
                    .op_family_bit();
        }

        Ok(Self {
            target,
            required_vars,
            allowed_op_mask,
            required_subexprs: LinearGuard::dismiss(required_subexprs),
            pattern,
        })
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
        pool: &AbstractExprPool,
        prefix: &[AbstractExprId],
        remaining_ops: u8,
    ) -> Result<PruneDecision, ExprWalkError> using alloc: Alloc<'_> {
        // 1. Every input variable required by the target must be present in the prefix's inputs.
        let (prefix_vars, _, extra) = pool.summarize(prefix, self.allowed_op_mask, |_| Ok(()))?;
        let missing_vars = self.required_vars & !prefix_vars;
        if missing_vars != 0 {
            return Ok(PruneDecision::Prune(PruneReason::MissingRequiredInputs {
                missing_mask: missing_vars,
            }));
        }

        // 2. Direct match or algebraically equivalent pattern completion (e.g. LoRA concat form).
        let required = self.required_subexprs.len();
        for &id in prefix {
            if id == self.target {
                return Ok(PruneDecision::Keep { matched_subexprs: required, min_ops_needed: 0 });
            }
            if self.pattern.is_some() && discover_fusion_pattern(pool, id) == self.pattern
            {
                return Ok(PruneDecision::Keep { matched_subexprs: required, min_ops_needed: 0 });
            }
        }

        // 3. Reject prefixes that introduce an operator family unreachable from the target spec.
        if extra != 0 {
            return Ok(PruneDecision::Prune(PruneReason::UnreachableOpFamily {
                extra_op_mask: extra,
            }));
        }

        // 4. Lower-bound remaining operators needed from unmatched required sub-expressions.
        let mut has_lora_concat = false;
        if let Some(FusionPattern::Lora { w, b, x, .. }) = self.pattern {
            for &id in prefix {
                if let Some(AbstractExpr::Concat { lhs, rhs, .. }) = pool.get(id) {
                    has_lora_concat |= (lhs == w && rhs == b) || lhs == x;
                }
            }
        }

        let mut present = CompactVec::try_from_elem(false, pool.len())
            .map_err(ExprWalkError::Allocation)?;
        for &id in prefix {
            if let Some(slot) = present.get_mut(id.index()) {
                *slot = true;
            }
        }
        let raw_missing = self.required_subexprs.as_slice().iter()
            .filter(|req| present.get(req.index()) != Some(&true)).count();
        present.free();
        // When synthesizing LoRA via `Concat([W, B]) @ Concat([X, A@X])`, `Add` + `MatMul(W,X)`
        // + `MatMul(B,AX)` collapse into `Concat(X,AX)` + `MatMul`, saving up to 1 op once
        // `Concat(W, B)` is present.
        let min_ops_needed =
            if has_lora_concat { raw_missing.saturating_sub(1).max(1) } else { raw_missing };

        Ok(if min_ops_needed > usize::from(remaining_ops) {
            PruneDecision::Prune(PruneReason::InsufficientOpBudget {
                min_ops_needed,
                remaining_ops,
            })
        } else {
            PruneDecision::Keep { matched_subexprs: required.strict_sub(raw_missing), min_ops_needed }
        })
    }
}

#[cfg(test)]
#[derive(Debug)]
enum PrefixTestError {
    InternInput,
    InternOperator,
    Walk(ExprWalkError),
}

#[cfg(test)]
#[test]
fn prefix_budget_does_not_clip_the_required_operator_count() -> Result<(), PrefixTestError> {
    use blaze_own::{Erased, testing::TestHeap};

    let erased = Erased::new(&TestHeap);
    let handle = erased.handle();
    with alloc = handle {
        let mut pool = LinearGuard::new(AbstractExprPool::new(), |p| p.drop_with(handle));
        let input = pool.var(0).ok_or(PrefixTestError::InternInput)?;
        let mut target = input;
        for _ in 0..256 {
            target = pool.exp(target).ok_or(PrefixTestError::InternOperator)?;
        }
        let pruner = PrefixPruner::new(&pool, target).map_err(PrefixTestError::Walk)?;
        assert!(matches!(
            pruner.check_prefix(&pool, &[input], u8::MAX),
            Ok(PruneDecision::Prune(PruneReason::InsufficientOpBudget {
                min_ops_needed: 256,
                remaining_ops: 255,
            }))
        ));
        pruner.drop_with(handle);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn abstract_walk_rejects_missing_children_and_releases_scratch() -> Result<(), &'static str> {
    use blaze_own::{Erased, testing::{Counting, TestHeap}};

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let mut pool = LinearGuard::new(AbstractExprPool::new(), |p| p.drop_with(handle));
        let input = pool.var(3).ok_or("intern input")?;
        let sum = pool.add(input, input).ok_or("intern shared expression")?;
        assert_eq!(pool.collect_var_mask(sum), Ok(8));
        let invalid = pool.add(sum, AbstractExprId(42)).ok_or("intern dangling child")?;
        assert_eq!(pool.collect_op_mask(invalid), Err(ExprWalkError::InvalidId(42)));
        let pruner = PrefixPruner::new(&pool, invalid);
        assert!(matches!(&pruner, Err(ExprWalkError::InvalidId(42))));
        pruner.drop_with(handle);
    }
    counting.assert_empty();
    Ok(())
}

#[cfg(test)]
#[test]
fn lax_rejects_unrepresentable_scales() {
    for factor in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
        let op = ElemOp::Scale(factor.to_bits());
        assert!(matches!(
            apply_lax_elem(op, LaxVal::ONE, LaxVal::ONE, 0, 0),
            Err(LaxEvalError::InvalidGraph)
        ));
    }
    for factor in [0.0_f32, -0.0, -1.0] {
        let op = ElemOp::Scale(factor.to_bits());
        assert!(matches!(
            apply_lax_elem(op, LaxVal::NEG_INF, LaxVal::NEG_INF, 0, 0),
            Err(LaxEvalError::InvalidGraph)
        ));
    }
}
