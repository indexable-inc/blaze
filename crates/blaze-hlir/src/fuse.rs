//! Tree-level RVSDG combinator fusion pass (`Map ∘ Filter ∘ Map ∘ Reduce`/`Scan`/`Zip`).
//!
//! Collapses multi-stage functional stream pipelines into a single zero-allocation
//! [`NodeKind::FusedPipeline`] loop, eliminates intermediate stream nodes, preserves linear RVSDG
//! state edges, and re-verifies the resulting module.

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedVec};

use crate::ir::{
    EffectMask, FusedSink, FusedStage, HlirModule, HlirTy, NodeId, NodeKind, RangeU32, RegionId,
    ScalarTy, Uniformity, ValDef, ValId,
};
use crate::verify::{HlirVerifyError, VerifiedHlir, verify_module};

/// Maximum number of combinator stages fused into one [`NodeKind::FusedPipeline`].
pub const MAX_FUSED_STAGES: usize = 32;

/// Telemetry returned by [`fuse_module`] proving causal fusion occurred (Rule 23).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[must_use]
pub struct FusionStats {
    /// Total combinator stages collapsed into fused pipelines (e.g. `Map + Filter + Reduce = 3`).
    pub fused_stages: u32,
    /// Number of intermediate stream loops eliminated (`fused_stages - pipelines_created`).
    pub loops_eliminated: u32,
    /// Number of [`NodeKind::FusedPipeline`] single-loop nodes created.
    pub pipelines_created: u32,
    /// Number of dead intermediate stream nodes removed from region node lists.
    pub dead_nodes_eliminated: u32,
}

/// Typed error returned by [`fuse_module`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FuseError {
    /// Post-fusion module failed RVSDG verification.
    Verify(HlirVerifyError),
}

impl fmt::Display for FuseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Verify(e) => write!(f, "HLIR fusion produced invalid RVSDG: {e}"),
        }
    }
}

impl core::error::Error for FuseError {}

/// Describes one discovered fusible combinator chain in a region.
#[derive(Clone, Copy)]
struct FusibleChain {
    sink_node: NodeId,
    source_node: NodeId,
    rhs_source_node: Option<NodeId>,
    source_buf: ValId,
    rhs_buf: Option<ValId>,
    len: u32,
    elem: ScalarTy,
    /// Initial linear state token consumed by the first `Source`.
    in_state: ValId,
    /// Final linear state token produced by the source(s), remapped to the fused pipeline's state output.
    out_state_old: ValId,
    stages: [FusedStage; MAX_FUSED_STAGES],
    stage_count: usize,
    sink: FusedSink,
    /// Intermediate nodes eliminated when this chain fuses (`Source`, `Zip`, `Map`, `Filter`).
    dead_nodes: [NodeId; MAX_FUSED_STAGES + 3],
    dead_count: usize,
}

/// Performs tree-level combinator fusion across every region of `module`, returning a freshly
/// verified fused [`HlirModule`] alongside its [`VerifiedHlir`] proof token and [`FusionStats`].
pub fn fuse_module<'id, A: Allocator>(
    module: &HlirModule<'id>,
    _verified: &VerifiedHlir,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(HlirModule<'id>, VerifiedHlir, FusionStats), FuseError> {
    // Clone the existing module tables into a fresh mutable module (zero stored allocators).
    let mut out = LinearGuard::new(clone_module(module, alloc), |m: HlirModule<'id>| m.free(alloc));
    let mut stats = FusionStats::default();

    let n_count = out.node_count();
    let v_count = out.val_count();

    // Count value uses across the entire module so we only fuse single-consumer streams.
    let mut use_counts = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    use_counts.resize(alloc, v_count, 0);
    count_value_uses(&out, use_counts.as_mut_slice());

    // Track per-value remappings (`old_val -> new_val`) created when replacing chains.
    let mut val_remap = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
    val_remap.resize(alloc, v_count, ValId(u32::MAX));

    // Track nodes eliminated from region node lists.
    let mut node_dead = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    node_dead.resize(alloc, n_count, false);

    // Process every region in the module.
    let r_count = out.region_count();
    for r_idx in 0..r_count {
        let rid = RegionId(r_idx as u32);
        let region_nodes_range = out.region_node_ranges()[r_idx];
        let mut new_nodes = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
        let mut region_changed = false;

        // First scan: detect fusible chains terminating at `Reduce` or `Scan` inside `rid`.
        let mut chains = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, FusibleChain>| v.free(alloc));
        let node_len = region_nodes_range.len as usize;
        for pos in 0..node_len {
            let nid = out.node_pool.as_slice()[region_nodes_range.start as usize + pos];
            if node_dead.as_slice()[nid.index()] {
                continue;
            }
            if let Some(chain) =
                try_match_chain(&out, rid, pos, nid, use_counts.as_slice(), node_dead.as_slice())
            {
                for d in 0..chain.dead_count {
                    node_dead.as_mut_slice()[chain.dead_nodes[d].index()] = true;
                }
                chains.push(alloc, chain);
                region_changed = true;
            }
        }

        if !region_changed {
            continue;
        }

        // Rebuild `rid`'s node list, replacing each matched sink with a `FusedPipeline` node and
        // dropping dead intermediate stream nodes.
        for pos in 0..node_len {
            let nid = out.node_pool.as_slice()[region_nodes_range.start as usize + pos];
            if node_dead.as_slice()[nid.index()] {
                stats.dead_nodes_eliminated += 1;
                continue;
            }
            let matched = chains.as_slice().iter().find(|c| c.sink_node == nid).copied();
            if let Some(chain) = matched {
                let stage_range =
                    out.push_fused_stages(alloc, &chain.stages[..chain.stage_count]);
                let old_sink_out = out.node_outputs(nid)[0];
                let out_ty = out.val_ty(old_sink_out).unwrap_or(HlirTy::F32);
                let out_unif = out.val_uniformity(old_sink_out).unwrap_or(Uniformity::Uniform);
                let sink_policy = out.node_policies()[nid.index()];
                let effects = match chain.sink {
                    FusedSink::Reduce { .. } => EffectMask::READ_MEM,
                    FusedSink::Scan { .. } | FusedSink::Store { .. } => {
                        EffectMask::READ_MEM | EffectMask::WRITE_MEM
                    }
                };
                let fused_nid = out.push_node(
                    alloc,
                    NodeKind::FusedPipeline {
                        source_buf: chain.source_buf,
                        rhs_buf: chain.rhs_buf,
                        len: chain.len,
                        elem: chain.elem,
                        state: chain.in_state,
                        stages: stage_range,
                        sink: chain.sink,
                    },
                    effects,
                    out_unif,
                    sink_policy,
                    &[
                        (out_ty, out_unif, EffectMask::PURE),
                        (HlirTy::State, Uniformity::Uniform, effects),
                    ],
                );
                let fused_outs = out.node_outputs(fused_nid);
                let new_val = fused_outs[0];
                let new_state = fused_outs[1];

                // Extend remap table to cover newly created values if needed.
                while val_remap.len() < out.val_count() {
                    val_remap.push(alloc, ValId(u32::MAX));
                }
                val_remap.as_mut_slice()[old_sink_out.index()] = new_val;
                val_remap.as_mut_slice()[chain.out_state_old.index()] = new_state;

                // Total stages = upstream combinators (Map/Filter) + terminal sink (Reduce/Scan).
                let total_stages = (chain.stage_count as u32) + 1;
                stats.fused_stages += total_stages;
                stats.loops_eliminated += total_stages.saturating_sub(1);
                stats.pipelines_created += 1;

                new_nodes.push(alloc, fused_nid);
            } else {
                new_nodes.push(alloc, nid);
            }
        }

        let new_range = out.push_node_list(alloc, new_nodes.as_slice());
        out.regions.column_mut::<2>()[r_idx] = new_range;
    }

    // Apply value remappings across all nodes and region results if any fusion occurred.
    if stats.pipelines_created > 0 {
        apply_val_remaps(&mut out, val_remap.as_slice());
    }

    let verified = verify_module(&out, alloc).map_err(FuseError::Verify)?;
    Ok((LinearGuard::dismiss(out), verified, stats))
}

fn try_match_chain(
    module: &HlirModule<'_>,
    region: RegionId,
    sink_pos: usize,
    sink_node: NodeId,
    use_counts: &[u32],
    node_dead: &[bool],
) -> Option<FusibleChain> {
    let sink_kind = module.node_kind(sink_node)?;
    let (mut cur_stream, sink) = match sink_kind {
        NodeKind::Reduce { input, op, init } => (input, FusedSink::Reduce { op, init }),
        NodeKind::Scan { input, op, init, out_buf, inclusive } => {
            (input, FusedSink::Scan { op, init, out_buf, inclusive })
        }
        _ => return None,
    };

    let mut rev_stages = [FusedStage::Map { region: RegionId(0) }; MAX_FUSED_STAGES];
    let mut rev_count = 0usize;
    let mut dead_nodes = [NodeId(0); MAX_FUSED_STAGES + 3];
    let mut dead_count = 0usize;

    let region_nodes = module.region_nodes(region);

    loop {
        let ValDef::NodeOutput { node: prod_nid, output: 0 } =
            *module.val_defs().get(cur_stream.index())?
        else {
            return None;
        };
        if node_dead.get(prod_nid.index()).copied().unwrap_or(true) {
            return None;
        }
        // Only fuse single-consumer streams defined earlier in the same region.
        if use_counts.get(cur_stream.index()).copied().unwrap_or(0) != 1 {
            return None;
        }
        let prod_pos = region_nodes[..sink_pos].iter().position(|&n| n == prod_nid)?;
        let prod_kind = module.node_kind(prod_nid)?;

        match prod_kind {
            NodeKind::Map { input, body_region } => {
                if rev_count >= MAX_FUSED_STAGES {
                    return None;
                }
                // Check if `input` is a `Zip` of two `Source`s!
                let is_zip = matches!(module.val_ty(input), Some(HlirTy::ZippedStream { .. }));
                if is_zip {
                    rev_stages[rev_count] = FusedStage::ZipMap { region: body_region };
                } else {
                    rev_stages[rev_count] = FusedStage::Map { region: body_region };
                }
                rev_count += 1;
                dead_nodes[dead_count] = prod_nid;
                dead_count += 1;
                cur_stream = input;
            }
            NodeKind::Filter { input, pred_region } => {
                if rev_count >= MAX_FUSED_STAGES {
                    return None;
                }
                rev_stages[rev_count] = FusedStage::Filter { region: pred_region };
                rev_count += 1;
                dead_nodes[dead_count] = prod_nid;
                dead_count += 1;
                cur_stream = input;
            }
            NodeKind::Zip { lhs, rhs } => {
                // Both `lhs` and `rhs` must be single-use `Source` nodes in this region.
                if use_counts.get(lhs.index()).copied().unwrap_or(0) != 1
                    || use_counts.get(rhs.index()).copied().unwrap_or(0) != 1
                {
                    return None;
                }
                let ValDef::NodeOutput { node: lhs_n, output: 0 } =
                    *module.val_defs().get(lhs.index())?
                else {
                    return None;
                };
                let ValDef::NodeOutput { node: rhs_n, output: 0 } =
                    *module.val_defs().get(rhs.index())?
                else {
                    return None;
                };
                let lhs_pos = region_nodes[..prod_pos].iter().position(|&n| n == lhs_n)?;
                let rhs_pos = region_nodes[..prod_pos].iter().position(|&n| n == rhs_n)?;
                let NodeKind::Source { buf: buf_a, len: len_a, elem: elem_a, state: s_a } =
                    module.node_kind(lhs_n)?
                else {
                    return None;
                };
                let NodeKind::Source { buf: buf_b, len: len_b, state: s_b, .. } =
                    module.node_kind(rhs_n)?
                else {
                    return None;
                };
                if len_a != len_b {
                    return None;
                }
                // Check linear state chaining between the two Sources.
                let lhs_s_out = *module.node_outputs(lhs_n).get(1)?;
                let rhs_s_out = *module.node_outputs(rhs_n).get(1)?;
                let (in_state, out_state_old, last_src_pos) = if s_b == lhs_s_out {
                    (s_a, rhs_s_out, rhs_pos)
                } else if s_a == rhs_s_out {
                    (s_b, lhs_s_out, lhs_pos)
                } else {
                    return None;
                };
                // Ensure `out_state_old` is not consumed by any intervening node before `sink_pos`.
                if state_used_between(module, region_nodes, last_src_pos + 1, sink_pos, out_state_old)
                {
                    return None;
                }
                dead_nodes[dead_count] = prod_nid;
                dead_count += 1;
                dead_nodes[dead_count] = lhs_n;
                dead_count += 1;
                dead_nodes[dead_count] = rhs_n;
                dead_count += 1;

                let mut stages = [FusedStage::Map { region: RegionId(0) }; MAX_FUSED_STAGES];
                for i in 0..rev_count {
                    stages[i] = rev_stages[rev_count - 1 - i];
                }
                return Some(FusibleChain {
                    sink_node,
                    source_node: lhs_n,
                    rhs_source_node: Some(rhs_n),
                    source_buf: buf_a,
                    rhs_buf: Some(buf_b),
                    len: len_a,
                    elem: elem_a,
                    in_state,
                    out_state_old,
                    stages,
                    stage_count: rev_count,
                    sink,
                    dead_nodes,
                    dead_count,
                });
            }
            NodeKind::Source { buf, len, elem, state } => {
                // Fuse whenever at least 1 combinator stage (`Map`/`Filter`) sits above `Reduce`/`Scan`,
                // OR even a direct `Source -> Reduce/Scan` (turns stream into a single concrete loop).
                let out_state_old = *module.node_outputs(prod_nid).get(1)?;
                if state_used_between(module, region_nodes, prod_pos + 1, sink_pos, out_state_old) {
                    return None;
                }
                dead_nodes[dead_count] = prod_nid;
                dead_count += 1;

                let mut stages = [FusedStage::Map { region: RegionId(0) }; MAX_FUSED_STAGES];
                for i in 0..rev_count {
                    stages[i] = rev_stages[rev_count - 1 - i];
                }
                return Some(FusibleChain {
                    sink_node,
                    source_node: prod_nid,
                    rhs_source_node: None,
                    source_buf: buf,
                    rhs_buf: None,
                    len,
                    elem,
                    in_state: state,
                    out_state_old,
                    stages,
                    stage_count: rev_count,
                    sink,
                    dead_nodes,
                    dead_count,
                });
            }
            _ => return None,
        }
    }
}

/// Returns `true` if any node in `region_nodes[from..to]` references `state`.
fn state_used_between(
    module: &HlirModule<'_>,
    region_nodes: &[NodeId],
    from: usize,
    to: usize,
    state: ValId,
) -> bool {
    for &nid in &region_nodes[from..to] {
        if let Some(kind) = module.node_kind(nid) {
            let mut found = false;
            for_each_node_val(module, kind, |v| {
                if v == state {
                    found = true;
                }
            });
            if found {
                return true;
            }
        }
    }
    false
}

fn count_value_uses(module: &HlirModule<'_>, counts: &mut [u32]) {
    for &kind in module.node_kinds() {
        for_each_node_val(module, kind, |v| {
            if let Some(c) = counts.get_mut(v.index()) {
                *c = c.saturating_add(1);
            }
        });
    }
    for r_idx in 0..module.region_count() {
        for &rv in module.region_results(RegionId(r_idx as u32)) {
            if let Some(c) = counts.get_mut(rv.index()) {
                *c = c.saturating_add(1);
            }
        }
    }
}

fn for_each_node_val(module: &HlirModule<'_>, kind: NodeKind, mut f: impl FnMut(ValId)) {
    match kind {
        NodeKind::ConstI32(_)
        | NodeKind::ConstU32(_)
        | NodeKind::ConstI64(_)
        | NodeKind::ConstF32(_)
        | NodeKind::ConstBool(_)
        | NodeKind::GpuThreadId { .. }
        | NodeKind::GpuBuiltin { .. } => {}
        NodeKind::Unary { arg, .. } => f(arg),
        NodeKind::Binary { lhs, rhs, .. } => {
            f(lhs);
            f(rhs);
        }
        NodeKind::Select { cond, if_true, if_false } => {
            f(cond);
            f(if_true);
            f(if_false);
        }
        NodeKind::Load { buf, idx, state } | NodeKind::SoaField { base: buf, idx, state, .. } => {
            f(buf);
            f(idx);
            f(state);
        }
        NodeKind::Store { buf, idx, val, state } => {
            f(buf);
            f(idx);
            f(val);
            f(state);
        }
        NodeKind::Barrier { state } => f(state),
        NodeKind::If { cond, inputs, .. } => {
            f(cond);
            for &v in module.val_slice(inputs) {
                f(v);
            }
        }
        NodeKind::Switch { scrutinee, inputs, .. } => {
            f(scrutinee);
            for &v in module.val_slice(inputs) {
                f(v);
            }
        }
        NodeKind::For { start, end, step, init_vals, .. } => {
            f(start);
            f(end);
            f(step);
            for &v in module.val_slice(init_vals) {
                f(v);
            }
        }
        NodeKind::While { init_vals, .. } => {
            for &v in module.val_slice(init_vals) {
                f(v);
            }
        }
        NodeKind::Source { buf, state, .. } => {
            f(buf);
            f(state);
        }
        NodeKind::Map { input, .. }
        | NodeKind::Filter { input, .. }
        | NodeKind::Tile { input, .. } => f(input),
        NodeKind::Zip { lhs, rhs } => {
            f(lhs);
            f(rhs);
        }
        NodeKind::Reduce { input, init, .. } => {
            f(input);
            f(init);
        }
        NodeKind::Scan { input, init, out_buf, .. } => {
            f(input);
            f(init);
            f(out_buf);
        }
        NodeKind::FusedPipeline { source_buf, rhs_buf, state, sink, .. } => {
            f(source_buf);
            if let Some(rb) = rhs_buf {
                f(rb);
            }
            f(state);
            match sink {
                FusedSink::Reduce { init, .. } => f(init),
                FusedSink::Scan { init, out_buf, .. } => {
                    f(init);
                    f(out_buf);
                }
                FusedSink::Store { out_buf } => f(out_buf),
            }
        }
    }
}

#[inline]
fn resolve_val(remap: &[ValId], mut v: ValId) -> ValId {
    for _ in 0..8 {
        let Some(&next) = remap.get(v.index()) else {
            break;
        };
        if next.0 == u32::MAX || next == v {
            break;
        }
        v = next;
    }
    v
}

fn apply_val_remaps(module: &mut HlirModule<'_>, remap: &[ValId]) {
    // Remap all node operands.
    for kind in module.nodes.column_mut::<0>() {
        match kind {
            NodeKind::ConstI32(_)
            | NodeKind::ConstU32(_)
            | NodeKind::ConstI64(_)
            | NodeKind::ConstF32(_)
            | NodeKind::ConstBool(_)
            | NodeKind::GpuThreadId { .. }
            | NodeKind::GpuBuiltin { .. } => {}
            NodeKind::Unary { arg, .. } => *arg = resolve_val(remap, *arg),
            NodeKind::Binary { lhs, rhs, .. } => {
                *lhs = resolve_val(remap, *lhs);
                *rhs = resolve_val(remap, *rhs);
            }
            NodeKind::Select { cond, if_true, if_false } => {
                *cond = resolve_val(remap, *cond);
                *if_true = resolve_val(remap, *if_true);
                *if_false = resolve_val(remap, *if_false);
            }
            NodeKind::Load { buf, idx, state }
            | NodeKind::SoaField { base: buf, idx, state, .. } => {
                *buf = resolve_val(remap, *buf);
                *idx = resolve_val(remap, *idx);
                *state = resolve_val(remap, *state);
            }
            NodeKind::Store { buf, idx, val, state } => {
                *buf = resolve_val(remap, *buf);
                *idx = resolve_val(remap, *idx);
                *val = resolve_val(remap, *val);
                *state = resolve_val(remap, *state);
            }
            NodeKind::Barrier { state } => *state = resolve_val(remap, *state),
            NodeKind::If { cond, .. } => *cond = resolve_val(remap, *cond),
            NodeKind::Switch { scrutinee, .. } => *scrutinee = resolve_val(remap, *scrutinee),
            NodeKind::For { start, end, step, .. } => {
                *start = resolve_val(remap, *start);
                *end = resolve_val(remap, *end);
                *step = resolve_val(remap, *step);
            }
            NodeKind::While { .. } => {}
            NodeKind::Source { buf, state, .. } => {
                *buf = resolve_val(remap, *buf);
                *state = resolve_val(remap, *state);
            }
            NodeKind::Map { input, .. }
            | NodeKind::Filter { input, .. }
            | NodeKind::Tile { input, .. } => {
                *input = resolve_val(remap, *input);
            }
            NodeKind::Zip { lhs, rhs } => {
                *lhs = resolve_val(remap, *lhs);
                *rhs = resolve_val(remap, *rhs);
            }
            NodeKind::Reduce { input, init, .. } => {
                *input = resolve_val(remap, *input);
                *init = resolve_val(remap, *init);
            }
            NodeKind::Scan { input, init, out_buf, .. } => {
                *input = resolve_val(remap, *input);
                *init = resolve_val(remap, *init);
                *out_buf = resolve_val(remap, *out_buf);
            }
            NodeKind::FusedPipeline { source_buf, rhs_buf, state, sink, .. } => {
                *source_buf = resolve_val(remap, *source_buf);
                if let Some(rb) = rhs_buf {
                    *rb = resolve_val(remap, *rb);
                }
                *state = resolve_val(remap, *state);
                match sink {
                    FusedSink::Reduce { init, .. } => *init = resolve_val(remap, *init),
                    FusedSink::Scan { init, out_buf, .. } => {
                        *init = resolve_val(remap, *init);
                        *out_buf = resolve_val(remap, *out_buf);
                    }
                    FusedSink::Store { out_buf } => *out_buf = resolve_val(remap, *out_buf),
                }
            }
        }
    }

    // Remap `val_pool` entries belonging to region results and `If`/`Switch`/`For`/`While` inputs
    // (never touching region params or node output definitions).
    let mut ranges_to_remap = [RangeU32::EMPTY; 4];
    let r_count = module.region_count();
    for r_idx in 0..r_count {
        let res_range = module.region_result_ranges()[r_idx];
        remap_val_pool_range(&mut module.val_pool, res_range, remap);
    }
    let n_count = module.node_count();
    for n_idx in 0..n_count {
        let count = match module.node_kinds()[n_idx] {
            NodeKind::If { inputs, .. } | NodeKind::Switch { inputs, .. } => {
                ranges_to_remap[0] = inputs;
                1
            }
            NodeKind::For { init_vals, .. } | NodeKind::While { init_vals, .. } => {
                ranges_to_remap[0] = init_vals;
                1
            }
            _ => 0,
        };
        for &r in &ranges_to_remap[..count] {
            remap_val_pool_range(&mut module.val_pool, r, remap);
        }
    }
}

fn remap_val_pool_range(pool: &mut UnmanagedVec<'_, ValId>, range: RangeU32, remap: &[ValId]) {
    if let Some(slice) = pool.as_mut_slice().get_mut(range.as_range()) {
        for v in slice {
            *v = resolve_val(remap, *v);
        }
    }
}

fn clone_module<'id, A: Allocator>(
    src: &HlirModule<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> HlirModule<'id> {
    let mut dst = LinearGuard::new(HlirModule::new(), |m: HlirModule<'id>| m.free(alloc));
    for &f in src.funcs.as_slice() {
        dst.funcs.push(alloc, f);
    }
    dst.names.push_str(alloc, src.names.as_str());
    for (&ty, &unif, &eff, &def) in src.vals.iter() {
        dst.vals.push(alloc, (ty, unif, eff, def));
    }
    for (&kind, &outs, &eff, &unif, &pol) in src.nodes.iter() {
        dst.nodes.push(alloc, (kind, outs, eff, unif, pol));
    }
    for (&rk, &pr, &nr, &rr) in src.regions.iter() {
        dst.regions.push(alloc, (rk, pr, nr, rr));
    }
    for &v in src.val_pool.as_slice() {
        dst.val_pool.push(alloc, v);
    }
    for &n in src.node_pool.as_slice() {
        dst.node_pool.push(alloc, n);
    }
    for &a in src.switch_arms.as_slice() {
        dst.switch_arms.push(alloc, a);
    }
    for &s in src.fused_stages.as_slice() {
        dst.fused_stages.push(alloc, s);
    }
    LinearGuard::dismiss(dst)
}
