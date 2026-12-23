//! Verified Stage A compute graph lowering, target-aware fusion, and backend emission.

use core::alloc::Allocator;
use core::fmt;

use crate::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BinaryOp, ComputeGraph, ComputeGraphError, ComputeNodeId,
    ComputeOp, EffectMask, ElemOp, EventArray, EventOp, FusedSink, FusedStage, IndexSpace,
    MonoidOp, NodeId, NodeKind, NumericPolicy, ProcKind, RegionId, RegionKind, ScalarTy, UnaryOp,
    Uniformity, ValDef, ValId,
};
use blaze_lir::func::Func;
use blaze_own::cap::{BitCol, CompactVec, String};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::compute_gpu::MslTarget;
use crate::fuse::{FuseError, FusionStats, TargetMemHierarchy, fuse_module_for_target};
use crate::lower_gpu::{GpuEmitOpts, LowerGpuError, MslTargetVersion, emit_msl, emit_wgsl};
use crate::lower_lir::{LowerLirError, lower_func_to_lir};
use crate::lower_ptx::{PtxEmitOpts, PtxTarget, emit_ptx};
use crate::lower_spirv::{
    SpirvModule, SpirvStats, SpirvValidationError, emit_spirv, validate_spirv,
};
use crate::numeric::usize_to_u32_sat;
use crate::placement::Placement;
use crate::verify::{GpuAirVerifyError, VerifiedGpuAir, verify_module};

const MAX_INPUTS: usize = 32;

/// Error from compute graph lowering, fusion, or a backend consuming the verified AIR.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ComputeAirLowerError {
    Graph(ComputeGraphError),
    OutputCount { count: usize },
    UnsupportedNode { node: ComputeNodeId },
    UnsupportedMap { op: ElemOp },
    UnsupportedScalar { ty: ScalarTy },
    TooManyInputs { max: usize },
    InvalidProducer { consumer: usize, producer: ComputeNodeId },
    Verify(GpuAirVerifyError),
    Fuse(FuseError),
    Lir(LowerLirError),
    Gpu(LowerGpuError),
    SpirvValidation(SpirvValidationError),
}

impl ComputeAirLowerError {
    /// A short description of the failed lowering stage.
    pub const fn describe(&self) -> &'static str {
        match self {
            Self::Graph(_) => "invalid compute graph",
            Self::OutputCount { .. } => "compute AIR lowering requires one graph output",
            Self::UnsupportedNode { .. } => "compute operation has no compatible GPU AIR lowering",
            Self::UnsupportedMap { .. } => "elementwise operation has no GPU AIR combinator",
            Self::UnsupportedScalar { .. } => "scalar type has no GPU AIR monoid identity",
            Self::TooManyInputs { .. } => "compute graph exceeds GPU AIR input slots",
            Self::InvalidProducer { .. } => {
                "compute AIR operation requires a different producer representation"
            }
            Self::Verify(e) => e.describe(),
            Self::Fuse(e) => e.describe(),
            Self::Lir(e) => e.describe(),
            Self::Gpu(e) => e.describe(),
            Self::SpirvValidation(_) => "SPIR-V validation error",
        }
    }
}

impl fmt::Debug for ComputeAirLowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.describe())
    }
}

/// Selects the Welder [`TargetMemHierarchy`] profile matching a compute [`Placement`].
#[inline]
pub const fn target_hierarchy_for_placement(placement: Placement) -> TargetMemHierarchy {
    match placement {
        Placement::Cpu => TargetMemHierarchy::cpu_l1_l2_ram(),
        Placement::Gpu | Placement::Npu => TargetMemHierarchy::apple_m4(),
    }
}

/// Selects the Welder [`TargetMemHierarchy`] profile matching an NVIDIA [`PtxTarget`].
#[inline]
pub const fn target_hierarchy_for_ptx(target: PtxTarget) -> TargetMemHierarchy {
    match target {
        PtxTarget::Sm100a => TargetMemHierarchy::blackwell_sm100(),
        PtxTarget::Sm90a | PtxTarget::Sm80 | PtxTarget::Sm89 => TargetMemHierarchy::hopper_sm90(),
    }
}

/// Selects the Welder [`TargetMemHierarchy`] profile matching an Apple Silicon [`MslTarget`].
#[inline]
pub const fn target_hierarchy_for_msl(target: MslTarget) -> TargetMemHierarchy {
    match target {
        MslTarget::Msl24Simdgroup => TargetMemHierarchy::apple_m4(),
        MslTarget::Msl41NeuralAccelerator => TargetMemHierarchy::apple_m5(),
    }
}

/// Counts `(signals, waits)` recorded in a Cypress linear [`EventArray`].
#[inline]
pub fn count_event_ops(events: &EventArray) -> (usize, usize) {
    let ops = events.as_slice();
    let signals = ops.iter().filter(|op| match op {
        EventOp::Signal { .. } => true,
        EventOp::Wait { .. } => false,
    }).count();
    (signals, ops.len().strict_sub(signals))
}

const AIR_PORT: ComputeAirLowerError =
    ComputeAirLowerError::Verify(GpuAirVerifyError::InvalidTypeOrTable {
        what: "missing compute AIR value or incorrect port count",
    });

const AIR_CAPACITY: ComputeAirLowerError =
    ComputeAirLowerError::Verify(GpuAirVerifyError::InvalidTypeOrTable {
        what: "cannot reserve compute AIR tables",
    });

fn air_allocation(error: blaze_own::AllocFailure) -> ComputeAirLowerError {
    ComputeAirLowerError::Verify(GpuAirVerifyError::ScratchAllocation(error))
}

fn lower_compute_body(
    graph: &ComputeGraph,
    func_name: &str,
    is_gpu_kernel: bool,
    mut tile: Option<[u16; 3]>,
) -> Result<AirGpuModule, ComputeAirLowerError> using alloc: Alloc<'_> {
    graph.verify().map_err(ComputeAirLowerError::Graph)?;
    let &[primary_out] = graph.outputs() else {
        return Err(ComputeAirLowerError::OutputCount { count: graph.outputs().len() });
    };
    let output_id = primary_out;
    let primary_out = output_id.index();
    let n_count = graph.nodes().len();
    // AIR pools use u32 ranges. Each stream/map/reduction contributes fewer than
    // 16 entries per pool. Reserve another 256 for the root, tile and single
    // structured matmul or online attention body, independent of loop extents.
    if !u32::try_from(n_count).is_ok_and(|count| count <= (u32::MAX - 256) / 16)
        || u32::try_from(func_name.len()).is_err()
    {
        return Err(ComputeAirLowerError::UnsupportedNode { node: output_id });
    }

    // Collect live input slots and their scalar types.
    let mut input_slot_tys = [None; MAX_INPUTS];
    let lookup = |node: ComputeNodeId| {
        graph.nodes().get(node.index()).ok_or(ComputeAirLowerError::UnsupportedNode { node })
    };
    let out_node = lookup(output_id)?;
    let pointwise = matches!(out_node.op, ComputeOp::Input { .. } | ComputeOp::Map { .. });
    let mut stream_inputs = LinearGuard::new(
        BitCol::try_from_elem(false, if pointwise { 0 } else { n_count })
            .map_err(air_allocation)?,
        |bits: BitCol| bits.drop_with(alloc),
    );
    // The fixed root, optional tile, output and pointwise loop need at most
    // eight nodes, three regions and sixteen value slots plus root parameters.
    // Count every live operation, including any unused pointwise producers.
    let mut node_bound = 8usize;
    let mut region_bound = 3usize;
    let mut value_bound = 16usize;
    let mut stage_bound = 0usize;
    let mut max_slot: usize = 0;
    for (idx, node) in graph.nodes().iter().enumerate() {
        let id = ComputeNodeId(usize_to_u32_sat(idx));
        if graph.is_dead(id) {
            continue;
        }
        // The node count guard above bounds these sums even on 32-bit hosts.
        // Only the primary output can emit a structured loop nest.
        let (nodes, regions, values) = match node.op {
            ComputeOp::Input { .. } => (1, 0, 2),
            ComputeOp::Map { kind: ElemOp::NegInfMask, .. } if pointwise => (6, 0, 6),
            ComputeOp::Map { .. } if pointwise => (2, 0, 2),
            ComputeOp::Map { .. } => (3, 1, 6),
            ComputeOp::Reduce { .. } => (2, 0, 2),
            ComputeOp::FusedMapReduce { .. } => {
                stage_bound = stage_bound.strict_add(1);
                (4, 1, 7)
            }
            ComputeOp::MatMul { .. } | ComputeOp::FusedFlashAttention { .. } => {
                if idx == primary_out { (96, 6, 192) } else { (0, 0, 0) }
            }
            ComputeOp::Softmax { .. }
            | ComputeOp::Worklist { .. }
            | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. }
            | ComputeOp::FusedMapStencil { .. } => (0, 0, 0),
        };
        node_bound = node_bound.strict_add(nodes);
        region_bound = region_bound.strict_add(regions);
        value_bound = value_bound.strict_add(values);
        if !pointwise && matches!(node.op, ComputeOp::Map { .. } | ComputeOp::Reduce { .. }) {
            node.op.for_each_input(|dep| stream_inputs.set(dep.index(), true));
        }
        if let ComputeOp::Input { slot, .. } = node.op {
            let s = usize::from(slot);
            let Some(slot_ty) = input_slot_tys.get_mut(s) else {
                return Err(ComputeAirLowerError::TooManyInputs { max: MAX_INPUTS });
            };
            if slot_ty.is_some_and(|ty| ty != node.ty) {
                return Err(ComputeAirLowerError::UnsupportedNode { node: id });
            }
            *slot_ty = Some(node.ty);
            max_slot = max_slot.max(s.strict_add(1));
        }
    }

    let to_tile = |extent: u32| {
        let Ok(tile_extent) = u16::try_from(extent) else {
            return Err(ComputeAirLowerError::UnsupportedNode { node: output_id });
        };
        Ok(tile_extent)
    };
    if tile.is_none() {
        if let Some(annotation) = graph.tile(output_id) {
            let [m, n, ..] = annotation.layout.shape;
            tile = Some([to_tile(m)?, to_tile(n)?, 1]);
        }
    }
    let out_elem_ty = out_node.ty;
    let ptr_space = AddrSpace::Global;

    // Function params: (in0, ..., in_{K-1}, out_buf, state0)
    // Function returns: (result_scalar_or_u32, final_state)
    let mut param_specs =
        [(AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE); MAX_INPUTS + 2];
    // Sparse input numbering retains an unused f32 pointer for each gap in the ABI.
    for (dst, slot_ty) in param_specs.iter_mut().zip(input_slot_tys).take(max_slot) {
        *dst = (
            AirGpuTy::Ptr { elem: slot_ty.unwrap_or(ScalarTy::F32), space: ptr_space },
            Uniformity::Uniform,
            EffectMask::PURE,
        );
    }
    let out_buf_param_idx = max_slot;
    *param_specs.get_mut(out_buf_param_idx).ok_or(AIR_PORT)? = (
        AirGpuTy::Ptr { elem: out_elem_ty, space: ptr_space },
        Uniformity::Uniform,
        EffectMask::PURE,
    );
    let state_param_idx = max_slot.checked_add(1).ok_or(AIR_PORT)?;

    let mut module = LinearGuard::new(AirGpuModule::new(), |m: AirGpuModule| m.drop_with(alloc));
    let param_slice = param_specs.get(..=state_param_idx)
        .ok_or(ComputeAirLowerError::TooManyInputs { max: MAX_INPUTS })?;
    // Reserve before reading any generated ports. All create_region and
    // push_node calls below (including append_for and append_node) have at
    // most four ports or a bounded root parameter list. Their reservations
    // therefore fit without further allocation. Value slots include results
    // and loop init lists as well as formal parameters and node outputs.
    value_bound = value_bound.checked_add(param_slice.len()).ok_or(AIR_PORT)?;
    module.nodes.try_reserve_exact(node_bound).map_err(air_allocation)?;
    module.regions.try_reserve_exact(region_bound).map_err(air_allocation)?;
    module.vals.try_reserve_exact(value_bound).map_err(air_allocation)?;
    module.val_pool.try_reserve_exact(value_bound).map_err(air_allocation)?;
    module.node_pool.try_reserve_exact(node_bound).map_err(air_allocation)?;
    module.fused_stages.try_reserve_exact(stage_bound).map_err(air_allocation)?;
    module.names.try_reserve(func_name.len()).map_err(air_allocation)?;
    module.funcs.try_reserve(1).map_err(air_allocation)?;
    let root = module.create_region(RegionKind::FuncRoot, param_slice);
    let Some(&out_buf_val) = module.region_params(root).get(out_buf_param_idx) else {
        return Err(ComputeAirLowerError::TooManyInputs { max: MAX_INPUTS });
    };
    let Some(&init_cur_state) = module.region_params(root).get(state_param_idx) else {
        return Err(ComputeAirLowerError::TooManyInputs { max: MAX_INPUTS });
    };
    let mut cur_state = init_cur_state;

    let mut root_nodes =
        LinearGuard::new(CompactVec::new(), |v: CompactVec<NodeId>| v.drop_with(alloc));
    root_nodes.try_reserve_exact(node_bound).map_err(air_allocation)?;
    let mut node_vals =
        LinearGuard::new(CompactVec::new(), |v: CompactVec<ValId>| v.drop_with(alloc));
    node_vals.try_resize(n_count, ValId(u32::MAX)).map_err(air_allocation)?;
    let mut node_buf_vals =
        LinearGuard::new(CompactVec::new(), |v: CompactVec<ValId>| v.drop_with(alloc));
    node_buf_vals.try_resize(n_count, ValId(u32::MAX)).map_err(air_allocation)?;

    if pointwise {
        cur_state = build_pointwise_output(
            graph,
            primary_out,
            &mut module,
            &mut root_nodes,
            root,
            out_buf_val,
            cur_state,
        )?;
    }

    for (idx, node) in graph.nodes().iter().enumerate().take(if pointwise { 0 } else { n_count }) {
        let id = ComputeNodeId(usize_to_u32_sat(idx));
        if graph.is_dead(id) {
            continue;
        }
        let policy = node.policy;
        let elem = node.ty;
        let Ok(len) = u32::try_from(node.shape.elem_count()) else {
            return Err(ComputeAirLowerError::UnsupportedNode { node: id });
        };

        let read = |values: &[ValId], producer: ComputeNodeId| {
            values.get(producer.index()).copied()
                .filter(|value| value.0 != u32::MAX)
                .ok_or(ComputeAirLowerError::InvalidProducer { consumer: idx, producer })
        };
        match node.op {
            ComputeOp::Input { slot, .. } => {
                let Some(&ptr_val) = module.region_params(root).get(usize::from(slot)) else {
                    return Err(ComputeAirLowerError::TooManyInputs { max: MAX_INPUTS });
                };
                *node_buf_vals.as_mut_slice().get_mut(idx).ok_or(AIR_PORT)? = ptr_val;
                let entry = node_vals.as_mut_slice().get_mut(idx).ok_or(AIR_PORT)?;
                // Only materialize a `Source` stream if a stream consumer will use it; always safe
                // when the input feeds `Map`/`Reduce`. For `MatMul`-only inputs we still record `ptr_val`.
                if stream_inputs.get(idx) == Some(true) {
                    let src_n = module.push_node(
                        NodeKind::Source { buf: ptr_val, len, elem, state: cur_state },
                        EffectMask::READ_MEM,
                        Uniformity::Uniform,
                        policy,
                        &[
                            (AirGpuTy::Stream { elem, len }, Uniformity::Uniform, EffectMask::PURE),
                            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
                        ],
                    );
                    root_nodes.push(src_n);
                    let &[stream, state] = module.node_outputs(src_n) else { return Err(AIR_PORT) };
                    *entry = stream;
                    cur_state = state;
                } else {
                    *entry = ptr_val;
                }
            }

            ComputeOp::Map { inputs: [first, second], arity, kind, space } => {
                if space != (IndexSpace::Dense { len }) {
                    return Err(ComputeAirLowerError::UnsupportedNode { node: id });
                }
                let a_val = read(node_vals.as_slice(), first)?;

                let (map_input, body_r) = if arity == 2 && first != second {
                    let b_val = read(node_vals.as_slice(), second)?;
                    let zip_n = module.push_node(
                        NodeKind::Zip { lhs: a_val, rhs: b_val },
                        EffectMask::PURE,
                        Uniformity::Uniform,
                        policy,
                        &[(
                            AirGpuTy::ZippedStream { lhs: elem, rhs: elem, len },
                            Uniformity::Uniform,
                            EffectMask::PURE,
                        )],
                    );
                    root_nodes.push(zip_n);
                    let r = build_binary_elem_region(&mut module, kind, elem, policy)?;
                    (*module.node_outputs(zip_n).first().ok_or(AIR_PORT)?, r)
                } else {
                    let r = build_unary_elem_region(
                        &mut module,
                        kind,
                        lookup(first)?.ty,
                        elem,
                        policy,
                    )?;
                    (a_val, r)
                };

                let map_n = module.push_node(
                    NodeKind::Map { input: map_input, body_region: body_r },
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    policy,
                    &[(AirGpuTy::Stream { elem, len }, Uniformity::Uniform, EffectMask::PURE)],
                );
                root_nodes.push(map_n);
                *node_vals.as_mut_slice().get_mut(idx).ok_or(AIR_PORT)? =
                    *module.node_outputs(map_n).first().ok_or(AIR_PORT)?;
            }

            ComputeOp::Reduce { input, op, .. } => {
                check_scalar_reduction(graph, id, input)?;
                let in_val = read(node_vals.as_slice(), input)?;
                let init_n = push_monoid_identity(&mut module, op, elem, policy)?;
                root_nodes.push(init_n);
                let init_v = *module.node_outputs(init_n).first().ok_or(AIR_PORT)?;

                let red_n = module.push_node(
                    NodeKind::Reduce { input: in_val, op, init: init_v },
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    policy,
                    &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
                );
                root_nodes.push(red_n);
                *node_vals.as_mut_slice().get_mut(idx).ok_or(AIR_PORT)? =
                    *module.node_outputs(red_n).first().ok_or(AIR_PORT)?;
            }

            ComputeOp::FusedMapReduce { input, map_op, reduce_op, .. } => {
                check_scalar_reduction(graph, id, input)?;
                let src_buf = read(node_buf_vals.as_slice(), input)?;
                let source = lookup(input)?;
                let Ok(in_len) = u32::try_from(source.shape.elem_count()) else {
                    return Err(ComputeAirLowerError::UnsupportedNode { node: id });
                };
                let init_n = push_monoid_identity(&mut module, reduce_op, elem, policy)?;
                root_nodes.push(init_n);
                let init_v = *module.node_outputs(init_n).first().ok_or(AIR_PORT)?;

                let map_r = build_unary_elem_region(
                    &mut module,
                    map_op,
                    source.ty,
                    elem,
                    policy,
                )?;
                let stages = module.push_fused_stages(&[FusedStage::Map { region: map_r }]);
                let fused_n = module.push_node(
                    NodeKind::FusedPipeline {
                        source_buf: src_buf,
                        rhs_buf: None,
                        len: in_len,
                        elem,
                        state: cur_state,
                        stages,
                        sink: FusedSink::Reduce { op: reduce_op, init: init_v },
                    },
                    EffectMask::READ_MEM,
                    Uniformity::Uniform,
                    policy,
                    &[
                        (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
                        (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
                    ],
                );
                root_nodes.push(fused_n);
                let &[value, state] = module.node_outputs(fused_n) else { return Err(AIR_PORT) };
                *node_vals.as_mut_slice().get_mut(idx).ok_or(AIR_PORT)? = value;
                cur_state = state;
            }

            ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
                let left = lookup(lhs)?;
                let right = lookup(rhs)?;
                if idx != primary_out
                    || elem != ScalarTy::F32
                    || policy.accum != ScalarTy::F32
                    || left.ty != elem
                    || right.ty != elem
                    || left.shape.elem_count() > u64::from(u32::MAX)
                    || right.shape.elem_count() > u64::from(u32::MAX)
                {
                    return Err(ComputeAirLowerError::UnsupportedNode { node: id });
                }
                let lhs_buf = read(node_buf_vals.as_slice(), lhs)?;
                let rhs_buf = read(node_buf_vals.as_slice(), rhs)?;
                let (mm_state, zero_val) = build_structured_matmul(
                    &mut module,
                    &mut root_nodes,
                    lhs_buf,
                    rhs_buf,
                    out_buf_val,
                    cur_state,
                    m,
                    n,
                    k,
                    transpose_rhs,
                    elem,
                    policy,
                )?;
                cur_state = mm_state;
                *node_vals.as_mut_slice().get_mut(idx).ok_or(AIR_PORT)? = zero_val;
            }
            ComputeOp::FusedFlashAttention {
                q,
                k,
                v,
                seq_len,
                head_dim,
                tile_k,
                causal,
                scale_bits,
            } => {
                if idx != primary_out
                    || elem != ScalarTy::F32
                    || policy.accum != ScalarTy::F32
                    || seq_len == 0
                    || head_dim == 0
                    || !f32::from_bits(scale_bits).is_finite()
                    || lookup(q)?.ty != ScalarTy::F32
                    || lookup(k)?.ty != ScalarTy::F32
                    || lookup(v)?.ty != ScalarTy::F32
                {
                    return Err(ComputeAirLowerError::UnsupportedNode { node: id });
                }
                let buffer = |producer| read(node_buf_vals.as_slice(), producer);
                if tile.is_none() {
                    tile = Some([to_tile(seq_len)?, to_tile(head_dim)?, to_tile(tile_k)?]);
                }
                cur_state = build_online_attention(
                    &mut module,
                    &mut root_nodes,
                    policy,
                    [buffer(q)?, buffer(k)?, buffer(v)?, out_buf_val],
                    seq_len,
                    head_dim,
                    causal,
                    scale_bits,
                    cur_state,
                )?;
            }
            ComputeOp::Softmax { .. }
            | ComputeOp::Worklist { .. }
            | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. }
            | ComputeOp::FusedMapStencil { .. } => {
                return Err(ComputeAirLowerError::UnsupportedNode { node: id });
            }
        }
    }

    // Also write scalar reductions to the first output element.
    let final_res =
        if matches!(out_node.op, ComputeOp::Reduce { .. } | ComputeOp::FusedMapReduce { .. }) {
            let primary_val = *node_vals.as_slice().get(primary_out).ok_or(AIR_PORT)?;
            let zero_idx = module.push_node(
                NodeKind::ConstU32(0),
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
            );
            root_nodes.push(zero_idx);
            let idx0 = *module.node_outputs(zero_idx).first().ok_or(AIR_PORT)?;
            let store_n = module.push_node(
                NodeKind::Store { buf: out_buf_val, idx: idx0, val: primary_val, state: cur_state },
                EffectMask::WRITE_MEM,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
            );
            root_nodes.push(store_n);
            cur_state = *module.node_outputs(store_n).first().ok_or(AIR_PORT)?;
            primary_val
        } else if pointwise
            || matches!(
                out_node.op,
                ComputeOp::MatMul { .. } | ComputeOp::FusedFlashAttention { .. }
            )
        {
            let zero_u = module.push_node(
                NodeKind::ConstU32(0),
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
            );
            root_nodes.push(zero_u);
            *module.node_outputs(zero_u).first().ok_or(AIR_PORT)?
        } else {
            return Err(ComputeAirLowerError::UnsupportedNode { node: output_id });
        };

    if let Some([m, n, k]) = tile {
        let tile_body = module.create_region(RegionKind::TileBody, &[]);
        module.seal_region(tile_body, root_nodes.as_slice(), &[final_res, cur_state]);
        let input = *module.region_params(root).first().ok_or(AIR_PORT)?;
        let tile = module.push_node(
            NodeKind::Tile {
                input,
                tile_m: m.max(1),
                tile_n: n.max(1),
                tile_k: k.max(1),
                body_region: tile_body,
                cute_tile: graph.tile(output_id),
            },
            EffectMask::READ_MEM | EffectMask::WRITE_MEM,
            Uniformity::Uniform,
            out_node.policy,
            &[],
        );
        module.seal_region(root, &[tile], &[]);
    } else {
        module.seal_region(root, root_nodes.as_slice(), &[final_res, cur_state]);
    }
    module.push_func(func_name, root, is_gpu_kernel, [1, 1, 1]);
    Ok(LinearGuard::dismiss(module))
}

fn check_scalar_reduction(
    graph: &ComputeGraph,
    node: ComputeNodeId,
    input: ComputeNodeId,
) -> Result<(), ComputeAirLowerError> {
    let output = graph.nodes().get(node.index()).ok_or(ComputeAirLowerError::UnsupportedNode { node })?;
    let source = graph.nodes().get(input.index())
        .ok_or(ComputeAirLowerError::UnsupportedNode { node: input })?;
    if output.shape.elem_count() != 1 || source.ty != output.ty {
        return Err(ComputeAirLowerError::UnsupportedNode { node });
    }
    Ok(())
}

fn append_node<const N: usize>(
    module: &mut AirGpuModule,
    nodes: &mut CompactVec<NodeId>,
    kind: NodeKind,
    policy: NumericPolicy,
    effects: EffectMask,
    types: [AirGpuTy; N],
) -> Result<[ValId; N], ComputeAirLowerError> using alloc: Alloc<'_> {
    let outputs = types.map(|ty| {
        let value_effects = if ty.is_state() { effects } else { EffectMask::PURE };
        (ty, Uniformity::Uniform, value_effects)
    });
    let node = module.push_node(kind, effects, Uniformity::Uniform, policy, &outputs);
    nodes.try_push(node).map_err(|refused| air_allocation(refused.why))?;
    let Ok(outputs) = module.node_outputs(node).try_into() else { return Err(AIR_PORT) };
    Ok(outputs)
}

fn append_for<const N: usize>(
    module: &mut AirGpuModule,
    nodes: &mut CompactVec<NodeId>,
    policy: NumericPolicy,
    range: [ValId; 3],
    inits: [ValId; N],
    types: [AirGpuTy; N],
    effects: EffectMask,
    build_body: impl FnOnce(
        &mut AirGpuModule,
        &mut CompactVec<NodeId>,
        ValId,
        [ValId; N],
    ) -> Result<[ValId; N], ComputeAirLowerError>,
) -> Result<[ValId; N], ComputeAirLowerError> using alloc: Alloc<'_> {
    let mut params = LinearGuard::new(CompactVec::new(), |v: CompactVec<_>| v.drop_with(alloc));
    params.try_reserve_exact(N.checked_add(1).ok_or(AIR_CAPACITY)?)
        .map_err(air_allocation)?;
    params.push((AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE));
    for ty in types {
        params.push((ty, Uniformity::Uniform, EffectMask::PURE));
    }
    let body_region = module.create_region(RegionKind::ForBody, params.as_slice());
    let (&iv, tail) = module.region_params(body_region).split_first().ok_or(AIR_PORT)?;
    let Ok(args) = tail.try_into() else { return Err(AIR_PORT) };
    let mut body_nodes =
        LinearGuard::new(CompactVec::new(), |v: CompactVec<_>| v.drop_with(alloc));
    let results = build_body(module, &mut body_nodes, iv, args)?;
    module.seal_region(body_region, body_nodes.as_slice(), &results);

    let [start, end, step] = range;
    let init_vals = module.push_val_list(&inits);
    append_node(
        module,
        nodes,
        NodeKind::For { start, end, step, init_vals, body_region, unroll_hint: 0 },
        policy,
        effects,
        types,
    )
}

fn build_pointwise_output(
    graph: &ComputeGraph,
    output: usize,
    module: &mut AirGpuModule,
    root_nodes: &mut CompactVec<NodeId>,
    root: RegionId,
    out_buf: ValId,
    state: ValId,
) -> Result<ValId, ComputeAirLowerError> using alloc: Alloc<'_> {
    let nodes = graph.nodes();
    let unsupported =
        |idx| ComputeAirLowerError::UnsupportedNode { node: ComputeNodeId(usize_to_u32_sat(idx)) };
    let target = nodes.get(output).ok_or(unsupported(output))?;
    let policy = target.policy;
    let Ok(len) = u32::try_from(target.shape.elem_count()) else { return Err(unsupported(output)) };
    let mut reachable =
        LinearGuard::new(CompactVec::new(), |v: CompactVec<bool>| v.drop_with(alloc));
    reachable.try_resize(nodes.len(), false).map_err(air_allocation)?;
    *reachable.as_mut_slice().get_mut(output).ok_or(unsupported(output))? = true;
    for (idx, node) in nodes.iter().enumerate().rev() {
        if !*reachable.as_slice().get(idx).ok_or(unsupported(idx))? {
            continue;
        }
        match node.op {
            ComputeOp::Input { .. } => {}
            ComputeOp::Map { inputs: [first, second], kind, space, arity }
                if space == (IndexSpace::Dense { len }) => {
                let input_elem = nodes.get(first.index()).ok_or(unsupported(idx))?.ty;
                *reachable.as_mut_slice().get_mut(first.index()).ok_or(unsupported(idx))? = true;
                if arity == 2 {
                    *reachable.as_mut_slice().get_mut(second.index()).ok_or(unsupported(idx))? = true;
                }
                let valid = match kind {
                    ElemOp::Cast => true,
                    ElemOp::Scale(_) | ElemOp::NegInfMask => {
                        input_elem == ScalarTy::F32 && node.ty == ScalarTy::F32
                    }
                    ElemOp::Exp => input_elem.is_float() && node.ty == input_elem,
                    ElemOp::Add | ElemOp::Sub | ElemOp::Mul => {
                        node.ty == input_elem && node.ty == nodes.get(second.index()).ok_or(unsupported(idx))?.ty
                    }
                };
                if !valid {
                    return Err(unsupported(idx));
                }
            }
            ComputeOp::Map { .. }
            | ComputeOp::MatMul { .. }
            | ComputeOp::Softmax { .. }
            | ComputeOp::Reduce { .. }
            | ComputeOp::FusedFlashAttention { .. }
            | ComputeOp::FusedMapReduce { .. }
            | ComputeOp::Worklist { .. }
            | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. }
            | ComputeOp::FusedMapStencil { .. } => return Err(unsupported(idx)),
        }
    }
    if len == 0 {
        return Ok(state);
    }

    let mut constant = |n| {
        let [value] = append_node(
            module,
            root_nodes,
            NodeKind::ConstU32(n),
            policy,
            EffectMask::PURE,
            [AirGpuTy::U32],
        )?;
        Ok::<_, ComputeAirLowerError>(value)
    };
    let range = [constant(0)?, constant(len)?, constant(1)?];
    let params = module.region_params(root);
    let mut pointers = [ValId(u32::MAX); MAX_INPUTS];
    let [input_params @ .., _, _] = params else { return Err(unsupported(output)) };
    let slots = pointers.get_mut(..input_params.len()).ok_or(unsupported(output))?;
    for (slot, &param) in slots.iter_mut().zip(input_params) {
        *slot = param;
    }
    let mut values = LinearGuard::new(CompactVec::new(), |v: CompactVec<ValId>| v.drop_with(alloc));
    values.try_resize(nodes.len(), ValId(u32::MAX)).map_err(air_allocation)?;
    let [state] = append_for(
        module,
        root_nodes,
        policy,
        range,
        [state],
        [AirGpuTy::State],
        EffectMask::READ_MEM | EffectMask::WRITE_MEM,
        |module, body, index, [mut state]| {
            for (idx, node) in nodes.iter().enumerate() {
                if !*reachable.as_slice().get(idx).ok_or(unsupported(idx))? {
                    continue;
                }
                let ty = AirGpuTy::Scalar(node.ty);
                let value = match node.op {
                    ComputeOp::Input { slot, .. } => {
                        let [value, next_state] = append_node(
                            module,
                            body,
                            NodeKind::Load {
                                buf: *slots.get(usize::from(slot)).ok_or(unsupported(idx))?,
                                idx: index,
                                state,
                            },
                            node.policy,
                            EffectMask::READ_MEM,
                            [ty, AirGpuTy::State],
                        )?;
                        state = next_state;
                        value
                    }
                    ComputeOp::Map { inputs: [first, second], kind, .. } => {
                        let lhs = *values.as_slice().get(first.index()).ok_or(unsupported(idx))?;
                        let mut push = |kind, ty| {
                            let [value] = append_node(
                                module,
                                body,
                                kind,
                                node.policy,
                                EffectMask::PURE,
                                [ty],
                            )?;
                            Ok::<_, ComputeAirLowerError>(value)
                        };
                        // Verification guarantees the second operand only for binary maps.
                        let binary = |op| {
                            let rhs = *values.as_slice().get(second.index()).ok_or(unsupported(idx))?;
                            Ok::<_, ComputeAirLowerError>(NodeKind::Binary { op, lhs, rhs })
                        };
                        let kind = match kind {
                            ElemOp::Add => binary(BinaryOp::Add)?,
                            ElemOp::Sub => binary(BinaryOp::Sub)?,
                            ElemOp::Mul => binary(BinaryOp::Mul)?,
                            ElemOp::Scale(bits) => {
                                let rhs = push(NodeKind::ConstF32(bits), AirGpuTy::F32)?;
                                NodeKind::Binary { op: BinaryOp::Mul, lhs, rhs }
                            }
                            ElemOp::Exp => NodeKind::Unary { op: UnaryOp::Exp, arg: lhs },
                            ElemOp::Cast => {
                                NodeKind::Unary { op: UnaryOp::Cast(node.ty), arg: lhs }
                            }
                            ElemOp::NegInfMask => {
                                let [_, width, ..] = node.shape.dims;
                                let width = push(NodeKind::ConstU32(width), AirGpuTy::U32)?;
                                let row = push(
                                    NodeKind::Binary { op: BinaryOp::Div, lhs: index, rhs: width },
                                    AirGpuTy::U32,
                                )?;
                                let col = push(
                                    NodeKind::Binary { op: BinaryOp::Rem, lhs: index, rhs: width },
                                    AirGpuTy::U32,
                                )?;
                                let cond = push(
                                    NodeKind::Binary { op: BinaryOp::Gt, lhs: col, rhs: row },
                                    AirGpuTy::BOOL,
                                )?;
                                let masked = push(
                                    NodeKind::ConstF32(f32::NEG_INFINITY.to_bits()),
                                    AirGpuTy::F32,
                                )?;
                                NodeKind::Select { cond, if_true: masked, if_false: lhs }
                            }
                        };
                        push(kind, ty)?
                    }
                    ComputeOp::MatMul { .. }
                    | ComputeOp::Softmax { .. }
                    | ComputeOp::Reduce { .. }
                    | ComputeOp::FusedFlashAttention { .. }
                    | ComputeOp::FusedMapReduce { .. }
                    | ComputeOp::Worklist { .. }
                    | ComputeOp::Fft2d { .. }
                    | ComputeOp::Stencil2d { .. }
                    | ComputeOp::FusedMapStencil { .. } => return Err(unsupported(idx)),
                };
                *values.as_mut_slice().get_mut(idx).ok_or(unsupported(idx))? = value;
            }
            append_node(
                module,
                body,
                NodeKind::Store {
                    buf: out_buf,
                    idx: index,
                    val: *values.as_slice().get(output).ok_or(unsupported(output))?,
                    state,
                },
                policy,
                EffectMask::WRITE_MEM,
                [AirGpuTy::State],
            )
        },
    )?;
    Ok(state)
}

/// Online softmax streams each key/value row once per query. The output row carries the
/// unnormalized numerator until the final division, so no score matrix is materialized.
fn build_online_attention(
    module: &mut AirGpuModule,
    root_nodes: &mut CompactVec<NodeId>,
    policy: NumericPolicy,
    [q_buf, k_buf, v_buf, out_buf]: [ValId; 4],
    seq_len: u32,
    head_dim: u32,
    causal: bool,
    scale_bits: u32,
    state: ValId,
) -> Result<ValId, ComputeAirLowerError> using alloc: Alloc<'_> {
    const READ: EffectMask = EffectMask::READ_MEM;
    const WRITE: EffectMask = EffectMask::WRITE_MEM;
    const READ_WRITE: EffectMask = READ.union(WRITE);

    let scalar = |module: &mut AirGpuModule,
                  nodes: &mut CompactVec<NodeId>,
                  kind: NodeKind,
                  ty: AirGpuTy|
     -> Result<ValId, ComputeAirLowerError> {
        let [value] = append_node(module, nodes, kind, policy, EffectMask::PURE, [ty])?;
        Ok(value)
    };
    let binary = |module: &mut AirGpuModule,
                  nodes: &mut CompactVec<NodeId>,
                  op: BinaryOp,
                  lhs: ValId,
                  rhs: ValId,
                  ty: AirGpuTy|
     -> Result<ValId, ComputeAirLowerError> {
        scalar(module, nodes, NodeKind::Binary { op, lhs, rhs }, ty)
    };
    let load = |module: &mut AirGpuModule,
                nodes: &mut CompactVec<NodeId>,
                buf: ValId,
                idx: ValId,
                state: ValId|
     -> Result<[ValId; 2], ComputeAirLowerError> {
        append_node(
            module,
            nodes,
            NodeKind::Load { buf, idx, state },
            policy,
            READ,
            [AirGpuTy::F32, AirGpuTy::State],
        )
    };
    let store = |module: &mut AirGpuModule,
                 nodes: &mut CompactVec<NodeId>,
                 idx: ValId,
                 val: ValId,
                 state: ValId|
     -> Result<[ValId; 1], ComputeAirLowerError> {
        append_node(
            module,
            nodes,
            NodeKind::Store { buf: out_buf, idx, val, state },
            policy,
            WRITE,
            [AirGpuTy::State],
        )
    };

    let zero = scalar(module, root_nodes, NodeKind::ConstU32(0), AirGpuTy::U32)?;
    let one = scalar(module, root_nodes, NodeKind::ConstU32(1), AirGpuTy::U32)?;
    let rows = scalar(module, root_nodes, NodeKind::ConstU32(seq_len), AirGpuTy::U32)?;
    let width = scalar(module, root_nodes, NodeKind::ConstU32(head_dim), AirGpuTy::U32)?;
    let zero_f = scalar(module, root_nodes, NodeKind::ConstF32(0.0_f32.to_bits()), AirGpuTy::F32)?;
    let neg_inf =
        scalar(module, root_nodes, NodeKind::ConstF32(f32::NEG_INFINITY.to_bits()), AirGpuTy::F32)?;
    let scale = scalar(module, root_nodes, NodeKind::ConstF32(scale_bits), AirGpuTy::F32)?;
    let cols = [zero, width, one];

    let [state] = append_for(
        module,
        root_nodes,
        policy,
        [zero, rows, one],
        [state],
        [AirGpuTy::State],
        READ_WRITE,
        |module, row_nodes, row, [state]| {
            let query = binary(module, row_nodes, BinaryOp::Mul, row, width, AirGpuTy::U32)?;
            let [state] = append_for(
                module,
                row_nodes,
                policy,
                cols,
                [state],
                [AirGpuTy::State],
                WRITE,
                |module, nodes, col, [state]| {
                    let idx = binary(module, nodes, BinaryOp::Add, query, col, AirGpuTy::U32)?;
                    store(module, nodes, idx, zero_f, state)
                },
            )?;
            let key_end = if causal {
                binary(module, row_nodes, BinaryOp::Add, row, one, AirGpuTy::U32)?
            } else {
                rows
            };
            let [_, sum, state] = append_for(
                module,
                row_nodes,
                policy,
                [zero, key_end, one],
                [neg_inf, zero_f, state],
                [AirGpuTy::F32, AirGpuTy::F32, AirGpuTy::State],
                READ_WRITE,
                |module, key_nodes, key, [max, sum, state]| {
                    let key_row =
                        binary(module, key_nodes, BinaryOp::Mul, key, width, AirGpuTy::U32)?;
                    let [dot, state] = append_for(
                        module,
                        key_nodes,
                        policy,
                        cols,
                        [zero_f, state],
                        [AirGpuTy::F32, AirGpuTy::State],
                        READ,
                        |module, nodes, col, [dot, state]| {
                            let qi =
                                binary(module, nodes, BinaryOp::Add, query, col, AirGpuTy::U32)?;
                            let ki =
                                binary(module, nodes, BinaryOp::Add, key_row, col, AirGpuTy::U32)?;
                            let [q, state] = load(module, nodes, q_buf, qi, state)?;
                            let [k, state] = load(module, nodes, k_buf, ki, state)?;
                            let prod = binary(module, nodes, BinaryOp::Mul, q, k, AirGpuTy::F32)?;
                            let dot = binary(module, nodes, BinaryOp::Add, dot, prod, AirGpuTy::F32)?;
                            Ok([dot, state])
                        },
                    )?;
                    let logit =
                        binary(module, key_nodes, BinaryOp::Mul, dot, scale, AirGpuTy::F32)?;
                    let next_max =
                        binary(module, key_nodes, BinaryOp::Max, max, logit, AirGpuTy::F32)?;
                    let delta =
                        binary(module, key_nodes, BinaryOp::Sub, max, next_max, AirGpuTy::F32)?;
                    let alpha = scalar(
                        module,
                        key_nodes,
                        NodeKind::Unary { op: UnaryOp::Exp, arg: delta },
                        AirGpuTy::F32,
                    )?;
                    let delta =
                        binary(module, key_nodes, BinaryOp::Sub, logit, next_max, AirGpuTy::F32)?;
                    let beta = scalar(
                        module,
                        key_nodes,
                        NodeKind::Unary { op: UnaryOp::Exp, arg: delta },
                        AirGpuTy::F32,
                    )?;
                    let rescaled_sum =
                        binary(module, key_nodes, BinaryOp::Mul, sum, alpha, AirGpuTy::F32)?;
                    let next_sum = binary(
                        module,
                        key_nodes,
                        BinaryOp::Add,
                        rescaled_sum,
                        beta,
                        AirGpuTy::F32,
                    )?;
                    let [state] = append_for(
                        module,
                        key_nodes,
                        policy,
                        cols,
                        [state],
                        [AirGpuTy::State],
                        READ_WRITE,
                        |module, nodes, col, [state]| {
                            let oi =
                                binary(module, nodes, BinaryOp::Add, query, col, AirGpuTy::U32)?;
                            let vi =
                                binary(module, nodes, BinaryOp::Add, key_row, col, AirGpuTy::U32)?;
                            let [prev, state] = load(module, nodes, out_buf, oi, state)?;
                            let [v, state] = load(module, nodes, v_buf, vi, state)?;
                            let old =
                                binary(module, nodes, BinaryOp::Mul, prev, alpha, AirGpuTy::F32)?;
                            let new = binary(module, nodes, BinaryOp::Mul, v, beta, AirGpuTy::F32)?;
                            let next =
                                binary(module, nodes, BinaryOp::Add, old, new, AirGpuTy::F32)?;
                            store(module, nodes, oi, next, state)
                        },
                    )?;
                    Ok([next_max, next_sum, state])
                },
            )?;
            append_for(
                module,
                row_nodes,
                policy,
                cols,
                [state],
                [AirGpuTy::State],
                READ_WRITE,
                |module, nodes, col, [state]| {
                    let idx = binary(module, nodes, BinaryOp::Add, query, col, AirGpuTy::U32)?;
                    let [numerator, state] = load(module, nodes, out_buf, idx, state)?;
                    let result =
                        binary(module, nodes, BinaryOp::Div, numerator, sum, AirGpuTy::F32)?;
                    store(module, nodes, idx, result, state)
                },
            )
        },
    )?;
    Ok(state)
}

fn push_monoid_identity(
    module: &mut AirGpuModule,
    op: MonoidOp,
    elem: ScalarTy,
    policy: NumericPolicy,
) -> Result<NodeId, ComputeAirLowerError> using alloc: Alloc<'_> {
    let kind = match elem {
        ScalarTy::F32 => NodeKind::ConstF32(op.identity_f32().to_bits()),
        ScalarTy::I32 => {
            let v = match op {
                MonoidOp::Add => 0i32,
                MonoidOp::Mul => 1,
                MonoidOp::Min => i32::MAX,
                MonoidOp::Max => i32::MIN,
            };
            NodeKind::ConstI32(v)
        }
        ScalarTy::U32 => {
            let v = match op {
                MonoidOp::Add => 0u32,
                MonoidOp::Mul => 1,
                MonoidOp::Min => u32::MAX,
                MonoidOp::Max => 0,
            };
            NodeKind::ConstU32(v)
        }
        ScalarTy::I64 => NodeKind::ConstI64(match op {
            MonoidOp::Add => 0,
            MonoidOp::Mul => 1,
            MonoidOp::Min => i64::MAX,
            MonoidOp::Max => i64::MIN,
        }),
        ScalarTy::Bool => NodeKind::ConstBool(matches!(op, MonoidOp::Mul | MonoidOp::Min)),
        ScalarTy::I8 | ScalarTy::I16 | ScalarTy::U8 | ScalarTy::U16 | ScalarTy::U64
        | ScalarTy::Fp8 | ScalarTy::F16 | ScalarTy::Bf16 | ScalarTy::F64 => {
            return Err(ComputeAirLowerError::UnsupportedScalar { ty: elem });
        }
    };
    let ty = AirGpuTy::Scalar(elem);
    Ok(module.push_node(
        kind,
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(ty, Uniformity::Uniform, EffectMask::PURE)],
    ))
}

fn build_unary_elem_region(
    module: &mut AirGpuModule,
    op: ElemOp,
    input_elem: ScalarTy,
    elem: ScalarTy,
    policy: NumericPolicy,
) -> Result<RegionId, ComputeAirLowerError> using alloc: Alloc<'_> {
    let r = module.create_region(
        RegionKind::Combinator,
        &[(AirGpuTy::Scalar(input_elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    let x = *module.region_params(r).first().ok_or(AIR_PORT)?;

    match op {
        ElemOp::Scale(bits) => {
            let c = module.push_node(
                NodeKind::ConstF32(bits),
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let cv = *module.node_outputs(c).first().ok_or(AIR_PORT)?;
            let m = module.push_node(
                NodeKind::Binary { op: BinaryOp::Mul, lhs: x, rhs: cv },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = *module.node_outputs(m).first().ok_or(AIR_PORT)?;
            module.seal_region(r, &[c, m], &[res]);
        }
        ElemOp::Exp => {
            let e = module.push_node(
                NodeKind::Unary { op: UnaryOp::Exp, arg: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = *module.node_outputs(e).first().ok_or(AIR_PORT)?;
            module.seal_region(r, &[e], &[res]);
        }
        ElemOp::Add => {
            let n = module.push_node(
                NodeKind::Binary { op: BinaryOp::Add, lhs: x, rhs: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = *module.node_outputs(n).first().ok_or(AIR_PORT)?;
            module.seal_region(r, &[n], &[res]);
        }
        ElemOp::Mul => {
            let n = module.push_node(
                NodeKind::Binary { op: BinaryOp::Mul, lhs: x, rhs: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = *module.node_outputs(n).first().ok_or(AIR_PORT)?;
            module.seal_region(r, &[n], &[res]);
        }
        ElemOp::Sub => {
            let n = module.push_node(
                NodeKind::Binary { op: BinaryOp::Sub, lhs: x, rhs: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = *module.node_outputs(n).first().ok_or(AIR_PORT)?;
            module.seal_region(r, &[n], &[res]);
        }
        ElemOp::NegInfMask => return Err(ComputeAirLowerError::UnsupportedMap { op }),
        ElemOp::Cast => {
            let n = module.push_node(
                NodeKind::Unary { op: UnaryOp::Cast(elem), arg: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = *module.node_outputs(n).first().ok_or(AIR_PORT)?;
            module.seal_region(r, &[n], &[res]);
        }
    }
    Ok(r)
}

fn build_binary_elem_region(
    module: &mut AirGpuModule,
    op: ElemOp,
    elem: ScalarTy,
    policy: NumericPolicy,
) -> Result<RegionId, ComputeAirLowerError> using alloc: Alloc<'_> {
    let r = module.create_region(
        RegionKind::Combinator,
        &[
            (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let a = *module.region_params(r).first().ok_or(AIR_PORT)?;
    let b = *module.region_params(r).get(1).ok_or(AIR_PORT)?;
    let bin_op = match op {
        ElemOp::Add => BinaryOp::Add,
        ElemOp::Scale(_) | ElemOp::Exp | ElemOp::NegInfMask | ElemOp::Cast => {
            return Err(ComputeAirLowerError::UnsupportedMap { op });
        }
        ElemOp::Sub => BinaryOp::Sub,
        ElemOp::Mul => BinaryOp::Mul,
    };
    let n = module.push_node(
        NodeKind::Binary { op: bin_op, lhs: a, rhs: b },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    let res = *module.node_outputs(n).first().ok_or(AIR_PORT)?;
    module.seal_region(r, &[n], &[res]);
    Ok(r)
}

fn build_structured_matmul(
    module: &mut AirGpuModule,
    root_nodes: &mut CompactVec<NodeId>,
    lhs_buf: ValId,
    rhs_buf: ValId,
    out_buf: ValId,
    init_state: ValId,
    m: u32,
    n: u32,
    k: u32,
    transpose_rhs: bool,
    elem: ScalarTy,
    policy: NumericPolicy,
) -> Result<(ValId, ValId), ComputeAirLowerError> using alloc: Alloc<'_> {
    let c0 = module.push_node(
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c1 = module.push_node(
        NodeKind::ConstU32(1),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let cm = module.push_node(
        NodeKind::ConstU32(m),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let cn = module.push_node(
        NodeKind::ConstU32(n),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let ck = module.push_node(
        NodeKind::ConstU32(k),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let fzero = module.push_node(
        NodeKind::ConstF32(0.0_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    for &nid in &[c0, c1, cm, cn, ck, fzero] {
        root_nodes.push(nid);
    }
    let v0 = *module.node_outputs(c0).first().ok_or(AIR_PORT)?;
    let v1 = *module.node_outputs(c1).first().ok_or(AIR_PORT)?;
    let vm = *module.node_outputs(cm).first().ok_or(AIR_PORT)?;
    let vn = *module.node_outputs(cn).first().ok_or(AIR_PORT)?;
    let vk = *module.node_outputs(ck).first().ok_or(AIR_PORT)?;
    let vfz = *module.node_outputs(fzero).first().ok_or(AIR_PORT)?;

    // Outer loop i in 0..m
    let i_region = module.create_region(
        RegionKind::ForBody,
        &[
            (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let i_iv = *module.region_params(i_region).first().ok_or(AIR_PORT)?;
    let i_state = *module.region_params(i_region).get(1).ok_or(AIR_PORT)?;

    // Middle loop j in 0..n
    let j_region = module.create_region(
        RegionKind::ForBody,
        &[
            (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let j_iv = *module.region_params(j_region).first().ok_or(AIR_PORT)?;
    let j_state = *module.region_params(j_region).get(1).ok_or(AIR_PORT)?;

    // Inner dot loop kk in 0..k carrying (acc, state)
    let k_region = module.create_region(
        RegionKind::ForBody,
        &[
            (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let k_iv = *module.region_params(k_region).first().ok_or(AIR_PORT)?;
    let k_acc = *module.region_params(k_region).get(1).ok_or(AIR_PORT)?;
    let k_state = *module.region_params(k_region).get(2).ok_or(AIR_PORT)?;

    let a_row = module.push_node(
        NodeKind::Binary { op: BinaryOp::Mul, lhs: i_iv, rhs: vk },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let a_idx = module.push_node(
        NodeKind::Binary { op: BinaryOp::Add, lhs: *module.node_outputs(a_row).first().ok_or(AIR_PORT)?, rhs: k_iv },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let (b_row, b_idx) = if transpose_rhs {
        let br = module.push_node(
            NodeKind::Binary { op: BinaryOp::Mul, lhs: j_iv, rhs: vk },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let bi = module.push_node(
            NodeKind::Binary { op: BinaryOp::Add, lhs: *module.node_outputs(br).first().ok_or(AIR_PORT)?, rhs: k_iv },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        (br, bi)
    } else {
        let br = module.push_node(
            NodeKind::Binary { op: BinaryOp::Mul, lhs: k_iv, rhs: vn },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let bi = module.push_node(
            NodeKind::Binary { op: BinaryOp::Add, lhs: *module.node_outputs(br).first().ok_or(AIR_PORT)?, rhs: j_iv },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        (br, bi)
    };
    let la = module.push_node(
        NodeKind::Load { buf: lhs_buf, idx: *module.node_outputs(a_idx).first().ok_or(AIR_PORT)?, state: k_state },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        policy,
        &[
            (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let lb = module.push_node(
        NodeKind::Load {
            buf: rhs_buf,
            idx: *module.node_outputs(b_idx).first().ok_or(AIR_PORT)?,
            state: *module.node_outputs(la).get(1).ok_or(AIR_PORT)?,
        },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        policy,
        &[
            (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let prod = module.push_node(
        NodeKind::Binary {
            op: BinaryOp::Mul,
            lhs: *module.node_outputs(la).first().ok_or(AIR_PORT)?,
            rhs: *module.node_outputs(lb).first().ok_or(AIR_PORT)?,
        },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    let next_acc = module.push_node(
        NodeKind::Binary { op: BinaryOp::Add, lhs: k_acc, rhs: *module.node_outputs(prod).first().ok_or(AIR_PORT)? },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    module.seal_region(
        k_region,
        &[a_row, a_idx, b_row, b_idx, la, lb, prod, next_acc],
        &[*module.node_outputs(next_acc).first().ok_or(AIR_PORT)?, *module.node_outputs(lb).get(1).ok_or(AIR_PORT)?],
    );

    let k_inits = module.push_val_list(&[vfz, j_state]);
    let k_for = module.push_node(
        NodeKind::For {
            start: v0,
            end: vk,
            step: v1,
            init_vals: k_inits,
            body_region: k_region,
            unroll_hint: 0,
        },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        policy,
        &[
            (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let c_row = module.push_node(
        NodeKind::Binary { op: BinaryOp::Mul, lhs: i_iv, rhs: vn },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c_idx = module.push_node(
        NodeKind::Binary { op: BinaryOp::Add, lhs: *module.node_outputs(c_row).first().ok_or(AIR_PORT)?, rhs: j_iv },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let store_c = module.push_node(
        NodeKind::Store {
            buf: out_buf,
            idx: *module.node_outputs(c_idx).first().ok_or(AIR_PORT)?,
            val: *module.node_outputs(k_for).first().ok_or(AIR_PORT)?,
            state: *module.node_outputs(k_for).get(1).ok_or(AIR_PORT)?,
        },
        EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
    );
    module.seal_region(
        j_region,
        &[k_for, c_row, c_idx, store_c],
        &[*module.node_outputs(store_c).first().ok_or(AIR_PORT)?],
    );

    let j_inits = module.push_val_list(&[i_state]);
    let j_for = module.push_node(
        NodeKind::For {
            start: v0,
            end: vn,
            step: v1,
            init_vals: j_inits,
            body_region: j_region,
            unroll_hint: 0,
        },
        EffectMask::READ_MEM | EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM | EffectMask::WRITE_MEM)],
    );
    module.seal_region(i_region, &[j_for], &[*module.node_outputs(j_for).first().ok_or(AIR_PORT)?]);

    let i_inits = module.push_val_list(&[init_state]);
    let i_for = module.push_node(
        NodeKind::For {
            start: v0,
            end: vm,
            step: v1,
            init_vals: i_inits,
            body_region: i_region,
            unroll_hint: 0,
        },
        EffectMask::READ_MEM | EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM | EffectMask::WRITE_MEM)],
    );
    root_nodes.push(i_for);
    Ok((*module.node_outputs(i_for).first().ok_or(AIR_PORT)?, v0))
}

/// Returns the producer node in `nodes_before` defining `val`, guaranteeing same-region scope and
/// strict topological order (acyclic by construction for Cypress [`EventArray`] verification).
#[inline]
fn same_region_producer(
    module: &AirGpuModule,
    nodes_before: &BitCol,
    val: ValId,
) -> Option<NodeId> {
    let ValDef::NodeOutput { node: prod_nid, .. } = *module.val_defs().get(val.index())? else {
        return None;
    };
    (nodes_before.get(prod_nid.index()) == Some(true)).then_some(prod_nid)
}

/// Emits compile-time erased Cypress linear [`EventArray`] `Signal`/`Wait` edges across reachable
/// async producer→consumer stage transitions in `module`:
/// - `Load` (`TmaCopy`) → `Binary::Mul` (`Mma`) inside MatMul / tile inner loops.
/// - `Binary::Mul` fed by `Load` (`Mma`) → `Binary::Add` (`Compute`) accumulation stage.
/// - `For` (`Mma`) → `Store` (`CommPut`) tile epilogue writeback.
/// - `Reduce` / `FusedPipeline` / `Scan` (`Compute`) → `Store` (`CommPut`) writeback (strictly
///   outside fusible stream chains so Welder's [`fuse_module_for_target`] still fuses
///   `Source -> Map -> Reduce` and automatically remaps `Signal.producer_node` to `FusedPipeline`).
fn annotate_cypress_events(
    module: &mut AirGpuModule,
) -> Result<(), blaze_own::AllocFailure> using alloc: Alloc<'_> {
    let mut worklist =
        LinearGuard::new(CompactVec::new(), |v: CompactVec<RegionId>| v.drop_with(alloc));
    for &func in module.funcs.as_slice() {
        worklist.try_push(func.root_region).map_err(|r| r.why)?;
    }

    let mut edges = LinearGuard::new(
        CompactVec::new(),
        |v: CompactVec<(NodeId, NodeId, ProcKind, ProcKind)>| v.drop_with(alloc),
    );

    let mut visited = LinearGuard::new(
        BitCol::try_from_elem(false, module.region_count())?,
        |v: BitCol| v.drop_with(alloc),
    );
    let mut before = LinearGuard::new(
        BitCol::try_from_elem(false, module.node_count())?,
        |v: BitCol| v.drop_with(alloc),
    );
    while let Some(rid) = worklist.pop() {
        if visited.get(rid.index()) != Some(false) {
            continue;
        }
        visited.set(rid.index(), true);

        let nodes = module.region_nodes(rid);
        let region_kind = module.region_kinds().get(rid.index()).copied();

        for &cons_nid in nodes {
            let Some(kind) = module.node_kind(cons_nid) else {
                continue;
            };

            match kind {
                NodeKind::If { then_region, else_region, .. } => {
                    worklist.try_push(then_region).map_err(|r| r.why)?;
                    worklist.try_push(else_region).map_err(|r| r.why)?;
                }
                NodeKind::Switch { arms, default_region, .. } => {
                    worklist.try_push(default_region).map_err(|r| r.why)?;
                    for &arm in module.switch_arm_slice(arms) {
                        worklist.try_push(arm.region).map_err(|r| r.why)?;
                    }
                }
                NodeKind::For { body_region, .. } | NodeKind::Tile { body_region, .. } => {
                    worklist.try_push(body_region).map_err(|r| r.why)?;
                }
                NodeKind::While { cond_region, body_region, .. } => {
                    worklist.try_push(cond_region).map_err(|r| r.why)?;
                    worklist.try_push(body_region).map_err(|r| r.why)?;
                }
                NodeKind::Binary { op: BinaryOp::Mul, lhs, rhs } => {
                    let lhs_load = same_region_producer(module, &before, lhs)
                        .filter(|&p| matches!(module.node_kind(p), Some(NodeKind::Load { .. })));
                    let rhs_load = same_region_producer(module, &before, rhs)
                        .filter(|&p| matches!(module.node_kind(p), Some(NodeKind::Load { .. })));
                    if let Some(lp) = lhs_load {
                        edges.try_push((lp, cons_nid, ProcKind::TmaCopy, ProcKind::Mma)).map_err(|r| r.why)?;
                    }
                    if let Some(rp) = rhs_load.filter(|&p| Some(p) != lhs_load) {
                        edges.try_push((rp, cons_nid, ProcKind::TmaCopy, ProcKind::Mma)).map_err(|r| r.why)?;
                    }
                }
                NodeKind::Binary { op: BinaryOp::Add, lhs, rhs } => {
                    let is_mma_mul = |p: NodeId| -> bool {
                        let Some(NodeKind::Binary { op: BinaryOp::Mul, lhs: ml, rhs: mr }) =
                            module.node_kind(p)
                        else {
                            return false;
                        };
                        let lhs_from_load =
                            same_region_producer(module, &before, ml).is_some_and(|lp| {
                                matches!(module.node_kind(lp), Some(NodeKind::Load { .. }))
                            });
                        let rhs_from_load =
                            same_region_producer(module, &before, mr).is_some_and(|rp| {
                                matches!(module.node_kind(rp), Some(NodeKind::Load { .. }))
                            });
                        lhs_from_load || rhs_from_load
                    };
                    let lhs_mma =
                        same_region_producer(module, &before, lhs).filter(|&p| is_mma_mul(p));
                    let rhs_mma =
                        same_region_producer(module, &before, rhs).filter(|&p| is_mma_mul(p));
                    if let Some(lp) = lhs_mma {
                        edges.try_push((lp, cons_nid, ProcKind::Mma, ProcKind::Compute)).map_err(|r| r.why)?;
                    }
                    if let Some(rp) = rhs_mma.filter(|&p| Some(p) != lhs_mma) {
                        edges.try_push((rp, cons_nid, ProcKind::Mma, ProcKind::Compute)).map_err(|r| r.why)?;
                    }
                }
                NodeKind::Store { val, state, .. } => {
                    let producer = same_region_producer(module, &before, val)
                        .and_then(|p| module.node_kind(p).map(|kind| (p, kind)));
                    if let Some((p, NodeKind::For { .. })) = producer {
                        edges.try_push((p, cons_nid, ProcKind::Mma, ProcKind::CommPut)).map_err(|r| r.why)?;
                    } else if let Some((p, NodeKind::Reduce { .. }
                        | NodeKind::FusedPipeline { .. } | NodeKind::Scan { .. })) = producer
                    {
                        edges.try_push((p, cons_nid, ProcKind::Compute, ProcKind::CommPut)).map_err(|r| r.why)?;
                    } else if let (
                        Some(RegionKind::TileBody),
                        Some((p, NodeKind::Binary { .. } | NodeKind::Unary { .. })),
                    ) = (region_kind, producer)
                    {
                        edges.try_push((p, cons_nid, ProcKind::Compute, ProcKind::CommPut)).map_err(|r| r.why)?;
                    } else if let Some(sp) = same_region_producer(module, &before, state) {
                        if matches!(module.node_kind(sp), Some(NodeKind::For { .. })) {
                            edges.try_push((sp, cons_nid, ProcKind::Mma, ProcKind::CommPut)).map_err(|r| r.why)?;
                        }
                    }
                }
                NodeKind::ConstI32(_) | NodeKind::ConstU32(_) | NodeKind::ConstI64(_)
                | NodeKind::ConstF32(_) | NodeKind::ConstBool(_) | NodeKind::Unary { .. }
                | NodeKind::Binary { .. } | NodeKind::Select { .. } | NodeKind::Load { .. }
                | NodeKind::AtomicAddU32 { .. } | NodeKind::AtomicMinU32 { .. }
                | NodeKind::AtomicAddU64 { .. } | NodeKind::AtomicMinU64 { .. }
                | NodeKind::AtomicCasU32 { .. } | NodeKind::SoaField { .. }
                | NodeKind::GpuThreadId { .. } | NodeKind::GpuBuiltin { .. }
                | NodeKind::Barrier { .. } | NodeKind::Source { .. } | NodeKind::Map { .. }
                | NodeKind::Filter { .. } | NodeKind::Zip { .. } | NodeKind::Reduce { .. }
                | NodeKind::Scan { .. } | NodeKind::MatMulTile { .. }
                | NodeKind::AttentionTile { .. } | NodeKind::FusedPipeline { .. } => {}
            }
            before.set(cons_nid.index(), true);
        }
        // Clear only this region's marks so the next region starts with an empty prefix.
        for &node in nodes {
            before.set(node.index(), false);
        }
    }

    for &(prod, cons, prod_proc, cons_proc) in edges.as_slice() {
        let ev = module.signal_event(prod, prod_proc)?;
        module.wait_event(ev, cons, cons_proc)?;
    }
    Ok(())
}

fn lower_verified(
    graph: &ComputeGraph,
    name: &str,
    tile: Option<[u16; 3]>,
    is_gpu_kernel: bool,
) -> Result<(AirGpuModule, VerifiedGpuAir), ComputeAirLowerError> using alloc: Alloc<'_> {
    let mut module = LinearGuard::new(
        lower_compute_body(graph, name, is_gpu_kernel, tile)?,
        |m: AirGpuModule| m.drop_with(alloc),
    );
    annotate_cypress_events(&mut module).map_err(air_allocation)?;
    let verified = verify_module(&module).map_err(ComputeAirLowerError::Verify)?;
    Ok((LinearGuard::dismiss(module), verified))
}

/// Lowers one compute graph output directly into verified GPU AIR with Cypress event edges.
///
/// The function binds input slots, then the destination buffer, then the internal state token.
/// Stream fusion supports scalar reductions. Structured matmul and online attention take direct
/// f32 tensor inputs. The result graph can also be a dense pointwise expression.
pub fn lower_graph_to_gpu_air(
    graph: &ComputeGraph,
    name: &str,
    is_gpu_kernel: bool,
) -> Result<(AirGpuModule, VerifiedGpuAir), ComputeAirLowerError> using alloc: Alloc<'_> {
    lower_verified(graph, name, None, is_gpu_kernel)
}

/// Lowers a compute graph into a tiled AIR region for target-aware traffic scoring.
pub fn lower_tiled_graph_to_gpu_air(
    graph: &ComputeGraph,
    name: &str,
    tile_dims: [u16; 3],
    is_gpu_kernel: bool,
) -> Result<(AirGpuModule, VerifiedGpuAir), ComputeAirLowerError> using alloc: Alloc<'_> {
    lower_verified(graph, name, Some(tile_dims), is_gpu_kernel)
}

/// Lowers `graph` to RVSDG [`AirGpuModule`] with Cypress [`EventArray`] edges and runs Welder's
/// target-aware [`fuse_module_for_target`] optimization pass for `target`.
pub fn fuse_graph_for_target(
    graph: &ComputeGraph,
    name: &str,
    is_gpu_kernel: bool,
    target: &TargetMemHierarchy,
) -> Result<(AirGpuModule, VerifiedGpuAir, FusionStats), ComputeAirLowerError> using alloc: Alloc<'_> {
    let (module, ver) = lower_graph_to_gpu_air(graph, name, is_gpu_kernel)?;
    let fused_res =
        fuse_module_for_target(&module, &ver, target).map_err(ComputeAirLowerError::Fuse);
    module.drop_with(alloc);
    fused_res
}

/// Lowers `graph` to RVSDG [`AirGpuModule`] with Cypress [`EventArray`] edges and runs Welder's
/// [`fuse_module_for_target`] using the [`TargetMemHierarchy`] selected from `placement`.
pub fn fuse_graph_for_placement(
    graph: &ComputeGraph,
    name: &str,
    placement: Placement,
) -> Result<(AirGpuModule, VerifiedGpuAir, FusionStats), ComputeAirLowerError> using alloc: Alloc<'_> {
    let target = target_hierarchy_for_placement(placement);
    let is_gpu_kernel = !matches!(placement, Placement::Cpu);
    fuse_graph_for_target(graph, name, is_gpu_kernel, &target)
}

/// Lowers `graph` through GPU AIR RVSDG + Welder `cpu_l1_l2_ram` combinator fusion into a
/// verified CPU [`blaze_lir::Func`], returning `(func, fusion_stats)`.
pub fn lower_graph_via_air_to_lir<B: Allocator + Copy>(
    graph: &ComputeGraph,
    name: &str,
    lir_alloc: B,
) -> Result<(Func<B>, FusionStats), ComputeAirLowerError> using alloc: Alloc<'_> {
    let target = target_hierarchy_for_placement(Placement::Cpu);
    let (fused, fused_ver, stats) = fuse_graph_for_target(graph, name, false, &target)?;
    let func_res = lower_func_to_lir(&fused, &fused_ver, 0, lir_alloc)
        .map_err(ComputeAirLowerError::Lir);
    fused.drop_with(alloc);
    let func = func_res?;
    Ok((func, stats))
}

// The emitter borrows the module. Keep both owners guarded until the
// module has been released, including when emission or teardown unwinds.
fn emit_fused<'a, T: DropWith<Alloc<'a>>>(
    graph: &ComputeGraph,
    name: &str,
    target: &TargetMemHierarchy,
    emit: impl FnOnce(&AirGpuModule, &VerifiedGpuAir) -> Result<T, LowerGpuError>,
) -> Result<(T, FusionStats), ComputeAirLowerError> using alloc: Alloc<'a> {
    let (fused, proof, stats) = fuse_graph_for_target(graph, name, true, target)?;
    let module = LinearGuard::new(fused, |m: AirGpuModule| m.drop_with(alloc));
    let output = LinearGuard::new(
        emit(&module, &proof).map_err(ComputeAirLowerError::Gpu)?,
        |value: T| value.drop_with(alloc),
    );
    drop(module);
    Ok((LinearGuard::dismiss(output), stats))
}

/// Emits structured MSL directly from `graph` via GPU AIR RVSDG + Welder target-aware
/// combinator fusion for `msl_target`. The Apple M4 AIR emitter uses MSL 3.2 and the Apple M5
/// AIR emitter uses MSL 4.1.
pub fn emit_compute_msl_via_air_for_target(
    graph: &ComputeGraph,
    name: &str,
    msl_target: MslTarget,
) -> Result<(String, FusionStats), ComputeAirLowerError> using alloc: Alloc<'_> {
    let target = target_hierarchy_for_msl(msl_target);
    let version = match msl_target {
        MslTarget::Msl24Simdgroup => MslTargetVersion::V3_2,
        MslTarget::Msl41NeuralAccelerator => MslTargetVersion::V4_1,
    };
    let opts = GpuEmitOpts::new().with_entry_name(name).with_msl_version(version);
    emit_fused(graph, name, &target, |module, proof| emit_msl(module, proof, 0, opts))
}

/// Emits structured MSL directly from `graph` via GPU AIR RVSDG + Welder `apple_m4`
/// combinator fusion (zero Relooper).
pub fn emit_compute_msl_via_air(
    graph: &ComputeGraph,
    name: &str,
) -> Result<(String, FusionStats), ComputeAirLowerError> using alloc: Alloc<'_> {
    emit_compute_msl_via_air_for_target(graph, name, MslTarget::Msl24Simdgroup)
}

/// Emits structured WGSL directly from `graph` via GPU AIR RVSDG + Welder target-aware
/// combinator fusion (zero Relooper).
pub fn emit_compute_wgsl_via_air(
    graph: &ComputeGraph,
    name: &str,
) -> Result<(String, FusionStats), ComputeAirLowerError> using alloc: Alloc<'_> {
    let target = target_hierarchy_for_placement(Placement::Gpu);
    let opts = GpuEmitOpts::new().with_entry_name(name);
    emit_fused(graph, name, &target, |module, proof| emit_wgsl(module, proof, 0, opts))
}

/// Emits and validates a SPIR-V 1.6 binary directly from `graph` via GPU AIR RVSDG +
/// Welder target-aware combinator fusion for `target` (zero Relooper).
pub fn emit_compute_spirv_via_air_for_target(
    graph: &ComputeGraph,
    name: &str,
    target: &TargetMemHierarchy,
) -> Result<(SpirvModule, SpirvStats, FusionStats), ComputeAirLowerError> using alloc: Alloc<'_> {
    let opts = GpuEmitOpts::new().with_entry_name(name);
    let (spv, stats) = emit_fused(graph, name, target, |module, proof| {
        emit_spirv(module, proof, 0, opts)
    })?;
    let spv = LinearGuard::new(spv, |v: SpirvModule| v.drop_with(alloc));
    let checked = validate_spirv(spv.as_words()).map_err(ComputeAirLowerError::SpirvValidation)?;
    Ok((LinearGuard::dismiss(spv), checked, stats))
}

/// Emits and validates a SPIR-V 1.6 binary directly from `graph` via GPU AIR RVSDG +
/// Welder `apple_m4` combinator fusion (zero Relooper).
pub fn emit_compute_spirv_via_air(
    graph: &ComputeGraph,
    name: &str,
) -> Result<(SpirvModule, SpirvStats, FusionStats), ComputeAirLowerError> using alloc: Alloc<'_> {
    let target = target_hierarchy_for_placement(Placement::Gpu);
    emit_compute_spirv_via_air_for_target(graph, name, &target)
}

/// Emits NVIDIA PTX 8.4 / 8.7 directly from `graph` via GPU AIR RVSDG + Welder target-aware
/// combinator fusion (`hopper_sm90` / `blackwell_sm100`, zero Relooper).
pub fn emit_compute_ptx_via_air(
    graph: &ComputeGraph,
    name: &str,
    opts: PtxEmitOpts<'_>,
) -> Result<(String, FusionStats), ComputeAirLowerError> using alloc: Alloc<'_> {
    let target = target_hierarchy_for_ptx(opts.target);
    let opts = if opts.entry_name.is_some() { opts } else { opts.with_entry_name(name) };
    emit_fused(graph, name, &target, |module, proof| emit_ptx(module, proof, 0, opts))
}
