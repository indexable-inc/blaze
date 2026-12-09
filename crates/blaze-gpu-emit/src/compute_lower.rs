//! Verified Stage A compute graph lowering, target-aware fusion, and backend emission.

use core::alloc::Allocator;
use core::fmt;

use blaze_air::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BinaryOp, ComputeGraph, ComputeGraphError, ComputeNodeId,
    ComputeOp, EffectMask, ElemOp, EventArray, EventOp, FusedSink, FusedStage, IndexSpace,
    MonoidOp, NodeId, NodeKind, NumericPolicy, ProcKind, RegionId, RegionKind, ScalarTy, UnaryOp,
    Uniformity, ValDef, ValId,
};
use blaze_lir::func::Func;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec};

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
pub fn count_event_ops(events: &EventArray<'_>) -> (usize, usize) {
    let mut signals = 0usize;
    let mut waits = 0usize;
    for &op in events.as_slice() {
        match op {
            EventOp::Signal { .. } => signals += 1,
            EventOp::Wait { .. } => waits += 1,
        }
    }
    (signals, waits)
}

fn lower_compute_body<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    func_name: &str,
    is_gpu_kernel: bool,
    mut tile: Option<[u16; 3]>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<AirGpuModule<'id>, ComputeAirLowerError> {
    graph.verify().map_err(ComputeAirLowerError::Graph)?;
    let &[primary_out] = graph.outputs() else {
        return Err(ComputeAirLowerError::OutputCount { count: graph.outputs().len() });
    };
    let primary_out = primary_out.index();
    let n_count = graph.nodes().len();

    // Collect live input slots and their scalar types.
    let mut input_slot_tys = [None; MAX_INPUTS];
    let mut max_slot: usize = 0;
    for (idx, node) in graph.nodes().iter().enumerate() {
        let id = ComputeNodeId(usize_to_u32_sat(idx));
        if graph.is_dead(id) {
            continue;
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
            max_slot = max_slot.max(s + 1);
        }
    }

    let out_node = &graph.nodes()[primary_out];
    let output_id = ComputeNodeId(usize_to_u32_sat(primary_out));
    if let Some(annotation) = graph.tile(output_id) {
        let [m, n, ..] = annotation.layout.shape;
        tile.get_or_insert([
            u16::try_from(m).unwrap_or(u16::MAX),
            u16::try_from(n).unwrap_or(u16::MAX),
            1,
        ]);
    }
    let out_elem_ty = out_node.ty;
    let ptr_space = AddrSpace::Global;

    // Function params: (in0, ..., in_{K-1}, out_buf, state0)
    // Function returns: (result_scalar_or_u32, final_state)
    let mut param_specs =
        [(AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE); MAX_INPUTS + 2];
    for (dst, slot_ty) in param_specs.iter_mut().zip(input_slot_tys).take(max_slot) {
        *dst = (
            AirGpuTy::Ptr { elem: slot_ty.unwrap_or(ScalarTy::F32), space: ptr_space },
            Uniformity::Uniform,
            EffectMask::PURE,
        );
    }
    let out_buf_param_idx = max_slot;
    if let Some(slot) = param_specs.get_mut(out_buf_param_idx) {
        *slot = (
            AirGpuTy::Ptr { elem: out_elem_ty, space: ptr_space },
            Uniformity::Uniform,
            EffectMask::PURE,
        );
    }
    let state_param_idx = max_slot + 1;
    if let Some(slot) = param_specs.get_mut(state_param_idx) {
        *slot = (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE);
    }

    let mut module = LinearGuard::new(AirGpuModule::new(), |m: AirGpuModule<'id>| m.free(alloc));
    let param_slice = param_specs.get(..=state_param_idx).unwrap_or(&param_specs);
    let root = module.create_region(alloc, RegionKind::FuncRoot, param_slice);
    let Some(&out_buf_val) = module.region_params(root).get(out_buf_param_idx) else {
        return Err(ComputeAirLowerError::TooManyInputs { max: MAX_INPUTS });
    };
    let Some(&init_cur_state) = module.region_params(root).get(state_param_idx) else {
        return Err(ComputeAirLowerError::TooManyInputs { max: MAX_INPUTS });
    };
    let mut cur_state = init_cur_state;

    let mut root_nodes =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
    let mut node_vals =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
    node_vals.resize(alloc, n_count, ValId(u32::MAX));
    let mut node_buf_vals =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
    node_buf_vals.resize(alloc, n_count, ValId(u32::MAX));

    let pointwise = matches!(out_node.op, ComputeOp::Input { .. } | ComputeOp::Map { .. });
    if pointwise {
        cur_state = build_pointwise_output(
            graph,
            primary_out,
            &mut module,
            &mut root_nodes,
            alloc,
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
        let len = u32::try_from(node.shape.elem_count())
            .map_err(|_| ComputeAirLowerError::UnsupportedNode { node: id })?;

        match node.op {
            ComputeOp::Input { slot, .. } => {
                let Some(&ptr_val) = module.region_params(root).get(usize::from(slot)) else {
                    return Err(ComputeAirLowerError::TooManyInputs { max: MAX_INPUTS });
                };
                if let Some(entry) = node_buf_vals.as_mut_slice().get_mut(idx) {
                    *entry = ptr_val;
                }
                // Only materialize a `Source` stream if a stream consumer will use it; always safe
                // when the input feeds `Map`/`Reduce`. For `MatMul`-only inputs we still record `ptr_val`.
                let used_by_stream = is_used_by_stream_op(graph, id);
                if used_by_stream {
                    let src_n = module.push_node(
                        alloc,
                        NodeKind::Source { buf: ptr_val, len, elem, state: cur_state },
                        EffectMask::READ_MEM,
                        Uniformity::Uniform,
                        policy,
                        &[
                            (AirGpuTy::Stream { elem, len }, Uniformity::Uniform, EffectMask::PURE),
                            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
                        ],
                    );
                    root_nodes.push(alloc, src_n);
                    if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                        *entry = module.node_outputs(src_n)[0];
                    }
                    cur_state = module.node_outputs(src_n)[1];
                } else if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                    *entry = ptr_val;
                }
            }

            ComputeOp::Map { inputs, arity, kind, space } => {
                if space != (IndexSpace::Dense { len }) {
                    return Err(ComputeAirLowerError::UnsupportedNode { node: id });
                }
                let a_idx = inputs[0].index();
                let a_val = node_vals.as_slice().get(a_idx).copied().unwrap_or(ValId(u32::MAX));
                if a_val.0 == u32::MAX {
                    return Err(ComputeAirLowerError::InvalidProducer {
                        consumer: idx,
                        producer: inputs[0],
                    });
                }

                let (map_input, body_r) = if arity == 2 && inputs[0] != inputs[1] {
                    let b_idx = inputs[1].index();
                    let b_val = node_vals.as_slice().get(b_idx).copied().unwrap_or(ValId(u32::MAX));
                    if b_val.0 == u32::MAX {
                        return Err(ComputeAirLowerError::InvalidProducer {
                            consumer: idx,
                            producer: inputs[1],
                        });
                    }
                    let zip_n = module.push_node(
                        alloc,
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
                    root_nodes.push(alloc, zip_n);
                    let r = build_binary_elem_region(&mut module, kind, elem, policy, alloc)?;
                    (module.node_outputs(zip_n)[0], r)
                } else {
                    let r = build_unary_elem_region(
                        &mut module,
                        kind,
                        graph.nodes()[a_idx].ty,
                        elem,
                        policy,
                        alloc,
                    )?;
                    (a_val, r)
                };

                let map_n = module.push_node(
                    alloc,
                    NodeKind::Map { input: map_input, body_region: body_r },
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    policy,
                    &[(AirGpuTy::Stream { elem, len }, Uniformity::Uniform, EffectMask::PURE)],
                );
                root_nodes.push(alloc, map_n);
                if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                    *entry = module.node_outputs(map_n)[0];
                }
            }

            ComputeOp::Reduce { input, op, .. } => {
                check_scalar_reduction(graph, id, input)?;
                let in_val =
                    node_vals.as_slice().get(input.index()).copied().unwrap_or(ValId(u32::MAX));
                if in_val.0 == u32::MAX {
                    return Err(ComputeAirLowerError::InvalidProducer {
                        consumer: idx,
                        producer: input,
                    });
                }
                let init_n = push_monoid_identity(&mut module, op, elem, policy, alloc)?;
                root_nodes.push(alloc, init_n);
                let init_v = module.node_outputs(init_n)[0];

                let red_n = module.push_node(
                    alloc,
                    NodeKind::Reduce { input: in_val, op, init: init_v },
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    policy,
                    &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
                );
                root_nodes.push(alloc, red_n);
                if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                    *entry = module.node_outputs(red_n)[0];
                }
            }

            ComputeOp::FusedMapReduce { input, map_op, reduce_op, .. } => {
                check_scalar_reduction(graph, id, input)?;
                let src_buf =
                    node_buf_vals.as_slice().get(input.index()).copied().unwrap_or(ValId(u32::MAX));
                if src_buf.0 == u32::MAX {
                    return Err(ComputeAirLowerError::InvalidProducer {
                        consumer: idx,
                        producer: input,
                    });
                }
                let in_len = u32::try_from(graph.nodes()[input.index()].shape.elem_count())
                    .map_err(|_| ComputeAirLowerError::UnsupportedNode { node: id })?;
                let init_n = push_monoid_identity(&mut module, reduce_op, elem, policy, alloc)?;
                root_nodes.push(alloc, init_n);
                let init_v = module.node_outputs(init_n)[0];

                let map_r = build_unary_elem_region(
                    &mut module,
                    map_op,
                    graph.nodes()[input.index()].ty,
                    elem,
                    policy,
                    alloc,
                )?;
                let stages = module.push_fused_stages(alloc, &[FusedStage::Map { region: map_r }]);
                let fused_n = module.push_node(
                    alloc,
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
                root_nodes.push(alloc, fused_n);
                if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                    *entry = module.node_outputs(fused_n)[0];
                }
                cur_state = module.node_outputs(fused_n)[1];
            }

            ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
                if idx != primary_out
                    || elem != ScalarTy::F32
                    || policy.accum != ScalarTy::F32
                    || graph.nodes()[lhs.index()].ty != elem
                    || graph.nodes()[rhs.index()].ty != elem
                    || graph.nodes()[lhs.index()].shape.elem_count() > u64::from(u32::MAX)
                    || graph.nodes()[rhs.index()].shape.elem_count() > u64::from(u32::MAX)
                {
                    return Err(ComputeAirLowerError::UnsupportedNode { node: id });
                }
                let lhs_buf =
                    node_buf_vals.as_slice().get(lhs.index()).copied().unwrap_or(ValId(u32::MAX));
                let rhs_buf =
                    node_buf_vals.as_slice().get(rhs.index()).copied().unwrap_or(ValId(u32::MAX));
                if lhs_buf.0 == u32::MAX {
                    return Err(ComputeAirLowerError::InvalidProducer {
                        consumer: idx,
                        producer: lhs,
                    });
                }
                if rhs_buf.0 == u32::MAX {
                    return Err(ComputeAirLowerError::InvalidProducer {
                        consumer: idx,
                        producer: rhs,
                    });
                }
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
                    alloc,
                );
                cur_state = mm_state;
                if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                    *entry = zero_val;
                }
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
                    || [q, k, v].iter().any(|id| graph.nodes()[id.index()].ty != ScalarTy::F32)
                {
                    return Err(ComputeAirLowerError::UnsupportedNode { node: id });
                }
                let [q_buf, k_buf, v_buf] =
                    [q, k, v].map(|input| node_buf_vals.as_slice()[input.index()]);
                for (input, buf) in [(q, q_buf), (k, k_buf), (v, v_buf)] {
                    if buf.0 == u32::MAX {
                        return Err(ComputeAirLowerError::InvalidProducer {
                            consumer: idx,
                            producer: input,
                        });
                    }
                }
                let to_tile = |extent| u16::try_from(extent).unwrap_or(u16::MAX).max(1);
                tile.get_or_insert([to_tile(seq_len), to_tile(head_dim), to_tile(tile_k)]);
                cur_state = build_online_attention(
                    &mut module,
                    &mut root_nodes,
                    alloc,
                    policy,
                    [q_buf, k_buf, v_buf, out_buf_val],
                    seq_len,
                    head_dim,
                    causal,
                    scale_bits,
                    cur_state,
                );
            }
            _ => return Err(ComputeAirLowerError::UnsupportedNode { node: id }),
        }
    }

    let primary_val = node_vals.as_slice()[primary_out];
    // If primary output is a scalar reduction result, also write it to `out_buf[0]` and return it.
    let final_res =
        if matches!(out_node.op, ComputeOp::Reduce { .. } | ComputeOp::FusedMapReduce { .. }) {
            let zero_idx = module.push_node(
                alloc,
                NodeKind::ConstU32(0),
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
            );
            root_nodes.push(alloc, zero_idx);
            let idx0 = module.node_outputs(zero_idx)[0];
            let store_n = module.push_node(
                alloc,
                NodeKind::Store { buf: out_buf_val, idx: idx0, val: primary_val, state: cur_state },
                EffectMask::WRITE_MEM,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
            );
            root_nodes.push(alloc, store_n);
            cur_state = module.node_outputs(store_n)[0];
            primary_val
        } else if pointwise
            || matches!(
                out_node.op,
                ComputeOp::MatMul { .. } | ComputeOp::FusedFlashAttention { .. }
            )
        {
            let zero_u = module.push_node(
                alloc,
                NodeKind::ConstU32(0),
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
            );
            root_nodes.push(alloc, zero_u);
            module.node_outputs(zero_u)[0]
        } else {
            return Err(ComputeAirLowerError::UnsupportedNode { node: output_id });
        };

    if let Some([m, n, k]) = tile {
        let tile_body = module.create_region(alloc, RegionKind::TileBody, &[]);
        module.seal_region(alloc, tile_body, root_nodes.as_slice(), &[final_res, cur_state]);
        let input = module.region_params(root)[0];
        let tile = module.push_node(
            alloc,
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
        module.seal_region(alloc, root, &[tile], &[]);
    } else {
        module.seal_region(alloc, root, root_nodes.as_slice(), &[final_res, cur_state]);
    }
    module.push_func(alloc, func_name, root, is_gpu_kernel, [1, 1, 1]);
    Ok(LinearGuard::dismiss(module))
}

fn check_scalar_reduction(
    graph: &ComputeGraph<'_>,
    node: ComputeNodeId,
    input: ComputeNodeId,
) -> Result<(), ComputeAirLowerError> {
    let output = &graph.nodes()[node.index()];
    if output.shape.elem_count() != 1 || graph.nodes()[input.index()].ty != output.ty {
        return Err(ComputeAirLowerError::UnsupportedNode { node });
    }
    Ok(())
}

fn append_node<'id, A: Allocator, const N: usize>(
    module: &mut AirGpuModule<'id>,
    nodes: &mut UnmanagedVec<'id, NodeId>,
    alloc: &BrandedAlloc<'id, A>,
    kind: NodeKind,
    policy: NumericPolicy,
    effects: EffectMask,
    types: [AirGpuTy; N],
) -> [ValId; N] {
    let outputs = types.map(|ty| {
        let value_effects = if ty.is_state() { effects } else { EffectMask::PURE };
        (ty, Uniformity::Uniform, value_effects)
    });
    let node = module.push_node(alloc, kind, effects, Uniformity::Uniform, policy, &outputs);
    nodes.push(alloc, node);
    core::array::from_fn(|i| module.node_outputs(node)[i])
}

fn append_for<'id, A: Allocator, const N: usize>(
    module: &mut AirGpuModule<'id>,
    nodes: &mut UnmanagedVec<'id, NodeId>,
    alloc: &BrandedAlloc<'id, A>,
    policy: NumericPolicy,
    range: [ValId; 3],
    inits: [ValId; N],
    types: [AirGpuTy; N],
    effects: EffectMask,
    build_body: impl FnOnce(
        &mut AirGpuModule<'id>,
        &mut UnmanagedVec<'id, NodeId>,
        ValId,
        [ValId; N],
    ) -> [ValId; N],
) -> [ValId; N] {
    let mut params = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, _>| v.free(alloc));
    params.push(alloc, (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE));
    for ty in types {
        params.push(alloc, (ty, Uniformity::Uniform, EffectMask::PURE));
    }
    let body_region = module.create_region(alloc, RegionKind::ForBody, params.as_slice());
    let iv = module.region_params(body_region)[0];
    let args = core::array::from_fn(|i| module.region_params(body_region)[i + 1]);
    let mut body_nodes =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, _>| v.free(alloc));
    let results = build_body(module, &mut body_nodes, iv, args);
    module.seal_region(alloc, body_region, body_nodes.as_slice(), &results);

    let [start, end, step] = range;
    let init_vals = module.push_val_list(alloc, &inits);
    append_node(
        module,
        nodes,
        alloc,
        NodeKind::For { start, end, step, init_vals, body_region, unroll_hint: 0 },
        policy,
        effects,
        types,
    )
}

fn build_pointwise_output<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    output: usize,
    module: &mut AirGpuModule<'id>,
    root_nodes: &mut UnmanagedVec<'id, NodeId>,
    alloc: &BrandedAlloc<'id, A>,
    root: RegionId,
    out_buf: ValId,
    state: ValId,
) -> Result<ValId, ComputeAirLowerError> {
    let nodes = graph.nodes();
    let policy = nodes[output].policy;
    let unsupported =
        |idx| ComputeAirLowerError::UnsupportedNode { node: ComputeNodeId(usize_to_u32_sat(idx)) };
    let len = u32::try_from(nodes[output].shape.elem_count()).map_err(|_| unsupported(output))?;
    let mut reachable =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    reachable.resize(alloc, nodes.len(), false);
    reachable.as_mut_slice()[output] = true;
    for (idx, node) in nodes.iter().enumerate().rev() {
        if !reachable.as_slice()[idx] {
            continue;
        }
        match node.op {
            ComputeOp::Input { .. } => {}
            ComputeOp::Map { inputs, kind, space, .. } if space == (IndexSpace::Dense { len }) => {
                let input_elem = nodes[inputs[0].index()].ty;
                let valid = match kind {
                    ElemOp::Cast => true,
                    ElemOp::Scale(_) | ElemOp::NegInfMask => {
                        input_elem == ScalarTy::F32 && node.ty == ScalarTy::F32
                    }
                    ElemOp::Exp => input_elem.is_float() && node.ty == input_elem,
                    ElemOp::Add | ElemOp::Sub | ElemOp::Mul => {
                        node.ty == input_elem && node.ty == nodes[inputs[1].index()].ty
                    }
                };
                if !valid {
                    return Err(unsupported(idx));
                }
            }
            _ => return Err(unsupported(idx)),
        }
        node.op.for_each_input(|id| reachable.as_mut_slice()[id.index()] = true);
    }
    if len == 0 {
        return Ok(state);
    }

    let [start, end, step] = [0, len, 1].map(|n| {
        append_node(
            module,
            root_nodes,
            alloc,
            NodeKind::ConstU32(n),
            policy,
            EffectMask::PURE,
            [AirGpuTy::U32],
        )[0]
    });
    let params = module.region_params(root);
    let mut pointers = [ValId(u32::MAX); MAX_INPUTS];
    let input_count = params.len() - 2;
    pointers[..input_count].copy_from_slice(&params[..input_count]);
    let [state] = append_for(
        module,
        root_nodes,
        alloc,
        policy,
        [start, end, step],
        [state],
        [AirGpuTy::State],
        EffectMask::READ_MEM | EffectMask::WRITE_MEM,
        |module, body, index, [mut state]| {
            let mut values =
                LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
            values.resize(alloc, nodes.len(), ValId(u32::MAX));
            for (idx, node) in nodes.iter().enumerate() {
                if !reachable.as_slice()[idx] {
                    continue;
                }
                let ty = AirGpuTy::Scalar(node.ty);
                let value = match node.op {
                    ComputeOp::Input { slot, .. } => {
                        let [value, next_state] = append_node(
                            module,
                            body,
                            alloc,
                            NodeKind::Load { buf: pointers[usize::from(slot)], idx: index, state },
                            node.policy,
                            EffectMask::READ_MEM,
                            [ty, AirGpuTy::State],
                        );
                        state = next_state;
                        value
                    }
                    ComputeOp::Map { inputs, kind, .. } => {
                        let lhs = values.as_slice()[inputs[0].index()];
                        let mut push = |kind, ty| {
                            append_node(
                                module,
                                body,
                                alloc,
                                kind,
                                node.policy,
                                EffectMask::PURE,
                                [ty],
                            )[0]
                        };
                        let kind = match kind {
                            ElemOp::Add | ElemOp::Sub | ElemOp::Mul => {
                                let op = match kind {
                                    ElemOp::Add => BinaryOp::Add,
                                    ElemOp::Sub => BinaryOp::Sub,
                                    _ => BinaryOp::Mul,
                                };
                                NodeKind::Binary {
                                    op,
                                    lhs,
                                    rhs: values.as_slice()[inputs[1].index()],
                                }
                            }
                            ElemOp::Scale(bits) => {
                                let rhs = push(NodeKind::ConstF32(bits), AirGpuTy::F32);
                                NodeKind::Binary { op: BinaryOp::Mul, lhs, rhs }
                            }
                            ElemOp::Exp => NodeKind::Unary { op: UnaryOp::Exp, arg: lhs },
                            ElemOp::Cast => {
                                NodeKind::Unary { op: UnaryOp::Cast(node.ty), arg: lhs }
                            }
                            ElemOp::NegInfMask => {
                                let width =
                                    push(NodeKind::ConstU32(node.shape.dims[1]), AirGpuTy::U32);
                                let row = push(
                                    NodeKind::Binary { op: BinaryOp::Div, lhs: index, rhs: width },
                                    AirGpuTy::U32,
                                );
                                let col = push(
                                    NodeKind::Binary { op: BinaryOp::Rem, lhs: index, rhs: width },
                                    AirGpuTy::U32,
                                );
                                let cond = push(
                                    NodeKind::Binary { op: BinaryOp::Gt, lhs: col, rhs: row },
                                    AirGpuTy::BOOL,
                                );
                                let masked = push(
                                    NodeKind::ConstF32(f32::NEG_INFINITY.to_bits()),
                                    AirGpuTy::F32,
                                );
                                NodeKind::Select { cond, if_true: masked, if_false: lhs }
                            }
                        };
                        push(kind, ty)
                    }
                    _ => unreachable!("pointwise graph was validated before emitting the loop"),
                };
                values.as_mut_slice()[idx] = value;
            }
            append_node(
                module,
                body,
                alloc,
                NodeKind::Store { buf: out_buf, idx: index, val: values.as_slice()[output], state },
                policy,
                EffectMask::WRITE_MEM,
                [AirGpuTy::State],
            )
        },
    );
    Ok(state)
}

/// Online softmax streams each key/value row once per query. The output row carries the
/// unnormalized numerator until the final division, so no score matrix is materialized.
fn build_online_attention<'id, A: Allocator>(
    module: &mut AirGpuModule<'id>,
    root_nodes: &mut UnmanagedVec<'id, NodeId>,
    alloc: &BrandedAlloc<'id, A>,
    policy: NumericPolicy,
    [q_buf, k_buf, v_buf, out_buf]: [ValId; 4],
    seq_len: u32,
    head_dim: u32,
    causal: bool,
    scale_bits: u32,
    state: ValId,
) -> ValId {
    const READ: EffectMask = EffectMask::READ_MEM;
    const WRITE: EffectMask = EffectMask::WRITE_MEM;
    const READ_WRITE: EffectMask = READ.union(WRITE);

    let scalar = |module: &mut AirGpuModule<'id>,
                  nodes: &mut UnmanagedVec<'id, NodeId>,
                  kind: NodeKind,
                  ty: AirGpuTy|
     -> ValId {
        append_node(module, nodes, alloc, kind, policy, EffectMask::PURE, [ty])[0]
    };
    let binary = |module: &mut AirGpuModule<'id>,
                  nodes: &mut UnmanagedVec<'id, NodeId>,
                  op: BinaryOp,
                  lhs: ValId,
                  rhs: ValId,
                  ty: AirGpuTy|
     -> ValId { scalar(module, nodes, NodeKind::Binary { op, lhs, rhs }, ty) };
    let load = |module: &mut AirGpuModule<'id>,
                nodes: &mut UnmanagedVec<'id, NodeId>,
                buf: ValId,
                idx: ValId,
                state: ValId|
     -> [ValId; 2] {
        append_node(
            module,
            nodes,
            alloc,
            NodeKind::Load { buf, idx, state },
            policy,
            READ,
            [AirGpuTy::F32, AirGpuTy::State],
        )
    };
    let store = |module: &mut AirGpuModule<'id>,
                 nodes: &mut UnmanagedVec<'id, NodeId>,
                 idx: ValId,
                 val: ValId,
                 state: ValId|
     -> [ValId; 1] {
        append_node(
            module,
            nodes,
            alloc,
            NodeKind::Store { buf: out_buf, idx, val, state },
            policy,
            WRITE,
            [AirGpuTy::State],
        )
    };

    let zero = scalar(module, root_nodes, NodeKind::ConstU32(0), AirGpuTy::U32);
    let one = scalar(module, root_nodes, NodeKind::ConstU32(1), AirGpuTy::U32);
    let rows = scalar(module, root_nodes, NodeKind::ConstU32(seq_len), AirGpuTy::U32);
    let width = scalar(module, root_nodes, NodeKind::ConstU32(head_dim), AirGpuTy::U32);
    let zero_f = scalar(module, root_nodes, NodeKind::ConstF32(0.0_f32.to_bits()), AirGpuTy::F32);
    let neg_inf =
        scalar(module, root_nodes, NodeKind::ConstF32(f32::NEG_INFINITY.to_bits()), AirGpuTy::F32);
    let scale = scalar(module, root_nodes, NodeKind::ConstF32(scale_bits), AirGpuTy::F32);
    let cols = [zero, width, one];

    append_for(
        module,
        root_nodes,
        alloc,
        policy,
        [zero, rows, one],
        [state],
        [AirGpuTy::State],
        READ_WRITE,
        |module, row_nodes, row, [state]| {
            let query = binary(module, row_nodes, BinaryOp::Mul, row, width, AirGpuTy::U32);
            let [state] = append_for(
                module,
                row_nodes,
                alloc,
                policy,
                cols,
                [state],
                [AirGpuTy::State],
                WRITE,
                |module, nodes, col, [state]| {
                    let idx = binary(module, nodes, BinaryOp::Add, query, col, AirGpuTy::U32);
                    store(module, nodes, idx, zero_f, state)
                },
            );
            let key_end = if causal {
                binary(module, row_nodes, BinaryOp::Add, row, one, AirGpuTy::U32)
            } else {
                rows
            };
            let [_, sum, state] = append_for(
                module,
                row_nodes,
                alloc,
                policy,
                [zero, key_end, one],
                [neg_inf, zero_f, state],
                [AirGpuTy::F32, AirGpuTy::F32, AirGpuTy::State],
                READ_WRITE,
                |module, key_nodes, key, [max, sum, state]| {
                    let key_row =
                        binary(module, key_nodes, BinaryOp::Mul, key, width, AirGpuTy::U32);
                    let [dot, state] = append_for(
                        module,
                        key_nodes,
                        alloc,
                        policy,
                        cols,
                        [zero_f, state],
                        [AirGpuTy::F32, AirGpuTy::State],
                        READ,
                        |module, nodes, col, [dot, state]| {
                            let qi =
                                binary(module, nodes, BinaryOp::Add, query, col, AirGpuTy::U32);
                            let ki =
                                binary(module, nodes, BinaryOp::Add, key_row, col, AirGpuTy::U32);
                            let [q, state] = load(module, nodes, q_buf, qi, state);
                            let [k, state] = load(module, nodes, k_buf, ki, state);
                            let prod = binary(module, nodes, BinaryOp::Mul, q, k, AirGpuTy::F32);
                            [binary(module, nodes, BinaryOp::Add, dot, prod, AirGpuTy::F32), state]
                        },
                    );
                    let logit =
                        binary(module, key_nodes, BinaryOp::Mul, dot, scale, AirGpuTy::F32);
                    let next_max =
                        binary(module, key_nodes, BinaryOp::Max, max, logit, AirGpuTy::F32);
                    let delta =
                        binary(module, key_nodes, BinaryOp::Sub, max, next_max, AirGpuTy::F32);
                    let alpha = scalar(
                        module,
                        key_nodes,
                        NodeKind::Unary { op: UnaryOp::Exp, arg: delta },
                        AirGpuTy::F32,
                    );
                    let delta =
                        binary(module, key_nodes, BinaryOp::Sub, logit, next_max, AirGpuTy::F32);
                    let beta = scalar(
                        module,
                        key_nodes,
                        NodeKind::Unary { op: UnaryOp::Exp, arg: delta },
                        AirGpuTy::F32,
                    );
                    let rescaled_sum =
                        binary(module, key_nodes, BinaryOp::Mul, sum, alpha, AirGpuTy::F32);
                    let next_sum = binary(
                        module,
                        key_nodes,
                        BinaryOp::Add,
                        rescaled_sum,
                        beta,
                        AirGpuTy::F32,
                    );
                    let [state] = append_for(
                        module,
                        key_nodes,
                        alloc,
                        policy,
                        cols,
                        [state],
                        [AirGpuTy::State],
                        READ_WRITE,
                        |module, nodes, col, [state]| {
                            let oi =
                                binary(module, nodes, BinaryOp::Add, query, col, AirGpuTy::U32);
                            let vi =
                                binary(module, nodes, BinaryOp::Add, key_row, col, AirGpuTy::U32);
                            let [prev, state] = load(module, nodes, out_buf, oi, state);
                            let [v, state] = load(module, nodes, v_buf, vi, state);
                            let old =
                                binary(module, nodes, BinaryOp::Mul, prev, alpha, AirGpuTy::F32);
                            let new = binary(module, nodes, BinaryOp::Mul, v, beta, AirGpuTy::F32);
                            let next =
                                binary(module, nodes, BinaryOp::Add, old, new, AirGpuTy::F32);
                            store(module, nodes, oi, next, state)
                        },
                    );
                    [next_max, next_sum, state]
                },
            );
            append_for(
                module,
                row_nodes,
                alloc,
                policy,
                cols,
                [state],
                [AirGpuTy::State],
                READ_WRITE,
                |module, nodes, col, [state]| {
                    let idx = binary(module, nodes, BinaryOp::Add, query, col, AirGpuTy::U32);
                    let [numerator, state] = load(module, nodes, out_buf, idx, state);
                    let result =
                        binary(module, nodes, BinaryOp::Div, numerator, sum, AirGpuTy::F32);
                    store(module, nodes, idx, result, state)
                },
            )
        },
    )[0]
}

fn is_used_by_stream_op(graph: &ComputeGraph<'_>, target: ComputeNodeId) -> bool {
    graph.nodes().iter().enumerate().any(|(idx, node)| {
        !graph.is_dead(ComputeNodeId(usize_to_u32_sat(idx)))
            && match node.op {
                ComputeOp::Map { inputs, arity, .. } => {
                    inputs[0] == target || (arity == 2 && inputs[1] == target)
                }
                ComputeOp::Reduce { input, .. } => input == target,
                _ => false,
            }
    })
}

fn push_monoid_identity<'id, A: Allocator>(
    module: &mut AirGpuModule<'id>,
    op: MonoidOp,
    elem: ScalarTy,
    policy: NumericPolicy,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<NodeId, ComputeAirLowerError> {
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
        _ => return Err(ComputeAirLowerError::UnsupportedScalar { ty: elem }),
    };
    let ty = match kind {
        NodeKind::ConstF32(_) => AirGpuTy::F32,
        NodeKind::ConstI32(_) => AirGpuTy::I32,
        NodeKind::ConstU32(_) => AirGpuTy::U32,
        NodeKind::ConstI64(_) => AirGpuTy::I64,
        NodeKind::ConstBool(_) => AirGpuTy::BOOL,
        _ => AirGpuTy::Scalar(elem),
    };
    Ok(module.push_node(
        alloc,
        kind,
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(ty, Uniformity::Uniform, EffectMask::PURE)],
    ))
}

fn build_unary_elem_region<'id, A: Allocator>(
    module: &mut AirGpuModule<'id>,
    op: ElemOp,
    input_elem: ScalarTy,
    elem: ScalarTy,
    policy: NumericPolicy,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<RegionId, ComputeAirLowerError> {
    let r = module.create_region(
        alloc,
        RegionKind::Combinator,
        &[(AirGpuTy::Scalar(input_elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    let x = module.region_params(r)[0];

    match op {
        ElemOp::Scale(bits) => {
            let c = module.push_node(
                alloc,
                NodeKind::ConstF32(bits),
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let cv = module.node_outputs(c)[0];
            let m = module.push_node(
                alloc,
                NodeKind::Binary { op: BinaryOp::Mul, lhs: x, rhs: cv },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(m)[0];
            module.seal_region(alloc, r, &[c, m], &[res]);
        }
        ElemOp::Exp => {
            let e = module.push_node(
                alloc,
                NodeKind::Unary { op: UnaryOp::Exp, arg: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(e)[0];
            module.seal_region(alloc, r, &[e], &[res]);
        }
        ElemOp::Add => {
            let n = module.push_node(
                alloc,
                NodeKind::Binary { op: BinaryOp::Add, lhs: x, rhs: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(n)[0];
            module.seal_region(alloc, r, &[n], &[res]);
        }
        ElemOp::Mul => {
            let n = module.push_node(
                alloc,
                NodeKind::Binary { op: BinaryOp::Mul, lhs: x, rhs: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(n)[0];
            module.seal_region(alloc, r, &[n], &[res]);
        }
        ElemOp::Sub => {
            let n = module.push_node(
                alloc,
                NodeKind::Binary { op: BinaryOp::Sub, lhs: x, rhs: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(n)[0];
            module.seal_region(alloc, r, &[n], &[res]);
        }
        ElemOp::NegInfMask => return Err(ComputeAirLowerError::UnsupportedMap { op }),
        ElemOp::Cast => {
            let n = module.push_node(
                alloc,
                NodeKind::Unary { op: UnaryOp::Cast(elem), arg: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(n)[0];
            module.seal_region(alloc, r, &[n], &[res]);
        }
    }
    Ok(r)
}

fn build_binary_elem_region<'id, A: Allocator>(
    module: &mut AirGpuModule<'id>,
    op: ElemOp,
    elem: ScalarTy,
    policy: NumericPolicy,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<RegionId, ComputeAirLowerError> {
    let r = module.create_region(
        alloc,
        RegionKind::Combinator,
        &[
            (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let a = module.region_params(r)[0];
    let b = module.region_params(r)[1];
    let bin_op = match op {
        ElemOp::Add => BinaryOp::Add,
        _ => return Err(ComputeAirLowerError::UnsupportedMap { op }),
        ElemOp::Sub => BinaryOp::Sub,
        ElemOp::Mul => BinaryOp::Mul,
    };
    let n = module.push_node(
        alloc,
        NodeKind::Binary { op: bin_op, lhs: a, rhs: b },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    let res = module.node_outputs(n)[0];
    module.seal_region(alloc, r, &[n], &[res]);
    Ok(r)
}

fn build_structured_matmul<'id, A: Allocator>(
    module: &mut AirGpuModule<'id>,
    root_nodes: &mut UnmanagedVec<'id, NodeId>,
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
    alloc: &BrandedAlloc<'id, A>,
) -> (ValId, ValId) {
    let c0 = module.push_node(
        alloc,
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c1 = module.push_node(
        alloc,
        NodeKind::ConstU32(1),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let cm = module.push_node(
        alloc,
        NodeKind::ConstU32(m),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let cn = module.push_node(
        alloc,
        NodeKind::ConstU32(n),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let ck = module.push_node(
        alloc,
        NodeKind::ConstU32(k),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let fzero = module.push_node(
        alloc,
        NodeKind::ConstF32(0.0_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    for &nid in &[c0, c1, cm, cn, ck, fzero] {
        root_nodes.push(alloc, nid);
    }
    let v0 = module.node_outputs(c0)[0];
    let v1 = module.node_outputs(c1)[0];
    let vm = module.node_outputs(cm)[0];
    let vn = module.node_outputs(cn)[0];
    let vk = module.node_outputs(ck)[0];
    let vfz = module.node_outputs(fzero)[0];

    // Outer loop i in 0..m
    let i_region = module.create_region(
        alloc,
        RegionKind::ForBody,
        &[
            (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let i_iv = module.region_params(i_region)[0];
    let i_state = module.region_params(i_region)[1];

    // Middle loop j in 0..n
    let j_region = module.create_region(
        alloc,
        RegionKind::ForBody,
        &[
            (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let j_iv = module.region_params(j_region)[0];
    let j_state = module.region_params(j_region)[1];

    // Inner dot loop kk in 0..k carrying (acc, state)
    let k_region = module.create_region(
        alloc,
        RegionKind::ForBody,
        &[
            (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let k_iv = module.region_params(k_region)[0];
    let k_acc = module.region_params(k_region)[1];
    let k_state = module.region_params(k_region)[2];

    let a_row = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Mul, lhs: i_iv, rhs: vk },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let a_idx = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: module.node_outputs(a_row)[0], rhs: k_iv },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let (b_row, b_idx) = if transpose_rhs {
        let br = module.push_node(
            alloc,
            NodeKind::Binary { op: BinaryOp::Mul, lhs: j_iv, rhs: vk },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let bi = module.push_node(
            alloc,
            NodeKind::Binary { op: BinaryOp::Add, lhs: module.node_outputs(br)[0], rhs: k_iv },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        (br, bi)
    } else {
        let br = module.push_node(
            alloc,
            NodeKind::Binary { op: BinaryOp::Mul, lhs: k_iv, rhs: vn },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let bi = module.push_node(
            alloc,
            NodeKind::Binary { op: BinaryOp::Add, lhs: module.node_outputs(br)[0], rhs: j_iv },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        (br, bi)
    };
    let la = module.push_node(
        alloc,
        NodeKind::Load { buf: lhs_buf, idx: module.node_outputs(a_idx)[0], state: k_state },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        policy,
        &[
            (AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let lb = module.push_node(
        alloc,
        NodeKind::Load {
            buf: rhs_buf,
            idx: module.node_outputs(b_idx)[0],
            state: module.node_outputs(la)[1],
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
        alloc,
        NodeKind::Binary {
            op: BinaryOp::Mul,
            lhs: module.node_outputs(la)[0],
            rhs: module.node_outputs(lb)[0],
        },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    let next_acc = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: k_acc, rhs: module.node_outputs(prod)[0] },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    module.seal_region(
        alloc,
        k_region,
        &[a_row, a_idx, b_row, b_idx, la, lb, prod, next_acc],
        &[module.node_outputs(next_acc)[0], module.node_outputs(lb)[1]],
    );

    let k_inits = module.push_val_list(alloc, &[vfz, j_state]);
    let k_for = module.push_node(
        alloc,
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
        alloc,
        NodeKind::Binary { op: BinaryOp::Mul, lhs: i_iv, rhs: vn },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c_idx = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: module.node_outputs(c_row)[0], rhs: j_iv },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let store_c = module.push_node(
        alloc,
        NodeKind::Store {
            buf: out_buf,
            idx: module.node_outputs(c_idx)[0],
            val: module.node_outputs(k_for)[0],
            state: module.node_outputs(k_for)[1],
        },
        EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        policy,
        &[(AirGpuTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
    );
    module.seal_region(
        alloc,
        j_region,
        &[k_for, c_row, c_idx, store_c],
        &[module.node_outputs(store_c)[0]],
    );

    let j_inits = module.push_val_list(alloc, &[i_state]);
    let j_for = module.push_node(
        alloc,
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
    module.seal_region(alloc, i_region, &[j_for], &[module.node_outputs(j_for)[0]]);

    let i_inits = module.push_val_list(alloc, &[init_state]);
    let i_for = module.push_node(
        alloc,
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
    root_nodes.push(alloc, i_for);
    (module.node_outputs(i_for)[0], v0)
}

/// Returns the producer node in `nodes_before` defining `val`, guaranteeing same-region scope and
/// strict topological order (acyclic by construction for Cypress [`EventArray`] verification).
#[inline]
fn same_region_producer(
    module: &AirGpuModule<'_>,
    nodes_before: &[NodeId],
    val: ValId,
) -> Option<NodeId> {
    let ValDef::NodeOutput { node: prod_nid, .. } = *module.val_defs().get(val.index())? else {
        return None;
    };
    nodes_before.contains(&prod_nid).then_some(prod_nid)
}

/// Emits compile-time erased Cypress linear [`EventArray`] `Signal`/`Wait` edges across reachable
/// async producer→consumer stage transitions in `module`:
/// - `Load` (`TmaCopy`) → `Binary::Mul` (`Mma`) inside MatMul / tile inner loops.
/// - `Binary::Mul` fed by `Load` (`Mma`) → `Binary::Add` (`Compute`) accumulation stage.
/// - `For` (`Mma`) → `Store` (`CommPut`) tile epilogue writeback.
/// - `Reduce` / `FusedPipeline` / `Scan` (`Compute`) → `Store` (`CommPut`) writeback (strictly
///   outside fusible stream chains so Welder's [`fuse_module_for_target`] still fuses
///   `Source -> Map -> Reduce` and automatically remaps `Signal.producer_node` to `FusedPipeline`).
fn annotate_cypress_events<'id, A: Allocator>(
    module: &mut AirGpuModule<'id>,
    alloc: &BrandedAlloc<'id, A>,
) {
    let mut worklist =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, RegionId>| v.free(alloc));
    for &func in module.funcs.as_slice() {
        worklist.push(alloc, func.root_region);
    }

    let mut edges = LinearGuard::new(
        UnmanagedVec::new(),
        |v: UnmanagedVec<'id, (NodeId, NodeId, ProcKind, ProcKind)>| v.free(alloc),
    );

    let mut visited_count = 0usize;
    while let Some(rid) = worklist.pop() {
        if visited_count >= module.region_count() {
            break;
        }
        visited_count += 1;

        let nodes = module.region_nodes(rid);
        let region_kind = module.region_kinds().get(rid.index()).copied();

        for (cons_pos, &cons_nid) in nodes.iter().enumerate() {
            let Some(kind) = module.node_kind(cons_nid) else {
                continue;
            };
            let before = &nodes[..cons_pos];

            match kind {
                NodeKind::If { then_region, else_region, .. } => {
                    worklist.push(alloc, then_region);
                    worklist.push(alloc, else_region);
                }
                NodeKind::Switch { arms, default_region, .. } => {
                    worklist.push(alloc, default_region);
                    for &arm in module.switch_arm_slice(arms) {
                        worklist.push(alloc, arm.region);
                    }
                }
                NodeKind::For { body_region, .. } | NodeKind::Tile { body_region, .. } => {
                    worklist.push(alloc, body_region);
                }
                NodeKind::While { cond_region, body_region, .. } => {
                    worklist.push(alloc, cond_region);
                    worklist.push(alloc, body_region);
                }
                NodeKind::Binary { op: BinaryOp::Mul, lhs, rhs } => {
                    let lhs_load = same_region_producer(module, before, lhs)
                        .filter(|&p| matches!(module.node_kind(p), Some(NodeKind::Load { .. })));
                    let rhs_load = same_region_producer(module, before, rhs)
                        .filter(|&p| matches!(module.node_kind(p), Some(NodeKind::Load { .. })));
                    if let Some(lp) = lhs_load {
                        edges.push(alloc, (lp, cons_nid, ProcKind::TmaCopy, ProcKind::Mma));
                    }
                    if let Some(rp) = rhs_load
                        && Some(rp) != lhs_load
                    {
                        edges.push(alloc, (rp, cons_nid, ProcKind::TmaCopy, ProcKind::Mma));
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
                            same_region_producer(module, before, ml).is_some_and(|lp| {
                                matches!(module.node_kind(lp), Some(NodeKind::Load { .. }))
                            });
                        let rhs_from_load =
                            same_region_producer(module, before, mr).is_some_and(|rp| {
                                matches!(module.node_kind(rp), Some(NodeKind::Load { .. }))
                            });
                        lhs_from_load || rhs_from_load
                    };
                    let lhs_mma =
                        same_region_producer(module, before, lhs).filter(|&p| is_mma_mul(p));
                    let rhs_mma =
                        same_region_producer(module, before, rhs).filter(|&p| is_mma_mul(p));
                    if let Some(lp) = lhs_mma {
                        edges.push(alloc, (lp, cons_nid, ProcKind::Mma, ProcKind::Compute));
                    }
                    if let Some(rp) = rhs_mma
                        && Some(rp) != lhs_mma
                    {
                        edges.push(alloc, (rp, cons_nid, ProcKind::Mma, ProcKind::Compute));
                    }
                }
                NodeKind::Store { val, state, .. } => {
                    let val_prod = same_region_producer(module, before, val);
                    match val_prod.and_then(|p| module.node_kind(p).map(|k| (p, k))) {
                        Some((p, NodeKind::For { .. })) => {
                            edges.push(alloc, (p, cons_nid, ProcKind::Mma, ProcKind::CommPut));
                        }
                        Some((
                            p,
                            NodeKind::Reduce { .. }
                            | NodeKind::FusedPipeline { .. }
                            | NodeKind::Scan { .. },
                        )) => {
                            edges.push(alloc, (p, cons_nid, ProcKind::Compute, ProcKind::CommPut));
                        }
                        Some((p, NodeKind::Binary { .. } | NodeKind::Unary { .. }))
                            if region_kind == Some(RegionKind::TileBody) =>
                        {
                            edges.push(alloc, (p, cons_nid, ProcKind::Compute, ProcKind::CommPut));
                        }
                        _ => {
                            if let Some(sp) = same_region_producer(module, before, state)
                                && matches!(module.node_kind(sp), Some(NodeKind::For { .. }))
                            {
                                edges.push(alloc, (sp, cons_nid, ProcKind::Mma, ProcKind::CommPut));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    for &(prod, cons, prod_proc, cons_proc) in edges.as_slice() {
        let ev = module.signal_event(alloc, prod, prod_proc);
        module.wait_event(alloc, ev, cons, cons_proc);
    }
}

fn lower_verified<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    tile: Option<[u16; 3]>,
    is_gpu_kernel: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(AirGpuModule<'id>, VerifiedGpuAir), ComputeAirLowerError> {
    let mut module = LinearGuard::new(
        lower_compute_body(graph, name, is_gpu_kernel, tile, alloc)?,
        |m: AirGpuModule<'id>| m.free(alloc),
    );
    annotate_cypress_events(&mut module, alloc);
    let verified = verify_module(&module, alloc).map_err(ComputeAirLowerError::Verify)?;
    Ok((LinearGuard::dismiss(module), verified))
}

/// Lowers one compute graph output directly into verified GPU AIR with Cypress event edges.
///
/// The function binds input slots, then the destination buffer, then the internal state token.
/// Stream fusion supports scalar reductions. Structured matmul and online attention take direct
/// f32 tensor inputs. The result graph can also be a dense pointwise expression.
pub fn lower_graph_to_gpu_air<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    is_gpu_kernel: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(AirGpuModule<'id>, VerifiedGpuAir), ComputeAirLowerError> {
    lower_verified(graph, name, None, is_gpu_kernel, alloc)
}

/// Lowers a compute graph into a tiled AIR region for target-aware traffic scoring.
pub fn lower_tiled_graph_to_gpu_air<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    tile_dims: [u16; 3],
    is_gpu_kernel: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(AirGpuModule<'id>, VerifiedGpuAir), ComputeAirLowerError> {
    lower_verified(graph, name, Some(tile_dims), is_gpu_kernel, alloc)
}

/// Lowers `graph` to RVSDG [`AirGpuModule`] with Cypress [`EventArray`] edges and runs Welder's
/// target-aware [`fuse_module_for_target`] optimization pass for `target`.
pub fn fuse_graph_for_target<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    is_gpu_kernel: bool,
    target: &TargetMemHierarchy,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(AirGpuModule<'id>, VerifiedGpuAir, FusionStats), ComputeAirLowerError> {
    let (module, ver) = lower_graph_to_gpu_air(graph, name, is_gpu_kernel, alloc)?;
    let fused_res =
        fuse_module_for_target(&module, &ver, target, alloc).map_err(ComputeAirLowerError::Fuse);
    module.drop_with(alloc);
    fused_res
}

/// Lowers `graph` to RVSDG [`AirGpuModule`] with Cypress [`EventArray`] edges and runs Welder's
/// [`fuse_module_for_target`] using the [`TargetMemHierarchy`] selected from `placement`.
pub fn fuse_graph_for_placement<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    placement: Placement,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(AirGpuModule<'id>, VerifiedGpuAir, FusionStats), ComputeAirLowerError> {
    let target = target_hierarchy_for_placement(placement);
    let is_gpu_kernel = !matches!(placement, Placement::Cpu);
    fuse_graph_for_target(graph, name, is_gpu_kernel, &target, alloc)
}

/// Lowers `graph` through GPU AIR RVSDG + Welder `cpu_l1_l2_ram` combinator fusion into a
/// verified CPU [`blaze_lir::Func`], returning `(func, fusion_stats)`.
pub fn lower_graph_via_air_to_lir<'id, A: Allocator, B: Allocator + Copy>(
    graph: &ComputeGraph<'_>,
    name: &str,
    branded: &BrandedAlloc<'id, A>,
    lir_alloc: B,
) -> Result<(Func<B>, FusionStats), ComputeAirLowerError> {
    let target = target_hierarchy_for_placement(Placement::Cpu);
    let (fused, fused_ver, stats) = fuse_graph_for_target(graph, name, false, &target, branded)?;
    let func_res = lower_func_to_lir(&fused, &fused_ver, 0, branded, lir_alloc)
        .map_err(ComputeAirLowerError::Lir);
    fused.drop_with(branded);
    let func = func_res?;
    Ok((func, stats))
}

/// Emits structured MSL directly from `graph` via GPU AIR RVSDG + Welder target-aware
/// combinator fusion for `msl_target`. The Apple M4 AIR emitter uses MSL 3.2 and the Apple M5
/// AIR emitter uses MSL 4.1.
pub fn emit_compute_msl_via_air_for_target<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    msl_target: MslTarget,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), ComputeAirLowerError> {
    let target = target_hierarchy_for_msl(msl_target);
    let version = match msl_target {
        MslTarget::Msl24Simdgroup => MslTargetVersion::V3_2,
        MslTarget::Msl41NeuralAccelerator => MslTargetVersion::V4_1,
    };
    let (fused, fused_ver, stats) = fuse_graph_for_target(graph, name, true, &target, alloc)?;
    let msl_res = emit_msl(
        &fused,
        &fused_ver,
        0,
        GpuEmitOpts::new().with_entry_name(name).with_msl_version(version),
        alloc,
    )
    .map_err(ComputeAirLowerError::Gpu);
    fused.drop_with(alloc);
    let msl = msl_res?;
    Ok((msl, stats))
}

/// Emits structured MSL directly from `graph` via GPU AIR RVSDG + Welder `apple_m4`
/// combinator fusion (zero Relooper).
pub fn emit_compute_msl_via_air<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), ComputeAirLowerError> {
    emit_compute_msl_via_air_for_target(graph, name, MslTarget::Msl24Simdgroup, alloc)
}

/// Emits structured WGSL directly from `graph` via GPU AIR RVSDG + Welder target-aware
/// combinator fusion (zero Relooper).
pub fn emit_compute_wgsl_via_air<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), ComputeAirLowerError> {
    let target = target_hierarchy_for_placement(Placement::Gpu);
    let (fused, fused_ver, stats) = fuse_graph_for_target(graph, name, true, &target, alloc)?;
    let wgsl_res =
        emit_wgsl(&fused, &fused_ver, 0, GpuEmitOpts::new().with_entry_name(name), alloc)
            .map_err(ComputeAirLowerError::Gpu);
    fused.drop_with(alloc);
    let wgsl = wgsl_res?;
    Ok((wgsl, stats))
}

/// Emits and validates a SPIR-V 1.6 binary directly from `graph` via GPU AIR RVSDG +
/// Welder target-aware combinator fusion for `target` (zero Relooper).
pub fn emit_compute_spirv_via_air_for_target<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    target: &TargetMemHierarchy,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(SpirvModule<'id>, SpirvStats, FusionStats), ComputeAirLowerError> {
    let (fused, fused_ver, stats) = fuse_graph_for_target(graph, name, true, target, alloc)?;
    let spv_res =
        emit_spirv(&fused, &fused_ver, 0, GpuEmitOpts::new().with_entry_name(name), alloc)
            .map_err(ComputeAirLowerError::Gpu);
    fused.drop_with(alloc);
    let spv = spv_res?;
    match validate_spirv(spv.as_words(), alloc) {
        Ok(spv_stats) => Ok((spv, spv_stats, stats)),
        Err(e) => {
            spv.drop_with(alloc);
            Err(ComputeAirLowerError::SpirvValidation(e))
        }
    }
}

/// Emits and validates a SPIR-V 1.6 binary directly from `graph` via GPU AIR RVSDG +
/// Welder `apple_m4` combinator fusion (zero Relooper).
pub fn emit_compute_spirv_via_air<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(SpirvModule<'id>, SpirvStats, FusionStats), ComputeAirLowerError> {
    let target = target_hierarchy_for_placement(Placement::Gpu);
    emit_compute_spirv_via_air_for_target(graph, name, &target, alloc)
}

/// Emits NVIDIA PTX 8.4 / 8.7 directly from `graph` via GPU AIR RVSDG + Welder target-aware
/// combinator fusion (`hopper_sm90` / `blackwell_sm100`, zero Relooper).
pub fn emit_compute_ptx_via_air<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    opts: PtxEmitOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), ComputeAirLowerError> {
    let target = target_hierarchy_for_ptx(opts.target);
    let (fused, fused_ver, stats) = fuse_graph_for_target(graph, name, true, &target, alloc)?;
    let effective_opts = if opts.entry_name.is_some() { opts } else { opts.with_entry_name(name) };
    let ptx_res =
        emit_ptx(&fused, &fused_ver, 0, effective_opts, alloc).map_err(ComputeAirLowerError::Gpu);
    fused.drop_with(alloc);
    let ptx = ptx_res?;
    Ok((ptx, stats))
}
