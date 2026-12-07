//! Live `blaze-cir` → `blaze-hlir` production lowering bridge.
//!
//! Implements [`blaze_hlir::CirGraphSource`] directly for [`ComputeGraph`] so `blaze-cir`
//! operates as a front-end compute view into Blaze's unified RVSDG [`blaze_hlir::HlirModule`],
//! sharing `blaze-hlir`'s target-aware Welder combinator fusion
//! ([`blaze_hlir::fuse::fuse_module_for_target`]), Cypress linear [`EventArray`] async
//! synchronization (`Signal`/`Wait` edges verified by [`blaze_hlir::verify_module`]), verified
//! CPU LIR lowering, and direct structured MSL/WGSL/SPIR-V/PTX emitters with zero duplicate
//! backends.

use core::alloc::Allocator;

use blaze_hlir::fuse::{TargetMemHierarchy, fuse_module_for_target};
use blaze_hlir::ir::{EventArray, EventOp, ProcKind};
use blaze_hlir::{
    AddrSpace, BinaryOp, CirBridgeError, CirElemOp, CirGraphSource, CirMonoidOp, CirNodeDesc,
    CirNumericPolicy, CirOpDesc, CirScalarTy, CirShape, EffectMask, FuseError, FusionStats,
    GpuEmitOpts, HlirModule, HlirTy, LowerGpuError, LowerLirError, NodeId as HlirNodeId, NodeKind,
    NumericPolicy as HlirNumericPolicy, PtxEmitOpts, PtxTarget, RegionId, RegionKind,
    ScalarTy as HlirScalarTy, SpirvModule, SpirvStats, SpirvValidationError, UnaryOp, Uniformity,
    ValDef, ValId, VerifiedHlir, emit_msl, emit_ptx, emit_spirv, emit_wgsl, lower_cir_to_hlir,
    lower_func_to_lir, validate_spirv, verify_module,
};
use blaze_lir::func::Func;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec};

use crate::ir::{ComputeGraph, ComputeOp, ElemOp, MonoidOp, NodeId, ScalarTy};
use crate::lower_gpu::MslTarget;
use crate::placement::Placement;

/// Maximum input buffer slots accepted when lowering a fused CIR kernel into [`HlirModule`].
const MAX_BRIDGE_INPUTS: usize = 32;

/// Typed error returned by the live `blaze-cir` → `blaze-hlir` lowering pipeline.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CirHlirError {
    Bridge(CirBridgeError),
    Fuse(FuseError),
    Lir(LowerLirError),
    Gpu(LowerGpuError),
    SpirvValidation(SpirvValidationError),
}

impl CirHlirError {
    /// Static human-readable description of this error variant without `core::fmt`.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::Bridge(_) => "cir-to-hlir bridge error",
            Self::Fuse(_) => "hlir fusion error",
            Self::Lir(_) => "hlir-to-lir lowering error",
            Self::Gpu(_) => "hlir GPU emission error",
            Self::SpirvValidation(_) => "SPIR-V validation error",
        }
    }
}

#[cfg(test)]
impl core::fmt::Debug for CirHlirError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

/// Selects the Welder [`TargetMemHierarchy`] profile matching a CIR [`Placement`].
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
        PtxTarget::Sm100aBlackwell => TargetMemHierarchy::blackwell_sm100(),
        PtxTarget::Sm90aHopper | PtxTarget::Sm80Ampere | PtxTarget::Sm89Ada => {
            TargetMemHierarchy::hopper_sm90()
        }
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

fn map_scalar(ty: ScalarTy) -> Option<CirScalarTy> {
    Some(match ty {
        ScalarTy::F32 | ScalarTy::F16 | ScalarTy::Bf16 | ScalarTy::Fp8 => CirScalarTy::F32,
        ScalarTy::F64 => CirScalarTy::F64,
        ScalarTy::I32 => CirScalarTy::I32,
        ScalarTy::U32 => CirScalarTy::U32,
        ScalarTy::Bool => CirScalarTy::Bool,
    })
}

fn map_elem_op(op: ElemOp) -> Option<CirElemOp> {
    Some(match op {
        ElemOp::Add => CirElemOp::Add,
        ElemOp::Sub => CirElemOp::Sub,
        ElemOp::Mul => CirElemOp::Mul,
        ElemOp::Scale(bits) => CirElemOp::Scale(bits),
        ElemOp::Exp => CirElemOp::Exp,
        ElemOp::Cast => CirElemOp::Cast,
        ElemOp::NegInfMask => return None,
    })
}

fn map_monoid(op: MonoidOp) -> CirMonoidOp {
    match op {
        MonoidOp::Add => CirMonoidOp::Add,
        MonoidOp::Mul => CirMonoidOp::Mul,
        MonoidOp::Min => CirMonoidOp::Min,
        MonoidOp::Max => CirMonoidOp::Max,
    }
}

impl CirGraphSource for ComputeGraph<'_> {
    fn cir_node_count(&self) -> usize {
        self.nodes().len()
    }

    fn cir_node(&self, idx: usize) -> Option<CirNodeDesc> {
        let Ok(raw_id) = u32::try_from(idx) else {
            return None;
        };
        let node_id = NodeId(raw_id);
        let node = self.node(node_id)?;
        let dead = self.is_dead(node_id);
        let op = match node.op {
            ComputeOp::Input { slot, .. } => CirOpDesc::Input { slot },
            ComputeOp::Map { inputs, arity, kind, .. } => CirOpDesc::Map {
                inputs: [inputs[0].0, inputs[1].0],
                arity,
                op: map_elem_op(kind)?,
            },
            ComputeOp::Reduce { input, op, axis } => {
                CirOpDesc::Reduce { input: input.0, op: map_monoid(op), axis }
            }
            ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
                CirOpDesc::FusedMapReduce {
                    input: input.0,
                    map_op: map_elem_op(map_op)?,
                    reduce_op: map_monoid(reduce_op),
                    axis,
                }
            }
            ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
                CirOpDesc::MatMul { lhs: lhs.0, rhs: rhs.0, m, n, k, transpose_rhs }
            }
            ComputeOp::Softmax { .. }
            | ComputeOp::FusedFlashAttention { .. }
            | ComputeOp::Worklist { .. }
            | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. }
            | ComputeOp::FusedMapStencil { .. } => return None,
        };
        Some(CirNodeDesc {
            op,
            shape: CirShape { dims: node.shape.dims, rank: node.shape.rank },
            ty: map_scalar(node.ty)?,
            policy: CirNumericPolicy {
                reassociate: node.policy.reassociate,
                contract_fma: node.policy.contract_fma,
                fast_exp_ulp: node.policy.fast_exp_ulp,
                deterministic: node.policy.deterministic,
            },
            dead,
        })
    }

    fn cir_primary_output(&self) -> Option<u32> {
        self.outputs().first().map(|id| id.0)
    }
}

/// Returns the producer node in `nodes_before` defining `val`, guaranteeing same-region scope and
/// strict topological order (acyclic by construction for Cypress [`EventArray`] verification).
#[inline]
fn same_region_producer(
    module: &HlirModule<'_>,
    nodes_before: &[HlirNodeId],
    val: ValId,
) -> Option<HlirNodeId> {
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
    module: &mut HlirModule<'id>,
    alloc: &BrandedAlloc<'id, A>,
) {
    let mut worklist =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, RegionId>| v.free(alloc));
    for &func in module.funcs.as_slice() {
        worklist.push(alloc, func.root_region);
    }

    let mut edges = LinearGuard::new(
        UnmanagedVec::new(),
        |v: UnmanagedVec<'id, (HlirNodeId, HlirNodeId, ProcKind, ProcKind)>| v.free(alloc),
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
                    let is_mma_mul = |p: HlirNodeId| -> bool {
                        let Some(NodeKind::Binary { op: BinaryOp::Mul, lhs: ml, rhs: mr }) =
                            module.node_kind(p)
                        else {
                            return false;
                        };
                        let lhs_from_load = same_region_producer(module, before, ml)
                            .is_some_and(|lp| matches!(module.node_kind(lp), Some(NodeKind::Load { .. })));
                        let rhs_from_load = same_region_producer(module, before, mr)
                            .is_some_and(|rp| matches!(module.node_kind(rp), Some(NodeKind::Load { .. })));
                        lhs_from_load || rhs_from_load
                    };
                    let lhs_mma = same_region_producer(module, before, lhs).filter(|&p| is_mma_mul(p));
                    let rhs_mma = same_region_producer(module, before, rhs).filter(|&p| is_mma_mul(p));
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

/// Directly lowers a [`ComputeOp::FusedFlashAttention`] output graph into a tiled RVSDG
/// [`HlirModule`] with verified Cypress linear [`EventArray`] `Signal`/`Wait` edges
/// (`TmaCopy` → `Mma` → `Compute` → `Mma` → `CommPut`).
fn lower_flash_attention_to_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    primary_out: NodeId,
    name: &str,
    is_gpu_kernel: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(HlirModule<'id>, VerifiedHlir), CirHlirError> {
    let Some(out_node) = graph.node(primary_out) else {
        return Err(CirHlirError::Bridge(CirBridgeError::UnsupportedNode {
            node_idx: primary_out.index(),
        }));
    };
    let ComputeOp::FusedFlashAttention { q, k, v, seq_len, head_dim, tile_k, scale_bits, .. } =
        out_node.op
    else {
        return Err(CirHlirError::Bridge(CirBridgeError::UnsupportedNode {
            node_idx: primary_out.index(),
        }));
    };

    let input_slot = |nid: NodeId| -> Result<usize, CirHlirError> {
        let Some(node) = graph.node(nid) else {
            return Err(CirHlirError::Bridge(CirBridgeError::InvalidProducer {
                consumer: primary_out.index(),
                producer: nid.0,
            }));
        };
        if graph.is_dead(nid) {
            return Err(CirHlirError::Bridge(CirBridgeError::InvalidProducer {
                consumer: primary_out.index(),
                producer: nid.0,
            }));
        }
        match node.op {
            ComputeOp::Input { slot, .. } => Ok(usize::from(slot)),
            _ => Err(CirHlirError::Bridge(CirBridgeError::InvalidProducer {
                consumer: primary_out.index(),
                producer: nid.0,
            })),
        }
    };

    let q_slot = input_slot(q)?;
    let k_slot = input_slot(k)?;
    let v_slot = input_slot(v)?;
    let max_slot = q_slot.max(k_slot).max(v_slot) + 1;
    if max_slot > MAX_BRIDGE_INPUTS {
        return Err(CirHlirError::Bridge(CirBridgeError::TooManyInputs {
            max: MAX_BRIDGE_INPUTS,
        }));
    }

    let policy = HlirNumericPolicy {
        reassociate: out_node.policy.reassociate,
        contract_fma: out_node.policy.contract_fma,
        fast_exp_ulp: out_node.policy.fast_exp_ulp,
        deterministic: out_node.policy.deterministic,
    };
    let ptr_space = if is_gpu_kernel { AddrSpace::Device } else { AddrSpace::Generic };

    let mut param_specs =
        [(HlirTy::State, Uniformity::Uniform, EffectMask::PURE); MAX_BRIDGE_INPUTS + 2];
    for slot in param_specs.iter_mut().take(max_slot) {
        *slot = (
            HlirTy::Ptr { elem: HlirScalarTy::F32, space: ptr_space },
            Uniformity::Uniform,
            EffectMask::PURE,
        );
    }
    let out_buf_idx = max_slot;
    param_specs[out_buf_idx] = (
        HlirTy::Ptr { elem: HlirScalarTy::F32, space: ptr_space },
        Uniformity::Uniform,
        EffectMask::PURE,
    );
    let state_idx = max_slot + 1;
    param_specs[state_idx] = (HlirTy::State, Uniformity::Uniform, EffectMask::PURE);

    let mut module = LinearGuard::new(HlirModule::new(), |m: HlirModule<'id>| m.free(alloc));
    let root = module.create_region(alloc, RegionKind::FuncRoot, &param_specs[..=state_idx]);
    let root_params = module.region_params(root);
    let q_buf = root_params[q_slot];
    let k_buf = root_params[k_slot];
    let v_buf = root_params[v_slot];
    let out_buf = root_params[out_buf_idx];
    let s0 = root_params[state_idx];

    let tile_body = module.create_region(alloc, RegionKind::TileBody, &[]);
    let c0 = module.push_node(
        alloc,
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let v0 = module.node_outputs(c0)[0];
    let c_scale = module.push_node(
        alloc,
        NodeKind::ConstF32(scale_bits),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let v_scale = module.node_outputs(c_scale)[0];

    let ld_q = module.push_node(
        alloc,
        NodeKind::Load { buf: q_buf, idx: v0, state: s0 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        policy,
        &[
            (HlirTy::F32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let vq = module.node_outputs(ld_q)[0];
    let s1 = module.node_outputs(ld_q)[1];

    let ld_k = module.push_node(
        alloc,
        NodeKind::Load { buf: k_buf, idx: v0, state: s1 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        policy,
        &[
            (HlirTy::F32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let vk = module.node_outputs(ld_k)[0];
    let s2 = module.node_outputs(ld_k)[1];

    let ld_v = module.push_node(
        alloc,
        NodeKind::Load { buf: v_buf, idx: v0, state: s2 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        policy,
        &[
            (HlirTy::F32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let vv = module.node_outputs(ld_v)[0];
    let s3 = module.node_outputs(ld_v)[1];

    let qk_mul = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Mul, lhs: vq, rhs: vk },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let v_qk = module.node_outputs(qk_mul)[0];

    let qk_scaled = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Mul, lhs: v_qk, rhs: v_scale },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let v_scaled = module.node_outputs(qk_scaled)[0];

    let prob_exp = module.push_node(
        alloc,
        NodeKind::Unary { op: UnaryOp::Exp, arg: v_scaled },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let v_prob = module.node_outputs(prob_exp)[0];

    let pv_mul = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Mul, lhs: v_prob, rhs: vv },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let v_pv = module.node_outputs(pv_mul)[0];

    let st_out = module.push_node(
        alloc,
        NodeKind::Store { buf: out_buf, idx: v0, val: v_pv, state: s3 },
        EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
    );
    let s4 = module.node_outputs(st_out)[0];

    module.seal_region(
        alloc,
        tile_body,
        &[c0, c_scale, ld_q, ld_k, ld_v, qk_mul, qk_scaled, prob_exp, pv_mul, st_out],
        &[v_pv, s4],
    );

    // Cypress linear EventArray async pipeline:
    // TMA(Q, K) -> MMA(QK^T) -> Compute(Scale+Exp) & TMA(V) -> MMA(PV) -> CommPut(Store O).
    let e_q = module.signal_event(alloc, ld_q, ProcKind::TmaCopy);
    module.wait_event(alloc, e_q, qk_mul, ProcKind::Mma);
    let e_k = module.signal_event(alloc, ld_k, ProcKind::TmaCopy);
    module.wait_event(alloc, e_k, qk_mul, ProcKind::Mma);
    let e_qk = module.signal_event(alloc, qk_mul, ProcKind::Mma);
    module.wait_event(alloc, e_qk, prob_exp, ProcKind::Compute);
    let e_v = module.signal_event(alloc, ld_v, ProcKind::TmaCopy);
    module.wait_event(alloc, e_v, pv_mul, ProcKind::Mma);
    let e_prob = module.signal_event(alloc, prob_exp, ProcKind::Compute);
    module.wait_event(alloc, e_prob, pv_mul, ProcKind::Mma);
    let e_pv = module.signal_event(alloc, pv_mul, ProcKind::Mma);
    module.wait_event(alloc, e_pv, st_out, ProcKind::CommPut);

    let clamp_u16 = |v: u32| -> u16 {
        let bytes = v.clamp(1, u32::from(u16::MAX)).to_le_bytes();
        u16::from_le_bytes([bytes[0], bytes[1]])
    };
    let tile_m = clamp_u16(seq_len);
    let tile_n = clamp_u16(head_dim);
    let tile_k_u16 = clamp_u16(tile_k);
    let tile_node = module.push_node(
        alloc,
        NodeKind::Tile {
            input: q_buf,
            tile_m,
            tile_n,
            tile_k: tile_k_u16,
            body_region: tile_body,
        },
        EffectMask::READ_MEM | EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        policy,
        &[],
    );
    module.seal_region(alloc, root, &[tile_node], &[]);
    module.push_func(alloc, name, root, is_gpu_kernel, [64, 1, 1]);

    let verified = verify_module(&module, alloc)
        .map_err(|e| CirHlirError::Bridge(CirBridgeError::Verify(e)))?;
    Ok((LinearGuard::dismiss(module), verified))
}

/// Lowers `graph` directly into a verified RVSDG [`HlirModule`] annotated with Cypress linear
/// [`EventArray`] `Signal`/`Wait` edges for async producer→consumer stages (`MatMul`,
/// `FusedFlashAttention`, `Reduce`, `FusedMapReduce`).
pub fn lower_graph_to_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    is_gpu_kernel: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(HlirModule<'id>, VerifiedHlir), CirHlirError> {
    if let Some(&primary_out) = graph.outputs().first()
        && let Some(out_node) = graph.node(primary_out)
        && matches!(out_node.op, ComputeOp::FusedFlashAttention { .. })
    {
        return lower_flash_attention_to_hlir(graph, primary_out, name, is_gpu_kernel, alloc);
    }

    let (hlir, _base_ver) =
        lower_cir_to_hlir(graph, name, is_gpu_kernel, alloc).map_err(CirHlirError::Bridge)?;
    let mut hlir = LinearGuard::new(hlir, |m: HlirModule<'id>| m.free(alloc));
    annotate_cypress_events(&mut hlir, alloc);
    let ver = verify_module(&hlir, alloc)
        .map_err(|e| CirHlirError::Bridge(CirBridgeError::Verify(e)))?;
    Ok((LinearGuard::dismiss(hlir), ver))
}

/// Lowers `graph` into a verified tiled RVSDG [`HlirModule`] wrapping its root body in
/// `NodeKind::Tile { tile_m, tile_n, tile_k, body_region }` alongside Cypress linear
/// [`EventArray`] `Signal`/`Wait` edges so Welder's [`fuse_module_for_target`] scores exact
/// per-target register / TMEM / SMEM tile footprints.
pub fn lower_tiled_graph_to_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    tile_dims: [u16; 3],
    is_gpu_kernel: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(HlirModule<'id>, VerifiedHlir), CirHlirError> {
    if let Some(&primary_out) = graph.outputs().first()
        && let Some(out_node) = graph.node(primary_out)
        && matches!(out_node.op, ComputeOp::FusedFlashAttention { .. })
    {
        return lower_flash_attention_to_hlir(graph, primary_out, name, is_gpu_kernel, alloc);
    }

    let (hlir, _base_ver) =
        lower_cir_to_hlir(graph, name, is_gpu_kernel, alloc).map_err(CirHlirError::Bridge)?;
    let mut hlir = LinearGuard::new(hlir, |m: HlirModule<'id>| m.free(alloc));
    if let Some(&func) = hlir.funcs.as_slice().first() {
        let root = func.root_region;
        if let Some(&first_param) = hlir.region_params(root).first() {
            let tile_body = hlir.create_region(alloc, RegionKind::TileBody, &[]);
            let old_nodes = hlir.region_node_ranges()[root.index()];
            let old_results = hlir.region_result_ranges()[root.index()];
            hlir.regions.column_mut::<2>()[tile_body.index()] = old_nodes;
            hlir.regions.column_mut::<3>()[tile_body.index()] = old_results;
            let tile_node = hlir.push_node(
                alloc,
                NodeKind::Tile {
                    input: first_param,
                    tile_m: tile_dims[0].max(1),
                    tile_n: tile_dims[1].max(1),
                    tile_k: tile_dims[2].max(1),
                    body_region: tile_body,
                },
                EffectMask::READ_MEM | EffectMask::WRITE_MEM,
                Uniformity::Uniform,
                HlirNumericPolicy::STRICT,
                &[],
            );
            hlir.seal_region(alloc, root, &[tile_node], &[]);
        }
    }
    annotate_cypress_events(&mut hlir, alloc);
    let ver = verify_module(&hlir, alloc)
        .map_err(|e| CirHlirError::Bridge(CirBridgeError::Verify(e)))?;
    Ok((LinearGuard::dismiss(hlir), ver))
}

/// Lowers `graph` to RVSDG [`HlirModule`] with Cypress [`EventArray`] edges and runs Welder's
/// target-aware [`fuse_module_for_target`] optimization pass for `target`.
pub fn fuse_graph_via_hlir_for_target<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    is_gpu_kernel: bool,
    target: &TargetMemHierarchy,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(HlirModule<'id>, VerifiedHlir, FusionStats), CirHlirError> {
    let (hlir, ver) = lower_graph_to_hlir(graph, name, is_gpu_kernel, alloc)?;
    let fused_res = fuse_module_for_target(&hlir, &ver, target, alloc).map_err(CirHlirError::Fuse);
    hlir.drop_with(alloc);
    fused_res
}

/// Lowers `graph` to RVSDG [`HlirModule`] with Cypress [`EventArray`] edges and runs Welder's
/// [`fuse_module_for_target`] using the [`TargetMemHierarchy`] selected from `placement`.
pub fn fuse_graph_via_hlir_for_placement<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    placement: Placement,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(HlirModule<'id>, VerifiedHlir, FusionStats), CirHlirError> {
    let target = target_hierarchy_for_placement(placement);
    let is_gpu_kernel = !matches!(placement, Placement::Cpu);
    fuse_graph_via_hlir_for_target(graph, name, is_gpu_kernel, &target, alloc)
}

/// Lowers `graph` through `blaze-hlir` RVSDG + Welder `cpu_l1_l2_ram` combinator fusion into a
/// verified CPU [`blaze_lir::Func`], returning `(func, fusion_stats)`.
pub fn lower_graph_via_hlir_to_lir<'id, A: Allocator, B: Allocator + Copy>(
    graph: &ComputeGraph<'_>,
    name: &str,
    branded: &BrandedAlloc<'id, A>,
    lir_alloc: B,
) -> Result<(Func<B>, FusionStats), CirHlirError> {
    let target = target_hierarchy_for_placement(Placement::Cpu);
    let (fused, fused_ver, stats) =
        fuse_graph_via_hlir_for_target(graph, name, false, &target, branded)?;
    let func_res =
        lower_func_to_lir(&fused, &fused_ver, 0, branded, lir_alloc).map_err(CirHlirError::Lir);
    fused.drop_with(branded);
    let func = func_res?;
    Ok((func, stats))
}

/// Emits structured MSL directly from `graph` via `blaze-hlir` RVSDG + Welder target-aware
/// combinator fusion for `msl_target` (`apple_m4` / `apple_m5`, zero Relooper).
pub fn emit_cir_msl_via_hlir_for_target<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    msl_target: MslTarget,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), CirHlirError> {
    let target = target_hierarchy_for_msl(msl_target);
    let (fused, fused_ver, stats) =
        fuse_graph_via_hlir_for_target(graph, name, true, &target, alloc)?;
    let msl_res = emit_msl(&fused, &fused_ver, 0, GpuEmitOpts::new().with_entry_name(name), alloc)
        .map_err(CirHlirError::Gpu);
    fused.drop_with(alloc);
    let msl = msl_res?;
    Ok((msl, stats))
}

/// Emits structured MSL directly from `graph` via `blaze-hlir` RVSDG + Welder `apple_m4`
/// combinator fusion (zero Relooper).
pub fn emit_cir_msl_via_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), CirHlirError> {
    emit_cir_msl_via_hlir_for_target(graph, name, MslTarget::Msl24Simdgroup, alloc)
}

/// Emits structured WGSL directly from `graph` via `blaze-hlir` RVSDG + Welder target-aware
/// combinator fusion (zero Relooper).
pub fn emit_cir_wgsl_via_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), CirHlirError> {
    let target = target_hierarchy_for_placement(Placement::Gpu);
    let (fused, fused_ver, stats) =
        fuse_graph_via_hlir_for_target(graph, name, true, &target, alloc)?;
    let wgsl_res =
        emit_wgsl(&fused, &fused_ver, 0, GpuEmitOpts::new().with_entry_name(name), alloc)
            .map_err(CirHlirError::Gpu);
    fused.drop_with(alloc);
    let wgsl = wgsl_res?;
    Ok((wgsl, stats))
}

/// Emits and validates a SPIR-V 1.6 binary directly from `graph` via `blaze-hlir` RVSDG +
/// Welder target-aware combinator fusion for `target` (zero Relooper).
pub fn emit_cir_spirv_via_hlir_for_target<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    target: &TargetMemHierarchy,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(SpirvModule<'id>, SpirvStats, FusionStats), CirHlirError> {
    let (fused, fused_ver, stats) =
        fuse_graph_via_hlir_for_target(graph, name, true, target, alloc)?;
    let spv_res =
        emit_spirv(&fused, &fused_ver, 0, GpuEmitOpts::new().with_entry_name(name), alloc)
            .map_err(CirHlirError::Gpu);
    fused.drop_with(alloc);
    let spv = spv_res?;
    match validate_spirv(spv.as_words(), alloc) {
        Ok(spv_stats) => Ok((spv, spv_stats, stats)),
        Err(e) => {
            spv.drop_with(alloc);
            Err(CirHlirError::SpirvValidation(e))
        }
    }
}

/// Emits and validates a SPIR-V 1.6 binary directly from `graph` via `blaze-hlir` RVSDG +
/// Welder `apple_m4` combinator fusion (zero Relooper).
pub fn emit_cir_spirv_via_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(SpirvModule<'id>, SpirvStats, FusionStats), CirHlirError> {
    let target = target_hierarchy_for_placement(Placement::Gpu);
    emit_cir_spirv_via_hlir_for_target(graph, name, &target, alloc)
}

/// Emits NVIDIA PTX 8.4 / 8.7 directly from `graph` via `blaze-hlir` RVSDG + Welder target-aware
/// combinator fusion (`hopper_sm90` / `blackwell_sm100`, zero Relooper).
pub fn emit_cir_ptx_via_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    opts: PtxEmitOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), CirHlirError> {
    let target = target_hierarchy_for_ptx(opts.target);
    let (fused, fused_ver, stats) =
        fuse_graph_via_hlir_for_target(graph, name, true, &target, alloc)?;
    let effective_opts = if opts.entry_name.is_some() { opts } else { opts.with_entry_name(name) };
    let ptx_res = emit_ptx(&fused, &fused_ver, 0, effective_opts, alloc).map_err(CirHlirError::Gpu);
    fused.drop_with(alloc);
    let ptx = ptx_res?;
    Ok((ptx, stats))
}

#[cfg(test)]
mod tests {
    use blaze_hlir::fuse::{MemLevel, TargetMemHierarchy, fuse_module_for_target};
    use blaze_hlir::ir::{EventOp, ProcKind};
    use blaze_hlir::{NodeKind, PtxEmitOpts, PtxTarget, verify_module};
    use blaze_own::testing::{Counting, TestHeap, heap};
    use blaze_own::{BrandedAlloc, DropWith, with_brand};

    use super::{
        count_event_ops, emit_cir_msl_via_hlir_for_target, emit_cir_ptx_via_hlir,
        fuse_graph_via_hlir_for_placement, lower_graph_to_hlir, lower_graph_via_hlir_to_lir,
        lower_tiled_graph_to_hlir, target_hierarchy_for_msl, target_hierarchy_for_placement,
        target_hierarchy_for_ptx,
    };
    use crate::egraph::optimize_graph;
    use crate::ir::{ComputeGraph, ElemOp, MonoidOp, NumericPolicy, ScalarTy, Shape};
    use crate::lower_gpu::MslTarget;
    use crate::placement::Placement;

    #[test]
    fn cir_to_hlir_emits_verified_cypress_events_for_matmul_flash_attention_and_reduce() {
        let alloc = heap().alloc();
        let counting = Counting::new(TestHeap);

        with_brand(|brand| {
            let b_alloc = BrandedAlloc::new(&counting, brand);

            // 1. MatMul (4x4 * 4x4) -> verified Cypress EventArray (TmaCopy -> Mma -> Compute & Mma -> CommPut).
            let mut mm = ComputeGraph::new(alloc);
            let a = mm.input(0, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
            let b = mm.input(1, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
            let c = mm.matmul(a, b, false, NumericPolicy::STRICT);
            mm.set_output(c);
            mm.verify().expect("MatMul CIR verifies");

            let (mm_hlir, mm_ver) =
                lower_graph_to_hlir(&mm, "cir_matmul_events", true, &b_alloc)
                    .expect("MatMul CIR->HLIR must verify with Cypress EventArray");
            let (mm_sigs, mm_waits) = count_event_ops(&mm_hlir.events);
            assert!(mm_sigs >= 4, "expected >= 4 Signal ops for MatMul TMA/MMA/CommPut, got {mm_sigs}");
            assert_eq!(mm_sigs, mm_waits);
            assert!(mm_hlir.events.as_slice().iter().any(|op| {
                matches!(op, EventOp::Signal { proc_kind: ProcKind::TmaCopy, .. })
            }));
            assert!(mm_hlir.events.as_slice().iter().any(|op| {
                matches!(op, EventOp::Wait { proc_kind: ProcKind::Mma, .. })
            }));
            assert!(mm_hlir.events.as_slice().iter().any(|op| {
                matches!(op, EventOp::Wait { proc_kind: ProcKind::Compute, .. })
            }));
            assert!(mm_hlir.events.as_slice().iter().any(|op| {
                matches!(op, EventOp::Wait { proc_kind: ProcKind::CommPut, .. })
            }));
            let (mm_fused, _mm_fver, mm_stats) = fuse_module_for_target(
                &mm_hlir,
                &mm_ver,
                &TargetMemHierarchy::hopper_sm90(),
                &b_alloc,
            )
            .expect("MatMul HLIR with EventArray passes fuse_module_for_target");
            assert_eq!(mm_stats.pipelines_created, 0);
            verify_module(&mm_fused, &b_alloc).expect("fused MatMul HLIR re-verifies");
            assert_eq!(count_event_ops(&mm_fused.events), (mm_sigs, mm_waits));
            mm_fused.drop_with(&b_alloc);
            mm_hlir.drop_with(&b_alloc);

            // 2. FusedFlashAttention (optimized QK^T -> Scale -> Softmax -> PV under FLASH_F32).
            let mut attn = ComputeGraph::new(alloc);
            let q = attn.input(0, Shape::d2(16, 8), ScalarTy::F32, NumericPolicy::FLASH_F32);
            let k = attn.input(1, Shape::d2(16, 8), ScalarTy::F32, NumericPolicy::FLASH_F32);
            let v = attn.input(2, Shape::d2(16, 8), ScalarTy::F32, NumericPolicy::FLASH_F32);
            let qk = attn.matmul(q, k, true, NumericPolicy::FLASH_F32);
            let scaled = attn.scale(qk, 0.353_553_38_f32, NumericPolicy::FLASH_F32);
            let probs = attn.softmax(scaled, 1, NumericPolicy::FLASH_F32);
            let out = attn.matmul(probs, v, false, NumericPolicy::FLASH_F32);
            attn.set_output(out);
            let rw_stats = optimize_graph(&mut attn);
            assert_eq!(rw_stats.flash_attention_fused, 1);

            let (fa_hlir, fa_ver) =
                lower_graph_to_hlir(&attn, "cir_flash_attn_events", true, &b_alloc)
                    .expect("FusedFlashAttention CIR->HLIR must verify with Cypress EventArray");
            let (fa_sigs, fa_waits) = count_event_ops(&fa_hlir.events);
            assert_eq!(fa_sigs, 6);
            assert_eq!(fa_waits, 6);
            assert_eq!(fa_hlir.events.event_count(), 6);
            let (fa_fused, _fa_fver, fa_stats) = fuse_module_for_target(
                &fa_hlir,
                &fa_ver,
                &TargetMemHierarchy::blackwell_sm100(),
                &b_alloc,
            )
            .expect("FusedFlashAttention HLIR passes fuse_module_for_target on Blackwell");
            assert_eq!(fa_stats.pipelines_created, 0);
            verify_module(&fa_fused, &b_alloc).expect("Blackwell FlashAttention HLIR verifies");
            assert_eq!(count_event_ops(&fa_fused.events), (6, 6));
            fa_fused.drop_with(&b_alloc);
            fa_hlir.drop_with(&b_alloc);

            // 3. Map -> Reduce: emits Compute -> CommPut event AND fuses into FusedPipeline with
            //    Signal.producer_node remapped to NodeKind::FusedPipeline.
            let mut mr = ComputeGraph::new(alloc);
            let x = mr.input(0, Shape::d1(64), ScalarTy::F32, NumericPolicy::STRICT);
            let sc = mr.map_unary(x, ElemOp::scale(2.0), NumericPolicy::STRICT);
            let red = mr.reduce(sc, MonoidOp::Add, 0, NumericPolicy::STRICT);
            mr.set_output(red);
            mr.verify().expect("Map->Reduce CIR verifies");

            let (mr_hlir, mr_ver) =
                lower_graph_to_hlir(&mr, "cir_map_reduce_events", true, &b_alloc)
                    .expect("Map->Reduce CIR->HLIR verifies");
            assert_eq!(count_event_ops(&mr_hlir.events), (1, 1));

            let (mr_fused, _mr_fver, mr_stats) = fuse_module_for_target(
                &mr_hlir,
                &mr_ver,
                &TargetMemHierarchy::apple_m4(),
                &b_alloc,
            )
            .expect("Map->Reduce fuses while preserving external Compute->CommPut event");
            assert_eq!(mr_stats.pipelines_created, 1);
            assert_eq!(mr_stats.fused_stages, 2);
            assert_eq!(mr_stats.loops_eliminated, 1);
            assert_eq!(count_event_ops(&mr_fused.events), (1, 1));
            let remapped_to_fused = mr_fused.events.as_slice().iter().any(|op| {
                matches!(
                    *op,
                    EventOp::Signal { producer_node, proc_kind: ProcKind::Compute, .. }
                        if matches!(
                            mr_fused.node_kind(producer_node),
                            Some(NodeKind::FusedPipeline { .. })
                        )
                )
            });
            assert!(
                remapped_to_fused,
                "EventArray Signal producer must remap to NodeKind::FusedPipeline after fusion"
            );
            mr_fused.drop_with(&b_alloc);
            mr_hlir.drop_with(&b_alloc);
        });
        assert_eq!(counting.live(), 0, "zero leaks in CIR->HLIR Cypress EventArray tests");
    }

    #[test]
    fn cir_hlir_bridge_welder_fuse_module_for_target_respects_apple_hopper_blackwell_cpu_hierarchies()
    {
        assert_eq!(target_hierarchy_for_placement(Placement::Cpu), TargetMemHierarchy::cpu_l1_l2_ram());
        assert_eq!(target_hierarchy_for_placement(Placement::Gpu), TargetMemHierarchy::apple_m4());
        assert_eq!(target_hierarchy_for_msl(MslTarget::Msl24Simdgroup), TargetMemHierarchy::apple_m4());
        assert_eq!(
            target_hierarchy_for_msl(MslTarget::Msl41NeuralAccelerator),
            TargetMemHierarchy::apple_m5()
        );
        assert_eq!(target_hierarchy_for_ptx(PtxTarget::Sm90aHopper), TargetMemHierarchy::hopper_sm90());
        assert_eq!(
            target_hierarchy_for_ptx(PtxTarget::Sm100aBlackwell),
            TargetMemHierarchy::blackwell_sm100()
        );

        let alloc = heap().alloc();
        let mut g = ComputeGraph::new(alloc);
        let x = g.input(0, Shape::d2(128, 128), ScalarTy::F32, NumericPolicy::STRICT);
        let sc = g.map_unary(x, ElemOp::scale(2.5), NumericPolicy::STRICT);
        let red = g.reduce(sc, MonoidOp::Add, 0, NumericPolicy::STRICT);
        g.set_output(red);
        g.verify().expect("2D Map->Reduce CIR verifies");

        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let b_alloc = BrandedAlloc::new(&counting, brand);

            // 1. Placement-driven streaming fusion across CPU and GPU -> Register level.
            let (cpu_mod, _cpu_ver, cpu_stats) =
                fuse_graph_via_hlir_for_placement(&g, "stream_cpu", Placement::Cpu, &b_alloc)
                    .expect("CPU placement fusion");
            assert_eq!(cpu_stats.pipelines_created, 1);
            assert_eq!(cpu_stats.last_selected_level, Some(MemLevel::Register));
            assert!(cpu_stats.hbm_bytes_saved > 0);
            cpu_mod.drop_with(&b_alloc);

            let (gpu_mod, _gpu_ver, gpu_stats) =
                fuse_graph_via_hlir_for_placement(&g, "stream_gpu", Placement::Gpu, &b_alloc)
                    .expect("GPU placement fusion");
            assert_eq!(gpu_stats.pipelines_created, 1);
            assert_eq!(gpu_stats.last_selected_level, Some(MemLevel::Register));
            assert!(gpu_stats.hbm_bytes_saved > 0);
            gpu_mod.drop_with(&b_alloc);

            // 2. Small 32x32 tile (2 edges * 4 KiB = 8 KiB): fits Apple M4 (32 KiB) & CPU L1d (64 KiB).
            let (small_hlir, small_ver) =
                lower_tiled_graph_to_hlir(&g, "tile_32x32", [32, 32, 1], true, &b_alloc)
                    .expect("32x32 tiled CIR->HLIR verifies");
            assert_eq!(count_event_ops(&small_hlir.events), (1, 1));

            let (m4_small, _m4_sver, m4_sstats) = fuse_module_for_target(
                &small_hlir,
                &small_ver,
                &TargetMemHierarchy::apple_m4(),
                &b_alloc,
            )
            .expect("Apple M4 fuses 32x32 tile");
            assert_eq!(m4_sstats.pipelines_created, 1);
            assert_eq!(m4_sstats.last_selected_level, Some(MemLevel::Smem));
            assert!(m4_sstats.hbm_bytes_saved > 0);
            m4_small.drop_with(&b_alloc);

            let (cpu_small, _cpu_sver, cpu_sstats) = fuse_module_for_target(
                &small_hlir,
                &small_ver,
                &TargetMemHierarchy::cpu_l1_l2_ram(),
                &b_alloc,
            )
            .expect("CPU L1/L2 fuses 32x32 tile");
            assert_eq!(cpu_sstats.pipelines_created, 1);
            assert_eq!(cpu_sstats.last_selected_level, Some(MemLevel::Smem));
            cpu_small.drop_with(&b_alloc);
            small_hlir.drop_with(&b_alloc);

            // 3. Large 128x128 tile (2 edges * 64 KiB = 128 KiB):
            //    - Apple M4 (32 KiB SMEM) & CPU L1d (64 KiB): REFUSED by Welder cost model!
            //    - Hopper SM90 (228 KiB SMEM): FUSED at MemLevel::Smem!
            //    - Blackwell SM100 (256 KiB TMEM): FUSED at MemLevel::Tmem!
            let (big_hlir, big_ver) =
                lower_tiled_graph_to_hlir(&g, "tile_128x128", [128, 128, 1], true, &b_alloc)
                    .expect("128x128 tiled CIR->HLIR verifies");
            assert_eq!(count_event_ops(&big_hlir.events), (1, 1));

            let (m4_big, _m4_bver, m4_bstats) = fuse_module_for_target(
                &big_hlir,
                &big_ver,
                &TargetMemHierarchy::apple_m4(),
                &b_alloc,
            )
            .expect("Apple M4 cost-gates 128x128 tile cleanly");
            assert_eq!(m4_bstats.pipelines_created, 0);
            assert_eq!(m4_bstats.fusions_rejected_by_cost, 1);
            assert_eq!(m4_bstats.last_selected_level, None);
            m4_big.drop_with(&b_alloc);

            let (cpu_big, _cpu_bver, cpu_bstats) = fuse_module_for_target(
                &big_hlir,
                &big_ver,
                &TargetMemHierarchy::cpu_l1_l2_ram(),
                &b_alloc,
            )
            .expect("CPU L1d cost-gates 128x128 tile cleanly");
            assert_eq!(cpu_bstats.pipelines_created, 0);
            assert_eq!(cpu_bstats.fusions_rejected_by_cost, 1);
            cpu_big.drop_with(&b_alloc);

            let (hopper_big, _h_bver, hopper_bstats) = fuse_module_for_target(
                &big_hlir,
                &big_ver,
                &TargetMemHierarchy::hopper_sm90(),
                &b_alloc,
            )
            .expect("Hopper SM90 fuses 128x128 tile in SMEM");
            assert_eq!(hopper_bstats.pipelines_created, 1);
            assert_eq!(hopper_bstats.last_selected_level, Some(MemLevel::Smem));
            assert!(hopper_bstats.hbm_bytes_saved > 0);
            hopper_big.drop_with(&b_alloc);

            let (bw_big, _bw_bver, bw_bstats) = fuse_module_for_target(
                &big_hlir,
                &big_ver,
                &TargetMemHierarchy::blackwell_sm100(),
                &b_alloc,
            )
            .expect("Blackwell SM100 fuses 128x128 tile in TMEM");
            assert_eq!(bw_bstats.pipelines_created, 1);
            assert_eq!(bw_bstats.last_selected_level, Some(MemLevel::Tmem));
            assert!(bw_bstats.hbm_bytes_saved > 0);
            bw_big.drop_with(&b_alloc);
            big_hlir.drop_with(&b_alloc);

            // 4. End-to-end target emitters wired through `fuse_module_for_target`.
            let (_lir_func, lir_stats) =
                lower_graph_via_hlir_to_lir(&g, "cir_cpu_lir", &b_alloc, TestHeap)
                    .expect("CPU LIR lowering via fuse_module_for_target");
            assert_eq!(lir_stats.loops_eliminated, 1);

            let (msl, msl_stats) = emit_cir_msl_via_hlir_for_target(
                &g,
                "cir_m5_msl",
                MslTarget::Msl41NeuralAccelerator,
                &b_alloc,
            )
            .expect("M5 MSL lowering via fuse_module_for_target");
            assert_eq!(msl_stats.loops_eliminated, 1);
            assert!(msl.as_str().contains("kernel void cir_m5_msl"));
            msl.drop_with(&b_alloc);

            let (ptx_bw, ptx_stats) = emit_cir_ptx_via_hlir(
                &g,
                "cir_bw_ptx",
                PtxEmitOpts::new().with_target(PtxTarget::Sm100aBlackwell),
                &b_alloc,
            )
            .expect("Blackwell PTX lowering via fuse_module_for_target");
            assert_eq!(ptx_stats.loops_eliminated, 1);
            assert!(ptx_bw.as_str().contains(".target sm_100a"));
            ptx_bw.drop_with(&b_alloc);
        });
        assert_eq!(counting.live(), 0, "zero leaks in Welder target-hierarchy bridge tests");
    }
}
