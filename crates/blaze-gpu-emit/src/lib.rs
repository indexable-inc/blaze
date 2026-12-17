//! Blaze-native SOTA GPU code generation & hot-reload delta producer (`blaze-gpu-emit`).
//!
//! All structured GPU emission (**Metal / MSL**, **WGSL**, **SPIR-V 1.6** + validator, and
//! **NVIDIA PTX 8.4 / 8.7**) and GPU safety verification ([`verify_safe_gpu_air`],
//! [`AirGpuSafetyCert`], [`VerifiedSafeGpuAir`]) consume Stage A [`crate::gpu`] directly.
//!
//! Stage A compute graphs also drive fusion, placement, differentiation, reference evaluation,
//! CPU LIR lowering, and FP16 MIL emission for Apple Neural Engine.
//!
//! [`hot_gpu`] owns deterministic shader identity ([`ShaderId`]), content hashing
//! ([`ShaderContentHash`]), uniform layout hashing & field diffing ([`UniformSchemaHash`],
//! [`hash_uniform_layout`]), content-addressed binary archive keys ([`binary_archive_key`]),
//! and minimal live shader + `#[comptime]` LUT hot-reload deltas ([`compile_shader_blob`],
//! [`diff_shader_blobs`], [`diff_shader_and_const_blobs`]).
//!
//! The emitter is `#![no_std]`, `#![blaze::sans_io]`, and `#![forbid(unsafe_code)]`.
//! GPU buffers use [`blaze_own::cap`] collections with an [`blaze_own::Alloc`] capability.

#![no_std]
#![feature(register_tool, custom_inner_attributes, allocator_api)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

// Unsigned ceiling division, including in const contexts. A nonzero remainder
// implies the quotient is below MAX, so the increment always fits.
macro_rules! ceil_div {
    ($value:expr, $divisor:expr) => {{
        let n = $value;
        let d = $divisor;
        n / d + if n % d == 0 { 0 } else { 1 }
    }};
}

pub mod compute_gpu;
pub mod compute_lir;
pub mod compute_lower;
pub mod compute_ptx;
pub mod diff;
pub mod egraph;
pub mod eval;
pub mod frontend;
pub mod fuse;
pub mod gpu;
pub mod hot_gpu;
pub mod lower_ane;
pub mod lower_gpu;
pub mod lower_lir;
pub mod lower_ptx;
pub mod lower_spirv;
pub mod msl_coop;
pub mod placement;
pub mod verify;

mod numeric;

/// Common ASCII identifier syntax for names inserted verbatim into shader source.
/// Backend-specific reserved words are outside this lexical check.
#[blaze::pure]
pub(crate) fn valid_gpu_identifier(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes.next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

#[cfg(test)]
#[test]
fn shader_identifiers_are_single_ascii_tokens() {
    for name in ["a", "_", "_stage2", "Kernel_0"] {
        assert!(valid_gpu_identifier(name));
    }
    for name in ["", "2stage", "entry\0", "a\nb", "a;", "x()", "aé", "a b"] {
        assert!(!valid_gpu_identifier(name));
    }
}

#[cfg(test)]
mod sim_dst;

#[cfg(test)]
mod tests;

pub use crate::gpu::{
    AirGpuModule, BoundaryMode, ComputeGraph, ComputeGraphError, ComputeNode, ComputeNodeId,
    ComputeOp, DeviceCap, ElemOp, IndexSpace, LoopletId, LoopletKind, LoopletNode, LoopletProgram,
    LoopletSimplifyStats, MonoidOp, NumericPolicy, ScalarTy, Shape, VerifiedGraph,
};
pub use compute_gpu::{
    Msl41ElemMode, MslTarget, emit_compute_msl, emit_compute_msl_for_target, emit_compute_wgsl,
    emit_looplet_msl, emit_looplet_wgsl, msl_dispatch_grid, msl_dispatch_grid_for_target,
    use_msl41_flash_attention, use_msl41_matmul, use_simd_flash_attention, use_simdgroup_matmul,
};
pub use compute_lir::{
    ComputeLirError, ComputeLirResult, lower_graph_to_lir, lower_looplet_program_to_lir,
    policy_to_lir_contract_mask,
};
pub use compute_lower::{
    ComputeAirLowerError, count_event_ops, emit_compute_msl_via_air,
    emit_compute_msl_via_air_for_target, emit_compute_ptx_via_air, emit_compute_spirv_via_air,
    emit_compute_spirv_via_air_for_target, emit_compute_wgsl_via_air, fuse_graph_for_placement,
    fuse_graph_for_target, lower_graph_to_gpu_air, lower_graph_via_air_to_lir,
    lower_tiled_graph_to_gpu_air, target_hierarchy_for_msl, target_hierarchy_for_placement,
    target_hierarchy_for_ptx,
};
pub use compute_ptx::{ComputePtxOpts, emit_compute_ptx};
pub use diff::{
    AuxInput, AuxInputKind, CotangentSeed, DiffError, DiffMode, ForwardDiffResult,
    ForwardOutputEntry, GradEntry, ReverseDiffResult, TangentInputEntry, differentiate_forward,
    differentiate_reverse, fill_aux_matrix,
};
pub use egraph::{
    AbstractExpr, AbstractExprId, AbstractExprPool, DEFAULT_LAX_TRIALS, EClassId, EGraph,
    FusionPattern, LAX_FIELD_P, LAX_FIELD_Q, LAX_OMEGA, LaxEvalError, LaxFieldEval, LaxVal,
    LaxVerifyResult, MAX_SATURATION_ROUNDS, PrefixPruner, PruneDecision, PruneReason, RewriteStats,
    discover_fusion_pattern, discover_graph_fusion_pattern, lax_mod_pow, optimize_graph,
};
pub use eval::{EvalError, EvalOutputs, eval_f32, eval_f32_verified, exp_f32};
pub use frontend::{
    CompiledCompute, FrontendError, compile_end_to_end, cost_model_from_profile,
    parse_and_lower_compute, problem_spec_for_graph, synthesize_graph_schedule,
};
pub use fuse::{
    FuseError, FusionStats, MAX_FUSED_STAGES, MAX_TILE_EDGES, MemLevel, TargetMemHierarchy,
    TileEdge, TileTrafficPlan, TrafficScore, fuse_module, fuse_module_for_target,
    propagate_tile_sizes, score_fusion_traffic, select_best_mem_level, set_connect,
};
pub use hot_gpu::{
    BINARY_ARCHIVE_KEY_DOMAIN, COMPTIME_CONST_DOMAIN, CompiledShaderBlob, ComptimeConstBlob,
    ConstTableDeltaEntry, EmitError, SHADER_CONTENT_DOMAIN, SHADER_ID_DOMAIN, ShaderBlobOpts,
    ShaderChangeKind, ShaderContentHash, ShaderDelta, ShaderDeltaEntry, ShaderId, ShaderStage,
    ShaderTarget, UNIFORM_LAYOUT_DOMAIN, UniformFieldDiff, UniformFieldDiffKind, UniformFieldOwned,
    UniformFieldSpec, UniformLayoutChange, UniformLayoutSnapshot, UniformLayoutSpec,
    UniformSchemaHash, binary_archive_key, compile_shader_blob, diff_shader_and_const_blobs,
    diff_shader_blobs, hash_uniform_layout,
};
pub use lower_ane::{
    ANE_FP16_BYTES, ANE_IOSURFACE_ROW_ALIGN, AneEmitError, AneTensorAbi, NpuIneligibleReason,
    NpuProof, ane_input_abi, ane_output_abi, ane_tensor_abi_for, check_npu_eligible, emit_ane_mil,
};
pub use lower_gpu::{
    CoopBridgeOp, CoopMatmulChain, CoopMatmulStage, GpuAbiMode, GpuEmitOpts, LowerGpuError,
    MAX_COOP_CHAIN_STAGES, MslTargetVersion, detect_coop_matmul_chain, emit_msl,
    emit_msl41_coop_chain, emit_wgsl,
};
pub use lower_lir::{LowerLirError, lower_func_to_lir};
pub use lower_ptx::{PtxEmitOpts, PtxTarget, emit_ptx};
pub use lower_spirv::{
    BLAZE_GENERATOR_ID, OP_ATOMIC_COMPARE_EXCHANGE, OP_ATOMIC_I_ADD, OP_ATOMIC_U_MIN, SPIRV_MAGIC,
    SPIRV_VERSION_1_6, SpirvModule, SpirvStats, SpirvValidationError, emit_spirv, validate_spirv,
};
pub use msl_coop::{
    MSL_STD_FLAG, MslCoopBridgeOp, MslCoopElemTy, MslCoopError, MslCoopMatmulMode,
    MslCoopMatmulSpec, MslCoopMatmulStage, MslVersion, emit_msl41_coop_matmul_chain,
};
pub use placement::{
    APPLE_M4_ANE, CoiterCardinality, CoiterCombineMode, DEFAULT_CPU_POWER_MW, DEFAULT_GPU_POWER_MW,
    DeviceCostModel, HwCapDescriptor, HwCapMatch, HwKernelCap, NpuCostModel, PPM_ONE, Placement,
    Placement3WayDecision, PlacementDecision, PlacementGoal, SparsityEstimate, choose_placement,
    choose_placement_3way, choose_placement_3way_with_caps, estimate_coiter_nnz,
    estimate_device_ns, estimate_energy_nj, estimate_npu_ns, match_hw_capability,
    match_hw_capability_with_sparsity,
};
pub use verify::{
    AirGpuSafetyCert, DEFAULT_GPU_LOOP_FUEL, DEFAULT_MAX_SHARED_BYTES, DEFAULT_MAX_STATIC_ITERS,
    GpuAirVerifyError, GpuSafetyPolicy, MAX_REGION_DEPTH, VerifiedGpuAir, VerifiedSafeGpuAir,
    is_combinator_region_kind, verify_module, verify_safe_gpu_air,
};

/// Lowers a verified RVSDG [`crate::gpu::AirGpuModule`] function containing a 2-stage chained
/// `Tile` matmul-bridge-matmul pipeline directly through [`emit_msl41_coop_matmul_chain`] into
/// Metal 4.1 (`-std=metal4.1`) register-resident `get_left_input_cooperative_tensor` MSL with
/// zero `threadgroup` spills.
pub fn lower_air_to_msl41_coop_chain(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    entry_name: Option<&str>,
) -> Result<blaze_own::cap::String, MslCoopError> using alloc: blaze_own::Alloc<'_> {
    if !verified.matches_module(module) {
        return Err(MslCoopError::InvalidSpec {
            what: "GPU AIR proof does not match module contents",
        });
    }
    let Some(func) = module.funcs.as_slice().get(func_idx) else {
        return Err(MslCoopError::InvalidSpec {
            what: "GPU AIR function index out of bounds for Metal 4.1 cooperative-tensor lowering",
        });
    };
    let Some(chain) = detect_coop_matmul_chain(module, func_idx) else {
        return Err(MslCoopError::InvalidSpec {
            what: "GPU AIR function has no valid chained Tile matmul-bridge-matmul pipeline",
        });
    };
    let [st0, st1] = chain.stages() else {
        return Err(MslCoopError::InvalidSpec {
            what: "emit_msl41_coop_matmul_chain requires a 2-stage chained GPU AIR Tile pipeline",
        });
    };
    let map_elem = |ty: crate::gpu::ScalarTy| -> Result<MslCoopElemTy, MslCoopError> {
        match ty {
            crate::gpu::ScalarTy::F16 => Ok(MslCoopElemTy::F16),
            crate::gpu::ScalarTy::Bf16 => Ok(MslCoopElemTy::BF16),
            crate::gpu::ScalarTy::F32 => Ok(MslCoopElemTy::F32),
            crate::gpu::ScalarTy::I8 => Ok(MslCoopElemTy::I8),
            crate::gpu::ScalarTy::I32 => Ok(MslCoopElemTy::I32),
            crate::gpu::ScalarTy::Bool
            | crate::gpu::ScalarTy::I16
            | crate::gpu::ScalarTy::I64
            | crate::gpu::ScalarTy::U8
            | crate::gpu::ScalarTy::U16
            | crate::gpu::ScalarTy::U32
            | crate::gpu::ScalarTy::U64
            | crate::gpu::ScalarTy::Fp8
            | crate::gpu::ScalarTy::F64 => Err(MslCoopError::InvalidSpec {
                what: "unsupported GPU AIR scalar type for Metal 4.1 cooperative_tensor matmul",
            }),
        }
    };
    let first = MslCoopMatmulStage::new(
        st0.m,
        st0.n,
        st0.k,
        map_elem(st0.input_elem)?,
        map_elem(st0.input_elem)?,
        map_elem(st0.output_elem)?,
    );
    let second = MslCoopMatmulStage::new(
        st1.m,
        st1.n,
        st1.k,
        map_elem(st1.input_elem)?,
        map_elem(st1.input_elem)?,
        map_elem(st1.output_elem)?,
    );
    let bridge = match st0.bridge_after {
        CoopBridgeOp::Identity => MslCoopBridgeOp::None,
        CoopBridgeOp::Relu => MslCoopBridgeOp::Relu,
        CoopBridgeOp::ScaleSoftmax { scale_bits } => {
            MslCoopBridgeOp::ScaleSoftmax { scale_bits: Some(scale_bits) }
        }
    };
    let kernel_name = entry_name.unwrap_or_else(|| {
        let n = module.func_name(func);
        if n.is_empty() { "air_msl41_coop_chain" } else { n }
    });
    let spec = MslCoopMatmulSpec::chained_attention(kernel_name, first, second).with_bridge(bridge);
    emit_msl41_coop_matmul_chain(&spec)
}

#[cfg(test)]
mod air_coop_bridge_tests {
    use crate::gpu::{
        AddrSpace, AirGpuModule, AirGpuTy, BinaryOp, EffectMask, NodeKind, NumericPolicy,
        RegionKind, ScalarTy, Uniformity,
    };
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{DropWith, Erased, LinearGuard, cap::String};

    use super::{lower_air_to_msl41_coop_chain, verify_module};

    #[test]
    fn air_chained_tile_delegates_through_emit_msl41_coop_matmul_chain() {
        let alloc_raw = Counting::new(TestHeap);
        let erased = Erased::new(&alloc_raw);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut module = LinearGuard::new(AirGpuModule::new(), move |m: AirGpuModule| {
                m.drop_with(alloc)
            });
            let m = &mut *module;
            let root = m.create_region(
                RegionKind::FuncRoot,
                &[
                    (
                        AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global },
                        Uniformity::Uniform,
                        EffectMask::PURE,
                    ),
                    (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
                ],
            );
            let in_buf = m.region_params(root)[0];
            let s0 = m.region_params(root)[1];
            let src = m.push_node(
                NodeKind::Source { buf: in_buf, len: 256, elem: ScalarTy::F32, state: s0 },
                EffectMask::READ_MEM,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[
                    (
                        AirGpuTy::Stream { elem: ScalarTy::F32, len: 256 },
                        Uniformity::Uniform,
                        EffectMask::PURE,
                    ),
                    (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
                ],
            );
            let stream0 = m.node_outputs(src)[0];
            let s1 = m.node_outputs(src)[1];

            let t0_body = m.create_region(RegionKind::TileBody, &[]);
            m.seal_region(t0_body, &[], &[]);
            let tile0 = m.push_node(
                NodeKind::Tile {
                    input: stream0,
                    tile_m: 16,
                    tile_n: 16,
                    tile_k: 16,
                    body_region: t0_body,
                    cute_tile: None,
                },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(
                    AirGpuTy::Stream { elem: ScalarTy::F32, len: 256 },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                )],
            );
            let t0_out = m.node_outputs(tile0)[0];

            let bridge_r = m.create_region(
                RegionKind::Combinator,
                &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let bx = m.region_params(bridge_r)[0];
            let zero_c = m.push_node(
                NodeKind::ConstF32(0.0_f32.to_bits()),
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let relu_n = m.push_node(
                NodeKind::Binary { op: BinaryOp::Max, lhs: bx, rhs: m.node_outputs(zero_c)[0] },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            m.seal_region(bridge_r, &[zero_c, relu_n], &[m.node_outputs(relu_n)[0]]);
            let bridge_map = m.push_node(
                NodeKind::Map { input: t0_out, body_region: bridge_r },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(
                    AirGpuTy::Stream { elem: ScalarTy::F32, len: 256 },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                )],
            );
            let bridged = m.node_outputs(bridge_map)[0];

            let t1_body = m.create_region(RegionKind::TileBody, &[]);
            m.seal_region(t1_body, &[], &[]);
            let tile1 = m.push_node(
                NodeKind::Tile {
                    input: bridged,
                    tile_m: 16,
                    tile_n: 16,
                    tile_k: 16,
                    body_region: t1_body,
                    cute_tile: None,
                },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(
                    AirGpuTy::Stream { elem: ScalarTy::F32, len: 256 },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                )],
            );
            let t1_out = m.node_outputs(tile1)[0];

            m.seal_region(root, &[src, tile0, bridge_map, tile1], &[t1_out, s1]);
            m.push_func("air_gpu_emit_chain", root, true, [32, 1, 1]);

            let Ok(ver) = verify_module(m) else {
                panic!("GPU AIR verifies");
            };
            let Ok(msl) = lower_air_to_msl41_coop_chain(m, &ver, 0, None) else {
                panic!("GPU AIR lowers via emit_msl41_coop_matmul_chain");
            };
            let msl = LinearGuard::new(msl, move |s: String| s.drop_with(alloc));
            let s = msl.as_str();
            assert!(s.contains("-std=metal4.1"));
            assert!(s.contains("is_compatible_as_left_input"));
            assert!(s.contains("get_left_input_cooperative_tensor"));
            assert!(!s.contains("threadgroup "));
        };
        assert_eq!(alloc_raw.live(), 0, "zero leaks");
    }
}
