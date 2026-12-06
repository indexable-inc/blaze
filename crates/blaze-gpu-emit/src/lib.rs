//! Blaze-native SOTA GPU code generation & hot-reload delta producer (`blaze-gpu-emit`).
//!
//! All structured GPU emission (**Metal / MSL**, **WGSL**, **SPIR-V 1.6** + validator, and
//! **NVIDIA PTX 8.4 / 8.7**) and GPU safety verification ([`verify_safe_gpu_hlir`],
//! [`HlirGpuSafetyCert`], [`VerifiedSafeGpuHlir`]) delegate directly to [`blaze_hlir`] —
//! **ZERO Relooper** and zero flat-CFG re-structurization (Rule 24 & Rule 30).
//!
//! [`hot_gpu`] owns deterministic shader identity ([`ShaderId`]), content hashing
//! ([`ShaderContentHash`]), uniform layout hashing & field diffing ([`UniformSchemaHash`],
//! [`hash_uniform_layout`]), content-addressed binary archive keys ([`binary_archive_key`]),
//! and minimal live shader + `#[comptime]` LUT hot-reload deltas ([`compile_shader_blob`],
//! [`diff_shader_blobs`], [`diff_shader_and_const_blobs`]).
//!
//! Strictly `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero third-party deps,
//! and **zero stored allocators**.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod hot_gpu;
pub mod msl_coop;

#[cfg(test)]
mod tests;

pub use blaze_hlir::lower_gpu::{
    HlirCoopBridgeOp, HlirCoopMatmulChain, HlirCoopMatmulStage, MAX_HLIR_COOP_CHAIN_STAGES,
    MslTargetVersion, detect_hlir_coop_matmul_chain, emit_hlir_msl41_coop_chain,
};
pub use blaze_hlir::{
    DEFAULT_GPU_LOOP_FUEL, DEFAULT_MAX_SHARED_BYTES, DEFAULT_MAX_STATIC_ITERS, GpuAbiMode,
    GpuEmitOpts, GpuSafetyPolicy, HlirGpuSafetyCert, HlirVerifyError, LowerGpuError, PtxEmitOpts,
    PtxTarget, SPIRV_MAGIC, SPIRV_VERSION_1_6, SpirvModule, SpirvStats, SpirvValidationError,
    VerifiedHlir, VerifiedSafeGpuHlir, emit_msl, emit_ptx, emit_spirv, emit_wgsl, validate_spirv,
    verify_module, verify_safe_gpu_hlir,
};
pub use msl_coop::{
    MSL_STD_FLAG, MslCoopBridgeOp, MslCoopElemTy, MslCoopError, MslCoopMatmulMode,
    MslCoopMatmulSpec, MslCoopMatmulStage, MslVersion, emit_msl41_coop_matmul_chain,
};
pub use hot_gpu::{
    BINARY_ARCHIVE_KEY_DOMAIN, COMPTIME_CONST_DOMAIN, CompiledShaderBlob, ComptimeConstBlob,
    ConstTableDeltaEntry, EmitError, SHADER_CONTENT_DOMAIN, SHADER_ID_DOMAIN, ShaderBlobOpts,
    ShaderChangeKind, ShaderContentHash, ShaderDelta, ShaderDeltaEntry, ShaderId, ShaderStage,
    ShaderTarget, UNIFORM_LAYOUT_DOMAIN, UniformFieldDiff, UniformFieldDiffKind,
    UniformFieldOwned, UniformFieldSpec, UniformLayoutChange, UniformLayoutSnapshot,
    UniformLayoutSpec, UniformSchemaHash, binary_archive_key, compile_shader_blob,
    diff_shader_and_const_blobs, diff_shader_blobs, hash_uniform_layout,
};

/// Lowers a verified RVSDG [`blaze_hlir::HlirModule`] function containing a 2-stage chained
/// `Tile` matmul-bridge-matmul pipeline directly through [`emit_msl41_coop_matmul_chain`] into
/// Metal 4.1 (`-std=metal4.1`) register-resident `get_left_input_cooperative_tensor` MSL with
/// zero `threadgroup` spills.
pub fn lower_hlir_to_msl41_coop_chain<'id, A: core::alloc::Allocator>(
    module: &blaze_hlir::HlirModule<'id>,
    _verified: &VerifiedHlir,
    func_idx: usize,
    entry_name: Option<&str>,
    alloc: &blaze_own::BrandedAlloc<'id, A>,
) -> Result<blaze_own::UnmanagedString<'id>, MslCoopError> {
    let Some(func) = module.funcs.as_slice().get(func_idx) else {
        return Err(MslCoopError::InvalidSpec {
            what: "HLIR function index out of bounds for Metal 4.1 cooperative-tensor lowering",
        });
    };
    let Some(chain) = detect_hlir_coop_matmul_chain(module, func_idx) else {
        return Err(MslCoopError::InvalidSpec {
            what: "HLIR function has no valid chained Tile matmul-bridge-matmul pipeline",
        });
    };
    let [st0, st1] = chain.stages() else {
        return Err(MslCoopError::InvalidSpec {
            what: "emit_msl41_coop_matmul_chain requires a 2-stage chained HLIR Tile pipeline",
        });
    };
    let map_elem = |ty: blaze_hlir::ScalarTy| -> Result<MslCoopElemTy, MslCoopError> {
        match ty {
            blaze_hlir::ScalarTy::F32 => Ok(MslCoopElemTy::F32),
            blaze_hlir::ScalarTy::I32 => Ok(MslCoopElemTy::I32),
            _ => Err(MslCoopError::InvalidSpec {
                what: "unsupported HLIR scalar type for Metal 4.1 cooperative_tensor matmul",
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
        HlirCoopBridgeOp::Identity => MslCoopBridgeOp::None,
        HlirCoopBridgeOp::Relu => MslCoopBridgeOp::Relu,
        HlirCoopBridgeOp::ScaleSoftmax { .. } => MslCoopBridgeOp::ScaleSoftmax,
    };
    let kernel_name = entry_name.unwrap_or_else(|| {
        let n = module.func_name(func);
        if n.is_empty() { "hlir_msl41_coop_chain" } else { n }
    });
    let spec = MslCoopMatmulSpec::chained_attention(kernel_name, first, second).with_bridge(bridge);
    emit_msl41_coop_matmul_chain(&spec, alloc)
}

#[cfg(test)]
mod hlir_coop_bridge_tests {
    use blaze_hlir::{
        AddrSpace, BinaryOp, EffectMask, HlirModule, HlirTy, NodeKind, NumericPolicy, RegionKind,
        ScalarTy, Uniformity, verify_module,
    };
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, DropWith, with_brand};

    use super::lower_hlir_to_msl41_coop_chain;

    #[test]
    fn hlir_chained_tile_delegates_through_emit_msl41_coop_matmul_chain() {
        let alloc_raw = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&alloc_raw, brand);
            let mut m = HlirModule::new();
            let root = m.create_region(
                &alloc,
                RegionKind::FuncRoot,
                &[
                    (
                        HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Device },
                        Uniformity::Uniform,
                        EffectMask::PURE,
                    ),
                    (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
                ],
            );
            let in_buf = m.region_params(root)[0];
            let s0 = m.region_params(root)[1];
            let src = m.push_node(
                &alloc,
                NodeKind::Source { buf: in_buf, len: 256, elem: ScalarTy::F32, state: s0 },
                EffectMask::READ_MEM,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[
                    (
                        HlirTy::Stream { elem: ScalarTy::F32, len: 256 },
                        Uniformity::Uniform,
                        EffectMask::PURE,
                    ),
                    (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
                ],
            );
            let stream0 = m.node_outputs(src)[0];
            let s1 = m.node_outputs(src)[1];

            let t0_body = m.create_region(&alloc, RegionKind::TileBody, &[]);
            m.seal_region(&alloc, t0_body, &[], &[]);
            let tile0 = m.push_node(
                &alloc,
                NodeKind::Tile {
                    input: stream0,
                    tile_m: 16,
                    tile_n: 16,
                    tile_k: 16,
                    body_region: t0_body,
                },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(
                    HlirTy::Stream { elem: ScalarTy::F32, len: 256 },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                )],
            );
            let t0_out = m.node_outputs(tile0)[0];

            let bridge_r = m.create_region(
                &alloc,
                RegionKind::Combinator,
                &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let bx = m.region_params(bridge_r)[0];
            let zero_c = m.push_node(
                &alloc,
                NodeKind::ConstF32(0.0_f32.to_bits()),
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let relu_n = m.push_node(
                &alloc,
                NodeKind::Binary { op: BinaryOp::Max, lhs: bx, rhs: m.node_outputs(zero_c)[0] },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            m.seal_region(&alloc, bridge_r, &[zero_c, relu_n], &[m.node_outputs(relu_n)[0]]);
            let bridge_map = m.push_node(
                &alloc,
                NodeKind::Map { input: t0_out, body_region: bridge_r },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(
                    HlirTy::Stream { elem: ScalarTy::F32, len: 256 },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                )],
            );
            let bridged = m.node_outputs(bridge_map)[0];

            let t1_body = m.create_region(&alloc, RegionKind::TileBody, &[]);
            m.seal_region(&alloc, t1_body, &[], &[]);
            let tile1 = m.push_node(
                &alloc,
                NodeKind::Tile {
                    input: bridged,
                    tile_m: 16,
                    tile_n: 16,
                    tile_k: 16,
                    body_region: t1_body,
                },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(
                    HlirTy::Stream { elem: ScalarTy::F32, len: 256 },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                )],
            );
            let t1_out = m.node_outputs(tile1)[0];

            m.seal_region(&alloc, root, &[src, tile0, bridge_map, tile1], &[t1_out, s1]);
            m.push_func(&alloc, "hlir_gpu_emit_chain", root, true, [32, 1, 1]);

            let Ok(ver) = verify_module(&m, &alloc) else {
                panic!("HLIR verifies");
            };
            let Ok(msl) = lower_hlir_to_msl41_coop_chain(&m, &ver, 0, None, &alloc) else {
                panic!("HLIR lowers via emit_msl41_coop_matmul_chain");
            };
            let s = msl.as_str();
            assert!(s.contains("-std=metal4.1"));
            assert!(s.contains("is_compatible_as_left_input"));
            assert!(s.contains("get_left_input_cooperative_tensor"));
            assert!(!s.contains("threadgroup "));

            msl.drop_with(&alloc);
            m.drop_with(&alloc);
        });
        assert_eq!(alloc_raw.live(), 0, "zero leaks");
    }
}
