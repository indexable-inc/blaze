//! Stage A AIR test suite for `blaze-gpu-emit` (zero Relooper):
//! - Direct structured **WGSL**, **MSL**, **SPIR-V 1.6** (+ structural/dominance validation),
//!   and **PTX 8.4 / 8.7** emission via `crate::gpu` and `compile_shader_blob`.
//! - Rule-74 `verify_safe_gpu_air` safety enforcement: deterministic BLAKE3 `AirGpuSafetyCert`,
//!   loud refusals on non-Pod `f64`, zero loop fuel for dynamic loops, and shared memory overflow.
//! - Deterministic `binary_archive_key` sensitivity across device name, content, and target.
//! - Zero-leak verification under `blaze_own::testing::Counting::assert_empty()` on every test.

use core::fmt;

use crate::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BarrierScope, BinaryOp, EffectMask, MonoidOp, NodeId,
    NodeKind, NumericPolicy, RegionKind, ScalarTy, Uniformity,
};
use blaze_own::{
    Alloc, DropWith, Erased, LinearGuard, cap::String,
    testing::{Counting, TestHeap},
};

use crate::{
    APPLE_M4_ANE, AneEmitError, ComputeGraph, ComputeOp, DeviceCostModel, EmitError,
    GpuAirVerifyError, GpuEmitOpts, GpuSafetyPolicy, MemLevel, Msl41ElemMode, MslCoopBridgeOp,
    MslCoopElemTy, MslCoopMatmulSpec, MslCoopMatmulStage, MslTarget, NpuIneligibleReason,
    OP_ATOMIC_COMPARE_EXCHANGE, OP_ATOMIC_I_ADD, OP_ATOMIC_U_MIN, Placement, PlacementGoal,
    PtxEmitOpts, PtxTarget, SPIRV_MAGIC, SPIRV_VERSION_1_6, ShaderBlobOpts, ShaderChangeKind,
    ShaderTarget, Shape, TargetMemHierarchy, TileEdge, TileTrafficPlan, UniformSchemaHash,
    ane_output_abi, binary_archive_key, check_npu_eligible, choose_placement,
    choose_placement_3way, compile_shader_blob, diff_shader_blobs, emit_ane_mil,
    emit_compute_msl_for_target, emit_compute_wgsl, emit_msl, emit_msl41_coop_matmul_chain,
    emit_ptx, emit_spirv, emit_wgsl, fuse_module, lower_func_to_lir, msl_dispatch_grid_for_target,
    optimize_graph, validate_spirv, verify_module, verify_safe_gpu_air,
};

/// Borrow a test buffer for an emitter that writes through core::fmt.
pub(crate) struct Sink<'s, 'a>(pub(crate) &'s mut String, pub(crate) Alloc<'a>);

impl fmt::Write for Sink<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let result = with alloc = self.1 { self.0.try_push_str(text) };
        match result {
            Ok(()) => Ok(()),
            Err(_) => Err(fmt::Error),
        }
    }
}

/// Builds a verified structured GPU compute kernel with a statically bounded `For` loop (`0..8`),
/// a uniform workgroup `Barrier`, and indexed global memory ops.
fn build_structured_compute_kernel(
    bias_f32: f32,
    static_iters: u32,
) -> AirGpuModule using alloc: Alloc<'_> {
    let mut m = AirGpuModule::new();
    let root = m.create_region(
        RegionKind::FuncRoot,
        &[
            (
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let p_in = m.region_params(root)[0];
    let p_out = m.region_params(root)[1];
    let p_uni = m.region_params(root)[2];
    let s0 = m.region_params(root)[3];

    let gid = m.push_node(
        NodeKind::GpuThreadId { axis: 0 },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Divergent, EffectMask::PURE)],
    );
    let c0 = m.push_node(
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c1 = m.push_node(
        NodeKind::ConstU32(1),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c_end = m.push_node(
        NodeKind::ConstU32(static_iters),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c_bias = m.push_node(
        NodeKind::ConstF32(bias_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );

    let ld_u = m.push_node(
        NodeKind::Load { buf: p_uni, idx: m.node_outputs(c0)[0], state: s0 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[
            (AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let u0 = m.node_outputs(ld_u)[0];
    let s1 = m.node_outputs(ld_u)[1];

    let ld_x = m.push_node(
        NodeKind::Load { buf: p_in, idx: m.node_outputs(gid)[0], state: s1 },
        EffectMask::READ_MEM,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[
            (AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Divergent, EffectMask::READ_MEM),
        ],
    );
    let x0 = m.node_outputs(ld_x)[0];
    let s2 = m.node_outputs(ld_x)[1];

    let bar = m.push_node(
        NodeKind::Barrier { state: s2, scope: BarrierScope::Workgroup },
        EffectMask::BARRIER,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::State, Uniformity::Uniform, EffectMask::BARRIER)],
    );
    let s3 = m.node_outputs(bar)[0];

    let init = m.push_node(
        NodeKind::Binary { op: BinaryOp::Add, lhs: x0, rhs: u0 },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE)],
    );

    let for_body = m.create_region(
        RegionKind::ForBody,
        &[
            (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE),
        ],
    );
    let acc_in = m.region_params(for_body)[1];
    let step_add = m.push_node(
        NodeKind::Binary { op: BinaryOp::Add, lhs: acc_in, rhs: m.node_outputs(c_bias)[0] },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE)],
    );
    m.seal_region(for_body, &[step_add], &[m.node_outputs(step_add)[0]]);

    let for_inits = m.push_val_list(&[m.node_outputs(init)[0]]);
    let for_n = m.push_node(
        NodeKind::For {
            start: m.node_outputs(c0)[0],
            end: m.node_outputs(c_end)[0],
            step: m.node_outputs(c1)[0],
            init_vals: for_inits,
            body_region: for_body,
            unroll_hint: 0,
        },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE)],
    );

    let st = m.push_node(
        NodeKind::Store {
            buf: p_out,
            idx: m.node_outputs(gid)[0],
            val: m.node_outputs(for_n)[0],
            state: s3,
        },
        EffectMask::WRITE_MEM,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::State, Uniformity::Divergent, EffectMask::WRITE_MEM)],
    );
    let s4 = m.node_outputs(st)[0];

    m.seal_region(
        root,
        &[gid, c0, c1, c_end, c_bias, ld_u, ld_x, bar, init, for_n, st],
        &[s4],
    );
    m.push_func("accum_kernel", root, true, [32, 1, 1]);
    m
}

#[test]
fn air_backends_emit_valid_wgsl_msl_spirv_and_ptx_zero_leaks() -> Result<(), EmitError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let module = LinearGuard::new(build_structured_compute_kernel(0.25, 8), |v| v.drop_with(alloc));
        let verified = verify_module(&module)
            .unwrap_or_else(|e| panic!("verify GPU AIR module: {}", e.describe()));
        let safe = verify_safe_gpu_air(&module, &verified, 0, GpuSafetyPolicy::default())
            .unwrap_or_else(|e| panic!("verify safe GPU AIR: {}", e.describe()));

        let cert = safe.cert();
        assert!(cert.digest.iter().any(|&b| b != 0), "non-zero BLAKE3 safety cert digest");
        assert_eq!(cert.uniform_barriers, 1);
        assert_eq!(cert.statically_bounded_loops, 1);
        assert_eq!(cert.fuel_instrumented_loops, 0);
        assert_eq!(cert.checked_memory_ops, 3);

        let emit_opts =
            GpuEmitOpts::new().with_entry_name("accum_kernel").with_workgroup_size(32, 1, 1);

        // 1. Direct WGSL
        let wgsl = emit_wgsl(&module, safe.verified(), safe.func_idx(), emit_opts)
            .unwrap_or_else(|e| panic!("emit WGSL: {}", e.describe()));
        assert!(wgsl.as_str().contains("@compute"));
        assert!(wgsl.as_str().contains("accum_kernel"));
        assert!(wgsl.as_str().contains("for ("));
        wgsl.free();

        // 2. Direct MSL
        let msl = emit_msl(&module, safe.verified(), safe.func_idx(), emit_opts)
            .unwrap_or_else(|e| panic!("emit MSL: {}", e.describe()));
        assert!(msl.as_str().contains("kernel void accum_kernel"));
        assert!(msl.as_str().contains("for ("));
        msl.free();

        // 3. Direct SPIR-V 1.6 + built-in validator
        let spv = emit_spirv(&module, safe.verified(), safe.func_idx(), emit_opts)
            .unwrap_or_else(|e| panic!("emit SPIR-V 1.6: {}", e.describe()));
        assert_eq!(spv.as_words()[0], SPIRV_MAGIC);
        assert_eq!(spv.as_words()[1], SPIRV_VERSION_1_6);
        let stats = validate_spirv(spv.as_words())
            .unwrap_or_else(|e| panic!("validate SPIR-V 1.6: {}", e.describe()));
        assert!(stats.word_count > 5);
        assert_eq!(stats.function_count, 1);
        assert_eq!(stats.loop_merges, 1);
        spv.free();

        // 4. Direct NVIDIA PTX 8.4 / 8.7
        for (target, version, arch) in [
            (PtxTarget::Sm80, ".version 8.4", ".target sm_80"),
            (PtxTarget::Sm89, ".version 8.4", ".target sm_89"),
            (PtxTarget::Sm90a, ".version 8.7", ".target sm_90a"),
            (PtxTarget::Sm100a, ".version 8.7", ".target sm_100a"),
        ] {
            let ptx = emit_ptx(
                &module,
                safe.verified(),
                safe.func_idx(),
                PtxEmitOpts::new()
                    .with_entry_name("accum_kernel")
                    .with_target(target)
                    .with_workgroup_size(32, 1, 1),
            )
            .unwrap_or_else(|e| panic!("emit PTX: {}", e.describe()));
            assert!(ptx.as_str().contains(version));
            assert!(ptx.as_str().contains(arch));
            assert!(ptx.as_str().contains(".visible .entry accum_kernel"));
            ptx.free();
        }

        // 5. All 4 targets via `compile_shader_blob`
        for target in
            [ShaderTarget::Wgsl, ShaderTarget::Msl, ShaderTarget::Spirv, ShaderTarget::Ptx]
        {
            let blob = compile_shader_blob(
                &module,
                &verified,
                0,
                ShaderBlobOpts::compute("bench::accum", target, "accum_kernel"),
            )?;
            assert!(!blob.source_bytes.is_empty());
            assert!(blob.safety_cert == *cert);
            blob.drop_with(erased.handle());
        }

    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn air_safety_enforces_pod_loop_fuel_and_shared_budget_zero_leaks() -> Result<(), EmitError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {

        // 1. Non-Pod `f64` buffer kernel refused loudly by `compile_shader_blob`.
        let mut f64_mod = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
        let root = f64_mod.create_region(
            RegionKind::FuncRoot,
            &[
                (
                    AirGpuTy::Ptr { elem: ScalarTy::F64, space: AddrSpace::Global },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let s0 = f64_mod.region_params(root)[1];
        f64_mod.seal_region(root, &[], &[s0]);
        f64_mod.push_func("f64_kernel", root, true, [64, 1, 1]);
        let verified_f64 = verify_module(&f64_mod)
            .unwrap_or_else(|e| panic!("verify f64 module: {}", e.describe()));

        let err = match compile_shader_blob(
            &f64_mod,
            &verified_f64,
            0,
            ShaderBlobOpts::compute("bad::f64", ShaderTarget::Wgsl, "f64_kernel"),
        ) {
            Err(err) => err,
            Ok(blob) => {
                blob.drop_with(erased.handle());
                panic!("f64 must be refused under require_pod=true");
            }
        };
        assert!(matches!(
            err,
            EmitError::Safety(GpuAirVerifyError::NonPodGpuType { ty: ScalarTy::F64, .. })
        ));

        // 2. Dynamic loop with `loop_fuel == 0` refused loudly with `ZeroLoopFuel`.
        let mut dyn_mod_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
        let dyn_mod = &mut *dyn_mod_guard;
        let root = dyn_mod.create_region(
            RegionKind::FuncRoot,
            &[
                (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
                (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let n_param = dyn_mod.region_params(root)[0];
        let s0 = dyn_mod.region_params(root)[1];
        let c0 = dyn_mod.push_node(
            NodeKind::ConstU32(0),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let c1 = dyn_mod.push_node(
            NodeKind::ConstU32(1),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let body = dyn_mod.create_region(
            RegionKind::ForBody,
            &[
                (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
                (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let acc = dyn_mod.region_params(body)[1];
        let next = dyn_mod.push_node(
            NodeKind::Binary { op: BinaryOp::Add, lhs: acc, rhs: dyn_mod.node_outputs(c1)[0] },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        dyn_mod.seal_region(body, &[next], &[dyn_mod.node_outputs(next)[0]]);
        let inits = dyn_mod.push_val_list(&[dyn_mod.node_outputs(c0)[0]]);
        let loop_n = dyn_mod.push_node(
            NodeKind::For {
                start: dyn_mod.node_outputs(c0)[0],
                end: n_param,
                step: dyn_mod.node_outputs(c1)[0],
                init_vals: inits,
                body_region: body,
                unroll_hint: 0,
            },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        dyn_mod.seal_region(root, &[c0, c1, loop_n], &[s0]);
        dyn_mod.push_func("dyn_loop", root, true, [64, 1, 1]);
        let verified_dyn = verify_module(&dyn_mod)
            .unwrap_or_else(|e| panic!("verify dyn_loop: {}", e.describe()));

        let mut zero_fuel_opts =
            ShaderBlobOpts::compute("bad::dyn_loop", ShaderTarget::Msl, "dyn_loop");
        zero_fuel_opts.safety_policy =
            GpuSafetyPolicy { loop_fuel: 0, ..GpuSafetyPolicy::default() };
        let err = match compile_shader_blob(&dyn_mod, &verified_dyn, 0, zero_fuel_opts) {
            Err(err) => err,
            Ok(blob) => {
                blob.drop_with(erased.handle());
                panic!("zero fuel on dynamic loop must fail");
            }
        };
        assert_eq!(err, EmitError::Safety(GpuAirVerifyError::ZeroLoopFuel));
        let mut fuel_opts =
            ShaderBlobOpts::compute("safe::dyn_loop", ShaderTarget::Msl, "dyn_loop");
        fuel_opts.safety_policy.loop_fuel = 1_234;
        let fueled = compile_shader_blob(&dyn_mod, &verified_dyn, 0, fuel_opts)?;
        assert_eq!(fueled.safety_cert.fuel_instrumented_loops, 1);
        assert_eq!(fueled.safety_cert.loop_fuel, Some(1_234));
        assert!(
            core::str::from_utf8(fueled.source_bytes.as_slice())
                .is_ok_and(|source| source.contains("_bz_gpu_fuel"))
        );
        fueled.drop_with(erased.handle());

        // 3. Shared buffer accounting accepts the exact budget and refuses one byte less.
        let mut shared = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
        let root = shared.create_region(
            RegionKind::FuncRoot,
            &[(
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Shared },
                Uniformity::Uniform,
                EffectMask::PURE,
            )],
        );
        shared.seal_region(root, &[], &[]);
        shared.push_func("shared_budget", root, true, [32, 1, 1]);
        let missing = verify_module(&shared)?;
        assert!(matches!(
            verify_safe_gpu_air(&shared, &missing, 0, GpuSafetyPolicy::default()),
            Err(GpuAirVerifyError::InvalidTypeOrTable { .. })
        ));
        let buf = shared.region_params(root)[0];
        shared.shared_tiles.push((buf, crate::gpu::CuteTileAnnotation {
            layout: crate::gpu::CuteLayoutAnnotation::new_2d(1, 256, 256, 1),
            swizzle: None,
            shared_bytes: 1024,
        }));
        let verified = verify_module(&shared)
            .unwrap_or_else(|e| panic!("verify shared buffer: {}", e.describe()));
        let policy = GpuSafetyPolicy { max_shared_bytes: 1024, ..GpuSafetyPolicy::default() };
        let safe = verify_safe_gpu_air(&shared, &verified, 0, policy)
            .unwrap_or_else(|e| panic!("exact shared budget: {}", e.describe()));
        assert_eq!(safe.cert().shared_memory_bytes, 1024);
        assert!(matches!(
            verify_safe_gpu_air(
                &shared,
                &verified,
                0,
                GpuSafetyPolicy { max_shared_bytes: 1023, ..policy },
            ),
            Err(GpuAirVerifyError::SharedMemoryLimitExceeded { bytes: 1024, limit: 1023 })
        ));
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn fused_streams_require_writable_sinks_and_fit_their_allocations() -> Result<(), GpuAirVerifyError> {
    use crate::gpu::{CuteLayoutAnnotation, CuteTileAnnotation, FusedSink, RangeU32};
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for (space, len) in [
            (AddrSpace::Constant, 1),
            (AddrSpace::Uniform, 1),
            (AddrSpace::Global, 5),
            (AddrSpace::Global, 1),
        ] {
            let mut m_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
            let m = &mut *m_guard;
            let u = Uniformity::Uniform;
            let pure = EffectMask::PURE;
            let elem = ScalarTy::U32;
            let root = m.create_region(RegionKind::FuncRoot, &[
                (AirGpuTy::Ptr { elem, space: AddrSpace::Shared }, u, pure),
                (AirGpuTy::Ptr { elem, space }, u, pure),
                (AirGpuTy::State, u, pure),
            ]);
            let source_buf = m.region_params(root)[0];
            let out_buf = m.region_params(root)[1];
            let state = m.region_params(root)[2];
            m.shared_tiles.push((source_buf, CuteTileAnnotation {
                layout: CuteLayoutAnnotation::new_2d(1, 4, 4, 1),
                swizzle: None,
                shared_bytes: 16,
            }));
            let pipeline = m.push_node(
                NodeKind::FusedPipeline {
                    source_buf, rhs_buf: None, len, elem, state, stages: RangeU32::EMPTY,
                    sink: FusedSink::Store { out_buf },
                },
                EffectMask::WRITE_MEM, u, NumericPolicy::STRICT,
                &[(AirGpuTy::U32, u, pure), (AirGpuTy::State, u, EffectMask::WRITE_MEM)],
            );
            m.seal_region(root, &[pipeline], &[m.node_outputs(pipeline)[1]]);
            m.push_func("stream", root, true, [1, 1, 1]);
            if space == AddrSpace::Global && len == 1 {
                let verified = verify_module(&m)?;
                let safe = verify_safe_gpu_air(&m, &verified, 0, GpuSafetyPolicy::default())?;
                assert_eq!(safe.cert().shared_memory_bytes, 16);
            } else {
                assert!(matches!(verify_module(&m), Err(GpuAirVerifyError::TypeMismatch { .. })));
            }
        }
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn binary_archive_key_is_deterministic_and_device_and_target_sensitive_zero_leaks() -> Result<(), EmitError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let m1 = LinearGuard::new(build_structured_compute_kernel(0.25, 8), |v| v.drop_with(alloc));
        let m2 = LinearGuard::new(build_structured_compute_kernel(0.50, 8), |v| v.drop_with(alloc));
        let v1 =
            verify_module(&m1).unwrap_or_else(|e| panic!("verify m1: {}", e.describe()));
        let v2 =
            verify_module(&m2).unwrap_or_else(|e| panic!("verify m2: {}", e.describe()));
        assert!(matches!(
            verify_safe_gpu_air(&m2, &v1, 0, GpuSafetyPolicy::default()),
            Err(GpuAirVerifyError::ProofMismatch)
        ));

        let msl_v1 = LinearGuard::new(compile_shader_blob(
            &m1,
            &v1,
            0,
            ShaderBlobOpts::compute("scene::pbr_cs", ShaderTarget::Msl, "pbr_main"),
        )?, |v| v.drop_with(alloc));
        let msl_v2 = LinearGuard::new(compile_shader_blob(
            &m2,
            &v2,
            0,
            ShaderBlobOpts::compute("scene::pbr_cs", ShaderTarget::Msl, "pbr_main"),
        )?, |v| v.drop_with(alloc));
        let wgsl_v1 = LinearGuard::new(compile_shader_blob(
            &m1,
            &v1,
            0,
            ShaderBlobOpts::compute("scene::pbr_cs", ShaderTarget::Wgsl, "pbr_main"),
        )?, |v| v.drop_with(alloc));

        let k_m4_a = binary_archive_key(&msl_v1, "Apple M4 Max");
        let k_m4_b = binary_archive_key(&msl_v1, "Apple M4 Max");
        let k_m3 = binary_archive_key(&msl_v1, "Apple M3 Pro");
        let k_edited = binary_archive_key(&msl_v2, "Apple M4 Max");
        let k_wgsl = binary_archive_key(&wgsl_v1, "Apple M4 Max");

        assert_eq!(k_m4_a, k_m4_b, "binary_archive_key must be deterministic");
        assert_ne!(k_m4_a, k_m3, "binary_archive_key must be device-name sensitive");
        assert_ne!(k_m4_a, k_edited, "binary_archive_key must be shader-content sensitive");
        assert_ne!(k_m4_a, k_wgsl, "binary_archive_key must be target sensitive");

        // Also confirm `diff_shader_blobs` marks edited shader with identical uniform schema as HotSwapLive.
        assert_eq!(msl_v1.uniform_schema_hash, UniformSchemaHash::NONE);
        let delta = diff_shader_blobs(
            core::slice::from_ref(&*msl_v1),
            core::slice::from_ref(&*msl_v2),
        )
        .map_err(EmitError::Allocation)?;
        assert_eq!(delta.shader_changes.len(), 1);
        assert!(matches!(delta.shader_changes.as_slice()[0].kind, ShaderChangeKind::HotSwapLive));
        delta.drop_with(erased.handle());

    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn welder_propagates_shared_tiles_and_refuses_capacity_and_register_exchange() -> Result<(), &'static str> {
    let target = TargetMemHierarchy::apple_m4();
    let mut plan = TileTrafficPlan::new([16, 16, 4]);
    let edge = plan
        .add_edge(TileEdge::new(NodeId(0), NodeId(1), 4, 4096, 2, true))
        .ok_or("one edge fits")?;
    assert!(plan.set_connect(edge, MemLevel::Smem));
    plan.propagate_tile_sizes();
    assert_eq!(plan.edges()[edge].tile_dims, [16, 16, 4]);
    let score = plan.score_fusion_traffic(&target);
    assert!(score.fits_capacity && score.profitable);
    assert_eq!(score.smem_bytes_used, 8192);
    assert_eq!(score.hbm_bytes_saved, 32_768);
    let tiny = TargetMemHierarchy { smem_bytes_per_sm: 8191, ..target };
    assert!(!plan.score_fusion_traffic(&tiny).fits_capacity);
    assert!(!plan.score_fusion_traffic(&tiny).profitable);

    assert!(plan.set_connect(edge, MemLevel::Register));
    plan.propagate_tile_sizes();
    assert!(
        !plan.score_fusion_traffic(&target).fits_capacity,
        "cross-lane exchange cannot be placed in private registers"
    );
    assert!(plan.set_connect(edge, MemLevel::Tmem));
    plan.propagate_tile_sizes();
    assert!(!plan.score_fusion_traffic(&target).fits_capacity, "M4 has no TMEM");
    assert!(plan.score_fusion_traffic(&TargetMemHierarchy::blackwell_sm100()).profitable);
    Ok(())
}

#[test]
fn welder_fuses_air_map_reduce_into_one_emitted_pipeline() -> Result<(), EmitError> {
    fn push(
        m: &mut AirGpuModule,
        kind: NodeKind,
        effects: EffectMask,
        outputs: &[AirGpuTy],
    ) -> NodeId using alloc: Alloc<'_> {
        let mut ports = [(AirGpuTy::State, Uniformity::Uniform, effects); 2];
        for (port, &ty) in ports.iter_mut().zip(outputs) {
            *port =
                (ty, Uniformity::Uniform, if ty.is_state() { effects } else { EffectMask::PURE });
        }
        m.push_node(
            kind,
            effects,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &ports[..outputs.len()],
        )
    }

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut module_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
        let module = &mut *module_guard;
        let root = module.create_region(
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
        let buf = module.region_params(root)[0];
        let state = module.region_params(root)[1];
        let stream = AirGpuTy::Stream { elem: ScalarTy::F32, len: 256 };
        let src = push(
            module,
            NodeKind::Source { buf, len: 256, elem: ScalarTy::F32, state },
            EffectMask::READ_MEM,
            &[stream, AirGpuTy::State],
        );
        let source = module.node_outputs(src)[0];
        let done = module.node_outputs(src)[1];
        let body = module.create_region(
            RegionKind::Combinator,
            &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let x = module.region_params(body)[0];
        let double = push(
            module,
            NodeKind::Binary { op: BinaryOp::Add, lhs: x, rhs: x },
            EffectMask::PURE,
            &[AirGpuTy::F32],
        );
        module.seal_region(body, &[double], &[module.node_outputs(double)[0]]);
        let map = push(
            module,
            NodeKind::Map { input: source, body_region: body },
            EffectMask::PURE,
            &[stream],
        );
        let mapped = module.node_outputs(map)[0];
        let zero =
            push(module, NodeKind::ConstF32(0), EffectMask::PURE, &[AirGpuTy::F32]);
        let init = module.node_outputs(zero)[0];
        let reduce = push(
            module,
            NodeKind::Reduce { input: mapped, op: MonoidOp::Add, init },
            EffectMask::PURE,
            &[AirGpuTy::F32],
        );
        module.seal_region(
            root,
            &[src, map, zero, reduce],
            &[module.node_outputs(reduce)[0], done],
        );
        module.push_func("welder_sum", root, true, [32, 1, 1]);
        let proof = verify_module(&module)?;
        let (fused, proof, stats) = fuse_module(&module, &proof).map_err(|crate::FuseError::Verify(err)| err)?;
        let fused = LinearGuard::new(fused, |v| v.drop_with(alloc));
        assert_eq!(stats.pipelines_created, 1);
        assert_eq!(stats.loops_eliminated, 1);
        assert!(stats.hbm_bytes_saved > 0);
        let source = emit_wgsl(&fused, &proof, 0, GpuEmitOpts::new())?;
        assert!(source.as_str().contains("welder_sum"));
        source.free();
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn msl41_bf16_relu_chain_keeps_the_handoff_in_registers_zero_leaks() -> Result<(), crate::MslCoopError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let first = MslCoopMatmulStage::new(
            16,
            32,
            16,
            MslCoopElemTy::BF16,
            MslCoopElemTy::BF16,
            MslCoopElemTy::BF16,
        );
        let second = MslCoopMatmulStage::new(
            16,
            16,
            32,
            MslCoopElemTy::BF16,
            MslCoopElemTy::BF16,
            MslCoopElemTy::F32,
        );
        let spec = MslCoopMatmulSpec::chained_attention("bf16_relu", first, second)
            .with_bridge(MslCoopBridgeOp::Relu);
        let msl = emit_msl41_coop_matmul_chain(&spec)?;
        let src = msl.as_str();
        assert!(src.contains("tensor<device bfloat"));
        assert!(src.contains("max(_bz_ct_0[_bz_i], bfloat(0))"));
        assert!(src.contains("is_compatible_as_left_input<bfloat, bfloat, float>"));
        assert!(src.contains("get_left_input_cooperative_tensor<bfloat, bfloat, float>"));
        assert!(!src.contains("threadgroup "));
        assert!(!src.contains("threadgroup_barrier"));
        msl.free();
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn rectangular_matmul_uses_msl24_simdgroups_and_graph_bound_ane_mil() -> Result<(), AneEmitError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
        let policy = NumericPolicy::RELAXED;
        let a = graph.input(0, Shape::d2(32, 16), ScalarTy::F32, policy);
        let b = graph.input(1, Shape::d2(16, 64), ScalarTy::F32, policy);
        let c = graph.matmul(a, b, false, policy);
        graph.set_output(c);
        let mut source = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
        emit_compute_msl_for_target(
            &graph,
            None,
            "rectangular_matmul",
            MslTarget::Msl24Simdgroup,
            Msl41ElemMode::FromGraph,
            &mut Sink(&mut source, alloc),
        )?;
        assert!(source.as_str().contains("simdgroup_multiply_accumulate"));

        let proof = check_npu_eligible(&graph, APPLE_M4_ANE.sram_bytes).map_err(AneEmitError::Ineligible)?;
        assert!(proof.graph_id() == graph.content_id());
        let abi = ane_output_abi(&graph, &proof, 0)?;
        assert_eq!([abi.n, abi.c, abi.h, abi.w], [1, 1, 32, 64]);
        assert_eq!(abi.row_stride_bytes, 128);
        source.clear();
        emit_ane_mil(&graph, &proof, &mut Sink(&mut source, alloc))?;
        assert!(source.as_str().starts_with("program(1.3)\n"));
        assert!(source.as_str().contains("tensor<fp16, [1, 1, 32, 64]> v2 = matmul"));
        assert!(!source.as_str().contains("tensor<fp16, [1, 64, 1, 32]>"));

        let cpu = DeviceCostModel { launch_overhead_ns: 100_000, ..DeviceCostModel::APPLE_M_CPU };
        let gpu = DeviceCostModel { launch_overhead_ns: 100_000, ..DeviceCostModel::APPLE_M_GPU };
        let decision =
            choose_placement_3way(&graph, &cpu, &gpu, &APPLE_M4_ANE, PlacementGoal::MinLatency);
        assert_eq!(decision.chosen, Placement::Npu);

        let edited = graph.scale(c, 0.5, policy);
        graph.set_output(edited);
        source.clear();
        assert!(matches!(
            emit_ane_mil(&graph, &proof, &mut Sink(&mut source, alloc)),
            Err(AneEmitError::ProofGraphMismatch)
        ));
        assert!(source.as_str().is_empty());
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn flash_attention_respects_numeric_policy_and_emits_msl41_and_wgsl_zero_leaks() -> Result<(), fmt::Error> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        for (policy, causal) in [
            (NumericPolicy::STRICT, false),
            (NumericPolicy::FLASH_F32, false),
            (NumericPolicy::FLASH_F32, true),
        ] {
            let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
            let q = graph.input(0, Shape::d2(128, 32), ScalarTy::F32, policy);
            let k = graph.input(1, Shape::d2(128, 32), ScalarTy::F32, policy);
            let v = graph.input(2, Shape::d2(128, 32), ScalarTy::F32, policy);
            let qk = graph.matmul(q, k, true, policy);
            let scaled = graph.scale(qk, 0.125, policy);
            let masked = if causal { graph.causal_mask(scaled, policy) } else { scaled };
            let probs = graph.softmax(masked, 1, policy);
            let output = graph.matmul(probs, v, false, policy);
            graph.set_output(output);
            assert!(graph.verify().is_ok(), "attention input graph");
            let stats = optimize_graph(&mut graph);
            assert!(graph.verify().is_ok(), "optimized attention graph");
            if policy == NumericPolicy::STRICT {
                assert_eq!(stats.flash_attention_fused, 0);
                assert!(stats.refused_by_numeric_contract > 0);
                assert!(matches!(graph.node(output).map(|node| node.op), Some(ComputeOp::MatMul { .. })));
                continue;
            }
            assert_eq!(stats.flash_attention_fused, 1);
            assert!(matches!(graph.node(output).map(|node| node.op),
                Some(ComputeOp::FusedFlashAttention { causal: actual_causal, seq_len: 128, head_dim: 32, scale_bits, .. })
                    if actual_causal == causal && scale_bits == 0.125_f32.to_bits()));
            let mut source = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
            emit_compute_msl_for_target(
                &graph,
                None,
                "attention",
                MslTarget::Msl41NeuralAccelerator,
                Msl41ElemMode::FromGraph,
                &mut Sink(&mut source, alloc),
            )?;
            assert!(source.as_str().contains("matmul2d"));
            assert!(source.as_str().contains("cooperative_tensor"));
            assert_eq!(source.as_str().contains("threadgroup "), causal);
            assert_eq!(source.as_str().contains("threadgroup_barrier"), causal);
            let (groups, threads) = msl_dispatch_grid_for_target(
                &graph,
                None,
                MslTarget::Msl41NeuralAccelerator,
                Msl41ElemMode::FromGraph,
                3,
            );
            assert_eq!(groups, [if causal { 4 } else { 1 }, 3, 1]);
            assert_eq!(threads, [if causal { 128 } else { 256 }, 1, 1]);
            source.clear();
            emit_compute_wgsl(&graph, None, "attention", &mut Sink(&mut source, alloc))?;
            assert!(source.as_str().contains("@compute"));
            assert!(source.as_str().contains("workgroupBarrier"));
        }
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn placement_accounts_for_launch_transfer_and_npu_eligibility_zero_leaks() -> Result<(), crate::ComputeGraphError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for (dim, ty, expected) in [
            (4, ScalarTy::F32, Placement::Cpu),
            (1024, ScalarTy::F32, Placement::Gpu),
            (4, ScalarTy::F64, Placement::Cpu),
        ] {
            let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
            let policy = NumericPolicy::STRICT;
            let a = graph.input(0, Shape::d2(dim, dim), ty, policy);
            let b = graph.input(1, Shape::d2(dim, dim), ty, policy);
            let product = graph.matmul(a, b, false, policy);
            graph.set_output(product);
            let _verified = graph.verify()?;
            let cpu = DeviceCostModel::APPLE_M_CPU;
            let gpu = DeviceCostModel::APPLE_M_GPU;
            let decision = choose_placement(&graph, &cpu, &gpu);
            assert_eq!(decision.chosen, expected);
            let discrete = DeviceCostModel { unified_memory: false, transfer_bw_gb_s: 32, ..gpu };
            assert!(
                choose_placement(&graph, &cpu, &discrete).gpu_est_ns > decision.gpu_est_ns,
                "host/device transfer adds latency with identical compute and launch costs"
            );
            let three_way =
                choose_placement_3way(&graph, &cpu, &gpu, &APPLE_M4_ANE, PlacementGoal::MinLatency);
            if ty == ScalarTy::F64 {
                assert!(matches!(
                    three_way.npu_ineligible,
                    Some(NpuIneligibleReason::UnsupportedScalarTy { ty: ScalarTy::F64, .. })
                ));
                assert_eq!(three_way.npu_est_ns, None);
                assert_ne!(three_way.chosen, Placement::Npu);
            } else {
                assert!(three_way.npu_ineligible.is_none(), "F32 converts to the ANE FP16 ABI");
                assert!(three_way.npu_est_ns.is_some());
            }
        }
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn device_atomics_emit_exact_msl_ptx_and_spirv_instructions_zero_leaks() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut m = AirGpuModule::new();
        let root = m.create_region(
            RegionKind::FuncRoot,
            &[
                (
                    AirGpuTy::Ptr { elem: ScalarTy::U32, space: AddrSpace::Global },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (
                    AirGpuTy::Ptr { elem: ScalarTy::U64, space: AddrSpace::Global },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (
                    AirGpuTy::Ptr { elem: ScalarTy::U32, space: AddrSpace::Global },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (
                    AirGpuTy::Ptr { elem: ScalarTy::U64, space: AddrSpace::Global },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
                (AirGpuTy::U64, Uniformity::Uniform, EffectMask::PURE),
                (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let params = m.region_params(root);
        let p_u32 = params[0];
        let p_u64 = params[1];
        let p_out_u32 = params[2];
        let p_out_u64 = params[3];
        let v_u32 = params[4];
        let v_u64 = params[5];
        let s0 = params[6];

        let rw = EffectMask::READ_MEM | EffectMask::WRITE_MEM;
        let gid = m.push_node(
            NodeKind::GpuThreadId { axis: 0 },
            EffectMask::PURE,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Divergent, EffectMask::PURE)],
        );
        let idx = m.node_outputs(gid)[0];

        let c_des = m.push_node(
            NodeKind::ConstU32(42),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let desired = m.node_outputs(c_des)[0];

        let a_add32 = m.push_node(
            NodeKind::AtomicAddU32 { buf: p_u32, idx, val: v_u32, state: s0 },
            rw,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[
                (AirGpuTy::U32, Uniformity::Divergent, rw),
                (AirGpuTy::State, Uniformity::Divergent, rw),
            ],
        );
        let old_add32 = m.node_outputs(a_add32)[0];
        let s1 = m.node_outputs(a_add32)[1];

        let a_min32 = m.push_node(
            NodeKind::AtomicMinU32 { buf: p_u32, idx, val: old_add32, state: s1 },
            rw,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[
                (AirGpuTy::U32, Uniformity::Divergent, rw),
                (AirGpuTy::State, Uniformity::Divergent, rw),
            ],
        );
        let old_min32 = m.node_outputs(a_min32)[0];
        let s2 = m.node_outputs(a_min32)[1];

        let a_cas32 = m.push_node(
            NodeKind::AtomicCasU32 {
                buf: p_u32,
                idx,
                expected: old_min32,
                desired,
                state: s2,
            },
            rw,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[
                (AirGpuTy::U32, Uniformity::Divergent, rw),
                (AirGpuTy::State, Uniformity::Divergent, rw),
            ],
        );
        let old_cas32 = m.node_outputs(a_cas32)[0];
        let s3 = m.node_outputs(a_cas32)[1];

        let a_add64 = m.push_node(
            NodeKind::AtomicAddU64 { buf: p_u64, idx, val: v_u64, state: s3 },
            rw,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[
                (AirGpuTy::U64, Uniformity::Divergent, rw),
                (AirGpuTy::State, Uniformity::Divergent, rw),
            ],
        );
        let old_add64 = m.node_outputs(a_add64)[0];
        let s4 = m.node_outputs(a_add64)[1];

        let a_min64 = m.push_node(
            NodeKind::AtomicMinU64 { buf: p_u64, idx, val: old_add64, state: s4 },
            rw,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[
                (AirGpuTy::U64, Uniformity::Divergent, rw),
                (AirGpuTy::State, Uniformity::Divergent, rw),
            ],
        );
        let old_min64 = m.node_outputs(a_min64)[0];
        let s5 = m.node_outputs(a_min64)[1];

        let st32 = m.push_node(
            NodeKind::Store { buf: p_out_u32, idx, val: old_cas32, state: s5 },
            EffectMask::WRITE_MEM,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[(AirGpuTy::State, Uniformity::Divergent, EffectMask::WRITE_MEM)],
        );
        let s6 = m.node_outputs(st32)[0];

        let st64 = m.push_node(
            NodeKind::Store { buf: p_out_u64, idx, val: old_min64, state: s6 },
            EffectMask::WRITE_MEM,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[(AirGpuTy::State, Uniformity::Divergent, EffectMask::WRITE_MEM)],
        );
        let s7 = m.node_outputs(st64)[0];

        m.seal_region(
            root,
            &[gid, c_des, a_add32, a_min32, a_cas32, a_add64, a_min64, st32, st64],
            &[s7],
        );
        m.push_func("atomic_ops_kernel", root, true, [64, 1, 1]);

        let verified = verify_module(&m)
            .unwrap_or_else(|e| panic!("verify atomic module: {}", e.describe()));
        let safe = verify_safe_gpu_air(&m, &verified, 0, GpuSafetyPolicy::default())
            .unwrap_or_else(|e| panic!("verify safe atomic module: {}", e.describe()));
        assert_eq!(safe.cert().checked_memory_ops, 7);

        let emit_opts = GpuEmitOpts::new()
            .with_entry_name("atomic_ops_kernel")
            .with_workgroup_size(64, 1, 1);

        // 1. Metal 3.2 MSL: exact atomic_fetch_add_explicit / atomic_fetch_min_explicit / CAS
        let msl = emit_msl(&m, safe.verified(), safe.func_idx(), emit_opts)
            .unwrap_or_else(|e| panic!("emit MSL atomics: {}", e.describe()));
        assert!(
            msl.as_str()
                .contains("atomic_fetch_add_explicit(reinterpret_cast<device atomic_uint*>"),
            "MSL missing u32 atomic_fetch_add_explicit:\n{}",
            msl.as_str()
        );
        assert!(
            msl.as_str()
                .contains("atomic_fetch_min_explicit(reinterpret_cast<device atomic_uint*>"),
            "MSL missing u32 atomic_fetch_min_explicit:\n{}",
            msl.as_str()
        );
        assert!(
            msl.as_str()
                .contains("atomic_fetch_add_explicit(reinterpret_cast<device atomic_ulong*>"),
            "MSL missing u64 atomic_fetch_add_explicit:\n{}",
            msl.as_str()
        );
        assert!(
            msl.as_str()
                .contains("atomic_fetch_min_explicit(reinterpret_cast<device atomic_ulong*>"),
            "MSL missing u64 atomic_fetch_min_explicit:\n{}",
            msl.as_str()
        );
        assert!(
            msl.as_str().contains(
                "atomic_compare_exchange_weak_explicit(reinterpret_cast<device atomic_uint*>"
            ),
            "MSL missing u32 atomic_compare_exchange_weak_explicit:\n{}",
            msl.as_str()
        );
        msl.free();

        // 2. PTX 8.4: exact atom.global.{add,min,cas}.{u32,u64,b32} instructions
        let ptx = emit_ptx(
            &m,
            safe.verified(),
            safe.func_idx(),
            PtxEmitOpts::new().with_target(PtxTarget::Sm80).with_entry_name("atomic_ops_kernel"),
        )
        .unwrap_or_else(|e| panic!("emit PTX atomics: {}", e.describe()));
        assert!(
            ptx.as_str().contains("atom.global.add.u32 "),
            "PTX missing atom.global.add.u32:\n{}",
            ptx.as_str()
        );
        assert!(
            ptx.as_str().contains("atom.global.min.u32 "),
            "PTX missing atom.global.min.u32:\n{}",
            ptx.as_str()
        );
        assert!(
            ptx.as_str().contains("atom.global.add.u64 "),
            "PTX missing atom.global.add.u64:\n{}",
            ptx.as_str()
        );
        assert!(
            ptx.as_str().contains("atom.global.min.u64 "),
            "PTX missing atom.global.min.u64:\n{}",
            ptx.as_str()
        );
        assert!(
            ptx.as_str().contains("atom.global.cas.b32 "),
            "PTX missing atom.global.cas.b32:\n{}",
            ptx.as_str()
        );
        ptx.free();

        // 3. SPIR-V 1.6: exact OpAtomicIAdd / OpAtomicUMin / OpAtomicCompareExchange + Int64Atomics
        let spv = emit_spirv(&m, safe.verified(), safe.func_idx(), emit_opts)
            .unwrap_or_else(|e| panic!("emit SPIR-V atomics: {}", e.describe()));
        let stats = validate_spirv(spv.as_words())
            .unwrap_or_else(|e| panic!("validate SPIR-V atomics: {}", e.describe()));
        assert!(stats.word_count > 5);

        let words = spv.as_words();
        let mut at = 5usize;
        let mut atomic_add_count = 0usize;
        let mut atomic_min_count = 0usize;
        let mut atomic_cas_count = 0usize;
        let mut has_int64_atomics_cap = false;
        while at < words.len() {
            let hdr = words[at];
            let wc = crate::numeric::u32_to_usize(hdr >> 16);
            let op = crate::numeric::u32_low_u16(hdr);
            if op == 17 && wc == 2 && words[at + 1] == 12 {
                has_int64_atomics_cap = true;
            }
            if op == OP_ATOMIC_I_ADD {
                assert_eq!(wc, 7, "OpAtomicIAdd must encode 7 words");
                atomic_add_count += 1;
            } else if op == OP_ATOMIC_U_MIN {
                assert_eq!(wc, 7, "OpAtomicUMin must encode 7 words");
                atomic_min_count += 1;
            } else if op == OP_ATOMIC_COMPARE_EXCHANGE {
                assert_eq!(wc, 9, "OpAtomicCompareExchange must encode 9 words");
                atomic_cas_count += 1;
            }
            at += wc;
        }
        assert!(has_int64_atomics_cap, "SPIR-V missing OpCapability Int64Atomics (12)");
        assert_eq!(atomic_add_count, 2, "expected u32 and u64 OpAtomicIAdd");
        assert_eq!(atomic_min_count, 2, "expected u32 and u64 OpAtomicUMin");
        assert_eq!(atomic_cas_count, 1, "expected u32 OpAtomicCompareExchange");
        spv.free();

        // 4. Loud refusals on unsupported targets (Rule 3: zero silent fallbacks)
        if let Ok(source) = emit_wgsl(&m, safe.verified(), safe.func_idx(), emit_opts) {
            source.free();
            m.free();
            panic!("WGSL must refuse u64/device atomics loudly");
        }
        assert!(
            lower_func_to_lir(&m, safe.verified(), safe.func_idx(), &counting).is_err(),
            "CPU LIR lowering must refuse device atomics loudly"
        );

        m.free();
    }
    counting.assert_empty();
}

#[test]
fn device_atomics_verifier_rejects_constant_addrspace_and_type_mismatch_zero_leaks() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut m = AirGpuModule::new();
        let root = m.create_region(
            RegionKind::FuncRoot,
            &[
                (
                    AirGpuTy::Ptr { elem: ScalarTy::U64, space: AddrSpace::Constant },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (AirGpuTy::U64, Uniformity::Uniform, EffectMask::PURE),
                (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let idx0 = m.push_node(
            NodeKind::ConstU32(0),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let rw = EffectMask::READ_MEM | EffectMask::WRITE_MEM;
        let params = m.region_params(root);
        let bad = m.push_node(
            NodeKind::AtomicMinU64 {
                buf: params[0],
                idx: m.node_outputs(idx0)[0],
                val: params[1],
                state: params[2],
            },
            rw,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[
                (AirGpuTy::U64, Uniformity::Uniform, rw),
                (AirGpuTy::State, Uniformity::Uniform, rw),
            ],
        );
        m.seal_region(root, &[idx0, bad], &[m.node_outputs(bad)[1]]);
        m.push_func("bad_const_atomic", root, true, [32, 1, 1]);

        assert!(
            matches!(verify_module(&m), Err(GpuAirVerifyError::TypeMismatch { .. })),
            "verifier must refuse AtomicMinU64 on AddrSpace::Constant"
        );
        m.free();
    }
    counting.assert_empty();
}

#[test]
fn divergent_while_cannot_reenter_a_condition_barrier() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut m = AirGpuModule::new();
        let u = Uniformity::Uniform;
        let state = (AirGpuTy::State, u, EffectMask::PURE);
        let root = m.create_region(RegionKind::FuncRoot, &[
            state, (AirGpuTy::BOOL, Uniformity::Divergent, EffectMask::PURE),
        ]);
        let cond_region = m.create_region(RegionKind::WhileCond, &[]);
        let body_region = m.create_region(RegionKind::WhileBody, &[]);
        let token = m.region_params(root)[0];
        let cond = m.region_params(root)[1];
        let barrier = m.push_node(
            NodeKind::Barrier { state: token, scope: BarrierScope::Workgroup },
            EffectMask::BARRIER, u, NumericPolicy::STRICT, &[state],
        );
        m.seal_region(cond_region, &[barrier], &[cond]);
        m.seal_region(body_region, &[], &[]);
        let loop_node = m.push_node(
            NodeKind::While { init_vals: crate::gpu::RangeU32::EMPTY, cond_region, body_region },
            EffectMask::BARRIER, u, NumericPolicy::STRICT, &[],
        );
        m.seal_region(root, &[loop_node], &[]);
        m.push_func("reentry", root, true, [32, 1, 1]);
        assert!(matches!(
            verify_module(&m),
            Err(GpuAirVerifyError::NonUniformBarrier { region, node })
                if region == cond_region && node == barrier
        ));
        m.free();
    }
    counting.assert_empty();
}

#[test]
fn portable_buffers_reject_boolean_elements() -> Result<(), GpuAirVerifyError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut m_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
        let m = &mut *m_guard;
        let ptr = AirGpuTy::Ptr { elem: ScalarTy::Bool, space: AddrSpace::Global };
        let root = m.create_region(RegionKind::FuncRoot, &[(ptr, Uniformity::Uniform, EffectMask::PURE)]);
        m.seal_region(root, &[], &[]);
        m.push_func("bool_buffer", root, true, [1, 1, 1]);
        let proof = verify_module(&m)?;
        assert!(matches!(
            verify_safe_gpu_air(&m, &proof, 0, GpuSafetyPolicy::default()),
            Err(GpuAirVerifyError::NonPodGpuType { ty: ScalarTy::Bool, .. })
        ));
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn ane_reduction_reserves_padded_rows_before_reshape() -> Result<(), NpuIneligibleReason> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for (axis, required) in [(0, 192_u64), (1, 320_u64)] {
            let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
            let policy = NumericPolicy::STRICT;
            let input = graph.input(0, Shape::d2(2, 3), ScalarTy::F16, policy);
            let result = graph.reduce(input, MonoidOp::Add, axis, policy);
            graph.set_output(result);
            assert_eq!(check_npu_eligible(&graph, required)?.required_sram_bytes(), required);
            assert!(matches!(
                check_npu_eligible(&graph, required - 1),
                Err(NpuIneligibleReason::ExceedsSramBudget { .. })
            ));
        }
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn lir_extrema_propagate_nan_and_keep_the_right_operand_on_ties() -> Result<(), crate::ComputeLirError> {
    use blaze_lir::flags::FloatCond;
    use blaze_lir::op::Op;

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for (op, cmp) in [(MonoidOp::Min, FloatCond::Olt), (MonoidOp::Max, FloatCond::Ogt)] {
            let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
            let input = graph.input(0, Shape::d2(2, 4), ScalarTy::F32, NumericPolicy::STRICT);
            let out = graph.reduce(input, op, 1, NumericPolicy::STRICT);
            graph.set_output(out);
            let lowered = crate::lower_graph_to_lir(&graph, None, &counting)?;
            let view = lowered.func.view();
            let conditions = (0..view.len())
                .filter(|&i| view.op(i) == Op::Fcmp)
                .map(|i| view.operands(i).float_cond());
            assert!(conditions.eq([cmp, FloatCond::Uno]));
            assert!(!(0..view.len()).any(|i| matches!(view.op(i), Op::FminNum | Op::FmaxNum)));
            assert!(op.combine_f32(f32::NAN, 1.0).is_nan());
            assert!(op.combine_f32(1.0, f32::NAN).is_nan());
            assert_eq!(op.combine_f32(0.0, -0.0).to_bits(), (-0.0_f32).to_bits());
        }
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn stencil_indices_preserve_full_width_extents() {
    use crate::gpu::BoundaryMode::{Clamp, Neumann, Wrap};
    const EDGE: usize = Neumann.resolve_index(i32::MAX, 1 << 30);
    assert_eq!(EDGE, 0);
    assert_eq!(Wrap.resolve_index(-1, u32::MAX), 4_294_967_294usize);
    assert_eq!(Clamp.resolve_index(17, u32::MAX), 17);
    assert_eq!(Neumann.resolve_index(i32::MIN, u32::MAX), 2_147_483_647usize);
    assert_eq!(Neumann.resolve_index_wide(4_294_967_295, u32::MAX), 4_294_967_294usize);
    assert_eq!(Wrap.resolve_index_wide(i64::MIN, 0), 0);
}

#[test]
fn looplet_folds_preserve_zero_sign_and_exceptional_products() -> Result<(), &'static str> {
    use crate::{ElemOp, LoopletKind, LoopletProgram};
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut p = LinearGuard::new(LoopletProgram::new(), |v| v.drop_with(alloc));
        let x = p.lookup(0, 4, 0, 1, 0);
        let zero = p.run(0, 4, 0.0);
        let neg_zero = p.run(0, 4, -0.0);
        let inf = p.run(0, 4, f32::INFINITY);
        for (a, b, op) in [
            (x, zero, ElemOp::Mul), (zero, x, ElemOp::Mul),
            (x, zero, ElemOp::Add), (zero, x, ElemOp::Add),
            (x, neg_zero, ElemOp::Sub), (x, x, ElemOp::Sub),
        ] {
            let result = p.coiterate(a, b, op);
            assert!(matches!(p.node(result).ok_or("missing looplet")?.kind, LoopletKind::Thunk { .. }));
        }
        let scale = p.thunk_unary(0, 4, ElemOp::scale(0.0), x);
        assert!(p.simplify(scale) == scale);
        let cast = p.thunk_unary(0, 4, ElemOp::Cast, inf);
        assert!(p.simplify(cast) == cast);
        let product = p.coiterate(inf, zero, ElemOp::Mul);
        assert!(p.node(product).ok_or("missing looplet")?.kind.run_value().is_some_and(f32::is_nan));
        let neg = p.thunk_unary(0, 4, ElemOp::scale(-1.0), zero);
        let folded = p.simplify(neg);
        assert_eq!(
            p.node(folded).ok_or("missing looplet")?.kind.run_value().map(f32::to_bits),
            Some(0x8000_0000),
        );
        let spike = p.spike(0, 4, zero, -0.0);
        let distinct = p.simplify(spike);
        assert!(matches!(p.node(distinct).ok_or("missing looplet")?.kind, LoopletKind::Spike { tail_bits: 0x8000_0000, .. }));
        let left = p.run(0, 2, 1.0);
        let right = p.run(2, 4, 2.0);
        let sequence = p.sequence(0, 4, 2, left, right);
        let body = p.run(0, 3, 1.0);
        let spike = p.spike(0, 4, body, 9.0);
        let product = p.coiterate(sequence, spike, ElemOp::Mul);
        let LoopletKind::Sequence { first, split: 2, .. } = p.node(product).ok_or("missing looplet")?.kind else {
            return Err("expected a split at the original sequence boundary");
        };
        assert_eq!(p.node(first).ok_or("missing looplet")?.kind.run_value(), Some(1.0));
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn evaluator_rounds_half_casts_once_including_subnormals() -> Result<(), crate::EvalError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
        let policy = NumericPolicy::STRICT;
        let x = graph.input(0, Shape::d1(9), ScalarTy::F32, policy);
        for ty in [ScalarTy::F16, ScalarTy::Bf16] {
            let cast = graph.cast(x, ty, policy);
            graph.add_output(cast);
        }
        let input = [
            -0.0, f32::from_bits(0x7f80_0001), 65_520.0,
            f32::from_bits(0x3300_0000), f32::from_bits(0x3300_0001),
            f32::from_bits(0x3f80_1000), f32::from_bits(0x3f80_3000),
            f32::from_bits(0x3f80_8000), f32::from_bits(0x3f81_8000),
        ];
        let result = LinearGuard::new(crate::eval_f32(&graph, &[&input])?, |v| v.drop_with(alloc));
        let (Some(half), Some(bf)) = (result.output(0), result.output(1)) else {
            panic!("expected both F16 and BF16 outputs");
        };
        for out in [half, bf] {
            assert_eq!(out[0].to_bits(), 0x8000_0000);
            assert!(out[1].is_nan());
        }
        assert_eq!(half[2], f32::INFINITY);
        assert_eq!(half[3].to_bits(), 0);
        assert_eq!(half[4].to_bits(), 0x3380_0000);
        assert_eq!(half[5], 1.0);
        assert_eq!(half[6].to_bits(), 0x3f80_4000);
        assert_eq!(bf[7], 1.0);
        assert_eq!(bf[8].to_bits(), 0x3f82_0000);
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn map_fusion_cannot_hide_invalid_arity_or_mask_rank() {
    use crate::{BoundaryMode, ComputeGraphError, ComputeNode, ElemOp};
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let policy = NumericPolicy::STRICT;
        let mut graph = ComputeGraph::new();
        let x = graph.input(0, Shape::d2(2, 4), ScalarTy::F32, policy);
        let invalid = graph.map_unary(x, ElemOp::Sub, policy);
        let r = graph.reduce(invalid, MonoidOp::Add, 0, policy);
        let s = graph.stencil2d(invalid, 1, BoundaryMode::Clamp, policy);
        graph.add_output(r);
        graph.add_output(s);
        let stats = optimize_graph(&mut graph);
        assert_eq!((stats.map_reduce_fused, stats.map_stencil_fused), (0, 0));
        assert!(matches!(graph.verify(), Err(ComputeGraphError::InvalidArity { .. })));
        graph.free();

        let mut graph = ComputeGraph::new();
        let input = graph.input(0, Shape::d1(4), ScalarTy::F32, policy);
        let masked = graph.push_node(ComputeNode {
            op: ComputeOp::FusedMapReduce {
                input, map_op: ElemOp::NegInfMask, reduce_op: MonoidOp::Add, axis: 0,
            },
            shape: Shape::scalar(),
            ty: ScalarTy::F32,
            policy,
        });
        graph.set_output(masked);
        assert!(matches!(graph.verify(), Err(ComputeGraphError::InvalidRank { rank: 1, .. })));
        graph.free();
    }
    counting.assert_empty();
}

#[test]
fn direct_emitters_refuse_unimplemented_casts_before_writing_any_shader() -> Result<(), crate::ComputeGraphError> {
    use crate::{BoundaryMode, ComputeNode, ComputePtxOpts, ElemOp, emit_compute_msl, emit_compute_ptx};
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let policy = NumericPolicy::STRICT;
        let shape = Shape::d2(2, 4);
        let mut src = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
        for ty in [ScalarTy::F16, ScalarTy::Bf16, ScalarTy::Fp8, ScalarTy::F64, ScalarTy::F32] {
            let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
            let input = graph.input(0, shape, ScalarTy::F32, policy);
            let cast = graph.cast(input, ty, policy);
            let reduce = graph.push_node(ComputeNode {
                op: ComputeOp::FusedMapReduce {
                    input, map_op: ElemOp::Cast, reduce_op: MonoidOp::Add, axis: 1,
                },
                shape: Shape::d1(2),
                ty,
                policy,
            });
            let stencil = graph.push_node(ComputeNode {
                op: ComputeOp::FusedMapStencil {
                    input, map_op: ElemOp::Cast, width: 4, height: 2, radius: 1,
                    boundary: BoundaryMode::Clamp,
                },
                shape,
                ty,
                policy,
            });
            for output in [cast, reduce, stencil] {
                graph.set_output(output);
                let _verified = graph.verify()?;
                let supported = ty == ScalarTy::F32;
                let msl = emit_compute_msl(&graph, None, "cast_map", &mut Sink(&mut src, alloc));
                assert_eq!(msl.is_ok(), supported);
                assert_eq!(src.as_str().is_empty(), !supported);
                src.clear();
                let wgsl = emit_compute_wgsl(&graph, None, "cast_map", &mut Sink(&mut src, alloc));
                assert_eq!(wgsl.is_ok(), supported);
                assert_eq!(src.as_str().is_empty(), !supported);
                src.clear();
                let ptx = emit_compute_ptx(
                    &graph, None, "cast_map", ComputePtxOpts::BLACKWELL, &mut Sink(&mut src, alloc),
                );
                assert_eq!(ptx.is_ok(), supported);
                assert_eq!(src.as_str().is_empty(), !supported);
                src.clear();
            }
        }
    }
    counting.assert_empty();
    Ok(())
}

#[test]
fn fusion_keeps_stricter_intermediate_numeric_contracts() -> Result<(), crate::ComputeGraphError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
        let relaxed = NumericPolicy::FLASH_F32;
        let x = graph.input(0, Shape::d2(128, 32), ScalarTy::F32, relaxed);
        let strict_exp = graph.exp(x, NumericPolicy::STRICT);
        let sum = graph.reduce(strict_exp, MonoidOp::Add, 1, relaxed);
        let blur = graph.stencil2d(strict_exp, 1, crate::BoundaryMode::Clamp, relaxed);
        graph.add_output(sum);
        graph.add_output(blur);

        // Both stages allow online fusion, but the final matmul's policy would
        // loosen the intermediate softmax's exp error bound.
        let exact_exp = NumericPolicy { fast_exp_ulp: 0, ..relaxed };
        let scores = graph.matmul(x, x, true, relaxed);
        let weights = graph.softmax(scores, 1, exact_exp);
        let attention = graph.matmul(weights, x, false, relaxed);
        graph.add_output(attention);
        let _verified = graph.verify()?;
        let stats = optimize_graph(&mut graph);
        assert_eq!((stats.map_reduce_fused, stats.map_stencil_fused), (0, 0));
        assert_eq!(stats.flash_attention_fused, 0);
        assert_eq!(stats.refused_by_numeric_contract, 1);
        assert!(!graph.is_dead(strict_exp));
        assert!(!graph.is_dead(weights));
    }
    counting.assert_empty();
    Ok(())
}
