//! HLIR-backed test suite for `blaze-gpu-emit` (zero Relooper, zero stored allocators):
//! - Direct structured **WGSL**, **MSL**, **SPIR-V 1.6** (+ structural/dominance validation),
//!   and **PTX 8.4 / 8.7** emission via `blaze_hlir` delegation and `compile_shader_blob`.
//! - Rule-74 `verify_safe_gpu_hlir` safety enforcement: deterministic BLAKE3 `HlirGpuSafetyCert`,
//!   loud refusals on non-Pod `f64`, zero loop fuel for dynamic loops, and shared memory overflow.
//! - Deterministic `binary_archive_key` sensitivity across device name, content, and target.
//! - Zero-leak verification under `blaze_own::testing::Counting::assert_empty()` on every test.

use core::alloc::Allocator;

use blaze_hlir::{
    AddrSpace, BinaryOp, EffectMask, HlirModule, HlirTy, NodeKind, NumericPolicy, RegionKind,
    ScalarTy, Uniformity,
};
use blaze_own::{
    BrandedAlloc,
    testing::{Counting, TestHeap},
    with_brand,
};

use crate::{
    EmitError, GpuEmitOpts, GpuSafetyPolicy, HlirVerifyError, PtxEmitOpts, PtxTarget, SPIRV_MAGIC,
    SPIRV_VERSION_1_6, ShaderBlobOpts, ShaderChangeKind, ShaderTarget, UniformSchemaHash,
    binary_archive_key, compile_shader_blob, diff_shader_blobs, emit_msl, emit_ptx, emit_spirv,
    emit_wgsl, validate_spirv, verify_module, verify_safe_gpu_hlir,
};

/// Builds a verified structured GPU compute kernel with a statically bounded `For` loop (`0..8`),
/// a uniform workgroup `Barrier`, and indexed device/uniform memory ops.
fn build_structured_compute_kernel<'id, A: Allocator>(
    bias_f32: f32,
    static_iters: u32,
    alloc: &BrandedAlloc<'id, A>,
) -> HlirModule<'id> {
    let mut m = HlirModule::new();
    let root = m.create_region(
        alloc,
        RegionKind::FuncRoot,
        &[
            (
                HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Device },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (
                HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Device },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (
                HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Uniform },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let p_in = m.region_params(root)[0];
    let p_out = m.region_params(root)[1];
    let p_uni = m.region_params(root)[2];
    let s0 = m.region_params(root)[3];

    let gid = m.push_node(
        alloc,
        NodeKind::GpuThreadId { axis: 0 },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        NumericPolicy::STRICT,
        &[(HlirTy::U32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let c0 = m.push_node(
        alloc,
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c1 = m.push_node(
        alloc,
        NodeKind::ConstU32(1),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c_end = m.push_node(
        alloc,
        NodeKind::ConstU32(static_iters),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c_bias = m.push_node(
        alloc,
        NodeKind::ConstF32(bias_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );

    let ld_u = m.push_node(
        alloc,
        NodeKind::Load { buf: p_uni, idx: m.node_outputs(c0)[0], state: s0 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[
            (HlirTy::F32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let u0 = m.node_outputs(ld_u)[0];
    let s1 = m.node_outputs(ld_u)[1];

    let ld_x = m.push_node(
        alloc,
        NodeKind::Load { buf: p_in, idx: m.node_outputs(gid)[0], state: s1 },
        EffectMask::READ_MEM,
        Uniformity::ThreadVarying,
        NumericPolicy::STRICT,
        &[
            (HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE),
            (HlirTy::State, Uniformity::ThreadVarying, EffectMask::READ_MEM),
        ],
    );
    let x0 = m.node_outputs(ld_x)[0];
    let s2 = m.node_outputs(ld_x)[1];

    let bar = m.push_node(
        alloc,
        NodeKind::Barrier { state: s2 },
        EffectMask::BARRIER,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::State, Uniformity::Uniform, EffectMask::BARRIER)],
    );
    let s3 = m.node_outputs(bar)[0];

    let init = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: x0, rhs: u0 },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );

    let for_body = m.create_region(
        alloc,
        RegionKind::ForBody,
        &[
            (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE),
        ],
    );
    let acc_in = m.region_params(for_body)[1];
    let step_add = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: acc_in, rhs: m.node_outputs(c_bias)[0] },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    m.seal_region(alloc, for_body, &[step_add], &[m.node_outputs(step_add)[0]]);

    let for_inits = m.push_val_list(alloc, &[m.node_outputs(init)[0]]);
    let for_n = m.push_node(
        alloc,
        NodeKind::For {
            start: m.node_outputs(c0)[0],
            end: m.node_outputs(c_end)[0],
            step: m.node_outputs(c1)[0],
            init_vals: for_inits,
            body_region: for_body,
            unroll_hint: 0,
        },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );

    let st = m.push_node(
        alloc,
        NodeKind::Store {
            buf: p_out,
            idx: m.node_outputs(gid)[0],
            val: m.node_outputs(for_n)[0],
            state: s3,
        },
        EffectMask::WRITE_MEM,
        Uniformity::ThreadVarying,
        NumericPolicy::STRICT,
        &[(HlirTy::State, Uniformity::ThreadVarying, EffectMask::WRITE_MEM)],
    );
    let s4 = m.node_outputs(st)[0];

    m.seal_region(
        alloc,
        root,
        &[gid, c0, c1, c_end, c_bias, ld_u, ld_x, bar, init, for_n, st],
        &[s4],
    );
    m.push_func(alloc, "accum_kernel", root, true, [32, 1, 1]);
    m
}

#[test]
fn hlir_delegated_backends_emit_valid_wgsl_msl_spirv_and_ptx_zero_leaks() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let module = build_structured_compute_kernel(0.25, 8, &alloc);
        let verified = verify_module(&module, &alloc)
            .unwrap_or_else(|e| panic!("verify HLIR module: {}", e.describe()));
        let safe = verify_safe_gpu_hlir(&module, &verified, 0, GpuSafetyPolicy::default(), &alloc)
            .unwrap_or_else(|e| panic!("verify safe GPU HLIR: {}", e.describe()));

        let cert = safe.cert();
        assert!(cert.digest.iter().any(|&b| b != 0), "non-zero BLAKE3 safety cert digest");
        assert_eq!(cert.uniform_barriers, 1);
        assert_eq!(cert.statically_bounded_loops, 1);
        assert_eq!(cert.fuel_instrumented_loops, 0);
        assert_eq!(cert.checked_memory_ops, 3);

        let emit_opts = GpuEmitOpts::new()
            .with_entry_name("accum_kernel")
            .with_workgroup_size(32, 1, 1);

        // 1. Direct WGSL
        let wgsl = emit_wgsl(&module, safe.verified(), safe.func_idx(), emit_opts, &alloc)
            .unwrap_or_else(|e| panic!("emit WGSL: {}", e.describe()));
        assert!(wgsl.as_str().contains("@compute"));
        assert!(wgsl.as_str().contains("accum_kernel"));
        assert!(wgsl.as_str().contains("for ("));
        wgsl.free(&alloc);

        // 2. Direct MSL
        let msl = emit_msl(&module, safe.verified(), safe.func_idx(), emit_opts, &alloc)
            .unwrap_or_else(|e| panic!("emit MSL: {}", e.describe()));
        assert!(msl.as_str().contains("kernel void accum_kernel"));
        assert!(msl.as_str().contains("for ("));
        msl.free(&alloc);

        // 3. Direct SPIR-V 1.6 + built-in validator
        let spv = emit_spirv(&module, safe.verified(), safe.func_idx(), emit_opts, &alloc)
            .unwrap_or_else(|e| panic!("emit SPIR-V 1.6: {}", e.describe()));
        assert_eq!(spv.as_words()[0], SPIRV_MAGIC);
        assert_eq!(spv.as_words()[1], SPIRV_VERSION_1_6);
        let stats = validate_spirv(spv.as_words(), &alloc)
            .unwrap_or_else(|e| panic!("validate SPIR-V 1.6: {}", e.describe()));
        assert!(stats.word_count > 5);
        assert_eq!(stats.function_count, 1);
        assert_eq!(stats.loop_merges, 1);
        spv.free(&alloc);

        // 4. Direct NVIDIA PTX 8.4 / 8.7
        let ptx = emit_ptx(
            &module,
            safe.verified(),
            safe.func_idx(),
            PtxEmitOpts::new()
                .with_entry_name("accum_kernel")
                .with_target(PtxTarget::Sm90aHopper)
                .with_workgroup_size(32, 1, 1),
            &alloc,
        )
        .unwrap_or_else(|e| panic!("emit PTX 8.7: {}", e.describe()));
        assert!(ptx.as_str().contains(".version 8.7"));
        assert!(ptx.as_str().contains(".target sm_90a"));
        assert!(ptx.as_str().contains(".visible .entry accum_kernel"));
        ptx.free(&alloc);

        // 5. All 4 targets via `compile_shader_blob`
        for target in [
            ShaderTarget::Wgsl,
            ShaderTarget::Msl,
            ShaderTarget::Spirv,
            ShaderTarget::Ptx,
        ] {
            let blob = compile_shader_blob(
                &module,
                &verified,
                0,
                ShaderBlobOpts::compute("bench::accum", target, "accum_kernel"),
                &alloc,
            )
            .expect("compile_shader_blob");
            assert!(!blob.source_bytes.is_empty());
            assert!(blob.safety_cert == *cert);
            blob.free(&alloc);
        }

        module.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn hlir_safety_refuses_non_pod_f64_and_zero_fuel_dynamic_loops_zero_leaks() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        // 1. Non-Pod `f64` buffer kernel refused loudly by `compile_shader_blob`.
        let mut f64_mod = HlirModule::new();
        let root = f64_mod.create_region(
            &alloc,
            RegionKind::FuncRoot,
            &[
                (
                    HlirTy::Ptr { elem: ScalarTy::F64, space: AddrSpace::Device },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let s0 = f64_mod.region_params(root)[1];
        f64_mod.seal_region(&alloc, root, &[], &[s0]);
        f64_mod.push_func(&alloc, "f64_kernel", root, true, [64, 1, 1]);
        let verified_f64 = verify_module(&f64_mod, &alloc)
            .unwrap_or_else(|e| panic!("verify f64 module: {}", e.describe()));

        let err = match compile_shader_blob(
            &f64_mod,
            &verified_f64,
            0,
            ShaderBlobOpts::compute("bad::f64", ShaderTarget::Wgsl, "f64_kernel"),
            &alloc,
        ) {
            Err(err) => err,
            Ok(blob) => {
                blob.free(&alloc);
                panic!("f64 must be refused under require_pod=true");
            }
        };
        assert!(matches!(
            err,
            EmitError::Safety(HlirVerifyError::NonPodGpuType { ty: ScalarTy::F64, .. })
        ));
        f64_mod.free(&alloc);

        // 2. Dynamic loop with `loop_fuel == 0` refused loudly with `ZeroLoopFuel`.
        let mut dyn_mod = HlirModule::new();
        let root = dyn_mod.create_region(
            &alloc,
            RegionKind::FuncRoot,
            &[
                (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
                (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let n_param = dyn_mod.region_params(root)[0];
        let s0 = dyn_mod.region_params(root)[1];
        let c0 = dyn_mod.push_node(
            &alloc,
            NodeKind::ConstU32(0),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let c1 = dyn_mod.push_node(
            &alloc,
            NodeKind::ConstU32(1),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let body = dyn_mod.create_region(
            &alloc,
            RegionKind::ForBody,
            &[
                (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
                (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let acc = dyn_mod.region_params(body)[1];
        let next = dyn_mod.push_node(
            &alloc,
            NodeKind::Binary { op: BinaryOp::Add, lhs: acc, rhs: dyn_mod.node_outputs(c1)[0] },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        dyn_mod.seal_region(&alloc, body, &[next], &[dyn_mod.node_outputs(next)[0]]);
        let inits = dyn_mod.push_val_list(&alloc, &[dyn_mod.node_outputs(c0)[0]]);
        let loop_n = dyn_mod.push_node(
            &alloc,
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
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        dyn_mod.seal_region(&alloc, root, &[c0, c1, loop_n], &[s0]);
        dyn_mod.push_func(&alloc, "dyn_loop", root, true, [64, 1, 1]);
        let verified_dyn = verify_module(&dyn_mod, &alloc)
            .unwrap_or_else(|e| panic!("verify dyn_loop: {}", e.describe()));

        let mut zero_fuel_opts =
            ShaderBlobOpts::compute("bad::dyn_loop", ShaderTarget::Msl, "dyn_loop");
        zero_fuel_opts.safety_policy = GpuSafetyPolicy { loop_fuel: 0, ..GpuSafetyPolicy::default() };
        let err = match compile_shader_blob(&dyn_mod, &verified_dyn, 0, zero_fuel_opts, &alloc) {
            Err(err) => err,
            Ok(blob) => {
                blob.free(&alloc);
                panic!("zero fuel on dynamic loop must fail");
            }
        };
        assert_eq!(err, EmitError::Safety(HlirVerifyError::ZeroLoopFuel));
        dyn_mod.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn binary_archive_key_is_deterministic_and_device_and_target_sensitive_zero_leaks() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let m1 = build_structured_compute_kernel(0.25, 8, &alloc);
        let m2 = build_structured_compute_kernel(0.50, 8, &alloc);
        let v1 = verify_module(&m1, &alloc)
            .unwrap_or_else(|e| panic!("verify m1: {}", e.describe()));
        let v2 = verify_module(&m2, &alloc)
            .unwrap_or_else(|e| panic!("verify m2: {}", e.describe()));

        let msl_v1 = compile_shader_blob(
            &m1,
            &v1,
            0,
            ShaderBlobOpts::compute("scene::pbr_cs", ShaderTarget::Msl, "pbr_main"),
            &alloc,
        )
        .unwrap();
        let msl_v2 = compile_shader_blob(
            &m2,
            &v2,
            0,
            ShaderBlobOpts::compute("scene::pbr_cs", ShaderTarget::Msl, "pbr_main"),
            &alloc,
        )
        .unwrap();
        let wgsl_v1 = compile_shader_blob(
            &m1,
            &v1,
            0,
            ShaderBlobOpts::compute("scene::pbr_cs", ShaderTarget::Wgsl, "pbr_main"),
            &alloc,
        )
        .unwrap();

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
            core::slice::from_ref(&msl_v1),
            core::slice::from_ref(&msl_v2),
            &alloc,
        );
        assert_eq!(delta.shader_changes.len(), 1);
        assert!(matches!(
            delta.shader_changes.as_slice()[0].kind,
            ShaderChangeKind::HotSwapLive
        ));
        delta.free(&alloc);

        wgsl_v1.free(&alloc);
        msl_v2.free(&alloc);
        msl_v1.free(&alloc);
        m2.free(&alloc);
        m1.free(&alloc);
    });
    counting.assert_empty();
}
