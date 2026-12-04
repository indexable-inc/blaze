use blaze_hw_probe::{
    DeviceMeta, HardwareProfile, MatrixUnit, ProbeKind, ProbeMeasurement, calibrate_profile,
};
use blaze_lir::flags::{FlagClass, Flags};
use blaze_lir::numeric::{NumericContractMask, verify_float_contract};
use blaze_lir::op::Op;
use blaze_lir::verify::verify_in;
use blaze_own::{AString, AVec, Alloc};

use crate::{
    ANE_IOSURFACE_ROW_ALIGN, AneEmitError, CirError, ComputeGraph, ComputeNode, ComputeOp,
    DeviceCostModel, ElemOp, MonoidOp, Msl41ElemMode, MslTarget, NpuCostModel,
    NpuIneligibleReason, NpuProof, NumericPolicy, Placement, PlacementGoal, PtxEmitOptions,
    PtxTarget, ScalarTy, Shape, check_npu_eligible, choose_placement, choose_placement_3way,
    compile_end_to_end, emit_cir_mil, emit_cir_msl, emit_cir_msl_for_target, emit_cir_ptx,
    emit_cir_wgsl, eval_f32, iosurface_nchw64_for, lower_graph_to_lir, msl_dispatch_grid,
    msl_dispatch_grid_for_target, optimize_graph, parse_and_lower_compute,
    policy_to_lir_contract_mask, synthesize_graph_schedule,
};

fn test_alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// Deterministic pseudo-random `f32` vector in `[-1.0, 1.0]` using a fixed SplitMix64 seed
/// (`nothing-ambient`, Rule 75).
fn deterministic_matrix(len: usize, mut seed: u64, alloc: Alloc<'_>) -> AVec<'_, f32> {
    let mut out = AVec::with_capacity_in(len, alloc);
    for _ in 0..len {
        seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        // Map top 24 bits to [-1.0, 1.0].
        let unit = ((z >> 40) as f32) * (1.0 / 16_777_216.0);
        out.push(unit * 2.0 - 1.0);
    }
    out
}

/// Builds `QK^T -> Scale(scale) -> [optional causal mask] -> Softmax -> PV`.
fn build_attention_graph<'a>(
    seq_len: u32,
    head_dim: u32,
    scale: f32,
    causal: bool,
    policy: NumericPolicy,
    alloc: Alloc<'a>,
) -> ComputeGraph<'a> {
    let mut g = ComputeGraph::new(alloc);
    let shape = Shape::d2(seq_len, head_dim);
    let q = g.input(0, shape, ScalarTy::F32, policy);
    let k = g.input(1, shape, ScalarTy::F32, policy);
    let v = g.input(2, shape, ScalarTy::F32, policy);

    let qk = g.matmul(q, k, true, policy);
    let scaled = g.scale(qk, scale, policy);
    let logits = if causal { g.causal_mask(scaled, policy) } else { scaled };
    let probs = g.softmax(logits, 1, policy);
    let out = g.matmul(probs, v, false, policy);
    g.set_output(out);
    g
}

fn max_abs_diff(a: &[f32], b: &[f32]) -> f32 {
    assert_eq!(a.len(), b.len(), "output buffer lengths must match");
    let mut worst = 0.0_f32;
    for (&x, &y) in a.iter().zip(b.iter()) {
        let diff = (x - y).abs();
        if diff > worst {
            worst = diff;
        }
    }
    worst
}

/// Test 1: Naive `QK^T -> Scale -> Softmax -> PV` (and causal variant) with `FLASH_F32` policy
/// fuses into `FusedFlashAttention`, eliminates the O(N^2) HBM intermediates, and agrees with
/// pre-fusion reference evaluation within `1e-5`.
#[test]
fn flash_attention_fusion_under_flash_f32_saves_hbm_and_matches_eval() {
    let alloc = test_alloc();
    let seq_len = 16u32;
    let head_dim = 8u32;
    let inv_sqrt_d = 0.353_553_38_f32; // 1 / sqrt(8)

    let q_data = deterministic_matrix((seq_len * head_dim) as usize, 1, alloc);
    let k_data = deterministic_matrix((seq_len * head_dim) as usize, 2, alloc);
    let v_data = deterministic_matrix((seq_len * head_dim) as usize, 3, alloc);
    let inputs = [q_data.as_slice(), k_data.as_slice(), v_data.as_slice()];

    // Non-causal FlashAttention.
    let mut g = build_attention_graph(seq_len, head_dim, inv_sqrt_d, false, NumericPolicy::FLASH_F32, alloc);
    let pre_verified = g.verify().expect("pre-fusion graph must verify");
    let pre_hbm = g.estimated_hbm_bytes();
    let pre_out = eval_f32(&g, &inputs, alloc).expect("pre-fusion eval");

    let stats = optimize_graph(&mut g);
    let post_verified = g.verify().expect("post-fusion graph must verify");
    let post_hbm = g.estimated_hbm_bytes();
    let post_out = eval_f32(&g, &inputs, alloc).expect("post-fusion eval");

    assert_eq!(stats.flash_attention_fused, 1);
    assert_eq!(stats.refused_by_numeric_contract, 0);
    // Unfused intermediates eliminated: S (write+read) + S_scaled (write+read) + P (write+read) = 6 * N^2 * 4 bytes.
    let n2_bytes = u64::from(seq_len) * u64::from(seq_len) * 4;
    let nd_bytes = u64::from(seq_len) * u64::from(head_dim) * 4;
    assert_eq!(stats.hbm_bytes_saved, 6 * n2_bytes);
    assert_eq!(pre_hbm - post_hbm, stats.hbm_bytes_saved);
    assert_eq!(post_hbm, 4 * nd_bytes, "fused FlashAttention HBM traffic must be O(N * D)");
    assert!(post_verified.live_nodes() < pre_verified.live_nodes());

    let out_id = g.outputs()[0];
    let out_node = g.node(out_id).expect("output node");
    assert!(matches!(
        out_node.op,
        ComputeOp::FusedFlashAttention {
            seq_len: 16,
            head_dim: 8,
            causal: false,
            tile_k,
            ..
        } if tile_k > 0 && tile_k < 16
    ));

    let err = max_abs_diff(pre_out.output(0).unwrap(), post_out.output(0).unwrap());
    assert!(err < 1e-5, "FlashAttention max abs diff {err} exceeded 1e-5");

    // Causal FlashAttention (`QK^T -> Scale -> NegInfMask -> Softmax -> PV`).
    let mut cg = build_attention_graph(seq_len, head_dim, inv_sqrt_d, true, NumericPolicy::FLASH_F32, alloc);
    let pre_causal = eval_f32(&cg, &inputs, alloc).expect("pre-fusion causal eval");
    let cstats = optimize_graph(&mut cg);
    cg.verify().expect("post-fusion causal graph must verify");
    let post_causal = eval_f32(&cg, &inputs, alloc).expect("post-fusion causal eval");

    assert_eq!(cstats.flash_attention_fused, 1);
    assert_eq!(cstats.refused_by_numeric_contract, 0);
    // Causal variant additionally eliminates masked tensor write+read => 8 * N^2 * 4 bytes saved.
    assert_eq!(cstats.hbm_bytes_saved, 8 * n2_bytes);
    assert!(matches!(
        cg.node(cg.outputs()[0]).unwrap().op,
        ComputeOp::FusedFlashAttention { causal: true, .. }
    ));

    let causal_err = max_abs_diff(pre_causal.output(0).unwrap(), post_causal.output(0).unwrap());
    assert!(causal_err < 1e-5, "causal FlashAttention max abs diff {causal_err} exceeded 1e-5");
}

/// Test 2: Exact same attention graph with `STRICT` policy (`reassociate = false`) MUST NOT fuse
/// and must record `refused_by_numeric_contract == 1`. Also verifies deterministic-only rejection
/// and `verify()` rejecting an illegally constructed `FusedFlashAttention` under `STRICT`.
#[test]
fn flash_attention_fusion_refused_under_strict_policy() {
    let alloc = test_alloc();
    let seq_len = 16u32;
    let head_dim = 8u32;

    let mut g = build_attention_graph(seq_len, head_dim, 0.25, true, NumericPolicy::STRICT, alloc);
    let pre_hbm = g.estimated_hbm_bytes();
    let pre_digest = g.verify().expect("strict graph verifies").digest();

    let stats = optimize_graph(&mut g);
    let post_digest = g.verify().expect("unfused strict graph still verifies").digest();

    assert_eq!(stats.flash_attention_fused, 0);
    assert_eq!(stats.refused_by_numeric_contract, 1);
    assert_eq!(stats.hbm_bytes_saved, 0);
    assert_eq!(g.estimated_hbm_bytes(), pre_hbm);
    assert_eq!(pre_digest, post_digest, "refused graph must remain byte-for-byte identical");
    assert!(matches!(
        g.node(g.outputs()[0]).unwrap().op,
        ComputeOp::MatMul { transpose_rhs: false, .. }
    ));

    // Also refuse when `reassociate == true` but `deterministic == true`.
    let det_policy = NumericPolicy {
        reassociate: true,
        contract_fma: true,
        fast_exp_ulp: 1,
        deterministic: true,
        accum: ScalarTy::F32,
    };
    assert!(!det_policy.allows_online_fusion());
    let mut dg = build_attention_graph(seq_len, head_dim, 0.25, false, det_policy, alloc);
    let dstats = optimize_graph(&mut dg);
    assert_eq!(dstats.flash_attention_fused, 0);
    assert_eq!(dstats.refused_by_numeric_contract, 1);

    // Soundness guard in `verify()`: hand-crafting `FusedFlashAttention` under STRICT is rejected.
    let mut bad = ComputeGraph::new(alloc);
    let q = bad.input(0, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let k = bad.input(1, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let v = bad.input(2, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let illegal = bad.push_node(ComputeNode {
        op: ComputeOp::FusedFlashAttention {
            q,
            k,
            v,
            seq_len: 4,
            head_dim: 4,
            causal: false,
            tile_k: 2,
            scale_bits: 1.0_f32.to_bits(),
        },
        shape: Shape::d2(4, 4),
        ty: ScalarTy::F32,
        policy: NumericPolicy::STRICT,
    });
    bad.set_output(illegal);
    assert_eq!(bad.verify(), Err(CirError::PolicyViolation { node: illegal }));
}

/// Test 3: `Map -> Reduce` fusion eliminates intermediate HBM allocation and produces bit-identical
/// output for both `Add` and `Max` (including self-binary `Mul(x, x) -> Reduce(Add)`).
#[test]
fn map_reduce_fusion_eliminates_hbm_and_is_bit_identical() {
    let alloc = test_alloc();
    let rows = 8u32;
    let cols = 16u32;
    let x_data = deterministic_matrix((rows * cols) as usize, 42, alloc);
    let inputs = [x_data.as_slice()];
    let intermediate_bytes = u64::from(rows) * u64::from(cols) * 4;

    for (monoid, factor) in [(MonoidOp::Add, 1.375_f32), (MonoidOp::Max, -0.625_f32)] {
        let mut g = ComputeGraph::new(alloc);
        let x = g.input(0, Shape::d2(rows, cols), ScalarTy::F32, NumericPolicy::STRICT);
        let mapped = g.scale(x, factor, NumericPolicy::STRICT);
        let reduced = g.reduce(mapped, monoid, 1, NumericPolicy::STRICT);
        g.set_output(reduced);

        let pre_hbm = g.estimated_hbm_bytes();
        let pre_out = eval_f32(&g, &inputs, alloc).expect("pre map-reduce eval");

        let stats = optimize_graph(&mut g);
        g.verify().expect("fused map-reduce verifies");
        let post_hbm = g.estimated_hbm_bytes();
        let post_out = eval_f32(&g, &inputs, alloc).expect("post map-reduce eval");

        assert_eq!(stats.map_reduce_fused, 1);
        assert_eq!(stats.hbm_bytes_saved, 2 * intermediate_bytes);
        assert_eq!(pre_hbm - post_hbm, 2 * intermediate_bytes);
        assert!(g.is_dead(mapped), "intermediate map buffer must be eliminated");
        assert!(matches!(
            g.node(reduced).unwrap().op,
            ComputeOp::FusedMapReduce { reduce_op, axis: 1, .. } if reduce_op == monoid
        ));

        let pre_slice = pre_out.output(0).unwrap();
        let post_slice = post_out.output(0).unwrap();
        assert_eq!(pre_slice.len(), rows as usize);
        for (&a, &b) in pre_slice.iter().zip(post_slice.iter()) {
            assert_eq!(
                a.to_bits(),
                b.to_bits(),
                "Map->Reduce({monoid:?}) must be bit-identical: {a} vs {b}"
            );
        }
    }

    // Self-binary `Mul(x, x) -> Reduce(Add)` (L2 norm squared) also fuses and stays bit-identical.
    let mut sq = ComputeGraph::new(alloc);
    let x = sq.input(0, Shape::d2(rows, cols), ScalarTy::F32, NumericPolicy::STRICT);
    let x2 = sq.map_binary(x, x, ElemOp::Mul, NumericPolicy::STRICT);
    let sum_sq = sq.reduce(x2, MonoidOp::Add, 1, NumericPolicy::STRICT);
    sq.set_output(sum_sq);

    let pre_sq = eval_f32(&sq, &inputs, alloc).expect("pre sum_sq eval");
    let sq_stats = optimize_graph(&mut sq);
    sq.verify().expect("fused sum_sq verifies");
    let post_sq = eval_f32(&sq, &inputs, alloc).expect("post sum_sq eval");

    assert_eq!(sq_stats.map_reduce_fused, 1);
    assert_eq!(sq_stats.hbm_bytes_saved, 2 * intermediate_bytes);
    for (&a, &b) in pre_sq.output(0).unwrap().iter().zip(post_sq.output(0).unwrap().iter()) {
        assert_eq!(a.to_bits(), b.to_bits());
    }
}

/// Test 4: `choose_placement` picks `Cpu` for a tiny `16x16` MatMul (launch overhead dominates),
/// picks `Gpu` for a large `1024x1024` MatMul, and accurately separates unified-memory Apple
/// Silicon (zero transfer) from discrete PCIe GPUs (host<->device copy penalty).
#[test]
fn placement_picks_cpu_for_small_gpu_for_large_and_models_unified_vs_pcie() {
    let alloc = test_alloc();
    let cpu = DeviceCostModel::APPLE_M_CPU;
    let unified_gpu = DeviceCostModel::APPLE_M_GPU;
    let pcie_gpu = DeviceCostModel::DISCRETE_PCIE_GPU;

    // 1. Tiny 16x16 MatMul: launch overhead dominates -> Cpu.
    let mut tiny = ComputeGraph::new(alloc);
    let a16 = tiny.input(0, Shape::d2(16, 16), ScalarTy::F32, NumericPolicy::FLASH_F32);
    let b16 = tiny.input(1, Shape::d2(16, 16), ScalarTy::F32, NumericPolicy::FLASH_F32);
    let c16 = tiny.matmul(a16, b16, false, NumericPolicy::FLASH_F32);
    tiny.set_output(c16);

    let tiny_unified = choose_placement(&tiny, &cpu, &unified_gpu);
    assert_eq!(tiny_unified.chosen, Placement::Cpu);
    assert!(tiny_unified.cpu_est_ns < tiny_unified.gpu_est_ns);

    let tiny_pcie = choose_placement(&tiny, &cpu, &pcie_gpu);
    assert_eq!(tiny_pcie.chosen, Placement::Cpu);
    assert!(tiny_pcie.cpu_est_ns < tiny_pcie.gpu_est_ns);

    // 2. Large 1024x1024 MatMul: high arithmetic intensity -> Gpu.
    let mut large = ComputeGraph::new(alloc);
    let a1k = large.input(0, Shape::d2(1024, 1024), ScalarTy::F32, NumericPolicy::FLASH_F32);
    let b1k = large.input(1, Shape::d2(1024, 1024), ScalarTy::F32, NumericPolicy::FLASH_F32);
    let c1k = large.matmul(a1k, b1k, false, NumericPolicy::FLASH_F32);
    large.set_output(c1k);

    let large_unified = choose_placement(&large, &cpu, &unified_gpu);
    assert_eq!(large_unified.chosen, Placement::Gpu);
    assert!(large_unified.gpu_est_ns < large_unified.cpu_est_ns);
    assert!(
        large_unified.arithmetic_intensity_x100 > 10_000,
        "1024x1024 matmul should have >100 FLOPs/byte AI"
    );

    let large_pcie = choose_placement(&large, &cpu, &pcie_gpu);
    assert_eq!(large_pcie.chosen, Placement::Gpu);
    assert!(large_pcie.gpu_est_ns < large_pcie.cpu_est_ns);

    // 3. Unified memory (zero transfer) vs discrete PCIe GPU on identical compute/memory specs:
    //    on a streaming 4 MiB elementwise Scale kernel, unified Apple Silicon GPU beats CPU
    //    (400 GB/s vs 150 GB/s, zero transfer), while discrete PCIe GPU loses to CPU because
    //    copying 8 MiB across a 32 GB/s PCIe bus costs ~250 us > CPU's ~55 us!
    let mut stream = ComputeGraph::new(alloc);
    let vec_in = stream.input(0, Shape::d1(1_048_576), ScalarTy::F32, NumericPolicy::STRICT);
    let vec_out = stream.scale(vec_in, 2.0, NumericPolicy::STRICT);
    stream.set_output(vec_out);

    let stream_unified = choose_placement(&stream, &cpu, &unified_gpu);
    let stream_pcie = choose_placement(&stream, &cpu, &pcie_gpu);
    assert_eq!(stream_unified.chosen, Placement::Gpu);
    assert_eq!(stream_pcie.chosen, Placement::Cpu);
    assert!(stream_unified.gpu_est_ns < stream_pcie.gpu_est_ns);

    // Controlled comparison with identical GPU specs differing ONLY in `unified_memory`:
    let same_spec_pcie = DeviceCostModel {
        name: "same-gpu-pcie",
        unified_memory: false,
        transfer_bw_gb_s: 32,
        ..unified_gpu
    };
    let cmp_unified = choose_placement(&large, &cpu, &unified_gpu);
    let cmp_pcie = choose_placement(&large, &cpu, &same_spec_pcie);
    let expected_transfer_ns = large.estimated_io_bytes().div_ceil(32);
    assert_eq!(cmp_pcie.gpu_est_ns - cmp_unified.gpu_est_ns, expected_transfer_ns);
}

// ============================================================================
// End-to-End Surface Syntax -> CIR -> E-Graph -> Schedule -> LIR & MSL/WGSL
// ============================================================================

const KIB: u64 = 1024;
const MIB: u64 = 1024 * 1024;
const GIB: u64 = 1024 * 1024 * 1024;

fn lat_probe(working_set_bytes: u64, latency_ns: u64) -> ProbeMeasurement {
    ProbeMeasurement {
        kind: ProbeKind::LatencyLadder { working_set_bytes },
        elapsed_ns: latency_ns * 1_000,
        bytes_moved: 8_000,
        flops_done: 0,
    }
}

fn bw_probe(working_set_bytes: u64, stride_bytes: u32, bw_gb_s: u64) -> ProbeMeasurement {
    ProbeMeasurement {
        kind: ProbeKind::BandwidthSweep { working_set_bytes, stride_bytes },
        elapsed_ns: 1_000,
        bytes_moved: bw_gb_s * 1_000,
        flops_done: 0,
    }
}

fn gcd_u16(mut a: u16, mut b: u16) -> u16 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
}

fn bank_probe(stride_words: u16, lanes: u16, base_ns: u64, bank_count: u16) -> ProbeMeasurement {
    let ways = gcd_u16(stride_words, bank_count).min(lanes);
    ProbeMeasurement {
        kind: ProbeKind::BankStrideSweep { stride_words, lanes },
        elapsed_ns: base_ns * u64::from(ways),
        bytes_moved: 0,
        flops_done: 0,
    }
}

fn compute_probe(flops_per_elem: u32, gflops: u64) -> ProbeMeasurement {
    ProbeMeasurement {
        kind: ProbeKind::ComputeRoofline { flops_per_elem },
        elapsed_ns: 1_000_000,
        bytes_moved: 1_000_000,
        flops_done: gflops * 1_000_000,
    }
}

fn launch_probe(overhead_ns: u64) -> ProbeMeasurement {
    ProbeMeasurement {
        kind: ProbeKind::LaunchOverhead,
        elapsed_ns: overhead_ns,
        bytes_moved: 0,
        flops_done: 0,
    }
}

fn calibrated_apple_gpu_profile() -> HardwareProfile {
    let meta = DeviceMeta {
        warp_lanes: 32,
        max_threads_per_group: 1024,
        max_regs_per_thread: 128,
        has_async_dma: false,
        has_warp_spec: false,
        unified_memory: true,
        has_explicit_sram: true,
        sram_word_bytes: 4,
        coalescing_bytes: 128,
        main_mem_bytes: Some(36 * GIB),
        matrix_unit: Some(MatrixUnit { tile_m: 8, tile_n: 8, tile_k: 8, peak_tflops: 15 }),
    };
    let measurements = [
        lat_probe(8 * KIB, 10),
        lat_probe(32 * KIB, 11),
        lat_probe(128 * KIB, 42),
        lat_probe(4 * MIB, 45),
        lat_probe(16 * MIB, 48),
        lat_probe(64 * MIB, 120),
        lat_probe(128 * MIB, 125),
        bw_probe(16 * KIB, 128, 3_200),
        bw_probe(4 * MIB, 128, 900),
        bw_probe(64 * MIB, 128, 400),
        bank_probe(1, 32, 11, 32),
        bank_probe(2, 32, 11, 32),
        bank_probe(4, 32, 11, 32),
        bank_probe(8, 32, 11, 32),
        bank_probe(16, 32, 11, 32),
        bank_probe(32, 32, 11, 32),
        bank_probe(64, 32, 11, 32),
        compute_probe(256, 7_500),
        launch_probe(2_000),
    ];
    calibrate_profile(&measurements, meta).expect("calibrated GPU profile")
}

fn calibrated_cpu_profile() -> HardwareProfile {
    let meta = DeviceMeta {
        warp_lanes: 8,
        max_threads_per_group: 64,
        max_regs_per_thread: 64,
        has_async_dma: false,
        has_warp_spec: false,
        unified_memory: true,
        has_explicit_sram: false,
        sram_word_bytes: 4,
        coalescing_bytes: 64,
        main_mem_bytes: Some(36 * GIB),
        matrix_unit: None,
    };
    let measurements = [
        lat_probe(16 * KIB, 1),
        lat_probe(64 * KIB, 1),
        lat_probe(128 * KIB, 2),
        lat_probe(512 * KIB, 6),
        lat_probe(4 * MIB, 7),
        lat_probe(16 * MIB, 8),
        lat_probe(64 * MIB, 65),
        bw_probe(64 * KIB, 64, 800),
        bw_probe(4 * MIB, 64, 400),
        bw_probe(64 * MIB, 64, 200),
        bank_probe(1, 32, 2, 1),
        bank_probe(2, 32, 2, 1),
        bank_probe(4, 32, 2, 1),
        bank_probe(8, 32, 2, 1),
        bank_probe(16, 32, 2, 1),
        bank_probe(32, 32, 2, 1),
        compute_probe(256, 1_500),
        launch_probe(250),
    ];
    calibrate_profile(&measurements, meta).expect("calibrated CPU profile")
}

/// Test 5 (E2E): Surface syntax with `with numeric(acc = f32, reassociate, contract_fma, fast_exp = ulp(2))`
/// parses -> fuses FlashAttention -> synthesizes bank-conflict-free schedule -> lowers to verified
/// LIR carrying `Flags::REASSOC` -> emits Aaltonen single-root-pointer MSL 2.4 + `@compute` WGSL.
#[test]
fn e2e_source_with_numeric_reassociate_fuses_flash_attention_and_emits_verified_lir_and_msl_wgsl() {
    let alloc = test_alloc();
    let cpu_profile = calibrated_cpu_profile();
    let gpu_profile = calibrated_apple_gpu_profile();

    let src = "\
with numeric(acc = f32, reassociate, contract_fma, fast_exp = ulp(2)) {
    input q: [16, 8] f32
    input k: [16, 8] f32
    input v: [16, 8] f32
    let s = for [i: 16, j: 16] { sum[d: 8](q[i, d] * k[j, d]) * 0.35355338 }
    let p = softmax(s)
    let o = for [i: 16, d: 8] { sum[j: 16](p[i, j] * v[j, d]) }
}
";

    let compiled = compile_end_to_end(src, &cpu_profile, &gpu_profile, alloc)
        .expect("end-to-end compile with numeric(reassociate) must succeed");

    assert_eq!(compiled.policy, NumericPolicy::FLASH_F32);
    assert_eq!(compiled.rewrite_stats.flash_attention_fused, 1);
    assert_eq!(compiled.rewrite_stats.refused_by_numeric_contract, 0);
    assert!(compiled.rewrite_stats.hbm_bytes_saved > 0);
    let sched = compiled.schedule.expect("schedule must be synthesized");
    assert!(sched.bank_conflict_free, "synthesized schedule must be bank-conflict-free");

    // Verify GPU-profile schedule synthesis produces a 32-bank conflict-free XOR swizzle too.
    let gpu_sched = synthesize_graph_schedule(&compiled.graph, &gpu_profile)
        .expect("GPU schedule synthesis must succeed");
    assert!(gpu_sched.bank_conflict_free);

    // Differential semantic check: fused compiled graph matches unfused parsed graph within 1e-5.
    let unfused = parse_and_lower_compute(src, alloc).expect("unfused parse");
    let q_data = deterministic_matrix(16 * 8, 11, alloc);
    let k_data = deterministic_matrix(16 * 8, 22, alloc);
    let v_data = deterministic_matrix(16 * 8, 33, alloc);
    let inputs = [q_data.as_slice(), k_data.as_slice(), v_data.as_slice()];
    let unfused_out = eval_f32(&unfused, &inputs, alloc).expect("unfused eval");
    let fused_out = eval_f32(&compiled.graph, &inputs, alloc).expect("fused eval");
    assert!(max_abs_diff(unfused_out.output(0).unwrap(), fused_out.output(0).unwrap()) < 1e-5);

    // Lower to CPU LIR and verify both LIR structure and `Flags::REASSOC` contract propagation.
    let lir = lower_graph_to_lir(&compiled.graph, compiled.schedule.as_ref(), alloc)
        .expect("CIR->LIR lowering must produce verified LIR");
    verify_in(lir.func.view(), alloc).expect("LIR must pass blaze_lir::verify_in");
    let expected_mask = policy_to_lir_contract_mask(compiled.policy);
    assert!(expected_mask.allows_reassociate());
    assert!(expected_mask.allows_contract());
    assert!(expected_mask.allows_approx_fn());
    assert!(lir.numeric_stats.float_ops_annotated > 0);
    assert_eq!(verify_float_contract(&lir.func.view(), expected_mask), Ok(()));
    assert!(
        verify_float_contract(&lir.func.view(), NumericContractMask::STRICT).is_err(),
        "REASSOC float ops must fail STRICT contract check"
    );

    let view = lir.func.view();
    let has_reassoc_float = (0..view.ops.len()).any(|i| {
        Op::from_byte(view.ops[i]).is_some_and(|op| op.info().flags == FlagClass::Float)
            && view.flags(i).contains(Flags::REASSOC)
    });
    assert!(has_reassoc_float, "lowered LIR must carry Flags::REASSOC on float ops");

    // Emit MSL 2.4 (Aaltonen single root pointer + threadgroup swizzled online-softmax kernel).
    let mut msl = AString::new_in(alloc);
    emit_cir_msl(&compiled.graph, Some(&gpu_sched), "flash_attn", &mut msl)
        .expect("MSL emission must succeed");
    assert!(msl.contains("const device FlashAttnRoot* root [[buffer(0)]]"), "missing single root pointer:\n{msl}");
    assert!(msl.contains("uint3 tpg_size [[threads_per_threadgroup]]"), "missing threads_per_threadgroup:\n{msl}");
    assert!(msl.contains("threadgroup float smem_k["), "missing threadgroup K staging:\n{msl}");
    assert!(msl.contains("threadgroup float smem_v["), "missing threadgroup V staging:\n{msl}");
    assert!(msl.contains("swizzle_sram_idx"), "missing XOR swizzle helper:\n{msl}");
    assert!(msl.contains("swizzled_col"), "missing bijective per-row XOR swizzle:\n{msl}");
    assert!(msl.contains("float m_new = fmax(m_i, score);"), "missing online softmax:\n{msl}");
    assert!(msl.contains("float inv_l = (l_i > 0.0f) ? (1.0f / l_i) : 0.0f;"), "missing guarded inv_l:\n{msl}");

    // Emit WGSL (`@compute` + `@group(0) @binding(0)` + `var<workgroup>`).
    let mut wgsl = AString::new_in(alloc);
    emit_cir_wgsl(&compiled.graph, Some(&gpu_sched), "flash_attn", &mut wgsl)
        .expect("WGSL emission must succeed");
    assert!(wgsl.contains("@compute"), "missing @compute attribute:\n{wgsl}");
    assert!(wgsl.contains("@group(0) @binding(0)"), "missing group/binding:\n{wgsl}");
    assert!(wgsl.contains("var<workgroup> smem_k:"), "missing workgroup staging:\n{wgsl}");
    assert!(wgsl.contains("swizzle_sram_idx"), "missing WGSL XOR swizzle helper:\n{wgsl}");
}

/// Test 6 (E2E): Same surface source WITHOUT `with numeric(reassociate)` refuses FlashAttention
/// fusion and lowers to verified strict IEEE-754 LIR (zero fast-math flags).
#[test]
fn e2e_source_without_reassociate_refuses_fusion_and_emits_strict_ieee_lir() {
    let alloc = test_alloc();
    let cpu_profile = calibrated_cpu_profile();
    let gpu_profile = calibrated_apple_gpu_profile();

    let src = "\
input q: [16, 8] f32
input k: [16, 8] f32
input v: [16, 8] f32
let s = for [i: 16, j: 16] { sum[d: 8](q[i, d] * k[j, d]) * 0.35355338 }
let p = softmax(s)
let o = for [i: 16, d: 8] { sum[j: 16](p[i, j] * v[j, d]) }
";

    let compiled = compile_end_to_end(src, &cpu_profile, &gpu_profile, alloc)
        .expect("strict IEEE compile must succeed");

    assert_eq!(compiled.policy, NumericPolicy::STRICT);
    assert_eq!(compiled.rewrite_stats.flash_attention_fused, 0);
    assert_eq!(compiled.rewrite_stats.refused_by_numeric_contract, 1);
    assert_eq!(compiled.rewrite_stats.hbm_bytes_saved, 0);

    let lir = lower_graph_to_lir(&compiled.graph, compiled.schedule.as_ref(), alloc)
        .expect("strict CIR->LIR lowering must produce verified LIR");
    verify_in(lir.func.view(), alloc).expect("strict LIR must verify");
    assert_eq!(lir.numeric_stats.float_ops_annotated, 0);
    assert_eq!(lir.numeric_stats.flags_added, 0);
    assert_eq!(
        verify_float_contract(&lir.func.view(), NumericContractMask::STRICT),
        Ok(()),
        "strict LIR must carry zero fast-math flags"
    );

    // Explicit `deterministic` inside `with numeric(...)` also refuses online-softmax fusion.
    let det_src = "\
with numeric(acc = f32, reassociate, contract_fma, fast_exp = ulp(2), deterministic) {
    input q: [16, 8] f32
    input k: [16, 8] f32
    input v: [16, 8] f32
    let s = for [i: 16, j: 16] { sum[d: 8](q[i, d] * k[j, d]) * 0.35355338 }
    let p = softmax(s)
    let o = for [i: 16, d: 8] { sum[j: 16](p[i, j] * v[j, d]) }
}
";
    let det_compiled = compile_end_to_end(det_src, &cpu_profile, &gpu_profile, alloc)
        .expect("deterministic compile must succeed");
    assert!(det_compiled.policy.deterministic);
    assert_eq!(det_compiled.rewrite_stats.flash_attention_fused, 0);
    assert_eq!(det_compiled.rewrite_stats.refused_by_numeric_contract, 1);
}

/// Test 7 (E2E): Surface `for` + `sum` map-reduce source fuses into `FusedMapReduce`, matches
/// unfused evaluation bit-for-bit, and emits verified LIR + MSL + WGSL.
#[test]
fn e2e_map_reduce_source_fuses_and_emits_lir_and_gpu() {
    let alloc = test_alloc();
    let cpu_profile = calibrated_cpu_profile();
    let gpu_profile = calibrated_apple_gpu_profile();

    let src = "\
M = 8, N = 16
scale = 1.375
input x: [M, N] f32
let y = for [i: M, j: N] { x[i, j] * scale }
let r = for [i: M] { sum[j: N](y[i, j]) }
";

    let unfused = parse_and_lower_compute(src, alloc).expect("unfused map-reduce parse");
    let compiled = compile_end_to_end(src, &cpu_profile, &gpu_profile, alloc)
        .expect("map-reduce e2e compile must succeed");

    assert_eq!(compiled.rewrite_stats.map_reduce_fused, 1);
    assert_eq!(compiled.rewrite_stats.hbm_bytes_saved, 2 * 8 * 16 * 4);
    let out_node = compiled.graph.node(compiled.graph.outputs()[0]).expect("output node");
    assert!(matches!(
        out_node.op,
        ComputeOp::FusedMapReduce { reduce_op: MonoidOp::Add, axis: 1, .. }
    ));

    // Bit-identical reference evaluation against unfused parsed graph.
    let x_data = deterministic_matrix(8 * 16, 77, alloc);
    let inputs = [x_data.as_slice()];
    let pre_out = eval_f32(&unfused, &inputs, alloc).expect("pre eval");
    let post_out = eval_f32(&compiled.graph, &inputs, alloc).expect("post eval");
    for (&a, &b) in pre_out.output(0).unwrap().iter().zip(post_out.output(0).unwrap().iter()) {
        assert_eq!(a.to_bits(), b.to_bits());
    }

    // Verified CPU LIR emission.
    let lir = lower_graph_to_lir(&compiled.graph, compiled.schedule.as_ref(), alloc)
        .expect("map-reduce LIR lowering must succeed");
    verify_in(lir.func.view(), alloc).expect("map-reduce LIR must verify");
    assert_eq!(verify_float_contract(&lir.func.view(), NumericContractMask::STRICT), Ok(()));

    // MSL 2.4 & WGSL emission.
    let mut msl = AString::new_in(alloc);
    emit_cir_msl(&compiled.graph, compiled.schedule.as_ref(), "map_reduce", &mut msl)
        .expect("map-reduce MSL emission");
    assert!(msl.contains("const device MapReduceRoot* root [[buffer(0)]]"), "missing MSL root pointer:\n{msl}");
    assert!(msl.contains("Fused Map-Reduce"), "missing fused map-reduce MSL kernel:\n{msl}");

    let mut wgsl = AString::new_in(alloc);
    emit_cir_wgsl(&compiled.graph, compiled.schedule.as_ref(), "map_reduce", &mut wgsl)
        .expect("map-reduce WGSL emission");
    assert!(wgsl.contains("@compute"), "missing @compute in map-reduce WGSL:\n{wgsl}");
    assert!(wgsl.contains("@group(0) @binding(0)"), "missing binding in map-reduce WGSL:\n{wgsl}");
}

// ============================================================================
// Apple Neural Engine (ANE / NPU) CoreML MIL 1.3 Backend & 3-Way Placement
// ============================================================================

/// Test 8 (ANE MIL 1.3): `compile_end_to_end` + `emit_cir_mil` emits live-executable Apple CoreML
/// MIL 1.3 starting directly with `program(1.3)` (no comments), `const()`-bound op attributes,
/// row-major `[1, 1, rows, cols]` fp16 tensors, native `scaled_dot_product_attention` for
/// non-causal default-scale FlashAttention, dynamic `matmul` for `MatMul`, `softmax`, and
/// `FusedMapReduce`, while `check_npu_eligible` rejects `ScalarTy::F64`.
#[test]
fn ane_mil_emission_for_flash_attention_and_matmul() {
    let alloc = test_alloc();
    let cpu_profile = calibrated_cpu_profile();
    let gpu_profile = calibrated_apple_gpu_profile();
    let sram = NpuCostModel::APPLE_M4_ANE.sram_bytes;

    assert_eq!(core::mem::size_of::<NpuProof>(), 0, "NpuProof must be zero-sized");

    // 1. Verify 64-byte aligned `[1, C, 1, S]` IOSurface geometry on unaligned widths.
    let spec = iosurface_nchw64_for(Shape::d2(17, 5), 2);
    assert_eq!((spec.n, spec.c, spec.h, spec.w), (1, 5, 1, 17));
    assert_eq!(spec.row_stride_bytes, 64);
    assert_eq!(spec.total_bytes, 5 * 64);
    assert_eq!(spec.row_stride_bytes % ANE_IOSURFACE_ROW_ALIGN, 0);
    assert_eq!(spec.total_bytes % u64::from(ANE_IOSURFACE_ROW_ALIGN), 0);

    // 2. End-to-end surface syntax -> non-causal default-scale FusedFlashAttention -> native SDPA.
    let src = "\
with numeric(acc = f32, reassociate, contract_fma, fast_exp = ulp(2)) {
    input q: [16, 8] f32
    input k: [16, 8] f32
    input v: [16, 8] f32
    let s = for [i: 16, j: 16] { sum[d: 8](q[i, d] * k[j, d]) * 0.35355338 }
    let p = softmax(s)
    let o = for [i: 16, d: 8] { sum[j: 16](p[i, j] * v[j, d]) }
}
";
    let compiled = compile_end_to_end(src, &cpu_profile, &gpu_profile, alloc)
        .expect("FlashAttention compile_end_to_end must succeed");
    assert_eq!(compiled.rewrite_stats.flash_attention_fused, 1);

    let mut fa_mil = AString::new_in(alloc);
    emit_cir_mil(&compiled.graph, "flash_attn_ane", sram, &mut fa_mil)
        .expect("ANE MIL emission for FlashAttention must succeed");

    assert!(fa_mil.starts_with("program(1.3)\n"), "MIL must start directly with program(1.3):\n{fa_mil}");
    assert!(!fa_mil.contains("//"), "live MIL 1.3 must not contain // comments:\n{fa_mil}");
    assert!(
        fa_mil.contains("[buildInfo = dict<string, string>({{\"coremlc-component-MIL\", \"3510.10.1\"}"),
        "missing verified Apple coremlc buildInfo:\n{fa_mil}"
    );
    assert!(
        fa_mil.contains("func main<ios18>(tensor<fp16, [1, 1, 16, 8]> in0, tensor<fp16, [1, 1, 16, 8]> in1, tensor<fp16, [1, 1, 16, 8]> in2)"),
        "missing row-major fp16 [1, 1, rows, cols] ios18 signature:\n{fa_mil}"
    );
    assert!(
        fa_mil.contains("scaled_dot_product_attention(query=in0, key=in1, value=in2)[name=string("),
        "missing native MIL scaled_dot_product_attention:\n{fa_mil}"
    );

    // 2b. Causal FlashAttention -> verified matmul -> mul -> causal mask -> softmax -> matmul.
    let mut causal_g = build_attention_graph(16, 8, 0.353_553_38, true, NumericPolicy::FLASH_F32, alloc);
    assert_eq!(optimize_graph(&mut causal_g).flash_attention_fused, 1);
    let mut causal_mil = AString::new_in(alloc);
    emit_cir_mil(&causal_g, "causal_fa_ane", sram, &mut causal_mil)
        .expect("ANE MIL emission for causal FlashAttention must succeed");
    assert!(causal_mil.starts_with("program(1.3)\n"));
    assert!(!causal_mil.contains("//"));
    assert!(causal_mil.contains("const()[name=string("), "missing const() SSA attributes:\n{causal_mil}");
    assert!(causal_mil.contains("matmul(transpose_x="), "missing QK^T / PV matmul:\n{causal_mil}");
    assert!(causal_mil.contains("band_part(lower="), "missing causal band_part mask:\n{causal_mil}");
    assert!(causal_mil.contains("softmax(axis="), "missing softmax:\n{causal_mil}");

    // 3. Dense MatMul -> dynamic MIL 1.3 `matmul` with const() transpose_x/transpose_y attributes.
    let mut mm = ComputeGraph::new(alloc);
    let a = mm.input(0, Shape::d2(32, 64), ScalarTy::F16, NumericPolicy::FLASH_F32);
    let b = mm.input(1, Shape::d2(64, 48), ScalarTy::F16, NumericPolicy::FLASH_F32);
    let c = mm.matmul(a, b, false, NumericPolicy::FLASH_F32);
    mm.set_output(c);

    let mut mm_mil = AString::new_in(alloc);
    emit_cir_mil(&mm, "gemm_ane", sram, &mut mm_mil)
        .expect("ANE MIL emission for MatMul must succeed");
    assert!(mm_mil.starts_with("program(1.3)\n"));
    assert!(!mm_mil.contains("//"));
    assert!(
        mm_mil.contains("func main<ios18>(tensor<fp16, [1, 1, 32, 64]> in0, tensor<fp16, [1, 1, 64, 48]> in1)"),
        "missing row-major fp16 matmul signature:\n{mm_mil}"
    );
    assert!(mm_mil.contains("const()[name=string("), "missing const() bindings:\n{mm_mil}");
    assert!(mm_mil.contains("val=bool(false)"), "missing const transpose bool:\n{mm_mil}");
    assert!(
        mm_mil.contains("tensor<fp16, [1, 1, 32, 48]> v2 = matmul(transpose_x=v2_tx, transpose_y=v2_ty, x=in0, y=in1)"),
        "MatMul must lower to dynamic MIL matmul:\n{mm_mil}"
    );

    // 3b. Transposed RHS MatMul (`transpose_rhs = true`) sets `transpose_y = bool(true)`.
    let mut mmt = ComputeGraph::new(alloc);
    let at = mmt.input(0, Shape::d2(32, 64), ScalarTy::F16, NumericPolicy::FLASH_F32);
    let bt = mmt.input(1, Shape::d2(48, 64), ScalarTy::F16, NumericPolicy::FLASH_F32);
    let ct = mmt.matmul(at, bt, true, NumericPolicy::FLASH_F32);
    mmt.set_output(ct);
    let mut mmt_mil = AString::new_in(alloc);
    emit_cir_mil(&mmt, "gemm_t_ane", sram, &mut mmt_mil)
        .expect("ANE MIL emission for transposed MatMul must succeed");
    assert!(mmt_mil.contains("val=bool(true)"), "transpose_rhs=true must emit val=bool(true):\n{mmt_mil}");

    // 4. Softmax (`axis = -1` via const()) and FusedMapReduce (`mul` + `reduce_sum`).
    let mut sm_g = ComputeGraph::new(alloc);
    let x = sm_g.input(0, Shape::d2(16, 32), ScalarTy::F16, NumericPolicy::STRICT);
    let sm = sm_g.softmax(x, 1, NumericPolicy::STRICT);
    let scaled = sm_g.scale(sm, 2.0, NumericPolicy::STRICT);
    let sum = sm_g.reduce(scaled, MonoidOp::Add, 1, NumericPolicy::STRICT);
    sm_g.set_output(sum);
    let mr_stats = optimize_graph(&mut sm_g);
    assert_eq!(mr_stats.map_reduce_fused, 1);

    let mut sm_mil = AString::new_in(alloc);
    emit_cir_mil(&sm_g, "softmax_mr_ane", sram, &mut sm_mil)
        .expect("ANE MIL emission for Softmax + FusedMapReduce must succeed");
    assert!(sm_mil.starts_with("program(1.3)\n"));
    assert!(!sm_mil.contains("//"));
    assert!(sm_mil.contains("val=int32(-1)"), "missing const axis=-1 for softmax:\n{sm_mil}");
    assert!(sm_mil.contains("softmax(axis="), "missing MIL softmax:\n{sm_mil}");
    assert!(sm_mil.contains("mul(x="), "missing MIL mul for fused scale:\n{sm_mil}");
    assert!(sm_mil.contains("reduce_sum(axes="), "missing MIL reduce_sum:\n{sm_mil}");
    assert!(sm_mil.contains("keep_dims="), "missing const keep_dims on reduce_sum:\n{sm_mil}");

    // 5. `ScalarTy::F64` is rejected up front by `check_npu_eligible`.
    let mut f64_g = ComputeGraph::new(alloc);
    let xf64 = f64_g.input(0, Shape::d2(8, 8), ScalarTy::F64, NumericPolicy::STRICT);
    let yf64 = f64_g.scale(xf64, 2.0, NumericPolicy::STRICT);
    f64_g.set_output(yf64);
    assert_eq!(
        check_npu_eligible(&f64_g, sram),
        Err(NpuIneligibleReason::UnsupportedScalarTy { node: xf64, ty: ScalarTy::F64 })
    );
}

/// Test 9 (ANE Eligibility & 3-Way Placement): `check_npu_eligible` refuses dynamic `Worklist`
/// graphs with `ContainsDynamicWorklist`, and `choose_placement_3way` routes:
/// (a) tiny `8x8` MatMul -> `Placement::Cpu`,
/// (b) dynamic `Worklist` raytracing graph -> `Placement::Gpu` (NPU refused with typed reason),
/// (c) dense `512x512` FlashAttention under `PlacementGoal::MinEnergy` -> `Placement::Npu` (ANE).
#[test]
fn ane_refuses_dynamic_worklist_and_3way_placement_routes_cpu_gpu_npu() {
    let alloc = test_alloc();
    let cpu = DeviceCostModel::APPLE_M_CPU;
    let gpu = DeviceCostModel::APPLE_M_GPU;
    let ane = NpuCostModel::APPLE_M4_ANE;

    // Empty graph is refused cleanly.
    let empty = ComputeGraph::new(alloc);
    assert_eq!(check_npu_eligible(&empty, ane.sram_bytes), Err(NpuIneligibleReason::EmptyGraph));

    // (a) Tiny 8x8 MatMul -> Cpu (launch overhead dominates GPU and ANE).
    let mut tiny = ComputeGraph::new(alloc);
    let a8 = tiny.input(0, Shape::d2(8, 8), ScalarTy::F32, NumericPolicy::FLASH_F32);
    let b8 = tiny.input(1, Shape::d2(8, 8), ScalarTy::F32, NumericPolicy::FLASH_F32);
    let c8 = tiny.matmul(a8, b8, false, NumericPolicy::FLASH_F32);
    tiny.set_output(c8);

    let tiny_lat = choose_placement_3way(&tiny, &cpu, &gpu, &ane, PlacementGoal::MinLatency);
    assert_eq!(tiny_lat.chosen, Placement::Cpu);
    assert_eq!(tiny_lat.npu_ineligible, None);
    assert!(tiny_lat.npu_est_ns.is_some());
    assert!(tiny_lat.cpu_est_ns < tiny_lat.gpu_est_ns);
    assert!(tiny_lat.cpu_est_ns < tiny_lat.npu_est_ns.expect("npu est"));

    // (b) Dynamic Worklist raytracing graph -> NPU refused, routed to Gpu.
    let mut wl = ComputeGraph::new(alloc);
    let init_rays = wl.input(0, Shape::d1(65_536), ScalarTy::F32, NumericPolicy::STRICT);
    let wave = wl.worklist(init_rays, 32, 65_536, NumericPolicy::STRICT);
    wl.set_output(wave);

    assert_eq!(
        check_npu_eligible(&wl, ane.sram_bytes),
        Err(NpuIneligibleReason::ContainsDynamicWorklist { node: wave })
    );
    let mut refused_mil = AString::new_in(alloc);
    assert_eq!(
        emit_cir_mil(&wl, "raytrace_worklist", ane.sram_bytes, &mut refused_mil),
        Err(AneEmitError::Ineligible(NpuIneligibleReason::ContainsDynamicWorklist { node: wave }))
    );
    assert!(refused_mil.is_empty(), "refused MIL emission must not emit partial output");

    let wl_dec = choose_placement_3way(&wl, &cpu, &gpu, &ane, PlacementGoal::MinLatency);
    assert_eq!(wl_dec.chosen, Placement::Gpu);
    assert_eq!(wl_dec.npu_est_ns, None);
    assert_eq!(wl_dec.npu_energy_nj, None);
    assert_eq!(
        wl_dec.npu_ineligible,
        Some(NpuIneligibleReason::ContainsDynamicWorklist { node: wave })
    );
    assert!(wl_dec.gpu_est_ns < wl_dec.cpu_est_ns);

    // (c) Dense 512x512 fused FlashAttention under MinEnergy -> Npu (Apple M4 ANE @ 4.5W).
    let mut fa = build_attention_graph(
        512,
        512,
        0.044_194_174, // 1 / sqrt(512)
        true,
        NumericPolicy::FLASH_F32,
        alloc,
    );
    let fa_stats = optimize_graph(&mut fa);
    assert_eq!(fa_stats.flash_attention_fused, 1);

    let fa_energy = choose_placement_3way(&fa, &cpu, &gpu, &ane, PlacementGoal::MinEnergy);
    assert_eq!(fa_energy.chosen, Placement::Npu);
    assert_eq!(fa_energy.npu_ineligible, None);
    let npu_nj = fa_energy.npu_energy_nj.expect("ANE energy must be present");
    assert!(
        npu_nj < fa_energy.gpu_energy_nj,
        "ANE energy ({npu_nj} nJ) must beat GPU ({} nJ)",
        fa_energy.gpu_energy_nj
    );
    assert!(
        npu_nj < fa_energy.cpu_energy_nj,
        "ANE energy ({npu_nj} nJ) must beat CPU ({} nJ)",
        fa_energy.cpu_energy_nj
    );

    // Also verify SRAM budget refusal when working set exceeds available SRAM.
    assert!(matches!(
        check_npu_eligible(&fa, 1024),
        Err(NpuIneligibleReason::ExceedsSramBudget { required, available: 1024 }) if required > 1024
    ));
}

/// Test 10 (Real-Silicon MSL 2.4): verifies `threads_per_threadgroup` cooperative loading,
/// 32 KiB SRAM capping on `head_dim = 128`, large `head_dim > 128` register-spill avoidance,
/// transposed & non-transposed `MatMul`, and bijective per-row `swizzle_sram_idx`.
#[test]
fn msl_real_silicon_invariants_matmul_flash_attention_and_bijective_swizzle() {
    let alloc = test_alloc();
    let gpu_profile = calibrated_apple_gpu_profile();

    // 1. MatMul (transpose_rhs = false & true): 64x48x32 uses hardware simdgroup_float8x8 32x32 tiles.
    for transpose_rhs in [false, true] {
        let mut mm = ComputeGraph::new(alloc);
        let a = mm.input(0, Shape::d2(64, 48), ScalarTy::F32, NumericPolicy::FLASH_F32);
        let b_shape = if transpose_rhs { Shape::d2(32, 48) } else { Shape::d2(48, 32) };
        let b = mm.input(1, b_shape, ScalarTy::F32, NumericPolicy::FLASH_F32);
        let c = mm.matmul(a, b, transpose_rhs, NumericPolicy::FLASH_F32);
        mm.set_output(c);

        let sched = synthesize_graph_schedule(&mm, &gpu_profile).expect("matmul GPU schedule");
        let mut msl = AString::new_in(alloc);
        emit_cir_msl(&mm, Some(&sched), "gemm_gpu", &mut msl).expect("MSL matmul emission");

        assert!(msl.contains("#include <metal_simdgroup_matrix>"));
        assert!(msl.contains("const device GemmGpuRoot* root [[buffer(0)]]"));
        assert!(msl.contains("uint3 tpg_size [[threads_per_threadgroup]]"));
        assert!(msl.contains("simdgroup_float8x8 acc00"));
        assert!(msl.contains("simdgroup_multiply_accumulate(acc00, a0, b0, acc00);"));
        assert!(msl.contains("swizzled_col"));
        let (tgs, tpg) = msl_dispatch_grid(&mm, Some(&sched));
        assert_eq!(tgs, [1, 2, 1]);
        assert_eq!(tpg, [128, 1, 1]);
    }

    // 1b. Odd-shaped MatMul (20x12x20) uses the general tiled fallback with tpg_size.x/y.
    {
        let mut mm_odd = ComputeGraph::new(alloc);
        let a = mm_odd.input(0, Shape::d2(20, 12), ScalarTy::F32, NumericPolicy::FLASH_F32);
        let b = mm_odd.input(1, Shape::d2(12, 20), ScalarTy::F32, NumericPolicy::FLASH_F32);
        let c = mm_odd.matmul(a, b, false, NumericPolicy::FLASH_F32);
        mm_odd.set_output(c);

        let mut msl_odd = AString::new_in(alloc);
        emit_cir_msl(&mm_odd, None, "gemm_odd", &mut msl_odd).expect("MSL odd matmul emission");
        assert!(msl_odd.contains("uint tpg_x = max(tpg_size.x, 1u);"));
        assert!(msl_odd.contains("uint tpg_y = max(tpg_size.y, 1u);"));
    }

    // 2. FlashAttention with head_dim = 128 uses register-resident Q + simd_sum cooperative lanes
    //    and caps KV_TILE <= 16 (2 * 16 * 128 * 4 == 16384 B <= 24576 B <= 32 KiB).
    let mut fa128 = build_attention_graph(128, 128, 0.088_388_35, false, NumericPolicy::FLASH_F32, alloc);
    assert_eq!(optimize_graph(&mut fa128).flash_attention_fused, 1);
    let sched128 = synthesize_graph_schedule(&fa128, &gpu_profile).expect("fa128 GPU schedule");
    let mut msl128 = AString::new_in(alloc);
    emit_cir_msl(&fa128, Some(&sched128), "fa_128", &mut msl128).expect("MSL fa128 emission");
    assert!(msl128.contains("float q_reg[4];"));
    assert!(msl128.contains("float dot = simd_sum(partial);"));
    let (fa_tgs, fa_tpg) = msl_dispatch_grid(&fa128, Some(&sched128));
    assert_eq!(fa_tgs, [32, 1, 1]);
    assert_eq!(fa_tpg, [128, 1, 1]);
    // Verify emitted smem_k element count satisfies 2 * smem_elems * 4 <= 24576 (smem_elems <= 3072).
    let msl128_s: &str = &msl128;
    let smem_marker = "threadgroup float smem_k[";
    let start = msl128_s.find(smem_marker).expect("smem_k declaration") + smem_marker.len();
    let end = start + msl128_s[start..].find(']').expect("closing bracket");
    let smem_elems: u32 = msl128_s[start..end].parse().expect("numeric smem_k size");
    assert!(
        u64::from(smem_elems) * 8 <= 24_576,
        "2 * smem_elems * 4 ({}) must stay <= 24576 B",
        u64::from(smem_elems) * 8
    );

    // 3. FlashAttention with head_dim = 256 (> 128) avoids `float acc[256];` register overflow.
    let mut fa256 = build_attention_graph(32, 256, 0.0625, false, NumericPolicy::FLASH_F32, alloc);
    assert_eq!(optimize_graph(&mut fa256).flash_attention_fused, 1);
    let mut msl256 = AString::new_in(alloc);
    emit_cir_msl(&fa256, None, "fa_256", &mut msl256).expect("MSL fa256 emission");
    assert!(!msl256.contains("float acc[256];"), "head_dim > 128 must not allocate stack acc[256]:\n{msl256}");
    assert!(msl256.contains("float prev = root->out0[row * HEAD_DIM + d];"));

    // 4. Exhaustive bijection & in-bounds check for the per-row XOR swizzle formula.
    for row_elems in [8u32, 16, 32, 64, 128] {
        for swizzle_bits in 0u32..=5 {
            let max_mask = (row_elems >> 2) - 1;
            let req_mask = (1u32 << swizzle_bits) - 1;
            let mask = req_mask.min(max_mask);
            for row in 0u32..32 {
                let mut seen = [false; 128];
                for col in 0u32..row_elems {
                    let swizzled_col = if swizzle_bits == 0 {
                        col
                    } else {
                        (col ^ ((row & mask) << 2)) & (row_elems - 1)
                    };
                    assert!(swizzled_col < row_elems);
                    assert!(
                        !seen[swizzled_col as usize],
                        "collision at row_elems={row_elems} bits={swizzle_bits} row={row} col={col}"
                    );
                    seen[swizzled_col as usize] = true;
                }
            }
        }
    }
}

/// Test 11 (Direct NVIDIA PTX 8.7): verifies PTX emission for Hopper (`sm_90a`) FlashAttention,
/// Blackwell (`sm_100a`) MatMul under both `contract_fma = true` (`FLASH_F32`) and strict IEEE
/// (`NumericPolicy::STRICT`), and `FusedMapReduce` with Aaltonen single-root-pointer ABI,
/// `cp.async`, warp butterfly `shfl.sync.bfly.b32`, `bar.sync 0`, and `ex2.approx.ftz.f32`.
#[test]
fn ptx_87_emission_hopper_and_blackwell_single_root_pointer() {
    let alloc = test_alloc();
    let gpu_profile = calibrated_apple_gpu_profile();

    // Target capability queries.
    assert_eq!(PtxTarget::Sm80Ampere.ptx_version(), "8.4");
    assert_eq!(PtxTarget::Sm80Ampere.sm_arch(), "sm_80");
    assert!(!PtxTarget::Sm80Ampere.supports_wgmma());
    assert!(!PtxTarget::Sm80Ampere.supports_tcgen05());

    assert_eq!(PtxTarget::Sm89Ada.ptx_version(), "8.4");
    assert_eq!(PtxTarget::Sm89Ada.sm_arch(), "sm_89");
    assert!(!PtxTarget::Sm89Ada.supports_wgmma());
    assert!(!PtxTarget::Sm89Ada.supports_tcgen05());

    assert_eq!(PtxTarget::Sm90aHopper.ptx_version(), "8.7");
    assert_eq!(PtxTarget::Sm90aHopper.sm_arch(), "sm_90a");
    assert!(PtxTarget::Sm90aHopper.supports_wgmma());
    assert!(!PtxTarget::Sm90aHopper.supports_tcgen05());

    assert_eq!(PtxTarget::Sm100aBlackwell.ptx_version(), "8.7");
    assert_eq!(PtxTarget::Sm100aBlackwell.sm_arch(), "sm_100a");
    assert!(PtxTarget::Sm100aBlackwell.supports_wgmma());
    assert!(PtxTarget::Sm100aBlackwell.supports_tcgen05());

    assert_eq!(PtxEmitOptions::HOPPER.target, PtxTarget::Sm90aHopper);
    assert!(PtxEmitOptions::HOPPER.use_tensor_cores);
    assert_eq!(PtxEmitOptions::BLACKWELL.target, PtxTarget::Sm100aBlackwell);
    assert!(PtxEmitOptions::BLACKWELL.use_tensor_cores);

    // 1. FusedFlashAttention on NVIDIA Hopper (sm_90a, PTX 8.7).
    let mut fa = build_attention_graph(
        16,
        8,
        0.353_553_38,
        true,
        NumericPolicy::FLASH_F32,
        alloc,
    );
    assert_eq!(optimize_graph(&mut fa).flash_attention_fused, 1);
    let fa_sched = synthesize_graph_schedule(&fa, &gpu_profile).expect("FA schedule");

    let mut fa_ptx = AString::new_in(alloc);
    emit_cir_ptx(&fa, Some(&fa_sched), "flash_attn_ptx", PtxEmitOptions::HOPPER, &mut fa_ptx)
        .expect("Hopper FlashAttention PTX emission must succeed");

    assert!(fa_ptx.contains(".version 8.7"), "missing .version 8.7:\n{fa_ptx}");
    assert!(fa_ptx.contains(".target sm_90a"), "missing .target sm_90a:\n{fa_ptx}");
    assert!(fa_ptx.contains(".address_size 64"), "missing .address_size 64:\n{fa_ptx}");
    assert!(fa_ptx.contains(".param .u64 root_ptr"), "missing Aaltonen root_ptr:\n{fa_ptx}");
    assert!(fa_ptx.contains("ld.param.u64    %rd_root, [root_ptr];"), "missing root_ptr load:\n{fa_ptx}");
    assert!(fa_ptx.contains("[%rd_root + 0]"), "missing in0 load:\n{fa_ptx}");
    assert!(fa_ptx.contains("[%rd_root + 8]"), "missing in1 load:\n{fa_ptx}");
    assert!(fa_ptx.contains("[%rd_root + 16]"), "missing in2 load:\n{fa_ptx}");
    assert!(fa_ptx.contains(".shared .align 16 .b8 smem_k["), "missing smem_k:\n{fa_ptx}");
    assert!(fa_ptx.contains(".shared .align 16 .b8 smem_v["), "missing smem_v:\n{fa_ptx}");
    assert!(fa_ptx.contains("cp.async.ca.shared.global"), "missing cp.async staging:\n{fa_ptx}");
    assert!(fa_ptx.contains("shfl.sync.bfly.b32"), "missing warp butterfly shuffle:\n{fa_ptx}");
    assert!(fa_ptx.contains("bar.sync 0"), "missing bar.sync 0:\n{fa_ptx}");
    assert!(fa_ptx.contains("ex2.approx.ftz.f32"), "missing fast ex2.approx.ftz.f32:\n{fa_ptx}");
    assert!(fa_ptx.contains("0f3FB8AA3B"), "missing exact log2(e) hex float literal:\n{fa_ptx}");
    assert!(fa_ptx.contains("fma.rn.f32"), "missing fma.rn.f32 under FLASH_F32:\n{fa_ptx}");
    assert!(fa_ptx.contains("wgmma.mma_async.sync.aligned"), "missing Hopper wgmma note:\n{fa_ptx}");
    assert!(fa_ptx.contains("ret;"), "missing ret;:\n{fa_ptx}");

    // 2a. MatMul on NVIDIA Blackwell (sm_100a, PTX 8.7) with contract_fma = true (FLASH_F32).
    let mut mm_fast = ComputeGraph::new(alloc);
    let a = mm_fast.input(0, Shape::d2(64, 48), ScalarTy::F32, NumericPolicy::FLASH_F32);
    let b = mm_fast.input(1, Shape::d2(48, 32), ScalarTy::F32, NumericPolicy::FLASH_F32);
    let c = mm_fast.matmul(a, b, false, NumericPolicy::FLASH_F32);
    mm_fast.set_output(c);
    let mm_sched = synthesize_graph_schedule(&mm_fast, &gpu_profile).expect("MatMul schedule");

    let mut mm_fast_ptx = AString::new_in(alloc);
    emit_cir_ptx(
        &mm_fast,
        Some(&mm_sched),
        "matmul_fast_ptx",
        PtxEmitOptions::BLACKWELL,
        &mut mm_fast_ptx,
    )
    .expect("Blackwell fast MatMul PTX emission must succeed");

    assert!(mm_fast_ptx.contains(".version 8.7"), "missing .version 8.7:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains(".target sm_100a"), "missing .target sm_100a:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains(".address_size 64"), "missing .address_size 64:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains(".param .u64 root_ptr"), "missing root_ptr:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains(".shared .align 16 .b8 smem_a["), "missing smem_a:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains(".shared .align 16 .b8 smem_b["), "missing smem_b:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains("cp.async.ca.shared.global"), "missing cp.async:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains("cp.async.commit_group;"), "missing cp.async.commit_group:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains("cp.async.wait_group 0;"), "missing cp.async.wait_group 0:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains("bar.sync 0"), "missing bar.sync 0:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains("fma.rn.f32"), "fast MatMul must emit fma.rn.f32:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains("tcgen05.mma"), "missing Blackwell tcgen05 note:\n{mm_fast_ptx}");
    assert!(mm_fast_ptx.contains("ret;"), "missing ret;:\n{mm_fast_ptx}");

    // 2b. MatMul on NVIDIA Blackwell (sm_100a) under strict IEEE-754 (contract_fma = false).
    let mut mm_strict = ComputeGraph::new(alloc);
    let sa = mm_strict.input(0, Shape::d2(64, 48), ScalarTy::F32, NumericPolicy::STRICT);
    let sb = mm_strict.input(1, Shape::d2(48, 32), ScalarTy::F32, NumericPolicy::STRICT);
    let sc = mm_strict.matmul(sa, sb, false, NumericPolicy::STRICT);
    mm_strict.set_output(sc);

    let mut mm_strict_ptx = AString::new_in(alloc);
    emit_cir_ptx(
        &mm_strict,
        Some(&mm_sched),
        "matmul_strict_ptx",
        PtxEmitOptions::BLACKWELL,
        &mut mm_strict_ptx,
    )
    .expect("Blackwell strict MatMul PTX emission must succeed");

    assert!(mm_strict_ptx.contains(".version 8.7"));
    assert!(mm_strict_ptx.contains(".target sm_100a"));
    assert!(mm_strict_ptx.contains(".address_size 64"));
    assert!(mm_strict_ptx.contains(".param .u64 root_ptr"));
    assert!(mm_strict_ptx.contains("bar.sync 0"));
    assert!(
        !mm_strict_ptx.contains("fma.rn.f32"),
        "strict IEEE MatMul must NOT contract into fma.rn.f32:\n{mm_strict_ptx}"
    );
    assert!(
        mm_strict_ptx.contains("mul.rn.f32"),
        "strict IEEE MatMul must emit separate mul.rn.f32:\n{mm_strict_ptx}"
    );
    assert!(
        mm_strict_ptx.contains("add.rn.f32"),
        "strict IEEE MatMul must emit separate add.rn.f32:\n{mm_strict_ptx}"
    );
    assert!(mm_strict_ptx.contains("ret;"));

    // 3. FusedMapReduce on Blackwell (zero intermediate global buffer).
    let mut mr = ComputeGraph::new(alloc);
    let x = mr.input(0, Shape::d2(8, 16), ScalarTy::F32, NumericPolicy::STRICT);
    let scaled = mr.scale(x, 1.375, NumericPolicy::STRICT);
    let reduced = mr.reduce(scaled, MonoidOp::Add, 1, NumericPolicy::STRICT);
    mr.set_output(reduced);
    assert_eq!(optimize_graph(&mut mr).map_reduce_fused, 1);

    let mut mr_ptx = AString::new_in(alloc);
    emit_cir_ptx(&mr, None, "map_reduce_ptx", PtxEmitOptions::BLACKWELL, &mut mr_ptx)
        .expect("FusedMapReduce PTX emission must succeed");

    assert!(mr_ptx.contains(".version 8.7"), "missing .version 8.7:\n{mr_ptx}");
    assert!(mr_ptx.contains(".target sm_100a"), "missing .target sm_100a:\n{mr_ptx}");
    assert!(mr_ptx.contains(".address_size 64"), "missing .address_size 64:\n{mr_ptx}");
    assert!(mr_ptx.contains(".param .u64 root_ptr"), "missing root_ptr:\n{mr_ptx}");
    assert!(mr_ptx.contains("Fused Map-Reduce"), "missing Fused Map-Reduce comment:\n{mr_ptx}");
    assert!(mr_ptx.contains("mul.rn.f32"), "missing scale mul.rn.f32:\n{mr_ptx}");
    assert!(mr_ptx.contains("add.rn.f32"), "missing reduce add.rn.f32:\n{mr_ptx}");
    assert!(mr_ptx.contains("st.global.f32"), "missing st.global.f32:\n{mr_ptx}");
    assert!(mr_ptx.contains("ret;"), "missing ret;:\n{mr_ptx}");
}

/// Test 12 (Metal 4.1 Neural Accelerators): verifies `mpp::tensor_ops::matmul2d` + L2-swizzled
/// GEMM emission across FP32-strict, FP32-relaxed, FP16, BF16->FP32, and INT8->INT32 (including
/// `transpose_rhs = true`), plus in-register `cooperative_tensor` FlashAttention-3 in FP16 and
/// FP32 with multi-head batching and exact dispatch grids.
#[test]
fn msl41_neural_accelerator_matmul_and_flash_attention_emission() {
    let alloc = test_alloc();

    assert!(NumericPolicy::FLASH_F32.allows_relaxed_matmul());
    assert!(!NumericPolicy::STRICT.allows_relaxed_matmul());

    // 1. MatMul across all 6 precision modes (1024x1024x1024).
    let mut mm = ComputeGraph::new(alloc);
    let a = mm.input(0, Shape::d2(1024, 1024), ScalarTy::F32, NumericPolicy::STRICT);
    let b = mm.input(1, Shape::d2(1024, 1024), ScalarTy::F32, NumericPolicy::STRICT);
    let c = mm.matmul(a, b, false, NumericPolicy::STRICT);
    mm.set_output(c);

    let cases: &[(Msl41ElemMode, &str, &str, &str, &str, &str, bool, [usize; 3])] = &[
        (
            Msl41ElemMode::Fp32Strict,
            "float",
            "float",
            "constexpr int BM = 64;",
            "constexpr int BN = 64;",
            "constexpr uint SWIZZLE_M = 8u;",
            false,
            [16, 16, 1],
        ),
        (
            Msl41ElemMode::Fp32Relaxed,
            "float",
            "float",
            "constexpr int BM = 64;",
            "constexpr int BN = 128;",
            "constexpr uint SWIZZLE_M = 8u;",
            true,
            [8, 16, 1],
        ),
        (
            Msl41ElemMode::Fp16,
            "half",
            "half",
            "constexpr int BM = 128;",
            "constexpr int BN = 64;",
            "constexpr uint SWIZZLE_M = 8u;",
            false,
            [16, 8, 1],
        ),
        (
            Msl41ElemMode::Bf16ToFp32,
            "bfloat",
            "float",
            "constexpr int BM = 128;",
            "constexpr int BN = 64;",
            "constexpr uint SWIZZLE_M = 8u;",
            false,
            [16, 8, 1],
        ),
        (
            Msl41ElemMode::Fp8E4M3,
            "uchar",
            "half",
            "constexpr int BM = 64;",
            "constexpr int BN = 64;",
            "constexpr uint SWIZZLE_M = 8u;",
            false,
            [16, 16, 1],
        ),
        (
            Msl41ElemMode::Int8ToInt32,
            "int8_t",
            "int32_t",
            "constexpr int BM = 64;",
            "constexpr int BN = 128;",
            "constexpr uint SWIZZLE_M = 16u;",
            false,
            [8, 16, 1],
        ),
    ];

    for &(mode, in_ty, out_ty, bm_decl, bn_decl, sw_decl, relaxed, expected_tgs) in cases {
        let mut src = AString::new_in(alloc);
        emit_cir_msl_for_target(
            &mm,
            None,
            "gemm_na",
            MslTarget::Msl41NeuralAccelerator,
            mode,
            &mut src,
        )
        .expect("MSL 4.1 matmul emission must succeed");

        assert!(src.contains("#include <metal_tensor>"), "missing <metal_tensor>:\n{src}");
        assert!(
            src.contains("#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>"),
            "missing MetalPerformancePrimitives header:\n{src}"
        );
        assert!(src.contains("using namespace mpp::tensor_ops;"), "missing mpp::tensor_ops:\n{src}");
        assert!(src.contains("const device GemmNaRoot* root [[buffer(0)]]"), "missing root ptr:\n{src}");
        let expected_in = match in_ty {
            "float" => "    device float* in0;",
            "half" => "    device half* in0;",
            "bfloat" => "    device bfloat* in0;",
            "uchar" => "    device uchar* in0;",
            "int8_t" => "    device int8_t* in0;",
            _ => unreachable!(),
        };
        let expected_out = match out_ty {
            "float" => "    device float* out0;",
            "half" => "    device half* out0;",
            "int32_t" => "    device int32_t* out0;",
            _ => unreachable!(),
        };
        assert!(src.contains(expected_in), "missing non-const device input ptr ({mode:?}):\n{src}");
        assert!(src.contains(expected_out), "missing device output ptr ({mode:?}):\n{src}");
        assert!(src.contains(bm_decl), "wrong BM tile for {mode:?}:\n{src}");
        assert!(src.contains(bn_decl), "wrong BN tile for {mode:?}:\n{src}");
        assert!(src.contains(sw_decl), "wrong L2 swizzle for {mode:?}:\n{src}");
        assert!(src.contains("uint gy = first_m + (in_group % cur_m);"), "missing L2 swizzle gy:\n{src}");
        assert!(src.contains("uint gx = in_group / cur_m;"), "missing L2 swizzle gx:\n{src}");
        assert!(src.contains("matmul2d_descriptor(BM, BN, static_cast<int>(dynamic_extent), false, false,"), "missing matmul2d_descriptor:\n{src}");
        if relaxed {
            assert!(src.contains(", false, true, matmul2d_descriptor::mode::multiply);"), "expected relaxed=true:\n{src}");
        } else {
            assert!(src.contains(", false, false, matmul2d_descriptor::mode::multiply);"), "expected relaxed=false:\n{src}");
        }
        assert!(src.contains("matmul2d<desc, execution_simdgroups<4>> op;"), "missing execution_simdgroups<4>:\n{src}");
        assert!(src.contains("op.run(mA, mB, mC);"), "missing op.run:\n{src}");

        let (tgs, tpg) = msl_dispatch_grid_for_target(
            &mm,
            None,
            MslTarget::Msl41NeuralAccelerator,
            mode,
            1,
        );
        assert_eq!(tgs, expected_tgs, "wrong threadgroup grid for {mode:?}");
        assert_eq!(tpg, [128, 1, 1], "wrong threads_per_threadgroup for {mode:?}");
    }

    // 1b. Transposed RHS MatMul (`transpose_rhs = true`) with small M=64 clamps BM=64 & slices B transposed.
    let mut mmt = ComputeGraph::new(alloc);
    let at = mmt.input(0, Shape::d2(64, 256), ScalarTy::F16, NumericPolicy::FLASH_F32);
    let bt = mmt.input(1, Shape::d2(128, 256), ScalarTy::F16, NumericPolicy::FLASH_F32);
    let ct = mmt.matmul(at, bt, true, NumericPolicy::FLASH_F32);
    mmt.set_output(ct);

    let mut mmt_src = AString::new_in(alloc);
    emit_cir_msl_for_target(
        &mmt,
        None,
        "gemm_t",
        MslTarget::Msl41NeuralAccelerator,
        Msl41ElemMode::FromGraph,
        &mut mmt_src,
    )
    .expect("transposed FP16 FromGraph matmul emission");
    assert!(mmt_src.contains("constexpr int BM = 64;"), "M < 128 must clamp BM=64:\n{mmt_src}");
    assert!(mmt_src.contains("device half* in0;"), "FromGraph F16 must emit half:\n{mmt_src}");
    assert!(mmt_src.contains("tB.slice<dynamic_extent, BN>(0, int(gx * uint(BN)))"), "missing transposed B slice:\n{mmt_src}");
    assert!(mmt_src.contains(", true, false, matmul2d_descriptor::mode::multiply);"), "missing transpose_rhs=true in descriptor:\n{mmt_src}");
    let (mmt_tgs, mmt_tpg) = msl_dispatch_grid_for_target(
        &mmt,
        None,
        MslTarget::Msl41NeuralAccelerator,
        Msl41ElemMode::FromGraph,
        1,
    );
    assert_eq!(mmt_tgs, [2, 1, 1]);
    assert_eq!(mmt_tpg, [128, 1, 1]);

    // 2. FP16 FlashAttention-3 (B=16, S=4096, D=128, causal=true).
    let mut fa_fp16 = build_attention_graph(
        4096,
        128,
        0.088_388_35,
        true,
        NumericPolicy::FLASH_F32,
        alloc,
    );
    assert_eq!(optimize_graph(&mut fa_fp16).flash_attention_fused, 1);

    let mut fa16_src = AString::new_in(alloc);
    emit_cir_msl_for_target(
        &fa_fp16,
        None,
        "fa3_fp16",
        MslTarget::Msl41NeuralAccelerator,
        Msl41ElemMode::Fp16,
        &mut fa16_src,
    )
    .expect("MSL 4.1 FP16 FA3 emission");

    assert!(fa16_src.contains("#include <metal_tensor>"));
    assert!(fa16_src.contains("#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>"));
    assert!(fa16_src.contains("device half* in0;"));
    assert!(fa16_src.contains("device half* out0;"));
    assert!(fa16_src.contains("constexpr int BQ = 32;"));
    assert!(fa16_src.contains("constexpr int BK = 256;"));
    assert!(fa16_src.contains("threadgroup half smem_sp[BQ * BK];"));
    assert!(fa16_src.contains("threadgroup float smem_m[BQ];"));
    assert!(fa16_src.contains("threadgroup float smem_l[BQ];"));
    assert!(fa16_src.contains("threadgroup half smem_rescale[BQ];"));
    assert!(fa16_src.contains("for (uint r = sg_id; r < uint(BQ); r += 4u)"));
    assert!(fa16_src.contains("reinterpret_cast<threadgroup half4*>(smem_sp + r * uint(BK))"));
    assert!(fa16_src.contains("float4 sv[2];"));
    assert!(fa16_src.contains("matmul2d_descriptor(BQ, BK, HD, false, true, false, matmul2d_descriptor::mode::multiply)"));
    assert!(fa16_src.contains("matmul2d_descriptor(BQ, HD, BK, false, false, false, matmul2d_descriptor::mode::multiply_accumulate)"));
    assert!(fa16_src.contains("matmul2d<desc_qk, execution_simdgroups<4>> op_qk;"));
    assert!(fa16_src.contains("matmul2d<desc_pv, execution_simdgroups<4>> op_pv;"));
    assert!(fa16_src.contains("get_destination_cooperative_tensor<decltype(tS), MVSlice, half>()"));
    assert!(fa16_src.contains("#pragma clang loop unroll(full)"));
    assert!(fa16_src.contains("oT.is_valid_element(i)"));
    assert!(fa16_src.contains("oT[i] *= smem_rescale[idx[1]];"));
    assert!(fa16_src.contains("smem_rescale[tid.x] = half((li > 0.0f) ? (1.0f / li) : 0.0f);"));
    assert!(fa16_src.contains("fast::exp2("));
    assert!(fa16_src.contains("int kb_limit = min(SEQ_LEN, qb + BQ);"));
    assert!(fa16_src.contains("ulong(tg_id.y) * ulong(SEQ_LEN) * ulong(HD)"));
    assert!(fa16_src.contains("oT.store(mO);"));

    let (fa16_tgs, fa16_tpg) = msl_dispatch_grid_for_target(
        &fa_fp16,
        None,
        MslTarget::Msl41NeuralAccelerator,
        Msl41ElemMode::Fp16,
        16,
    );
    assert_eq!(fa16_tgs, [128, 16, 1]);
    assert_eq!(fa16_tpg, [128, 1, 1]);

    // 3. FP32 FlashAttention-3 (B=16, S=4096, D=64, causal=false).
    let mut fa_fp32 = build_attention_graph(
        4096,
        64,
        0.125,
        false,
        NumericPolicy::FLASH_F32,
        alloc,
    );
    assert_eq!(optimize_graph(&mut fa_fp32).flash_attention_fused, 1);

    let mut fa32_src = AString::new_in(alloc);
    emit_cir_msl_for_target(
        &fa_fp32,
        None,
        "fa3_fp32",
        MslTarget::Msl41NeuralAccelerator,
        Msl41ElemMode::Fp32Strict,
        &mut fa32_src,
    )
    .expect("MSL 4.1 FP32 FA3 emission");

    assert!(fa32_src.contains("device float* in0;"));
    assert!(fa32_src.contains("device float* out0;"));
    assert!(fa32_src.contains("constexpr int BQ_SG = 16;"));
    assert!(fa32_src.contains("constexpr int NSG = 2;"));
    assert!(fa32_src.contains("constexpr int BK = 32;"));
    assert!(fa32_src.contains("constexpr float MARGIN = 12.0f;"));
    assert!(fa32_src.contains("bool ch = (tm > mo + MARGIN);"));
    assert!(!fa32_src.contains("threadgroup "));
    assert!(fa32_src.contains("matmul2d<desc_qk, execution_simdgroup> op_qk;"));
    assert!(fa32_src.contains("matmul2d<desc_pv, execution_simdgroup> op_pv;"));
    assert!(fa32_src.contains("qT.load(mQ_dev);"));
    assert!(fa32_src.contains("reduce_rows(sT, runMaxT, reduction_operation::max"));
    assert!(fa32_src.contains("reduce_rows(sT, rowSumT, reduction_operation::sum"));
    assert!(fa32_src.contains("runMaxT.map_iterator(s_it)"));
    assert!(fa32_src.contains("op_pv.get_left_input_cooperative_tensor<ElemTy, ElemTy, ElemTy>(sT)"));
    assert!(fa32_src.contains("oT.store(mO);"));

    let (fa32_tgs, fa32_tpg) = msl_dispatch_grid_for_target(
        &fa_fp32,
        None,
        MslTarget::Msl41NeuralAccelerator,
        Msl41ElemMode::Fp32Strict,
        16,
    );
    assert_eq!(fa32_tgs, [128, 16, 1]);
    assert_eq!(fa32_tpg, [64, 1, 1]);

    // 4. Small FlashAttention (seq_len=16 < 32) cleanly delegates to MSL 2.4 emitter & grid.
    let mut fa_small = build_attention_graph(
        16,
        32,
        0.176_776_7,
        false,
        NumericPolicy::FLASH_F32,
        alloc,
    );
    assert_eq!(optimize_graph(&mut fa_small).flash_attention_fused, 1);

    let mut small_src = AString::new_in(alloc);
    emit_cir_msl_for_target(
        &fa_small,
        None,
        "fa_small",
        MslTarget::Msl41NeuralAccelerator,
        Msl41ElemMode::Fp16,
        &mut small_src,
    )
    .expect("small FA delegation must succeed");
    assert!(small_src.contains("#include <metal_simdgroup_matrix>"));
    assert!(!small_src.contains("#include <metal_tensor>"));
    assert_eq!(
        msl_dispatch_grid_for_target(
            &fa_small,
            None,
            MslTarget::Msl41NeuralAccelerator,
            Msl41ElemMode::Fp16,
            16,
        ),
        msl_dispatch_grid(&fa_small, None)
    );
}
