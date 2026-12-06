use blaze_hw_probe::{
    DeviceMeta, HardwareProfile, MatrixUnit, ProbeKind, ProbeMeasurement, calibrate_profile,
};
use blaze_lir::flags::{FlagClass, Flags};
use blaze_lir::numeric::{NumericContractMask, verify_float_contract};
use blaze_lir::op::Op;
use blaze_lir::verify::verify_in;
use blaze_own::{AString, AVec, Alloc};

use crate::{
    ANE_IOSURFACE_ROW_ALIGN, AneEmitError, BoundaryMode, CirError, ComputeGraph, ComputeNode,
    ComputeOp, CotangentSeed, DeviceCostModel, DiffError, DiffMode, ElemOp, MonoidOp,
    Msl41ElemMode, MslTarget, NodeId, NpuCostModel, NpuIneligibleReason, NpuProof, NumericPolicy,
    Placement, PlacementGoal, PtxEmitOptions, PtxTarget, ScalarTy, Shape, check_npu_eligible,
    choose_placement, choose_placement_3way, compile_end_to_end, differentiate_forward,
    differentiate_reverse, emit_cir_mil, emit_cir_msl, emit_cir_msl_for_target, emit_cir_ptx,
    emit_cir_wgsl, eval_f32, exp_f32, iosurface_nchw64_for, lower_graph_to_lir, msl_dispatch_grid,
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

// ============================================================================
// Symbolic Reverse-Mode (VJP) & Forward-Mode (JVP) Differentiation on CIR
// ============================================================================

/// Helper: computes `sum_i (cotangent[i] * out[i])` for central finite-difference verification.
fn dot_slice(a: &[f32], b: &[f32]) -> f32 {
    assert_eq!(a.len(), b.len());
    let mut acc = 0.0_f64;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc += f64::from(x) * f64::from(y);
    }
    acc as f32
}

fn eval_fd_objective(
    graph: &ComputeGraph<'_>,
    base_inputs: &[&[f32]],
    target_slot: usize,
    replacement: &[f32],
    cotangent: Option<&[f32]>,
    alloc: Alloc<'_>,
) -> f32 {
    let mut slices = AVec::with_capacity_in(base_inputs.len(), alloc);
    for (i, &s) in base_inputs.iter().enumerate() {
        if i == target_slot {
            slices.push(replacement);
        } else {
            slices.push(s);
        }
    }
    let out = eval_f32(graph, slices.as_slice(), alloc).expect("FD eval");
    match cotangent {
        Some(c) => dot_slice(out.output(0).unwrap(), c),
        None => out.output(0).unwrap().iter().copied().sum::<f32>(),
    }
}

/// Helper: central finite-difference gradient `(f(x + h e_i) - f(x - h e_i)) / (2h)` of
/// `sum(cotangent * eval_f32(graph)[0])` with respect to input `target_slot`.
fn central_fd_grad<'a>(
    graph: &ComputeGraph<'_>,
    base_inputs: &[&[f32]],
    target_slot: usize,
    cotangent: Option<&[f32]>,
    h: f32,
    alloc: Alloc<'a>,
) -> AVec<'a, f32> {
    let target = base_inputs[target_slot];
    let mut grad = AVec::with_capacity_in(target.len(), alloc);
    let mut perturbed = AVec::from_slice_in(target, alloc);

    for idx in 0..target.len() {
        let orig = target[idx];

        perturbed[idx] = orig + h;
        let fp = eval_fd_objective(graph, base_inputs, target_slot, perturbed.as_slice(), cotangent, alloc);

        perturbed[idx] = orig - h;
        let fm = eval_fd_objective(graph, base_inputs, target_slot, perturbed.as_slice(), cotangent, alloc);

        perturbed[idx] = orig;
        grad.push((fp - fm) / (2.0 * h));
    }

    grad
}

#[test]
fn cir_diff_reverse_and_forward_elementwise_and_reduce_match_central_fd_and_emit_msl() {
    let alloc = test_alloc();
    assert_ne!(DiffMode::Reverse, DiffMode::Forward);

    // f(x, y) = sum_i (exp(0.5 * x_i) * (x_i - y_i) + x_i * y_i)
    let mut g = ComputeGraph::new(alloc);
    let x = g.input(0, Shape::d1(8), ScalarTy::F32, NumericPolicy::STRICT);
    let y = g.input(1, Shape::d1(8), ScalarTy::F32, NumericPolicy::STRICT);
    let half_x = g.scale(x, 0.5, NumericPolicy::STRICT);
    let ex = g.exp(half_x, NumericPolicy::STRICT);
    let diff = g.map_binary(x, y, ElemOp::Sub, NumericPolicy::STRICT);
    let term1 = g.map_binary(ex, diff, ElemOp::Mul, NumericPolicy::STRICT);
    let term2 = g.map_binary(x, y, ElemOp::Mul, NumericPolicy::STRICT);
    let sum_terms = g.map_binary(term1, term2, ElemOp::Add, NumericPolicy::STRICT);
    let out = g.reduce(sum_terms, MonoidOp::Add, 0, NumericPolicy::STRICT);
    g.set_output(out);

    let x_data = deterministic_matrix(8, 101, alloc);
    let y_data = deterministic_matrix(8, 202, alloc);
    let vx_data = deterministic_matrix(8, 303, alloc);
    let vy_data = deterministic_matrix(8, 404, alloc);
    let primal_inputs = [x_data.as_slice(), y_data.as_slice()];
    let tangent_inputs = [vx_data.as_slice(), vy_data.as_slice()];

    // 1. Reverse-mode VJP with unit cotangent.
    let rev = differentiate_reverse(&g, out, CotangentSeed::Unit, alloc)
        .expect("reverse diff must succeed");
    assert!(rev.simplifications > 0, "expected algebraic simplifications in reverse pass");
    assert_eq!(rev.cotangent_slot, None);
    assert!(rev.aux_inputs.is_empty());
    assert!(rev.grad_of(x).is_some());
    assert!(rev.grad_of(y).is_some());

    let rev_eval = rev.eval_f32(&primal_inputs, None, alloc).expect("reverse eval");
    let grad_x = rev_eval.output(0).unwrap();
    let grad_y = rev_eval.output(1).unwrap();

    let fd_x = central_fd_grad(&g, &primal_inputs, 0, None, 1e-3, alloc);
    let fd_y = central_fd_grad(&g, &primal_inputs, 1, None, 1e-3, alloc);
    assert!(
        max_abs_diff(grad_x, fd_x.as_slice()) < 1e-3,
        "reverse grad_x mismatch vs FD: {}",
        max_abs_diff(grad_x, fd_x.as_slice())
    );
    assert!(
        max_abs_diff(grad_y, fd_y.as_slice()) < 1e-3,
        "reverse grad_y mismatch vs FD: {}",
        max_abs_diff(grad_y, fd_y.as_slice())
    );

    // 2. Forward-mode JVP + inner-product adjoint check `<J v, 1> == <v, grad>`.
    let fwd = differentiate_forward(&g, alloc).expect("forward diff must succeed");
    assert_eq!(fwd.outputs.len(), 1);
    let fwd_eval = fwd
        .eval_f32(&primal_inputs, &tangent_inputs, alloc)
        .expect("forward eval");
    let jvp_val = fwd_eval.output(fwd.outputs[0].tangent_output_index).unwrap()[0];
    let vjp_dot = dot_slice(grad_x, vx_data.as_slice()) + dot_slice(grad_y, vy_data.as_slice());
    assert!(
        (jvp_val - vjp_dot).abs() < 1e-4,
        "JVP {jvp_val} must equal <grad, v> {vjp_dot}"
    );

    // 3. Lower both differentiated graphs directly to Metal MSL.
    let mut rev_msl = AString::new_in(alloc);
    emit_cir_msl(&rev.graph, None, "elem_grad_rev", &mut rev_msl)
        .expect("emit_cir_msl on reverse-differentiated graph must succeed");
    assert!(rev_msl.contains("kernel void elem_grad_rev("));

    let mut fwd_msl = AString::new_in(alloc);
    emit_cir_msl(&fwd.graph, None, "elem_jvp_fwd", &mut fwd_msl)
        .expect("emit_cir_msl on forward-differentiated graph must succeed");
    assert!(fwd_msl.contains("kernel void elem_jvp_fwd("));
}

#[test]
fn cir_diff_second_order_reverse_and_forward_over_reverse_hvp() {
    let alloc = test_alloc();

    // Separable scalar objective: f(x) = sum_i (x_i * exp(x_i))
    // f'(x_i) = (1 + x_i) * exp(x_i)
    // f''(x_i) = (2 + x_i) * exp(x_i)
    let mut g = ComputeGraph::new(alloc);
    let x = g.input(0, Shape::d1(6), ScalarTy::F32, NumericPolicy::STRICT);
    let ex = g.exp(x, NumericPolicy::STRICT);
    let prod = g.map_binary(x, ex, ElemOp::Mul, NumericPolicy::STRICT);
    let out = g.reduce(prod, MonoidOp::Add, 0, NumericPolicy::STRICT);
    g.set_output(out);

    let x_data = deterministic_matrix(6, 555, alloc);
    let inputs = [x_data.as_slice()];

    let rev1 = differentiate_reverse(&g, out, CotangentSeed::Unit, alloc)
        .expect("1st-order reverse diff");
    let grad1_node = rev1.grad_of(x).expect("grad1 node");
    let rev1_out = rev1.eval_f32(&inputs, None, alloc).expect("rev1 eval");
    for (i, &xi) in x_data.iter().enumerate() {
        let exact_d1 = (1.0 + xi) * exp_f32(xi);
        assert!(
            (rev1_out.output(0).unwrap()[i] - exact_d1).abs() < 1e-5,
            "1st derivative mismatch at {i}"
        );
    }

    // Call differentiate_reverse a SECOND time directly on `rev1.graph`!
    let rev2 = differentiate_reverse(&rev1.graph, grad1_node, CotangentSeed::Unit, alloc)
        .expect("2nd-order reverse-over-reverse diff");
    let rev2_out = rev2.eval_f32(&inputs, None, alloc).expect("rev2 eval");
    for (i, &xi) in x_data.iter().enumerate() {
        let exact_d2 = (2.0 + xi) * exp_f32(xi);
        assert!(
            (rev2_out.output(0).unwrap()[i] - exact_d2).abs() < 1e-5,
            "2nd derivative mismatch at {i}: got {}, expected {exact_d2}",
            rev2_out.output(0).unwrap()[i]
        );
    }

    // Forward-over-reverse exact Hessian-Vector Product (HVP) on coupled f(x, y) = sum((x * y) * exp(0.25 * x)).
    let mut g2 = ComputeGraph::new(alloc);
    let gx = g2.input(0, Shape::d1(4), ScalarTy::F32, NumericPolicy::STRICT);
    let gy = g2.input(1, Shape::d1(4), ScalarTy::F32, NumericPolicy::STRICT);
    let xy = g2.map_binary(gx, gy, ElemOp::Mul, NumericPolicy::STRICT);
    let sx = g2.scale(gx, 0.25, NumericPolicy::STRICT);
    let esx = g2.exp(sx, NumericPolicy::STRICT);
    let prod2 = g2.map_binary(xy, esx, ElemOp::Mul, NumericPolicy::STRICT);
    let out2 = g2.reduce(prod2, MonoidOp::Add, 0, NumericPolicy::STRICT);
    g2.set_output(out2);

    let rev_g2 = differentiate_reverse(&g2, out2, CotangentSeed::Unit, alloc).expect("rev g2");
    let hvp = differentiate_forward(&rev_g2.graph, alloc).expect("forward-over-reverse HVP");

    let xv = deterministic_matrix(4, 701, alloc);
    let yv = deterministic_matrix(4, 702, alloc);
    let vx = deterministic_matrix(4, 703, alloc);
    let vy = deterministic_matrix(4, 704, alloc);
    let hvp_eval = hvp
        .eval_f32(&[xv.as_slice(), yv.as_slice()], &[vx.as_slice(), vy.as_slice()], alloc)
        .expect("HVP eval");
    let hvp_x = hvp_eval.output(hvp.outputs[0].tangent_output_index).unwrap();
    let hvp_y = hvp_eval.output(hvp.outputs[1].tangent_output_index).unwrap();

    // Compare HVP against directional central finite differences of `rev_g2`.
    let h = 1e-3_f32;
    let mut xp = AVec::with_capacity_in(4, alloc);
    let mut xm = AVec::with_capacity_in(4, alloc);
    let mut yp = AVec::with_capacity_in(4, alloc);
    let mut ym = AVec::with_capacity_in(4, alloc);
    for i in 0..4 {
        xp.push(xv[i] + h * vx[i]);
        xm.push(xv[i] - h * vx[i]);
        yp.push(yv[i] + h * vy[i]);
        ym.push(yv[i] - h * vy[i]);
    }
    let gp = rev_g2.eval_f32(&[xp.as_slice(), yp.as_slice()], None, alloc).expect("gp");
    let gm = rev_g2.eval_f32(&[xm.as_slice(), ym.as_slice()], None, alloc).expect("gm");
    for i in 0..4 {
        let fd_hx = (gp.output(0).unwrap()[i] - gm.output(0).unwrap()[i]) / (2.0 * h);
        let fd_hy = (gp.output(1).unwrap()[i] - gm.output(1).unwrap()[i]) / (2.0 * h);
        assert!((hvp_x[i] - fd_hx).abs() < 1e-3, "HVP x mismatch at {i}: {} vs {fd_hx}", hvp_x[i]);
        assert!((hvp_y[i] - fd_hy).abs() < 1e-3, "HVP y mismatch at {i}: {} vs {fd_hy}", hvp_y[i]);
    }

    let mut msl = AString::new_in(alloc);
    emit_cir_msl(&rev2.graph, None, "second_order_grad", &mut msl)
        .expect("emit_cir_msl on 2nd-order graph must succeed");
    assert!(msl.contains("kernel void second_order_grad("));
}

#[test]
fn cir_diff_matmul_softmax_and_flash_attention_match_central_fd() {
    let alloc = test_alloc();

    // 1. Non-square MatMul backward (`transpose_rhs = false`): C [3, 2] = A [3, 4] @ B [4, 2].
    let mut mm = ComputeGraph::new(alloc);
    let a = mm.input(0, Shape::d2(3, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let b = mm.input(1, Shape::d2(4, 2), ScalarTy::F32, NumericPolicy::STRICT);
    let c = mm.matmul(a, b, false, NumericPolicy::STRICT);
    mm.set_output(c);

    let a_data = deterministic_matrix(12, 11, alloc);
    let b_data = deterministic_matrix(8, 22, alloc);
    let dc_data = deterministic_matrix(6, 33, alloc);
    let mm_inputs = [a_data.as_slice(), b_data.as_slice()];

    let mm_rev = differentiate_reverse(&mm, c, CotangentSeed::ExplicitInput, alloc)
        .expect("matmul reverse diff");
    let mm_rev_out = mm_rev
        .eval_f32(&mm_inputs, Some(dc_data.as_slice()), alloc)
        .expect("matmul reverse eval");
    let fd_da = central_fd_grad(&mm, &mm_inputs, 0, Some(dc_data.as_slice()), 1e-3, alloc);
    let fd_db = central_fd_grad(&mm, &mm_inputs, 1, Some(dc_data.as_slice()), 1e-3, alloc);
    assert!(max_abs_diff(mm_rev_out.output(0).unwrap(), fd_da.as_slice()) < 1e-3);
    assert!(max_abs_diff(mm_rev_out.output(1).unwrap(), fd_db.as_slice()) < 1e-3);

    let mut mm_msl = AString::new_in(alloc);
    emit_cir_msl(&mm_rev.graph, None, "matmul_grad", &mut mm_msl)
        .expect("emit_cir_msl on MatMul backward graph must succeed");
    assert!(mm_msl.contains("kernel void matmul_grad("));

    // 2. Non-square MatMul backward (`transpose_rhs = true`) with Unit cotangent:
    //    C [3, 2] = A [3, 4] @ B^T where B is [2, 4].
    let mut mmt = ComputeGraph::new(alloc);
    let at = mmt.input(0, Shape::d2(3, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let bt = mmt.input(1, Shape::d2(2, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let ct = mmt.matmul(at, bt, true, NumericPolicy::STRICT);
    mmt.set_output(ct);

    let mmt_rev = differentiate_reverse(&mmt, ct, CotangentSeed::Unit, alloc)
        .expect("transposed matmul reverse diff");
    let mmt_out = mmt_rev.eval_f32(&mm_inputs, None, alloc).expect("transposed matmul eval");
    let fd_dat = central_fd_grad(&mmt, &mm_inputs, 0, None, 1e-3, alloc);
    let fd_dbt = central_fd_grad(&mmt, &mm_inputs, 1, None, 1e-3, alloc);
    assert!(max_abs_diff(mmt_out.output(0).unwrap(), fd_dat.as_slice()) < 1e-3);
    assert!(max_abs_diff(mmt_out.output(1).unwrap(), fd_dbt.as_slice()) < 1e-3);

    // 3. Rectangular 2D Softmax VJP + JVP (`[3, 4]`).
    let mut sm = ComputeGraph::new(alloc);
    let sx = sm.input(0, Shape::d2(3, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let sy = sm.softmax(sx, 1, NumericPolicy::STRICT);
    sm.set_output(sy);

    let sm_x = deterministic_matrix(12, 44, alloc);
    let sm_dy = deterministic_matrix(12, 55, alloc);
    let sm_vx = deterministic_matrix(12, 66, alloc);
    let sm_rev = differentiate_reverse(&sm, sy, CotangentSeed::ExplicitInput, alloc)
        .expect("softmax reverse diff");
    let sm_rev_out = sm_rev
        .eval_f32(&[sm_x.as_slice()], Some(sm_dy.as_slice()), alloc)
        .expect("softmax reverse eval");
    let fd_sm = central_fd_grad(&sm, &[sm_x.as_slice()], 0, Some(sm_dy.as_slice()), 1e-3, alloc);
    assert!(max_abs_diff(sm_rev_out.output(0).unwrap(), fd_sm.as_slice()) < 1e-3);

    let sm_fwd = differentiate_forward(&sm, alloc).expect("softmax forward diff");
    let sm_fwd_out = sm_fwd
        .eval_f32(&[sm_x.as_slice()], &[sm_vx.as_slice()], alloc)
        .expect("softmax forward eval");
    let sm_jvp_dot = dot_slice(
        sm_fwd_out.output(sm_fwd.outputs[0].tangent_output_index).unwrap(),
        sm_dy.as_slice(),
    );
    let sm_vjp_dot = dot_slice(sm_rev_out.output(0).unwrap(), sm_vx.as_slice());
    assert!((sm_jvp_dot - sm_vjp_dot).abs() < 1e-4);

    // 4. Fused FlashAttention (causal = true) reverse VJP & forward JVP vs central FD.
    let mut fa = build_attention_graph(4, 4, 0.5, true, NumericPolicy::FLASH_F32, alloc);
    assert_eq!(optimize_graph(&mut fa).flash_attention_fused, 1);
    let fa_out_id = fa.outputs()[0];

    let q_data = deterministic_matrix(16, 71, alloc);
    let k_data = deterministic_matrix(16, 72, alloc);
    let v_data = deterministic_matrix(16, 73, alloc);
    let do_data = deterministic_matrix(16, 74, alloc);
    let fa_inputs = [q_data.as_slice(), k_data.as_slice(), v_data.as_slice()];

    let fa_rev = differentiate_reverse(&fa, fa_out_id, CotangentSeed::ExplicitInput, alloc)
        .expect("FlashAttention reverse diff");
    let fa_rev_out = fa_rev
        .eval_f32(&fa_inputs, Some(do_data.as_slice()), alloc)
        .expect("FlashAttention reverse eval");

    for slot in 0..3 {
        let fd = central_fd_grad(&fa, &fa_inputs, slot, Some(do_data.as_slice()), 1e-3, alloc);
        let err = max_abs_diff(fa_rev_out.output(slot).unwrap(), fd.as_slice());
        assert!(err < 1e-3, "FlashAttention d(input {slot}) mismatch vs FD: {err}");
    }

    let fa_fwd = differentiate_forward(&fa, alloc).expect("FlashAttention forward diff");
    assert!(fa_fwd.aux_inputs.is_empty(), "FlashAttention JVP needs zero aux inputs");
    let dq_t = deterministic_matrix(16, 81, alloc);
    let dk_t = deterministic_matrix(16, 82, alloc);
    let dv_t = deterministic_matrix(16, 83, alloc);
    let fa_fwd_out = fa_fwd
        .eval_f32(&fa_inputs, &[dq_t.as_slice(), dk_t.as_slice(), dv_t.as_slice()], alloc)
        .expect("FlashAttention forward eval");
    let jvp_o = fa_fwd_out.output(fa_fwd.outputs[0].tangent_output_index).unwrap();
    let lhs_ip = dot_slice(jvp_o, do_data.as_slice());
    let rhs_ip = dot_slice(fa_rev_out.output(0).unwrap(), dq_t.as_slice())
        + dot_slice(fa_rev_out.output(1).unwrap(), dk_t.as_slice())
        + dot_slice(fa_rev_out.output(2).unwrap(), dv_t.as_slice());
    assert!(
        (lhs_ip - rhs_ip).abs() < 1e-4,
        "FlashAttention JVP-VJP inner-product mismatch: {lhs_ip} vs {rhs_ip}"
    );
}

#[test]
fn cir_diff_fused_map_reduce_and_error_cases() {
    let alloc = test_alloc();

    // FusedMapReduce L2-norm-squared: sum(x * x) -> grad = 2 * x.
    let mut sq = ComputeGraph::new(alloc);
    let x = sq.input(0, Shape::d2(2, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let x2 = sq.map_binary(x, x, ElemOp::Mul, NumericPolicy::STRICT);
    let sum_sq = sq.reduce(x2, MonoidOp::Add, 1, NumericPolicy::STRICT);
    sq.set_output(sum_sq);
    assert_eq!(optimize_graph(&mut sq).map_reduce_fused, 1);

    let x_data = deterministic_matrix(8, 99, alloc);
    let rev_sq = differentiate_reverse(&sq, sum_sq, CotangentSeed::Unit, alloc)
        .expect("fused map-reduce reverse diff");
    let rev_sq_out = rev_sq.eval_f32(&[x_data.as_slice()], None, alloc).expect("eval");
    for (i, &xi) in x_data.iter().enumerate() {
        assert!((rev_sq_out.output(0).unwrap()[i] - 2.0 * xi).abs() < 1e-6);
    }

    // Error handling: empty graph, invalid node, non-differentiable worklist & int cast, Reduce(Max).
    let empty = ComputeGraph::new(alloc);
    assert_eq!(
        differentiate_reverse(&empty, NodeId(0), CotangentSeed::Unit, alloc).unwrap_err(),
        DiffError::EmptyGraph
    );
    assert_eq!(differentiate_forward(&empty, alloc).unwrap_err(), DiffError::EmptyGraph);
    assert_eq!(
        differentiate_reverse(&sq, NodeId(999), CotangentSeed::Unit, alloc).unwrap_err(),
        DiffError::InvalidNode
    );

    let mut wl = ComputeGraph::new(alloc);
    let wi = wl.input(0, Shape::d1(4), ScalarTy::F32, NumericPolicy::STRICT);
    let wo = wl.worklist(wi, 4, 16, NumericPolicy::STRICT);
    wl.set_output(wo);
    assert_eq!(
        differentiate_reverse(&wl, wo, CotangentSeed::Unit, alloc).unwrap_err(),
        DiffError::NonDifferentiableOp
    );
    assert_eq!(differentiate_forward(&wl, alloc).unwrap_err(), DiffError::NonDifferentiableOp);

    let mut rmax = ComputeGraph::new(alloc);
    let rx = rmax.input(0, Shape::d1(4), ScalarTy::F32, NumericPolicy::STRICT);
    let ro = rmax.reduce(rx, MonoidOp::Max, 0, NumericPolicy::STRICT);
    rmax.set_output(ro);
    assert!(matches!(
        differentiate_reverse(&rmax, ro, CotangentSeed::Unit, alloc),
        Err(DiffError::UnsupportedOp(_))
    ));
}

#[test]
fn fft2d_roundtrip_oracle_verify_roofline_and_gpu_emit() {
    let alloc = test_alloc();
    let height = 8u32;
    let width = 8u32;
    let elems_complex = (height * width * 2) as usize;
    let input_data = deterministic_matrix(elems_complex, 2040, alloc);

    // 1. Forward + Inverse complex 2D FFT round-trip on CPU oracle matches input to < 1e-4.
    let mut rt = ComputeGraph::new(alloc);
    let x = rt.input(0, Shape::d3(height, width, 2), ScalarTy::F32, NumericPolicy::STRICT);
    let spec = rt.fft2d(x, false, NumericPolicy::STRICT);
    let back = rt.fft2d(spec, true, NumericPolicy::STRICT);
    rt.set_output(back);
    rt.verify().expect("complex 2D FFT round-trip graph must verify");

    let rt_out = eval_f32(&rt, &[input_data.as_slice()], alloc).expect("fft2d round-trip eval");
    let err = max_abs_diff(rt_out.output(0).unwrap(), input_data.as_slice());
    assert!(err < 1e-4, "FFT2d forward+inverse round-trip max abs diff {err} exceeded 1e-4");

    // 2. Single-op FFT2d roofline FLOPs (5 * N * log2(N)), ANE ineligibility, MSL, WGSL, PTX, LIR.
    let mut fwd = ComputeGraph::new(alloc);
    let fx = fwd.input(0, Shape::d3(height, width, 2), ScalarTy::F32, NumericPolicy::STRICT);
    let fy = fwd.fft2d(fx, false, NumericPolicy::STRICT);
    fwd.set_output(fy);
    fwd.verify().expect("single fft2d verifies");

    // N = 64, log2(N) = 6 => 5 * 64 * 6 = 1920 FLOPs.
    let (flops, hbm_bytes) = fwd.estimate_flops_and_bytes();
    assert_eq!(flops, 5 * 64 * 6);
    assert_eq!(hbm_bytes, 2 * (elems_complex as u64) * 4);

    // ANE cleanly reports NpuIneligibleReason::UnsupportedOp.
    assert_eq!(
        check_npu_eligible(&fwd, NpuCostModel::APPLE_M4_ANE.sram_bytes),
        Err(NpuIneligibleReason::UnsupportedOp { node: fy, op: "Fft2d" })
    );
    let p3 = choose_placement_3way(
        &fwd,
        &DeviceCostModel::APPLE_M_CPU,
        &DeviceCostModel::APPLE_M_GPU,
        &NpuCostModel::APPLE_M4_ANE,
        PlacementGoal::MinLatency,
    );
    assert_eq!(
        p3.npu_ineligible,
        Some(NpuIneligibleReason::UnsupportedOp { node: fy, op: "Fft2d" })
    );

    // Emit MSL (threadgroup float2 s_buf + threadgroup_barrier + Radix-2 Cooley-Tukey).
    let mut msl = AString::new_in(alloc);
    emit_cir_msl(&fwd, None, "ocean_fft2d", &mut msl).expect("MSL FFT2d emit");
    assert!(msl.contains("threadgroup float2 s_buf["), "MSL missing threadgroup float2 s_buf:\n{msl}");
    assert!(
        msl.contains("threadgroup_barrier(mem_flags::mem_threadgroup);"),
        "MSL missing threadgroup_barrier:\n{msl}"
    );
    assert!(msl.contains("reverse_bits("), "MSL missing Radix-2 bit-reversal:\n{msl}");
    let (grid, tpg) = msl_dispatch_grid(&fwd, None);
    assert_eq!(grid, [1, 1, 1]);
    assert_eq!(tpg, [8, 1, 1]);

    // Emit WGSL (var<workgroup> s_buf + workgroupBarrier + reverseBits).
    let mut wgsl = AString::new_in(alloc);
    emit_cir_wgsl(&fwd, None, "ocean_fft2d", &mut wgsl).expect("WGSL FFT2d emit");
    assert!(wgsl.contains("var<workgroup> s_buf:"), "WGSL missing workgroup s_buf:\n{wgsl}");
    assert!(wgsl.contains("workgroupBarrier();"), "WGSL missing workgroupBarrier:\n{wgsl}");
    assert!(wgsl.contains("reverseBits("), "WGSL missing Radix-2 reverseBits:\n{wgsl}");

    // Emit PTX and LIR cleanly without panic.
    let mut ptx = AString::new_in(alloc);
    emit_cir_ptx(&fwd, None, "ocean_fft2d", PtxEmitOptions::HOPPER, &mut ptx).expect("PTX FFT2d");
    assert!(ptx.contains("smem_fft["), "PTX missing shared FFT staging:\n{ptx}");
    let lir = lower_graph_to_lir(&fwd, None, alloc).expect("LIR FFT2d lowering");
    verify_in(lir.func.view(), alloc).expect("LIR FFT2d verifies");

    // Large 64x64 grid (> 2048 elements) emits line-staged SRAM FFT (s_buf[64]).
    let mut big = ComputeGraph::new(alloc);
    let bx = big.input(0, Shape::d3(64, 64, 2), ScalarTy::F32, NumericPolicy::STRICT);
    let by = big.fft2d(bx, true, NumericPolicy::STRICT);
    big.set_output(by);
    big.verify().expect("64x64 FFT2d verifies");
    let mut big_msl = AString::new_in(alloc);
    emit_cir_msl(&big, None, "big_ifft", &mut big_msl).expect("large MSL IFFT2d emit");
    assert!(big_msl.contains("threadgroup float2 s_buf[64];"), "{big_msl}");

    // Verification rejects non-power-of-two and > 1024 FFT dimensions.
    let mut bad_pow2 = ComputeGraph::new(alloc);
    let bp_in = bad_pow2.input(0, Shape::d2(6, 8), ScalarTy::F32, NumericPolicy::STRICT);
    let bp_out = bad_pow2.fft2d(bp_in, false, NumericPolicy::STRICT);
    bad_pow2.set_output(bp_out);
    assert_eq!(bad_pow2.verify().unwrap_err(), CirError::InvalidBound { node: bp_out });

    let mut bad_max = ComputeGraph::new(alloc);
    let bm_in = bad_max.input(0, Shape::d2(2048, 8), ScalarTy::F32, NumericPolicy::STRICT);
    let bm_out = bad_max.fft2d(bm_in, false, NumericPolicy::STRICT);
    bad_max.set_output(bm_out);
    assert_eq!(bad_max.verify().unwrap_err(), CirError::InvalidBound { node: bm_out });
}

#[test]
fn stencil2d_map_fusion_oracle_and_gpu_emit() {
    let alloc = test_alloc();
    let h = 8u32;
    let w = 8u32;
    let x_data = deterministic_matrix((h * w) as usize, 3030, alloc);

    for (radius, boundary) in [
        (1u8, BoundaryMode::Neumann),
        (2u8, BoundaryMode::Wrap),
        (1u8, BoundaryMode::Clamp),
    ] {
        let mut g = ComputeGraph::new(alloc);
        let x = g.input(0, Shape::d2(h, w), ScalarTy::F32, NumericPolicy::STRICT);
        let scaled = g.scale(x, 0.75, NumericPolicy::STRICT);
        let st = g.stencil2d(scaled, radius, boundary, NumericPolicy::STRICT);
        g.set_output(st);
        g.verify().expect("pre-fusion map+stencil verifies");

        let pre_hbm = g.estimated_hbm_bytes();
        let pre_out = eval_f32(&g, &[x_data.as_slice()], alloc).expect("pre-fusion stencil eval");

        let stats = optimize_graph(&mut g);
        g.verify().expect("post-fusion map+stencil verifies");
        let post_out = eval_f32(&g, &[x_data.as_slice()], alloc).expect("post-fusion stencil eval");

        assert_eq!(stats.map_stencil_fused, 1);
        assert!(stats.hbm_bytes_saved > 0);
        assert_eq!(pre_hbm - g.estimated_hbm_bytes(), stats.hbm_bytes_saved);
        assert!(g.is_dead(scaled), "intermediate Map node must be eliminated");
        assert!(matches!(
            g.node(st).unwrap().op,
            ComputeOp::FusedMapStencil {
                input,
                map_op: ElemOp::Scale(_),
                width: 8,
                height: 8,
                radius: r,
                boundary: b,
            } if input == x && r == radius && b == boundary
        ));

        let diff = max_abs_diff(pre_out.output(0).unwrap(), post_out.output(0).unwrap());
        assert_eq!(diff, 0.0, "FusedMapStencil must match unfused Map->Stencil2d bit-for-bit");

        // Emit tiled threadgroup halo-cached MSL, WGSL, PTX, and verified LIR.
        let mut msl = AString::new_in(alloc);
        emit_cir_msl(&g, None, "wave_stencil", &mut msl).expect("MSL fused stencil emit");
        assert!(msl.contains("threadgroup float s_tile["), "{msl}");
        assert!(msl.contains("threadgroup_barrier(mem_flags::mem_threadgroup);"), "{msl}");

        let mut wgsl = AString::new_in(alloc);
        emit_cir_wgsl(&g, None, "wave_stencil", &mut wgsl).expect("WGSL fused stencil emit");
        assert!(wgsl.contains("var<workgroup> s_tile:"), "{wgsl}");
        assert!(wgsl.contains("workgroupBarrier();"), "{wgsl}");

        let mut ptx = AString::new_in(alloc);
        emit_cir_ptx(&g, None, "wave_stencil", PtxEmitOptions::HOPPER, &mut ptx)
            .expect("PTX fused stencil emit");
        assert!(ptx.contains("smem_tile["), "{ptx}");

        let lir = lower_graph_to_lir(&g, None, alloc).expect("LIR fused stencil lowering");
        verify_in(lir.func.view(), alloc).expect("LIR fused stencil verifies");
    }

    // Verification rejects out-of-range stencil radius (0 and 5).
    for bad_r in [0u8, 5u8] {
        let mut bad = ComputeGraph::new(alloc);
        let bx = bad.input(0, Shape::d2(8, 8), ScalarTy::F32, NumericPolicy::STRICT);
        let bs = bad.stencil2d(bx, bad_r, BoundaryMode::Neumann, NumericPolicy::STRICT);
        bad.set_output(bs);
        assert_eq!(bad.verify().unwrap_err(), CirError::InvalidBound { node: bs });
    }
}

#[test]
fn autodiff_reverse_and_forward_through_fft2d_and_stencil2d() {
    let alloc = test_alloc();

    // 1. Complex Fft2d (forward & inverse): reverse VJP & forward JVP vs central FD and <Jv, w> == <v, J^T w>.
    for inverse in [false, true] {
        let mut g = ComputeGraph::new(alloc);
        let x = g.input(0, Shape::d3(4, 4, 2), ScalarTy::F32, NumericPolicy::STRICT);
        let y = g.fft2d(x, inverse, NumericPolicy::STRICT);
        g.set_output(y);

        let x_data = deterministic_matrix(32, 4100 + u64::from(inverse), alloc);
        let dy_data = deterministic_matrix(32, 4200 + u64::from(inverse), alloc);
        let vx_data = deterministic_matrix(32, 4300 + u64::from(inverse), alloc);

        let rev = differentiate_reverse(&g, y, CotangentSeed::ExplicitInput, alloc)
            .expect("fft2d reverse diff");
        let rev_out = rev
            .eval_f32(&[x_data.as_slice()], Some(dy_data.as_slice()), alloc)
            .expect("fft2d reverse eval");
        let fd = central_fd_grad(&g, &[x_data.as_slice()], 0, Some(dy_data.as_slice()), 1e-3, alloc);
        let fd_err = max_abs_diff(rev_out.output(0).unwrap(), fd.as_slice());
        assert!(fd_err < 2e-2, "fft2d(inverse={inverse}) VJP vs FD mismatch: {fd_err}");

        let fwd = differentiate_forward(&g, alloc).expect("fft2d forward diff");
        let fwd_out = fwd
            .eval_f32(&[x_data.as_slice()], &[vx_data.as_slice()], alloc)
            .expect("fft2d forward eval");
        let jv = fwd_out.output(fwd.outputs[0].tangent_output_index).unwrap();
        let lhs_ip = dot_slice(jv, dy_data.as_slice());
        let rhs_ip = dot_slice(rev_out.output(0).unwrap(), vx_data.as_slice());
        assert!(
            (lhs_ip - rhs_ip).abs() < 1e-3,
            "fft2d(inverse={inverse}) JVP-VJP inner product mismatch: {lhs_ip} vs {rhs_ip}"
        );
    }

    // 2. Stencil2d (Wrap & Neumann) + FusedMapStencil: exact VJP & JVP vs central FD and inner product.
    for boundary in [BoundaryMode::Wrap, BoundaryMode::Neumann] {
        let mut sg = ComputeGraph::new(alloc);
        let x = sg.input(0, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
        let y = sg.stencil2d(x, 1, boundary, NumericPolicy::STRICT);
        sg.set_output(y);

        let x_data = deterministic_matrix(16, 4400 + boundary as u64, alloc);
        let dy_data = deterministic_matrix(16, 4500 + boundary as u64, alloc);
        let vx_data = deterministic_matrix(16, 4600 + boundary as u64, alloc);

        let rev = differentiate_reverse(&sg, y, CotangentSeed::ExplicitInput, alloc)
            .expect("stencil2d reverse diff");
        let rev_out = rev
            .eval_f32(&[x_data.as_slice()], Some(dy_data.as_slice()), alloc)
            .expect("stencil2d reverse eval");
        let fd = central_fd_grad(&sg, &[x_data.as_slice()], 0, Some(dy_data.as_slice()), 1e-3, alloc);
        let fd_err = max_abs_diff(rev_out.output(0).unwrap(), fd.as_slice());
        assert!(fd_err < 1e-3, "stencil2d({boundary:?}) VJP vs FD mismatch: {fd_err}");

        let fwd = differentiate_forward(&sg, alloc).expect("stencil2d forward diff");
        let fwd_out = fwd
            .eval_f32(&[x_data.as_slice()], &[vx_data.as_slice()], alloc)
            .expect("stencil2d forward eval");
        let jv = fwd_out.output(fwd.outputs[0].tangent_output_index).unwrap();
        let lhs_ip = dot_slice(jv, dy_data.as_slice());
        let rhs_ip = dot_slice(rev_out.output(0).unwrap(), vx_data.as_slice());
        assert!(
            (lhs_ip - rhs_ip).abs() < 1e-4,
            "stencil2d({boundary:?}) JVP-VJP inner product mismatch: {lhs_ip} vs {rhs_ip}"
        );
    }

    // 3. FusedMapStencil (`exp(x)` -> `stencil2d(..., Neumann)`) reverse & forward diff.
    let mut fg = ComputeGraph::new(alloc);
    let fx = fg.input(0, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let fe = fg.exp(fx, NumericPolicy::STRICT);
    let fy = fg.stencil2d(fe, 1, BoundaryMode::Neumann, NumericPolicy::STRICT);
    fg.set_output(fy);
    assert_eq!(optimize_graph(&mut fg).map_stencil_fused, 1);

    let fx_data = deterministic_matrix(16, 4700, alloc);
    let fdy_data = deterministic_matrix(16, 4800, alloc);
    let fvx_data = deterministic_matrix(16, 4900, alloc);
    let frev = differentiate_reverse(&fg, fy, CotangentSeed::ExplicitInput, alloc)
        .expect("fused map-stencil reverse diff");
    let frev_out = frev
        .eval_f32(&[fx_data.as_slice()], Some(fdy_data.as_slice()), alloc)
        .expect("fused map-stencil reverse eval");
    let ffd = central_fd_grad(&fg, &[fx_data.as_slice()], 0, Some(fdy_data.as_slice()), 1e-3, alloc);
    assert!(max_abs_diff(frev_out.output(0).unwrap(), ffd.as_slice()) < 2e-3);

    let ffwd = differentiate_forward(&fg, alloc).expect("fused map-stencil forward diff");
    let ffwd_out = ffwd
        .eval_f32(&[fx_data.as_slice()], &[fvx_data.as_slice()], alloc)
        .expect("fused map-stencil forward eval");
    let flhs = dot_slice(
        ffwd_out.output(ffwd.outputs[0].tangent_output_index).unwrap(),
        fdy_data.as_slice(),
    );
    let frhs = dot_slice(frev_out.output(0).unwrap(), fvx_data.as_slice());
    assert!((flhs - frhs).abs() < 1e-4);
}

#[test]
fn frontend_parses_fft2d_ifft2d_stencil2d_and_grad() {
    let alloc = test_alloc();

    let spectral_src = "
        H = 8, W = 8
        input field: [H, W, 2] f32
        let spec = fft2d(field)
        let recon = ifft2d(spec)
        output recon
    ";
    let g_fft = parse_and_lower_compute(spectral_src, alloc).expect("parse fft2d/ifft2d");
    assert!(matches!(
        g_fft.node(g_fft.outputs()[0]).unwrap().op,
        ComputeOp::Fft2d { width: 8, height: 8, inverse: true, .. }
    ));
    let data = deterministic_matrix(128, 5100, alloc);
    let out = eval_f32(&g_fft, &[data.as_slice()], alloc).expect("eval parsed fft2d/ifft2d");
    assert!(max_abs_diff(out.output(0).unwrap(), data.as_slice()) < 1e-4);

    let stencil_src = "
        input h: [8, 8] f32
        let scaled = scale(h, 0.5)
        let s1 = stencil2d(scaled, radius = 1, boundary = neumann)
        let s2 = stencil2d(s1, radius = 2, boundary = wrap)
        let s3 = stencil2d(s2, radius = 1, boundary = clamp)
        output s3
    ";
    let mut g_st = parse_and_lower_compute(stencil_src, alloc).expect("parse stencil2d modes");
    let stats = optimize_graph(&mut g_st);
    assert_eq!(stats.map_stencil_fused, 1);
    g_st.verify().expect("optimized parsed stencil graph verifies");

    let grad_src = "
        input x: [4, 4] f32
        let e = exp(x)
        let s = stencil2d(e, radius = 1, boundary = wrap)
        let dx = grad(s, x)
        output dx
    ";
    let g_grad = parse_and_lower_compute(grad_src, alloc).expect("parse grad(out, inp)");
    let gx_in = deterministic_matrix(16, 5200, alloc);
    let gx_out = eval_f32(&g_grad, &[gx_in.as_slice()], alloc).expect("eval grad(s, x)");
    // sum(stencil2d_wrap(exp(x))) == sum(exp(x)), so d/dx == exp(x)!
    for (i, &xv) in gx_in.iter().enumerate() {
        assert!((gx_out.output(0).unwrap()[i] - exp_f32(xv)).abs() < 1e-5);
    }
}

#[test]
fn cir_graph_roundtrips_through_unified_hlir_to_lir_msl_and_wgsl() {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, DropWith, with_brand};
    use crate::hlir_bridge::{
        emit_cir_msl_via_hlir, emit_cir_wgsl_via_hlir, lower_graph_via_hlir_to_lir,
    };

    let alloc = test_alloc();
    let mut g = ComputeGraph::new(alloc);
    let x = g.input(0, Shape::d1(16), ScalarTy::F32, NumericPolicy::STRICT);
    let scaled = g.map_unary(x, ElemOp::scale(2.5), NumericPolicy::STRICT);
    let total = g.reduce(scaled, MonoidOp::Add, 0, NumericPolicy::STRICT);
    g.set_output(total);
    g.verify().expect("CIR graph must verify");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let b_alloc = BrandedAlloc::new(&counting, brand);

        let (_lir_func, lir_stats) =
            lower_graph_via_hlir_to_lir(&g, "cir_hlir_scale_sum", &b_alloc, TestHeap)
                .expect("ComputeGraph -> blaze-hlir -> blaze-lir must succeed");
        assert_eq!(lir_stats.fused_stages, 2);
        assert_eq!(lir_stats.loops_eliminated, 1);

        let (msl, msl_stats) = emit_cir_msl_via_hlir(&g, "cir_hlir_scale_sum", &b_alloc)
            .expect("ComputeGraph -> blaze-hlir -> MSL must succeed");
        assert_eq!(msl_stats.loops_eliminated, 1);
        assert!(msl.as_str().contains("kernel void cir_hlir_scale_sum"));
        assert!(msl.as_str().contains("for ("));
        assert!(!msl.as_str().contains("switch"));
        msl.drop_with(&b_alloc);

        let (wgsl, wgsl_stats) = emit_cir_wgsl_via_hlir(&g, "cir_hlir_scale_sum", &b_alloc)
            .expect("ComputeGraph -> blaze-hlir -> WGSL must succeed");
        assert_eq!(wgsl_stats.loops_eliminated, 1);
        assert!(wgsl.as_str().contains("@compute"));
        assert!(wgsl.as_str().contains("fn cir_hlir_scale_sum"));
        assert!(wgsl.as_str().contains("for ("));
        assert!(!wgsl.as_str().contains("switch"));
        wgsl.drop_with(&b_alloc);
    });
    assert_eq!(counting.live(), 0, "zero leaks in CIR->HLIR bridge");
}

// ============================================================================
// SOTA Wave 2 (S5): Finch 8-Looplet Algebra, Mirage LAX + Prefix Pruner,
// Galley Sparsity Cardinality & Mosaic Hardware Capability Descriptors
// ============================================================================

#[test]
fn finch_looplet_algebra_zero_collapse_folding_and_closed_form_sum() {
    use blaze_own::{BrandedAlloc, DropWith, with_brand};
    use crate::ir::{IndexSpace, LoopletKind, LoopletProgram};

    let alloc = test_alloc();

    // 1. Lossless IndexSpace -> Looplet bridge keeps Dense/Ragged/Sparse intact.
    let dense_lp = IndexSpace::Dense { len: 128 }.to_looplet();
    assert_eq!((dense_lp.lo, dense_lp.hi), (0, 128));
    assert!(matches!(dense_lp.kind, LoopletKind::Lookup { buf_slot: 0, stride: 1, offset: 0 }));

    let ragged_lp = IndexSpace::Ragged { rows: 8, max_row_len: 16 }.to_looplet();
    assert_eq!((ragged_lp.lo, ragged_lp.hi), (0, 128));
    assert!(matches!(ragged_lp.kind, LoopletKind::Stepper { stride_hint: 16, .. }));

    let sparse_lp = IndexSpace::Sparse { rows: 256, nnz: 16 }.to_looplet();
    assert_eq!((sparse_lp.lo, sparse_lp.hi), (0, 256));
    assert!(matches!(sparse_lp.kind, LoopletKind::Jumper { nnz: 16, stride_hint: 16, .. }));

    with_brand(|brand| {
        let b_alloc = BrandedAlloc::new(alloc, brand);

        // 2. Algebraic zero-collapse: `Run(0) * x -> Run(0)` and `Scale(0)(x) -> Run(0)`.
        let mut prog = LoopletProgram::new();
        let zero_run = prog.run(0, 64, 0.0, &b_alloc);
        let dense_in = prog.lookup(0, 64, 0, 1, 0, &b_alloc);
        let mul_zero_l = prog.thunk_binary(0, 64, ElemOp::Mul, zero_run, dense_in, &b_alloc);
        let mul_zero_r = prog.thunk_binary(0, 64, ElemOp::Mul, dense_in, zero_run, &b_alloc);
        let scale_zero = prog.thunk_unary(0, 64, ElemOp::scale(0.0), dense_in, &b_alloc);

        let s_l = prog.simplify(mul_zero_l, &b_alloc);
        let s_r = prog.simplify(mul_zero_r, &b_alloc);
        let s_sc = prog.simplify(scale_zero, &b_alloc);
        assert!(prog.node(s_l).unwrap().kind.is_zero_run());
        assert!(prog.node(s_r).unwrap().kind.is_zero_run());
        assert!(prog.node(s_sc).unwrap().kind.is_zero_run());
        assert_eq!(prog.stats().zero_collapses, 3);

        // 3. Constant-run folding: `Run(c) + Run(d) -> Run(c + d)` & `sum_{lo..hi} Run(c) -> c * (hi - lo)`.
        let r_a = prog.run(10, 30, 2.25, &b_alloc);
        let r_b = prog.run(10, 30, 1.25, &b_alloc);
        let r_sum = prog.thunk_binary(10, 30, ElemOp::Add, r_a, r_b, &b_alloc);
        let s_sum = prog.simplify(r_sum, &b_alloc);
        assert_eq!(prog.node(s_sum).unwrap().kind.run_value(), Some(3.5));
        assert_eq!(prog.reduce_sum(s_sum, &b_alloc), Some(70.0)); // 3.5 * (30 - 10) == 70.0

        // 4. Closed-form Spike and Sequence summations.
        let body = prog.run(0, 9, 2.0, &b_alloc);
        let spike = prog.spike(0, 10, body, 5.0, &b_alloc);
        assert_eq!(prog.reduce_sum(spike, &b_alloc), Some(23.0)); // 2.0 * 9 + 5.0

        let p1 = prog.run(0, 5, 1.0, &b_alloc);
        let p2 = prog.run(5, 8, 4.0, &b_alloc);
        let seq = prog.sequence(0, 8, 5, p1, p2, &b_alloc);
        assert_eq!(prog.reduce_sum(seq, &b_alloc), Some(17.0)); // 1.0 * 5 + 4.0 * 3

        // 5. Sequence co-iteration with Run(0) collapses the zero half and preserves the live half.
        let zero_half = prog.run(0, 4, 0.0, &b_alloc);
        let live_half = prog.lookup(4, 8, 0, 1, 0, &b_alloc);
        let piecewise = prog.sequence(0, 8, 4, zero_half, live_half, &b_alloc);
        let full_dense = prog.lookup(0, 8, 1, 1, 0, &b_alloc);
        let coit = prog.coiterate(piecewise, full_dense, ElemOp::Mul, &b_alloc);
        match prog.node(coit).unwrap().kind {
            LoopletKind::Sequence { split: 4, first, second } => {
                assert!(
                    prog.node(first).unwrap().kind.is_zero_run(),
                    "first half must zero-collapse"
                );
                assert!(matches!(
                    prog.node(second).unwrap().kind,
                    LoopletKind::Thunk { expr_op: ElemOp::Mul, .. }
                ));
            }
            other => {
                panic!("expected Sequence after piecewise co-iteration, got {}", other.kind_name())
            }
        }
        prog.drop_with(&b_alloc);
    });
}

#[test]
fn finch_looplet_coiteration_jumper_demotion_and_cpu_gpu_lowering() {
    use blaze_own::{BrandedAlloc, DropWith, with_brand};
    use crate::ir::{IndexSpace, LoopletKind, LoopletProgram};
    use crate::lower_gpu::{emit_looplet_msl, emit_looplet_wgsl};
    use crate::lower_lir::lower_looplet_program_to_lir;

    let alloc = test_alloc();

    with_brand(|brand| {
        let b_alloc = BrandedAlloc::new(alloc, brand);

        // 1. Two Jumpers co-iterating: smaller-stride Jumper (stride=4) demotes to Stepper while
        //    larger-stride Jumper (stride=64) stays Jumper!
        let mut prog = LoopletProgram::new();
        let dense_jumper = prog.jumper(0, 256, 0, 1, 0, 64, 4, &b_alloc);
        let sparse_jumper = prog.jumper(0, 256, 2, 3, 0, 4, 64, &b_alloc);
        let inter = prog.coiterate(dense_jumper, sparse_jumper, ElemOp::Mul, &b_alloc);
        prog.set_root(inter);

        assert_eq!(prog.stats().jumper_demotions, 1);
        match prog.node(inter).unwrap().kind {
            LoopletKind::Thunk { expr_op: ElemOp::Mul, lhs, rhs: Some(rhs) } => {
                assert!(
                    matches!(prog.node(lhs).unwrap().kind, LoopletKind::Stepper { stride_hint: 4, .. }),
                    "smaller-stride Jumper must demote to Stepper"
                );
                assert!(
                    matches!(prog.node(rhs).unwrap().kind, LoopletKind::Jumper { stride_hint: 64, .. }),
                    "larger-stride Jumper must stay Jumper"
                );
            }
            other => panic!("expected co-iteration Thunk(Mul), got {}", other.kind_name()),
        }

        // Reversed argument order still demotes the smaller-stride Jumper (rhs).
        let inter_rev = prog.coiterate(sparse_jumper, dense_jumper, ElemOp::Mul, &b_alloc);
        assert_eq!(prog.stats().jumper_demotions, 2);
        match prog.node(inter_rev).unwrap().kind {
            LoopletKind::Thunk { expr_op: ElemOp::Mul, lhs, rhs: Some(rhs) } => {
                assert!(matches!(
                    prog.node(lhs).unwrap().kind,
                    LoopletKind::Jumper { stride_hint: 64, .. }
                ));
                assert!(matches!(
                    prog.node(rhs).unwrap().kind,
                    LoopletKind::Stepper { stride_hint: 4, .. }
                ));
            }
            other => panic!("expected reversed co-iteration Thunk(Mul), got {}", other.kind_name()),
        }

        // 2. Lower Stepper x Jumper co-iteration to verified CPU LIR + MSL + WGSL!
        let lir = lower_looplet_program_to_lir(&prog, NumericPolicy::STRICT, alloc)
            .expect("Looplet co-iteration CPU LIR lowering must succeed");
        verify_in(lir.func.view(), alloc).expect("Looplet LIR must verify");
        assert_eq!(verify_float_contract(&lir.func.view(), NumericContractMask::STRICT), Ok(()));

        let mut msl = AString::new_in(alloc);
        emit_looplet_msl(&prog, "sparse_inter", &mut msl).expect("Looplet MSL emit");
        assert!(msl.contains("const device SparseInterRoot* root [[buffer(0)]]"), "{msl}");
        assert!(msl.contains("sparse co-iteration intersection (Stepper x Jumper)"), "{msl}");
        assert!(msl.contains("pb += 64u"), "MSL Jumper gallop stride missing:\n{msl}");

        let mut wgsl = AString::new_in(alloc);
        emit_looplet_wgsl(&prog, "sparse_inter", &mut wgsl).expect("Looplet WGSL emit");
        assert!(wgsl.contains("@compute @workgroup_size(64, 1, 1)"), "{wgsl}");
        assert!(wgsl.contains("sparse co-iteration intersection (Stepper x Jumper)"), "{wgsl}");
        assert!(wgsl.contains("pb = pb + 64u"), "WGSL Jumper gallop stride missing:\n{wgsl}");
        prog.drop_with(&b_alloc);

        // 3. Lower a compound program exercising Switch + Sequence + Spike + Lookup + Run.
        let mut full_prog = LoopletProgram::new();
        let lk = full_prog.lookup(0, 16, 0, 1, 0, &b_alloc);
        let sp_body = full_prog.run(16, 31, 1.5, &b_alloc);
        let sp = full_prog.spike(16, 32, sp_body, 9.0, &b_alloc);
        let seq = full_prog.sequence(0, 32, 16, lk, sp, &b_alloc);
        let fallback_run = full_prog.run(0, 32, 0.0, &b_alloc);
        let sw = full_prog.switch(0, 32, 1, 10, seq, fallback_run, &b_alloc);
        full_prog.set_root(sw);

        let full_lir = lower_looplet_program_to_lir(&full_prog, NumericPolicy::FLASH_F32, alloc)
            .expect("compound 8-Looplet LIR lowering must succeed");
        verify_in(full_lir.func.view(), alloc).expect("compound Looplet LIR must verify");

        let mut full_msl = AString::new_in(alloc);
        emit_looplet_msl(&full_prog, "compound_lp", &mut full_msl).expect("compound MSL emit");
        assert!(full_msl.contains("Looplet::Switch"));
        assert!(full_msl.contains("Looplet::Sequence"));
        assert!(full_msl.contains("Looplet::Spike"));
        assert!(full_msl.contains("Looplet::Lookup"));

        let mut full_wgsl = AString::new_in(alloc);
        emit_looplet_wgsl(&full_prog, "compound_lp", &mut full_wgsl).expect("compound WGSL emit");
        assert!(full_wgsl.contains("Looplet::Switch"));
        assert!(full_wgsl.contains("Looplet::Sequence"));
        assert!(full_wgsl.contains("Looplet::Spike"));
        full_prog.drop_with(&b_alloc);
    });

    // 4. Sparse IndexSpace inside ComputeOp::Map lowers cleanly to LIR, MSL, and WGSL.
    let mut sp_graph = ComputeGraph::new(alloc);
    let sx = sp_graph.input(0, Shape::d1(64), ScalarTy::F32, NumericPolicy::STRICT);
    let sy = sp_graph.push_node(ComputeNode {
        op: ComputeOp::Map {
            inputs: [sx, sx],
            arity: 1,
            kind: ElemOp::scale(2.0),
            space: IndexSpace::Sparse { rows: 64, nnz: 12 },
        },
        shape: Shape::d1(64),
        ty: ScalarTy::F32,
        policy: NumericPolicy::STRICT,
    });
    sp_graph.set_output(sy);
    let sp_lir = lower_graph_to_lir(&sp_graph, None, alloc).expect("sparse map LIR");
    verify_in(sp_lir.func.view(), alloc).expect("sparse map LIR verifies");
    let mut sp_msl = AString::new_in(alloc);
    emit_cir_msl(&sp_graph, None, "sparse_map", &mut sp_msl).expect("sparse map MSL");
    assert!(sp_msl.contains("Finch Looplet index space: Jumper"));
}

#[test]
fn mirage_lax_field_verifier_accepts_equiv_and_rejects_non_equiv() {
    use blaze_own::{BrandedAlloc, DropWith, with_brand};
    use crate::egraph::{
        AbstractExprPool, DEFAULT_LAX_TRIALS, LAX_FIELD_P, LAX_FIELD_Q, LAX_OMEGA, LaxFieldEval,
        LaxVal, LaxVerifyResult, lax_mod_pow,
    };

    let alloc = test_alloc();

    // 1. Finite-field primitive 113th root of unity invariant in Z_227 x Z_113.
    assert_eq!(LAX_FIELD_P, 227);
    assert_eq!(LAX_FIELD_Q, 113);
    assert_ne!(LAX_OMEGA, 1);
    assert_eq!(lax_mod_pow(LAX_OMEGA, u32::from(LAX_FIELD_Q), LAX_FIELD_P), 1);
    for a_q in [0u16, 1, 7, 56, 112] {
        for b_q in [0u16, 2, 19, 77, 112] {
            let a = LaxVal::new(a_q, a_q);
            let b = LaxVal::new(b_q, b_q);
            assert_eq!(a.add(b).exp().p, a.exp().mul(b.exp()).p);
        }
    }

    // 2. ACCEPT: `exp(a + b)` == `exp(a) * exp(b)` in ComputeGraph.
    let mut exp_lhs = ComputeGraph::new(alloc);
    let ea0 = exp_lhs.input(0, Shape::d1(8), ScalarTy::F32, NumericPolicy::STRICT);
    let eb0 = exp_lhs.input(1, Shape::d1(8), ScalarTy::F32, NumericPolicy::STRICT);
    let esum = exp_lhs.map_binary(ea0, eb0, ElemOp::Add, NumericPolicy::STRICT);
    let eout_l = exp_lhs.exp(esum, NumericPolicy::STRICT);
    exp_lhs.set_output(eout_l);

    let mut exp_rhs = ComputeGraph::new(alloc);
    let ea1 = exp_rhs.input(0, Shape::d1(8), ScalarTy::F32, NumericPolicy::STRICT);
    let eb1 = exp_rhs.input(1, Shape::d1(8), ScalarTy::F32, NumericPolicy::STRICT);
    let e_a = exp_rhs.exp(ea1, NumericPolicy::STRICT);
    let e_b = exp_rhs.exp(eb1, NumericPolicy::STRICT);
    let eout_r = exp_rhs.map_binary(e_a, e_b, ElemOp::Mul, NumericPolicy::STRICT);
    exp_rhs.set_output(eout_r);

    let exp_res = LaxFieldEval::verify_equivalent(&exp_lhs, &exp_rhs, DEFAULT_LAX_TRIALS, 101, alloc);
    assert!(exp_res == LaxVerifyResult::Equivalent { trials_passed: DEFAULT_LAX_TRIALS });

    // 3. ACCEPT: Distributive MatMul `A @ (X + Y)` == `A @ X + A @ Y`.
    let mut dist_l = ComputeGraph::new(alloc);
    let da = dist_l.input(0, Shape::d2(4, 6), ScalarTy::F32, NumericPolicy::STRICT);
    let dx = dist_l.input(1, Shape::d2(6, 3), ScalarTy::F32, NumericPolicy::STRICT);
    let dy = dist_l.input(2, Shape::d2(6, 3), ScalarTy::F32, NumericPolicy::STRICT);
    let dxy = dist_l.map_binary(dx, dy, ElemOp::Add, NumericPolicy::STRICT);
    let dout_l = dist_l.matmul(da, dxy, false, NumericPolicy::STRICT);
    dist_l.set_output(dout_l);

    let mut dist_r = ComputeGraph::new(alloc);
    let ra = dist_r.input(0, Shape::d2(4, 6), ScalarTy::F32, NumericPolicy::STRICT);
    let rx = dist_r.input(1, Shape::d2(6, 3), ScalarTy::F32, NumericPolicy::STRICT);
    let ry = dist_r.input(2, Shape::d2(6, 3), ScalarTy::F32, NumericPolicy::STRICT);
    let rax = dist_r.matmul(ra, rx, false, NumericPolicy::STRICT);
    let ray = dist_r.matmul(ra, ry, false, NumericPolicy::STRICT);
    let rout = dist_r.map_binary(rax, ray, ElemOp::Add, NumericPolicy::STRICT);
    dist_r.set_output(rout);

    assert!(
        LaxFieldEval::verify_equivalent(&dist_l, &dist_r, DEFAULT_LAX_TRIALS, 202, alloc)
            .is_equivalent()
    );

    // 4. ACCEPT: LoRA Concatenation `W @ X + B @ (A @ X)` == `Concat(W, B, 1) @ Concat(X, A @ X, 0)`.
    with_brand(|brand| {
        let b_alloc = BrandedAlloc::new(alloc, brand);
        let mut pool = AbstractExprPool::new();
        let w = pool.var(0, &b_alloc);
        let x = pool.var(1, &b_alloc);
        let a = pool.var(2, &b_alloc);
        let b = pool.var(3, &b_alloc);
        let wx = pool.matmul(w, x, false, &b_alloc);
        let ax = pool.matmul(a, x, false, &b_alloc);
        let bax = pool.matmul(b, ax, false, &b_alloc);
        let lora_std = pool.add(wx, bax, &b_alloc);

        let wb = pool.concat(w, b, 1, &b_alloc);
        let x_ax = pool.concat(x, ax, 0, &b_alloc);
        let lora_concat = pool.matmul(wb, x_ax, false, &b_alloc);

        // W:[4, 6], X:[6, 3], A:[2, 6], B:[4, 2]
        let lora_shapes = [Shape::d2(4, 6), Shape::d2(6, 3), Shape::d2(2, 6), Shape::d2(4, 2)];
        let lora_res = LaxFieldEval::verify_abstract_equiv(
            &pool,
            lora_std,
            lora_concat,
            &lora_shapes,
            DEFAULT_LAX_TRIALS,
            303,
            alloc,
        );
        assert!(lora_res == LaxVerifyResult::Equivalent { trials_passed: DEFAULT_LAX_TRIALS });

        // (d) Subtly broken LoRA sign error: `W @ X - B @ (A @ X)` vs `Concat(W, B) @ Concat(X, A @ X)`.
        let lora_wrong_sign = pool.sub(wx, bax, &b_alloc);
        assert!(matches!(
            LaxFieldEval::verify_abstract_equiv(
                &pool,
                lora_wrong_sign,
                lora_concat,
                &lora_shapes,
                DEFAULT_LAX_TRIALS,
                707,
                alloc,
            ),
            LaxVerifyResult::NotEquivalent { .. }
        ));
        pool.drop_with(&b_alloc);
    });

    // 5. REJECT subtly non-equivalent graphs:
    // (a) `exp(a + b)` vs `exp(a) + exp(b)`
    let mut exp_bad = ComputeGraph::new(alloc);
    let ba = exp_bad.input(0, Shape::d1(8), ScalarTy::F32, NumericPolicy::STRICT);
    let bb = exp_bad.input(1, Shape::d1(8), ScalarTy::F32, NumericPolicy::STRICT);
    let eba = exp_bad.exp(ba, NumericPolicy::STRICT);
    let ebb = exp_bad.exp(bb, NumericPolicy::STRICT);
    let bad_sum = exp_bad.map_binary(eba, ebb, ElemOp::Add, NumericPolicy::STRICT);
    exp_bad.set_output(bad_sum);
    assert!(matches!(
        LaxFieldEval::verify_equivalent(&exp_lhs, &exp_bad, DEFAULT_LAX_TRIALS, 404, alloc),
        LaxVerifyResult::NotEquivalent { .. }
    ));

    // (b) `exp(a * b)` vs `exp(a) * exp(b)`
    let mut exp_mul_bad = ComputeGraph::new(alloc);
    let ma = exp_mul_bad.input(0, Shape::d1(8), ScalarTy::F32, NumericPolicy::STRICT);
    let mb = exp_mul_bad.input(1, Shape::d1(8), ScalarTy::F32, NumericPolicy::STRICT);
    let mab = exp_mul_bad.map_binary(ma, mb, ElemOp::Mul, NumericPolicy::STRICT);
    let emab = exp_mul_bad.exp(mab, NumericPolicy::STRICT);
    exp_mul_bad.set_output(emab);
    assert!(matches!(
        LaxFieldEval::verify_equivalent(&exp_mul_bad, &exp_rhs, DEFAULT_LAX_TRIALS, 505, alloc),
        LaxVerifyResult::NotEquivalent { .. }
    ));

    // (c) Non-commutativity of MatMul: `A @ B` vs `B @ A` on 4x4 matrices.
    let mut mm_ab = ComputeGraph::new(alloc);
    let m0 = mm_ab.input(0, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let m1 = mm_ab.input(1, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let ab = mm_ab.matmul(m0, m1, false, NumericPolicy::STRICT);
    mm_ab.set_output(ab);

    let mut mm_ba = ComputeGraph::new(alloc);
    let n0 = mm_ba.input(0, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let n1 = mm_ba.input(1, Shape::d2(4, 4), ScalarTy::F32, NumericPolicy::STRICT);
    let ba_mm = mm_ba.matmul(n1, n0, false, NumericPolicy::STRICT);
    mm_ba.set_output(ba_mm);
    assert!(matches!(
        LaxFieldEval::verify_equivalent(&mm_ab, &mm_ba, DEFAULT_LAX_TRIALS, 606, alloc),
        LaxVerifyResult::NotEquivalent { .. }
    ));
}

#[test]
fn mirage_abstract_expr_prefix_pruner_for_lora_rmsnorm_and_gated_mlp() {
    use blaze_own::{BrandedAlloc, DropWith, with_brand};
    use crate::egraph::{
        AbstractExprPool, FusionPattern, PrefixPruner, PruneDecision, PruneReason,
        discover_fusion_pattern,
    };

    let alloc = test_alloc();
    with_brand(|brand| {
        let b_alloc = BrandedAlloc::new(alloc, brand);
        let mut pool = AbstractExprPool::new();

        // 1. LoRA target: `W @ X + B @ (A @ X)` -> discovers FusionPattern::Lora.
        let w = pool.var(0, &b_alloc);
        let x = pool.var(1, &b_alloc);
        let a = pool.var(2, &b_alloc);
        let b = pool.var(3, &b_alloc);
        let wx = pool.matmul(w, x, false, &b_alloc);
        let ax = pool.matmul(a, x, false, &b_alloc);
        let bax = pool.matmul(b, ax, false, &b_alloc);
        let lora = pool.add(wx, bax, &b_alloc);

        assert!(discover_fusion_pattern(&pool, lora) == Some(FusionPattern::Lora { w, x, a, b }));
        let pruner = PrefixPruner::new(&pool, lora, &b_alloc);
        assert!(pruner.pattern() == Some(FusionPattern::Lora { w, x, a, b }));

        // Productive prefix with sufficient budget is kept.
        assert!(pruner.check_prefix(&pool, &[w, x, a, b, ax], 3, &b_alloc).is_kept());

        // LoRA Concat prefix `[W, X, A, B, A@X, Concat(W, B)]` is kept with budget 2, and completed
        // LoRA Concat expression matches with budget 0!
        let wb = pool.concat(w, b, 1, &b_alloc);
        let x_ax = pool.concat(x, ax, 0, &b_alloc);
        let lora_concat = pool.matmul(wb, x_ax, false, &b_alloc);
        assert!(pruner.check_prefix(&pool, &[w, x, a, b, ax, wb], 2, &b_alloc).is_kept());
        assert!(
            pruner.check_prefix(&pool, &[w, x, a, b, lora_concat], 0, &b_alloc)
                == PruneDecision::Keep { matched_subexprs: 4, min_ops_needed: 0 }
        );

        // Missing input `B` is pruned immediately.
        assert!(matches!(
            pruner.check_prefix(&pool, &[w, x, a, ax], 8, &b_alloc),
            PruneDecision::Prune(PruneReason::MissingRequiredInputs { missing_mask }) if missing_mask == (1 << 3)
        ));

        // Insufficient operator budget is pruned immediately.
        assert!(matches!(
            pruner.check_prefix(&pool, &[w, x, a, b, ax], 1, &b_alloc),
            PruneDecision::Prune(PruneReason::InsufficientOpBudget { min_ops_needed: 3, remaining_ops: 1 })
        ));

        // Unreachable operator family (`Exp` inside pure linear LoRA) is pruned immediately.
        let bogus_exp = pool.exp(x, &b_alloc);
        assert!(matches!(
            pruner.check_prefix(&pool, &[w, x, a, b, bogus_exp], 8, &b_alloc),
            PruneDecision::Prune(PruneReason::UnreachableOpFamily { .. })
        ));

        // 2. RMSNorm + MatMul pattern discovery.
        let rn_x = pool.rms_norm(x, &b_alloc);
        let rms_mm = pool.matmul(rn_x, w, false, &b_alloc);
        assert!(
            discover_fusion_pattern(&pool, rms_mm) == Some(FusionPattern::RmsNormMatMul { x, w })
        );

        // 3. GatedMLP (SwiGLU) pattern discovery.
        let wg = pool.var(4, &b_alloc);
        let wu = pool.var(5, &b_alloc);
        let wd = pool.var(6, &b_alloc);
        let x_wg = pool.matmul(x, wg, false, &b_alloc);
        let gate = pool.silu(x_wg, &b_alloc);
        let up = pool.matmul(x, wu, false, &b_alloc);
        let gated = pool.mul(gate, up, &b_alloc);
        let mlp = pool.matmul(gated, wd, false, &b_alloc);
        assert!(
            discover_fusion_pattern(&pool, mlp)
                == Some(FusionPattern::GatedMlp { x, w_gate: wg, w_up: wu, w_down: wd })
        );

        pruner.drop_with(&b_alloc);
        pool.drop_with(&b_alloc);
    });
}

#[test]
fn galley_sparsity_cardinality_and_mosaic_hw_capabilities() {
    use crate::ir::IndexSpace;
    use crate::placement::{
        CoiterCombineMode, HwKernelCap, PPM_ONE, SparsityEstimate,
        choose_placement_3way_with_caps, estimate_coiter_nnz, match_hw_capability,
        match_hw_capability_with_sparsity,
    };

    let alloc = test_alloc();

    // 1. Galley sparsity estimation: Intersection < min(a, b) <= max(a, b) < Union.
    let sp_a = SparsityEstimate::from_nnz(100, 1_000, 16, false);
    let sp_b = SparsityEstimate::from_nnz(200, 1_000, 16, false);
    assert_eq!(sp_a.nnz_ratio_ppm, 100_000);
    assert_eq!(sp_b.nnz_ratio_ppm, 200_000);
    assert!(sp_a.block_density_ppm > sp_a.nnz_ratio_ppm, "block occupancy must exceed scalar density");

    let inter = estimate_coiter_nnz(10_000, sp_a, sp_b, CoiterCombineMode::Intersection);
    let union = estimate_coiter_nnz(10_000, sp_a, sp_b, CoiterCombineMode::Union);
    assert_eq!(inter.output_sparsity.nnz_ratio_ppm, 20_000); // 0.1 * 0.2 == 0.02
    assert_eq!(inter.est_nnz, 200);
    assert_eq!(union.output_sparsity.nnz_ratio_ppm, 280_000); // 0.1 + 0.2 - 0.02 == 0.28
    assert_eq!(union.est_nnz, 2_800);
    assert!(inter.est_nnz < sp_a.estimated_nnz(10_000));
    assert!(union.est_nnz > sp_b.estimated_nnz(10_000));

    // Empty annihilator for intersection vs identity for union.
    let zero_inter = estimate_coiter_nnz(10_000, sp_a, SparsityEstimate::EMPTY, CoiterCombineMode::Intersection);
    let zero_union = estimate_coiter_nnz(10_000, sp_a, SparsityEstimate::EMPTY, CoiterCombineMode::Union);
    assert_eq!(zero_inter.est_nnz, 0);
    assert_eq!(zero_union.est_nnz, sp_a.estimated_nnz(10_000));

    // Structured block-sparse intersection preserves `is_structured == true`.
    let blk_a = SparsityEstimate { nnz_ratio_ppm: 250_000, block_density_ppm: 500_000, is_structured: true };
    let blk_b = SparsityEstimate { nnz_ratio_ppm: 250_000, block_density_ppm: 500_000, is_structured: true };
    let blk_inter = estimate_coiter_nnz(16_384, blk_a, blk_b, CoiterCombineMode::Intersection);
    assert!(blk_inter.output_sparsity.is_structured);
    assert!(blk_inter.output_sparsity.nnz_ratio_ppm <= 250_000);
    assert_eq!(SparsityEstimate::from_index_space(IndexSpace::Dense { len: 64 }).nnz_ratio_ppm, PPM_ONE);

    // 2. Mosaic HW capability matching across Sme2Gemm, Metal4CoopMatmul, AneMil, PtxTcgen05.
    let apple_caps = [HwKernelCap::Sme2Gemm, HwKernelCap::Metal4CoopMatmul, HwKernelCap::AneMil];

    // (a) Small 32x32 FP32 MatMul: zero-launch Sme2Gemm beats GPU & ANE launch overhead!
    let mut small_mm = ComputeGraph::new(alloc);
    let sa = small_mm.input(0, Shape::d2(32, 32), ScalarTy::F32, NumericPolicy::FLASH_F32);
    let sb = small_mm.input(1, Shape::d2(32, 32), ScalarTy::F32, NumericPolicy::FLASH_F32);
    let sc = small_mm.matmul(sa, sb, false, NumericPolicy::FLASH_F32);
    small_mm.set_output(sc);

    let small_match = match_hw_capability(&small_mm, &apple_caps, PlacementGoal::MinLatency)
        .expect("small MatMul must match Sme2Gemm");
    assert!(small_match.cap == HwKernelCap::Sme2Gemm);
    assert_eq!(small_match.placement, Placement::Cpu);

    // (b) Large 1024x1024 FP16 MatMul: Metal4CoopMatmul wins MinLatency on Apple Silicon.
    let mut large_mm = ComputeGraph::new(alloc);
    let la = large_mm.input(0, Shape::d2(1024, 1024), ScalarTy::F16, NumericPolicy::FLASH_F32);
    let lb = large_mm.input(1, Shape::d2(1024, 1024), ScalarTy::F16, NumericPolicy::FLASH_F32);
    let lc = large_mm.matmul(la, lb, false, NumericPolicy::FLASH_F32);
    large_mm.set_output(lc);

    let large_lat = match_hw_capability(&large_mm, &apple_caps, PlacementGoal::MinLatency)
        .expect("large FP16 MatMul must match Metal4CoopMatmul");
    assert!(large_lat.cap == HwKernelCap::Metal4CoopMatmul);
    assert_eq!(large_lat.placement, Placement::Gpu);

    // (c) 256x256 FP16 MatMul under MinEnergy: 4.5 W AneMil wins on energy!
    let mut med_mm = ComputeGraph::new(alloc);
    let ma = med_mm.input(0, Shape::d2(256, 256), ScalarTy::F16, NumericPolicy::FLASH_F32);
    let mb = med_mm.input(1, Shape::d2(256, 256), ScalarTy::F16, NumericPolicy::FLASH_F32);
    let mc = med_mm.matmul(ma, mb, false, NumericPolicy::FLASH_F32);
    med_mm.set_output(mc);

    let med_energy = match_hw_capability(&med_mm, &apple_caps, PlacementGoal::MinEnergy)
        .expect("medium FP16 MatMul must match AneMil on MinEnergy");
    assert!(med_energy.cap == HwKernelCap::AneMil);
    assert_eq!(med_energy.placement, Placement::Npu);

    // (d) Blackwell PtxTcgen05 with Galley 2:4 structured sparsity gets 2x effective speedup!
    let sp_2to4 = SparsityEstimate {
        nnz_ratio_ppm: 500_000,
        block_density_ppm: 500_000,
        is_structured: true,
    };
    let bw_dense = match_hw_capability_with_sparsity(
        &large_mm,
        None,
        &[HwKernelCap::Sme2Gemm, HwKernelCap::PtxTcgen05],
        PlacementGoal::MinLatency,
    )
    .expect("large MatMul matches PtxTcgen05");
    let bw_sparse = match_hw_capability_with_sparsity(
        &large_mm,
        Some(sp_2to4),
        &[HwKernelCap::Sme2Gemm, HwKernelCap::PtxTcgen05],
        PlacementGoal::MinLatency,
    )
    .expect("2:4 sparse MatMul matches PtxTcgen05");
    assert!(bw_dense.cap == HwKernelCap::PtxTcgen05);
    assert!(bw_sparse.cap == HwKernelCap::PtxTcgen05);
    assert_eq!(bw_sparse.sparsity_speedup_x100, 200);
    assert_eq!(bw_sparse.effective_gflops, bw_dense.effective_gflops * 2);

    // (e) End-to-end 3-way placement guided by Mosaic capabilities.
    let (dec, cap_opt) = choose_placement_3way_with_caps(
        &large_mm,
        &DeviceCostModel::APPLE_M_CPU,
        &DeviceCostModel::APPLE_M_GPU,
        &NpuCostModel::APPLE_M4_ANE,
        &apple_caps,
        None,
        PlacementGoal::MinLatency,
    );
    assert_eq!(dec.chosen, Placement::Gpu);
    assert!(cap_opt.map(|c| c.cap) == Some(HwKernelCap::Metal4CoopMatmul));
}

#[test]
fn cir_graph_roundtrips_through_unified_hlir_to_validated_spirv_and_ptx() {
    use blaze_hlir::{PtxEmitOpts, PtxTarget as HlirPtxTarget, SPIRV_MAGIC, SPIRV_VERSION_1_6};
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, DropWith, with_brand};
    use crate::hlir_bridge::{emit_cir_ptx_via_hlir, emit_cir_spirv_via_hlir};

    let alloc = test_alloc();
    let mut g = ComputeGraph::new(alloc);
    let x = g.input(0, Shape::d1(16), ScalarTy::F32, NumericPolicy::STRICT);
    let scaled = g.map_unary(x, ElemOp::scale(2.5), NumericPolicy::STRICT);
    let total = g.reduce(scaled, MonoidOp::Add, 0, NumericPolicy::STRICT);
    g.set_output(total);
    g.verify().expect("CIR graph must verify");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let b_alloc = BrandedAlloc::new(&counting, brand);

        // ComputeGraph -> blaze-hlir -> fuse_module -> validated SPIR-V 1.6 binary.
        let (spv, spv_stats, spv_fuse) =
            emit_cir_spirv_via_hlir(&g, "cir_hlir_spv_sum", &b_alloc)
                .expect("ComputeGraph -> blaze-hlir -> validated SPIR-V 1.6 must succeed");
        assert_eq!(spv_fuse.fused_stages, 2);
        assert_eq!(spv_fuse.loops_eliminated, 1);
        assert_eq!(spv.as_words()[0], SPIRV_MAGIC);
        assert_eq!(spv.as_words()[1], SPIRV_VERSION_1_6);
        assert_eq!(spv_stats.word_count, spv.as_words().len());
        assert_eq!(spv_stats.function_count, 1);
        assert!(spv_stats.loop_merges >= 1);
        spv.drop_with(&b_alloc);

        // ComputeGraph -> blaze-hlir -> fuse_module -> PTX 8.4 (Ampere) & PTX 8.7 (Blackwell).
        let (ptx84, ptx84_fuse) = emit_cir_ptx_via_hlir(
            &g,
            "cir_hlir_ptx84_sum",
            PtxEmitOpts::new().with_target(HlirPtxTarget::Sm80Ampere),
            &b_alloc,
        )
        .expect("ComputeGraph -> blaze-hlir -> PTX 8.4 must succeed");
        assert_eq!(ptx84_fuse.loops_eliminated, 1);
        assert!(ptx84.as_str().contains(".version 8.4"));
        assert!(ptx84.as_str().contains(".target sm_80"));
        assert!(ptx84.as_str().contains(".visible .entry cir_hlir_ptx84_sum("));
        assert!(ptx84.as_str().contains("0f40200000"), "exact IEEE-754 hex for 2.5f");
        assert!(ptx84.as_str().contains("mul.rn.f32"));
        assert!(ptx84.as_str().contains("add.rn.f32"));
        assert!(ptx84.as_str().contains("st.global.f32"));
        assert!(ptx84.as_str().contains("ret;"));
        ptx84.drop_with(&b_alloc);

        let (ptx87, ptx87_fuse) = emit_cir_ptx_via_hlir(
            &g,
            "cir_hlir_ptx87_sum",
            PtxEmitOpts::new().with_target(HlirPtxTarget::Sm100aBlackwell),
            &b_alloc,
        )
        .expect("ComputeGraph -> blaze-hlir -> PTX 8.7 must succeed");
        assert_eq!(ptx87_fuse.loops_eliminated, 1);
        assert!(ptx87.as_str().contains(".version 8.7"));
        assert!(ptx87.as_str().contains(".target sm_100a"));
        assert!(ptx87.as_str().contains(".visible .entry cir_hlir_ptx87_sum("));
        ptx87.drop_with(&b_alloc);
    });
    assert_eq!(counting.live(), 0, "zero leaks in CIR->HLIR SPIR-V/PTX bridge");
}
