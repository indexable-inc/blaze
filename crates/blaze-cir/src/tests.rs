use blaze_own::{AVec, Alloc};

use crate::{
    CirError, ComputeGraph, ComputeNode, ComputeOp, DeviceCostModel, ElemOp, MonoidOp,
    NumericPolicy, Placement, ScalarTy, Shape, choose_placement, eval_f32, optimize_graph,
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
