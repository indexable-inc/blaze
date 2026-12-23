//! End-to-end verification tests for `blaze-hw-probe`:
//! 1. Synthetic calibration recovery for NVIDIA-like, AMD-like, and Apple-M4-like traces.
//! 2. Automatic schedule adaptation across discrete GPU, unified-memory GPU, and CPU profiles,
//!    plus `MinLatency` small-M decode vs `MaxThroughput` large-M prefill and `MinEnergy`.
//! 3. Loud refusal (`Err(SynthError::NoFeasibleSchedule)`) on impossible SRAM constraints.
//! 4. Deterministic CPU calibration and schedule synthesis over the complete standard plan.

use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard};

use crate::probe::{
    DeviceMeta, ProbeError, ProbeKind, ProbeMeasurement, calibrate_profile,
    standard_probe_plan, standard_probe_spec,
};
use crate::profile::{
    HardwareProfile, MAX_MEM_LEVELS, MatrixUnit, MemKind, MemLevel, NeuralAccelerator,
};
use crate::synth::{
    ProblemSpec, SynthError, SynthGoal, synthesize_schedule, synthesize_top_k_schedules,
    verify_tile_swizzle,
};

const KIB: u64 = 1024;
const MIB: u64 = 1024 * 1024;
const GIB: u64 = 1024 * 1024 * 1024;

fn lat_probe(working_set_bytes: u64, latency_ns: u64) -> ProbeMeasurement {
    // 1000 pointer hops (8 bytes each) at `latency_ns` per hop.
    ProbeMeasurement {
        kind: ProbeKind::LatencyLadder { working_set_bytes },
        elapsed_ns: latency_ns * 1_000,
        bytes_moved: 8_000,
        flops_done: 0,
    }
}

fn bw_probe(working_set_bytes: u64, stride_bytes: u32, bw_gb_s: u64) -> ProbeMeasurement {
    // Move `bw_gb_s * 1_000` bytes in 1_000 ns => exact `bw_gb_s` GB/s.
    ProbeMeasurement {
        kind: ProbeKind::BandwidthSweep { working_set_bytes, stride_bytes },
        elapsed_ns: 1_000,
        bytes_moved: bw_gb_s * 1_000,
        flops_done: 0,
    }
}

fn bank_probe(stride_words: u16, lanes: u16, base_ns: u64, bank_count: u16) -> ProbeMeasurement {
    // Conflict ways = gcd(stride_words, bank_count).min(lanes).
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

fn gcd_u16(mut a: u16, mut b: u16) -> u16 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
}

fn calibrate_nvidia_h100_like() -> HardwareProfile {
    let meta = DeviceMeta {
        warp_lanes: 32,
        max_threads_per_group: 1024,
        max_regs_per_thread: 255,
        has_async_dma: true,
        has_warp_spec: true,
        unified_memory: false,
        has_explicit_sram: true,
        sram_word_bytes: 4,
        coalescing_bytes: 128,
        main_mem_bytes: Some(80 * GIB),
        matrix_unit: Some(MatrixUnit { tile_m: 16, tile_n: 16, tile_k: 16, peak_tflops: 989 }),
    };

    let measurements = [
        // SharedSram / L1 cliff at 228 KiB (233_472 B)
        lat_probe(16 * KIB, 25),
        lat_probe(64 * KIB, 26),
        lat_probe(228 * KIB, 28),
        // L2 cliff at 50 MiB
        lat_probe(512 * KIB, 190),
        lat_probe(4 * MIB, 195),
        lat_probe(50 * MIB, 210),
        // HBM3
        lat_probe(128 * MIB, 520),
        lat_probe(256 * MIB, 530),
        // Bandwidth sweeps per tier
        bw_probe(64 * KIB, 128, 19_000),
        bw_probe(4 * MIB, 128, 12_000),
        bw_probe(256 * MIB, 128, 3_350),
        // 32-bank SRAM stride sweep
        bank_probe(1, 32, 28, 32),
        bank_probe(2, 32, 28, 32),
        bank_probe(4, 32, 28, 32),
        bank_probe(8, 32, 28, 32),
        bank_probe(16, 32, 28, 32),
        bank_probe(32, 32, 28, 32),
        bank_probe(64, 32, 28, 32),
        // Compute roofline & launch overhead
        compute_probe(4, 15_000),
        compute_probe(256, 67_000),
        launch_probe(4_500),
    ];

    calibrate_profile(&measurements, meta).expect("NVIDIA-like calibration must succeed")
}

fn calibrate_amd_mi300x_like() -> HardwareProfile {
    let meta = DeviceMeta {
        warp_lanes: 64,
        max_threads_per_group: 1024,
        max_regs_per_thread: 256,
        has_async_dma: true,
        has_warp_spec: false,
        unified_memory: false,
        has_explicit_sram: true,
        sram_word_bytes: 4,
        coalescing_bytes: 128,
        main_mem_bytes: Some(192 * GIB),
        matrix_unit: Some(MatrixUnit { tile_m: 16, tile_n: 16, tile_k: 16, peak_tflops: 1307 }),
    };

    let measurements = [
        // 4-level hierarchy: 64 KiB LDS -> 4 MiB L1/L2 -> 256 MiB Infinity Cache -> 192 GiB HBM3
        lat_probe(16 * KIB, 22),
        lat_probe(64 * KIB, 24),
        lat_probe(256 * KIB, 95),
        lat_probe(4 * MIB, 100),
        lat_probe(32 * MIB, 210),
        lat_probe(256 * MIB, 220),
        lat_probe(512 * MIB, 490),
        // Bandwidth sweeps across all 4 tiers
        bw_probe(32 * KIB, 128, 16_000),
        bw_probe(2 * MIB, 128, 10_000),
        bw_probe(128 * MIB, 128, 8_000),
        bw_probe(512 * MIB, 128, 5_300),
        // 32-bank LDS stride sweep
        bank_probe(1, 32, 24, 32),
        bank_probe(2, 32, 24, 32),
        bank_probe(4, 32, 24, 32),
        bank_probe(8, 32, 24, 32),
        bank_probe(16, 32, 24, 32),
        bank_probe(32, 32, 24, 32),
        bank_probe(64, 32, 24, 32),
        // Compute roofline & launch overhead
        compute_probe(256, 81_700),
        launch_probe(6_000),
    ];

    calibrate_profile(&measurements, meta).expect("AMD-like calibration must succeed")
}

fn calibrate_apple_m4_gpu_like() -> HardwareProfile {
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
        // 32 KiB Threadgroup SRAM -> 16 MiB SLC/L2 -> 36 GiB Unified DRAM
        lat_probe(8 * KIB, 10),
        lat_probe(32 * KIB, 11),
        lat_probe(128 * KIB, 42),
        lat_probe(4 * MIB, 45),
        lat_probe(16 * MIB, 48),
        lat_probe(64 * MIB, 120),
        lat_probe(128 * MIB, 125),
        // Bandwidth sweeps
        bw_probe(16 * KIB, 128, 3_200),
        bw_probe(4 * MIB, 128, 900),
        bw_probe(64 * MIB, 128, 400),
        // 32-bank threadgroup SRAM
        bank_probe(1, 32, 11, 32),
        bank_probe(2, 32, 11, 32),
        bank_probe(4, 32, 11, 32),
        bank_probe(8, 32, 11, 32),
        bank_probe(16, 32, 11, 32),
        bank_probe(32, 32, 11, 32),
        bank_probe(64, 32, 11, 32),
        // Compute & launch
        compute_probe(256, 7_500),
        launch_probe(2_000),
    ];

    calibrate_profile(&measurements, meta).expect("Apple-M4-like calibration must succeed")
}

fn calibrate_cpu_sme_neon_like() -> HardwareProfile {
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
        // 128 KiB L1d -> 16 MiB L2 -> 36 GiB Unified DRAM
        lat_probe(16 * KIB, 1),
        lat_probe(64 * KIB, 1),
        lat_probe(128 * KIB, 2),
        lat_probe(512 * KIB, 6),
        lat_probe(4 * MIB, 7),
        lat_probe(16 * MIB, 8),
        lat_probe(64 * MIB, 65),
        // Bandwidth sweeps
        bw_probe(64 * KIB, 64, 800),
        bw_probe(4 * MIB, 64, 400),
        bw_probe(64 * MIB, 64, 200),
        // Flat bank-stride sweep (no warp-lockstep bank serialization on CPU)
        bank_probe(1, 32, 2, 1),
        bank_probe(2, 32, 2, 1),
        bank_probe(4, 32, 2, 1),
        bank_probe(8, 32, 2, 1),
        bank_probe(16, 32, 2, 1),
        bank_probe(32, 32, 2, 1),
        // Compute & launch
        compute_probe(256, 1_500),
        launch_probe(250),
    ];

    calibrate_profile(&measurements, meta).expect("CPU-SME/NEON-like calibration must succeed")
}

/// Test 1: `calibrate_profile` recovers exact memory hierarchy cliffs, bandwidths, bank count (32),
/// and launch overhead across synthetic NVIDIA-like, AMD-like (4-level!), and Apple-M4-like traces.
#[test]
fn calibrate_profile_recovers_nvidia_amd_and_apple_hierarchies() {
    // 1. NVIDIA H100-like (3 levels: SharedSram 228 KiB -> L2 50 MiB -> HBM 80 GiB).
    let nv = calibrate_nvidia_h100_like();
    assert_eq!(nv.level_count, 3);
    let nv_sram = nv.fast_sram().expect("NVIDIA fast_sram");
    assert_eq!(nv_sram.kind, MemKind::SharedSram);
    assert_eq!(nv_sram.capacity_bytes, 228 * KIB);
    assert_eq!(nv_sram.bandwidth_gb_s, 19_000);
    assert_eq!(nv_sram.bank_count, 32);
    assert_eq!(nv_sram.latency_ns, 26);

    let nv_l2 = nv.l2_cache().expect("NVIDIA L2");
    assert_eq!(nv_l2.capacity_bytes, 50 * MIB);
    assert_eq!(nv_l2.bandwidth_gb_s, 12_000);

    let nv_hbm = nv.main_mem().expect("NVIDIA HBM");
    assert_eq!(nv_hbm.kind, MemKind::Hbm);
    assert_eq!(nv_hbm.capacity_bytes, 80 * GIB);
    assert_eq!(nv_hbm.bandwidth_gb_s, 3_350);
    assert_eq!(nv_hbm.latency_ns, 525);
    assert_eq!(nv.launch_overhead_ns, 4_500);
    assert_eq!(nv.scalar_peak_gflops, 67_000);
    // 989_000 GFLOP/s / 3_350 GB/s = 295.22 -> ceil 296 FLOPs/byte.
    assert_eq!(nv.roofline_ridge_point(), 296);

    // 2. AMD MI300X-like (4 levels: SharedSram 64 KiB -> L1 4 MiB -> L2 256 MiB -> HBM 192 GiB).
    let amd = calibrate_amd_mi300x_like();
    assert_eq!(amd.level_count, 4);
    let amd_sram = amd.fast_sram().expect("AMD fast_sram");
    assert_eq!(amd_sram.kind, MemKind::SharedSram);
    assert_eq!(amd_sram.capacity_bytes, 64 * KIB);
    assert_eq!(amd_sram.bandwidth_gb_s, 16_000);
    assert_eq!(amd_sram.bank_count, 32);

    let amd_l1 = amd.level_of_kind(MemKind::L1Cache).expect("AMD L1");
    assert_eq!(amd_l1.capacity_bytes, 4 * MIB);
    assert_eq!(amd_l1.bandwidth_gb_s, 10_000);

    let amd_l2 = amd.l2_cache().expect("AMD Infinity Cache L2");
    assert_eq!(amd_l2.capacity_bytes, 256 * MIB);
    assert_eq!(amd_l2.bandwidth_gb_s, 8_000);

    let amd_hbm = amd.main_mem().expect("AMD HBM");
    assert_eq!(amd_hbm.kind, MemKind::Hbm);
    assert_eq!(amd_hbm.capacity_bytes, 192 * GIB);
    assert_eq!(amd_hbm.bandwidth_gb_s, 5_300);
    assert_eq!(amd.launch_overhead_ns, 6_000);

    // 3. Apple M4-like GPU (3 levels: SharedSram 32 KiB -> L2 16 MiB -> UnifiedDram 36 GiB).
    let apple = calibrate_apple_m4_gpu_like();
    assert_eq!(apple.level_count, 3);
    assert!(apple.unified_memory);
    let apple_sram = apple.fast_sram().expect("Apple fast_sram");
    assert_eq!(apple_sram.kind, MemKind::SharedSram);
    assert_eq!(apple_sram.capacity_bytes, 32 * KIB);
    assert_eq!(apple_sram.bandwidth_gb_s, 3_200);
    assert_eq!(apple_sram.bank_count, 32);

    let apple_l2 = apple.l2_cache().expect("Apple L2");
    assert_eq!(apple_l2.capacity_bytes, 16 * MIB);
    assert_eq!(apple_l2.bandwidth_gb_s, 900);

    let apple_dram = apple.main_mem().expect("Apple UnifiedDram");
    assert_eq!(apple_dram.kind, MemKind::UnifiedDram);
    assert_eq!(apple_dram.capacity_bytes, 36 * GIB);
    assert_eq!(apple_dram.bandwidth_gb_s, 400);
    assert_eq!(apple.launch_overhead_ns, 2_000);

    // 4. Error paths never silently fall back.
    let empty_err = calibrate_profile(&[], DeviceMeta {
        warp_lanes: 32,
        max_threads_per_group: 1024,
        max_regs_per_thread: 128,
        has_async_dma: false,
        has_warp_spec: false,
        unified_memory: false,
        has_explicit_sram: true,
        sram_word_bytes: 4,
        coalescing_bytes: 128,
        main_mem_bytes: None,
        matrix_unit: None,
    });
    assert_eq!(empty_err, Err(ProbeError::EmptyMeasurements));
}

/// Test 2: `synthesize_schedule` adapts automatically across 3 calibrated hardware profiles
/// (discrete GPU w/ async DMA vs unified-memory Apple GPU vs CPU SME/NEON), enforces SRAM &
/// 1-way bank-conflict-free swizzle invariants, and chooses smaller tiles & shallower pipelines
/// for `MinLatency` small-M decode than `MaxThroughput` large-M prefill.
#[test]
fn synthesize_schedule_adapts_across_profiles_and_goals() {
    let discrete_gpu = calibrate_nvidia_h100_like();
    let unified_gpu = calibrate_apple_m4_gpu_like();
    let cpu = calibrate_cpu_sme_neon_like();

    let prefill = ProblemSpec {
        m: 4096,
        n: 4096,
        k: 4096,
        elem_bytes: 2,
        goal: SynthGoal::MaxThroughput,
    };

    let sched_discrete =
        synthesize_schedule(prefill, &discrete_gpu).expect("discrete GPU prefill schedule");
    let sched_unified =
        synthesize_schedule(prefill, &unified_gpu).expect("unified GPU prefill schedule");
    let sched_cpu = synthesize_schedule(prefill, &cpu).expect("CPU prefill schedule");

    // Hard SRAM capacity and 1-way bank-conflict-free proof invariants on every profile.
    for (name, sched, prof) in [
        ("discrete", &sched_discrete, &discrete_gpu),
        ("unified", &sched_unified, &unified_gpu),
        ("cpu", &sched_cpu, &cpu),
    ] {
        let sram = prof.fast_sram().expect("fast_sram");
        assert!(
            sched.shared_bytes_used <= sram.capacity_bytes,
            "{name}: shared_bytes_used {} exceeded SRAM capacity {}",
            sched.shared_bytes_used,
            sram.capacity_bytes
        );
        assert!(sched.bank_conflict_free, "{name}: must be bank_conflict_free");
        assert_eq!(sched.proof.max_bank_ways(), 1, "{name}: proof must certify 1-way");
        assert_eq!(sched.proof.sram_capacity_bytes(), sram.capacity_bytes);

        let total_threads =
            (u16::from(sched.producer_warps) + u16::from(sched.consumer_warps)) * prof.warp_lanes;
        assert!(
            total_threads <= prof.max_threads_per_group,
            "{name}: total_threads {total_threads} exceeded {}",
            prof.max_threads_per_group
        );

        // Independently re-verify the synthesized XOR swizzle for both A and B tiles.
        let vec_bytes = u32::from(sched.vector_width) * u32::from(prefill.elem_bytes);
        let ways_a = verify_tile_swizzle(
            sched.tile_m,
            sched.tile_k * u32::from(prefill.elem_bytes),
            vec_bytes,
            sram.bank_count,
            sram.word_bytes,
            sched.swizzle_bits,
            sched.swizzle_shift,
        );
        let ways_b = verify_tile_swizzle(
            sched.tile_k,
            sched.tile_n * u32::from(prefill.elem_bytes),
            vec_bytes,
            sram.bank_count,
            sram.word_bytes,
            sched.swizzle_bits,
            sched.swizzle_shift,
        );
        assert_eq!(ways_a, 1, "{name}: tile A swizzle had {ways_a}-way bank conflict");
        assert_eq!(ways_b, 1, "{name}: tile B swizzle had {ways_b}-way bank conflict");
    }

    // Profile-specific adaptation checks:
    // 1) Discrete GPU uses async DMA, multi-stage pipelining, and non-zero XOR swizzle.
    assert!(sched_discrete.use_async_dma);
    assert!(sched_discrete.pipeline_stages >= 2);
    assert!(sched_discrete.swizzle_bits > 0);

    // 2) Unified Apple-like GPU cannot use async DMA and stays within its 32 KiB SRAM.
    assert!(!sched_unified.use_async_dma);
    assert_eq!(sched_unified.producer_warps, 0);
    assert!(sched_unified.shared_bytes_used <= 32 * KIB);
    assert!(sched_unified.shared_bytes_used < sched_discrete.shared_bytes_used);

    // 3) CPU SME/NEON disables async DMA, warp spec, and XOR swizzle (unbanked L1).
    assert!(!sched_cpu.use_async_dma);
    assert_eq!(sched_cpu.producer_warps, 0);
    assert_eq!(sched_cpu.swizzle_bits, 0);
    assert_ne!(
        (sched_discrete.tile_m, sched_discrete.tile_n, sched_discrete.use_async_dma),
        (sched_cpu.tile_m, sched_cpu.tile_n, sched_cpu.use_async_dma)
    );

    // Goal-driven adaptation: MinLatency small-M decode vs MaxThroughput large-M prefill.
    let decode = ProblemSpec {
        m: 16,
        n: 4096,
        k: 512,
        elem_bytes: 2,
        goal: SynthGoal::MinLatency,
    };
    let sched_decode =
        synthesize_schedule(decode, &discrete_gpu).expect("discrete GPU decode schedule");
    assert!(
        sched_decode.tile_m < sched_discrete.tile_m,
        "decode tile_m ({}) should be smaller than prefill tile_m ({})",
        sched_decode.tile_m,
        sched_discrete.tile_m
    );
    assert!(
        sched_decode.pipeline_stages < sched_discrete.pipeline_stages,
        "decode pipeline_stages ({}) should be shallower than prefill ({})",
        sched_decode.pipeline_stages,
        sched_discrete.pipeline_stages
    );
    assert!(sched_decode.bank_conflict_free);

    // MinEnergy goal + top-K synthesis with leak-checked explicit allocator.
    let energy_problem = ProblemSpec {
        m: 2048,
        n: 2048,
        k: 2048,
        elem_bytes: 2,
        goal: SynthGoal::MinEnergy,
    };
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc: Alloc<'_> = erased.handle();
    with alloc = alloc {
        let top_k = synthesize_top_k_schedules(energy_problem, &discrete_gpu, 4)
            .expect("top-k energy schedules");
        let top_k = LinearGuard::new(top_k, |v| v.drop_with(alloc));
        assert!(!top_k.is_empty());
        assert!(top_k.len() <= 4);
        let best_direct = synthesize_schedule(energy_problem, &discrete_gpu).expect("best energy");
        assert_eq!(top_k[0], best_direct);
    }
    counting.check().expect("zero allocator leaks in synthesize_top_k_schedules");
}

/// Test 3: Impossible hardware constraints (e.g. `SharedSram` capacity = 256 bytes, too tiny
/// for any aligned tile) cleanly return `Err(SynthError::NoFeasibleSchedule)` without fallback.
#[test]
fn impossible_sram_returns_no_feasible_schedule() {
    let mut levels = [None; MAX_MEM_LEVELS];
    levels[0] = Some(MemLevel {
        kind: MemKind::SharedSram,
        capacity_bytes: 256,
        bandwidth_gb_s: 10_000,
        latency_ns: 20,
        bank_count: 32,
        word_bytes: 4,
        coalescing_bytes: 128,
    });
    levels[1] = Some(MemLevel {
        kind: MemKind::Hbm,
        capacity_bytes: 16 * GIB,
        bandwidth_gb_s: 2_000,
        latency_ns: 400,
        bank_count: 1,
        word_bytes: 4,
        coalescing_bytes: 128,
    });

    let tiny_sram_gpu = HardwareProfile {
        levels,
        level_count: 2,
        warp_lanes: 32,
        max_threads_per_group: 1024,
        max_regs_per_thread: 255,
        has_async_dma: true,
        has_warp_spec: true,
        unified_memory: false,
        launch_overhead_ns: 3_000,
        matrix_unit: Some(MatrixUnit { tile_m: 16, tile_n: 16, tile_k: 16, peak_tflops: 200 }),
        scalar_peak_gflops: 20_000,
    };

    let problem = ProblemSpec {
        m: 1024,
        n: 1024,
        k: 1024,
        elem_bytes: 2,
        goal: SynthGoal::MaxThroughput,
    };

    assert_eq!(synthesize_schedule(problem, &tiny_sram_gpu), Err(SynthError::NoFeasibleSchedule));

    // Also verify scalar fp32 (smallest 8x8x8 fp32 tile = 512 B > 256 B) returns NoFeasibleSchedule.
    let mut tiny_scalar = tiny_sram_gpu;
    tiny_scalar.matrix_unit = None;
    let fp32_problem = ProblemSpec { elem_bytes: 4, ..problem };
    assert_eq!(synthesize_schedule(fp32_problem, &tiny_scalar), Err(SynthError::NoFeasibleSchedule));

    // Verify invalid problem dimensions return InvalidProblem.
    let zero_m = ProblemSpec { m: 0, ..problem };
    assert_eq!(synthesize_schedule(zero_m, &tiny_sram_gpu), Err(SynthError::InvalidProblem));
}

/// Test 4: Replay the full standard plan with a known L1 boundary so schedule synthesis
/// runs on every host, independent of wall-clock jitter.
#[test]
fn standard_cpu_probe_calibrates_and_synthesizes_schedule() {
    let spec = standard_probe_spec();
    let plan = standard_probe_plan();
    assert_eq!(spec.probes, plan);

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc: Alloc<'_> = erased.handle();

    with alloc = alloc {
        const L1_BYTES: u64 = 128 * KIB;
        let mut measurements = LinearGuard::new(
            blaze_own::cap::Vec::with_capacity(plan.len()),
            |v| v.drop_with(alloc),
        );
        for kind in plan {
            let sample = match kind {
                ProbeKind::LatencyLadder { working_set_bytes } => {
                    lat_probe(working_set_bytes, if working_set_bytes <= L1_BYTES { 2 } else { 65 })
                }
                ProbeKind::BandwidthSweep { working_set_bytes, stride_bytes } => {
                    let rate = if working_set_bytes <= L1_BYTES { 800 } else { 200 };
                    bw_probe(working_set_bytes, stride_bytes, rate)
                }
                ProbeKind::BankStrideSweep { stride_words, lanes } => {
                    bank_probe(stride_words, lanes, 2, 1)
                }
                ProbeKind::ComputeRoofline { flops_per_elem } => compute_probe(flops_per_elem, 1_500),
                ProbeKind::LaunchOverhead => launch_probe(250),
            };
            measurements.push(sample);
        }
        assert_eq!(measurements.len(), plan.len());

        let cpu_meta = DeviceMeta {
            warp_lanes: 8,
            max_threads_per_group: 64,
            max_regs_per_thread: 64,
            has_async_dma: false,
            has_warp_spec: false,
            unified_memory: true,
            has_explicit_sram: false,
            sram_word_bytes: 4,
            coalescing_bytes: 64,
            main_mem_bytes: None,
            matrix_unit: None,
        };

        let profile = calibrate_profile(measurements.as_slice(), cpu_meta);
        drop(measurements);
        let profile = profile.expect("CPU calibration must succeed");

        assert_eq!(profile.level_count, 2);
        assert!(profile.unified_memory);
        assert_eq!(profile.scalar_peak_gflops, 1_500);
        assert_eq!(profile.launch_overhead_ns, 250);

        let main = profile.main_mem().expect("CPU main memory detected");
        assert_eq!(main.kind, MemKind::UnifiedDram);
        assert_eq!(main.bandwidth_gb_s, 200);
        assert_eq!(main.latency_ns, 65);

        let sram = profile.fast_sram().expect("CPU L1 detected");
        assert_eq!(sram.kind, MemKind::L1Cache);
        assert_eq!(sram.capacity_bytes, L1_BYTES);
        assert_eq!(sram.bandwidth_gb_s, 800);

        let problem = ProblemSpec {
            m: 512,
            n: 512,
            k: 512,
            elem_bytes: 4,
            goal: SynthGoal::MaxThroughput,
        };
        let sched = synthesize_schedule(problem, &profile)
            .expect("CPU schedule synthesis must succeed");
        assert!(sched.shared_bytes_used <= sram.capacity_bytes);
        assert!(sched.bank_conflict_free);
        assert!(!sched.use_async_dma);
        assert_eq!(sched.producer_warps, 0);
        assert_eq!(sched.swizzle_bits, 0);
        assert!(sched.est_time_ns > 0);
    }

    counting.check().expect("zero allocator leaks during CPU probe");
}

fn calibrate_apple_m5_max_gpu_like() -> HardwareProfile {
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
        main_mem_bytes: Some(96 * GIB),
        matrix_unit: Some(MatrixUnit { tile_m: 8, tile_n: 8, tile_k: 8, peak_tflops: 16 }),
    };

    let measurements = [
        // 32 KiB Threadgroup SRAM -> 16 MiB L2/SLC -> 96 GiB Unified DRAM
        lat_probe(8 * KIB, 10),
        lat_probe(32 * KIB, 11),
        lat_probe(128 * KIB, 42),
        lat_probe(4 * MIB, 45),
        lat_probe(16 * MIB, 48),
        lat_probe(64 * MIB, 115),
        lat_probe(128 * MIB, 120),
        // Bandwidth sweeps (3200 GB/s SRAM, 1200 GB/s L2, 540 GB/s Unified DRAM)
        bw_probe(16 * KIB, 128, 3_200),
        bw_probe(4 * MIB, 128, 1_200),
        bw_probe(64 * MIB, 128, 540),
        // 32-bank threadgroup SRAM
        bank_probe(1, 32, 11, 32),
        bank_probe(2, 32, 11, 32),
        bank_probe(4, 32, 11, 32),
        bank_probe(8, 32, 11, 32),
        bank_probe(16, 32, 11, 32),
        bank_probe(32, 32, 11, 32),
        bank_probe(64, 32, 11, 32),
        // Compute & launch
        compute_probe(256, 16_000),
        launch_probe(2_000),
    ];

    let mut profile =
        calibrate_profile(&measurements, meta).expect("Apple-M5-Max-like calibration must succeed");
    profile.set_neural_accelerator(NeuralAccelerator {
        peak_fp16_tflops: 64,
        peak_int8_tops: 107,
        preferred_tile_m: 128,
        preferred_tile_n: 64,
    });
    profile
}

/// Test 5: Calibrated Apple M5 Max profile with per-core GPU Neural Accelerators automatically
/// selects `(128, 64)`, `l2_swizzle_group_m == 8`, and `use_neural_accelerator == true` for
/// large FP16 GEMM, selects `(64, 64)` with `l2_swizzle_group_m == 8` for FP32 GEMM, and keeps
/// `l2_swizzle_group_m == 0` for small `32×32×32` problems.
#[test]
fn m5_max_neural_accelerator_and_l2_swizzle_synthesis() {
    let m5_max = calibrate_apple_m5_max_gpu_like();

    assert_eq!(m5_max.level_count, 3);
    assert_eq!(
        m5_max.neural_accelerator(),
        Some(NeuralAccelerator {
            peak_fp16_tflops: 64,
            peak_int8_tops: 107,
            preferred_tile_m: 128,
            preferred_tile_n: 64,
        })
    );
    assert_eq!(m5_max.peak_compute_gflops(), 64_000);
    assert_eq!(m5_max.fast_sram().expect("M5 Max SRAM").capacity_bytes, 32 * KIB);
    assert_eq!(m5_max.l2_cache().expect("M5 Max L2").capacity_bytes, 16 * MIB);
    assert_eq!(m5_max.main_mem().expect("M5 Max DRAM").bandwidth_gb_s, 540);

    // 1. Large 4096×4096×4096 FP16 GEMM: Neural Accelerator (128×64) + L2 swizzle group 8.
    let fp16_large = ProblemSpec {
        m: 4096,
        n: 4096,
        k: 4096,
        elem_bytes: 2,
        goal: SynthGoal::MaxThroughput,
    };
    let sched_fp16 =
        synthesize_schedule(fp16_large, &m5_max).expect("M5 Max FP16 4096^3 schedule");
    assert!(sched_fp16.use_neural_accelerator);
    assert_eq!(sched_fp16.l2_swizzle_group_m, 8);
    assert_eq!((sched_fp16.tile_m, sched_fp16.tile_n), (128, 64));
    assert!(sched_fp16.bank_conflict_free);
    assert!(sched_fp16.shared_bytes_used <= 32 * KIB);

    // 2. Large 4096×4096×4096 FP32 GEMM: 64×64 tile + L2 swizzle group 8.
    let fp32_large = ProblemSpec {
        m: 4096,
        n: 4096,
        k: 4096,
        elem_bytes: 4,
        goal: SynthGoal::MaxThroughput,
    };
    let sched_fp32 =
        synthesize_schedule(fp32_large, &m5_max).expect("M5 Max FP32 4096^3 schedule");
    assert!(!sched_fp32.use_neural_accelerator);
    assert_eq!(sched_fp32.l2_swizzle_group_m, 8);
    assert_eq!((sched_fp32.tile_m, sched_fp32.tile_n), (64, 64));
    assert!(sched_fp32.bank_conflict_free);
    assert!(sched_fp32.shared_bytes_used <= 32 * KIB);

    // 3. Small 32×32×32 problem: no L2 swizzle and no Neural Accelerator dispatch.
    let small = ProblemSpec {
        m: 32,
        n: 32,
        k: 32,
        elem_bytes: 2,
        goal: SynthGoal::MaxThroughput,
    };
    let sched_small = synthesize_schedule(small, &m5_max).expect("M5 Max 32^3 schedule");
    assert_eq!(sched_small.l2_swizzle_group_m, 0);
    assert!(!sched_small.use_neural_accelerator);
    assert!(sched_small.bank_conflict_free);
}

#[test]
fn synthesis_rejects_free_or_impossible_l2_hits() {
    let problem = ProblemSpec {
        m: 4096,
        n: 4096,
        k: 4096,
        elem_bytes: 2,
        goal: SynthGoal::MaxThroughput,
    };
    let mut profile = calibrate_nvidia_h100_like();
    let cache = *profile.l2_cache().expect("NVIDIA L2");
    let index = profile.levels.iter().position(|level| *level == Some(cache)).expect("L2 slot");
    for invalid in [
        MemLevel { bandwidth_gb_s: 0, ..cache },
        MemLevel { capacity_bytes: 0, ..cache },
    ] {
        profile.levels[index] = Some(invalid);
        assert_eq!(synthesize_schedule(problem, &profile), Err(SynthError::InvalidProfile));
    }
    profile.levels[index] = None;
    assert!(synthesize_schedule(problem, &profile).is_ok());
}

#[test]
fn swizzle_handles_large_offsets_and_vectors() {
    assert_eq!(verify_tile_swizzle(8, 1 << 31, 16, 32, 4, 3, 4), 1);
    assert_eq!(verify_tile_swizzle(8, 1 << 31, 1 << 31, 32, 4, 0, 0), u16::MAX);
    assert_eq!(verify_tile_swizzle(8, 16, 16, 0, 4, 0, 0), u16::MAX);
}

#[test]
fn full_profile_retains_all_levels_on_accelerator_error() {
    let mut profile = calibrate_cpu_sme_neon_like();
    let level = *profile.main_mem().expect("CPU memory");
    while usize::from(profile.level_count) < MAX_MEM_LEVELS {
        profile.push_level(level).expect("free slot");
    }
    let before = profile;
    let na = calibrate_apple_m5_max_gpu_like().neural_accelerator().expect("accelerator");
    assert!(profile.try_set_neural_accelerator(na).is_err());
    assert_eq!(profile, before);
}
