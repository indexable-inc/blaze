//! Live 3-Engine Apple Silicon Benchmark & Apple M5 Max Theoretical-Floor Dashboard
//! (CPU Oracle + Metal GPU + Metal 4.1 Per-Core Neural Accelerators + Apple Neural Engine).
//!
//! Exercises the full Blaze 2040 compute stack end-to-end on real silicon with ZERO silent
//! fallbacks:
//! 1. Live Metal GPU discovery, Apple ANE (`h17g`) discovery, live Metal microbenchmark
//!    probing (including hardware `simdgroup_float8x8` matrix TFLOPS and Metal 4.1 per-core
//!    GPU Neural Accelerator FP16/INT8 rooflines) into a `blaze_hw_probe::HardwareProfile`,
//!    and live cold vs. warm `MTLBinaryArchive` AGX pipeline caching.
//! 2. `blaze_gpu_emit::gpu` graph construction, e-graph FlashAttention fusion (`optimize_graph`),
//!    constraint-verified schedule synthesis (`synthesize_schedule`, including L2 2D group
//!    swizzling and Neural Accelerator targeting), 3-way CPU/GPU/NPU placement
//!    (`choose_placement_3way`), and `blaze_gpu_emit` emission of MSL 2.4 (`emit_compute_msl`),
//!    Metal 4.1 Neural Accelerator MSL (`emit_compute_msl_for_target`), CoreML MIL 1.3
//!    (`emit_ane_mil`), and NVIDIA PTX 8.7 (`emit_compute_ptx` for Hopper `sm_90a` and Blackwell
//!    `sm_100a`) from the exact same Stage A graph.
//! 3. Live execution on CPU, Metal GPU (Aaltonen single-root-pointer `[[buffer(0)]]` with
//!    `simdgroup_float8x8`, Metal 4.1 `mpp::tensor_ops::matmul2d` & `cooperative_tensor`
//!    FlashAttention-3), and Apple ANE (64-byte aligned `IOSurface` fp16), with exact
//!    cross-engine numerical verification.

#[path = "support/numeric.rs"]
pub mod numeric;

use blaze_gpu_emit::gpu::{ComputeGraph, ComputeOp, NumericPolicy, ScalarTy, Shape};
use blaze_gpu_emit::{
    ANE_FP16_BYTES, ANE_IOSURFACE_ROW_ALIGN, AneTensorAbi, ComputePtxOpts, DeviceCostModel,
    Msl41ElemMode, MslTarget, NpuCostModel, Placement, PlacementGoal, ane_input_abi, ane_output_abi,
    ane_tensor_abi_for, check_npu_eligible, choose_placement_3way, cost_model_from_profile, emit_ane_mil,
    emit_compute_msl, emit_compute_msl_for_target, emit_compute_ptx, msl_dispatch_grid,
    msl_dispatch_grid_for_target, optimize_graph,
};
use blaze_hw_probe::{
    HardwareProfile, ProblemSpec, SynthGoal, SynthesizedSchedule, synthesize_schedule,
    synthesize_top_k_schedules,
};
use blaze_own::{DropWith, Erased, Inline, LinearGuard};
use blaze_silicon::MetalLanguageVersion;
use blaze_silicon::ane::{
    ANE_WEIGHT_BLOB_HEADER_BYTES, AneDeviceInfo, AneProgram, IoSurfaceBuf,
    build_fp16_weight_blob_header,
};
use blaze_silicon::fp16::{f16_to_f32, f32_to_f16};
use blaze_silicon::metal::MetalDevice;
use blaze_silicon::probe_live::{LiveMetalProbeReport, probe_metal_gpu};
use gpu::Pod as _;
use gpu::layout::{
    LayoutConstraintKind, LayoutEdgeKind, LayoutGraph, LayoutNode, SpaceKind, infer_tile_layouts,
};
use gpu::math::{round_f32, to_f32, to_usize};
use gpu::schedule::{FlattenedKernelSet, LateConfig, LoopNest, OptGoal, TargetModel, bind_config};
use numeric::{f64_from_u64, f64_from_usize};
use std::io::Write as _;
use std::process::ExitCode;
use std::time::Instant;

const WARMUP_RUNS: usize = 2;
const TIMED_RUNS: usize = 10;
const SAMPLED_VERIFY_ROWS: usize = 32;
const FLOOR_SAMPLED_VERIFY_ROWS: usize = 16;
const FLOOR_FA_SAMPLED_ROWS_PER_HEAD: usize = 8;
/// Apple M4/M5-family 16-core `h17g` Neural Engine true IEEE FP16 compute ceiling (19.0 TFLOPS).
/// Apple's marketed "38 TOPS" figure is INT8; FP16 throughput is half (19.0 TFLOPS).
const ANE_PEAK_FP16_TFLOPS: f64 = 19.0;

/// Aaltonen single-root-pointer argument struct matching `blaze_gpu_emit::emit_compute_msl` for 2-input
/// `MatMul` kernels (`[[buffer(0)]]` only).
#[repr(C)]
#[derive(Copy, Clone, gpu::Pod)]
struct AirMatMulRoot {
    in0: u64,
    in1: u64,
    out0: u64,
    dim0: u32,
    dim1: u32,
    dim2: u32,
    _pad: u32,
}

/// Aaltonen single-root-pointer argument struct matching `blaze_gpu_emit::emit_compute_msl` for 3-input
/// `FusedFlashAttention` kernels (`[[buffer(0)]]` only).
#[repr(C)]
#[derive(Copy, Clone, gpu::Pod)]
struct AirFlashAttnRoot {
    in0: u64,
    in1: u64,
    in2: u64,
    out0: u64,
    dim0: u32,
    dim1: u32,
    dim2: u32,
    _pad: u32,
}

const _: () = {
    assert!(core::mem::size_of::<AirMatMulRoot>() == 40);
    assert!(core::mem::offset_of!(AirMatMulRoot, dim0) == 24);
    assert!(core::mem::size_of::<AirFlashAttnRoot>() == 48);
    assert!(core::mem::offset_of!(AirFlashAttnRoot, dim0) == 32);
};

struct BenchmarkRow {
    workload: String,
    placement_lat: Placement,
    placement_energy: Placement,
    flops: f64,
    /// `Some((cpu_ms, cpu_gflops))` for full CPU oracle runs, or `None` when verified via
    /// exact 32-row CPU sampling on large (`>= 1024`) roofline workloads.
    cpu_timing: Option<(f64, f64)>,
    gpu_ms: f64,
    gpu_tflops: f64,
    gpu_max_err: f32,
    ane_ms: f64,
    ane_tflops: f64,
    ane_max_err: f32,
}

struct TheoreticalFloorRow {
    workload: String,
    ops: f64,
    is_int_ops: bool,
    best_ms: f64,
    best_tops: f64,
    med_ms: f64,
    med_tops: f64,
    floor_pct: f64,
    floor_label: &'static str,
    max_err_str: String,
}

/// Check the largest host representation (FP32) before allocating or indexing a tensor.
fn check_tensor_size(batch: u32, rows: u32, cols: u32) -> Result<(), String> {
    let elems = u128::from(batch) * u128::from(rows) * u128::from(cols);
    if elems == 0 || isize::try_from(elems * 4).is_err() {
        return Err(format!("invalid tensor dimensions [{batch}, {rows}, {cols}]"));
    }
    Ok(())
}

fn check_matmul_size(batch: u32, m: u32, n: u32, k: u32) -> Result<(), String> {
    check_tensor_size(batch, m, k)?;
    check_tensor_size(batch, k, n)?;
    check_tensor_size(batch, m, n)
}

/// Deterministic SplitMix64 `f32` matrix in `[-scale, +scale]` (no ambient RNG).
fn deterministic_matrix(len: usize, mut seed: u64, scale: f32) -> Vec<f32> {
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        let [hi, mid, lo, ..] = z.to_be_bytes();
        let unit = to_f32(u32::from_be_bytes([0, hi, mid, lo])) * (1.0 / 16_777_216.0);
        out.push((unit * 2.0 - 1.0) * scale);
    }
    out
}

/// Deterministic SplitMix64 `i8` matrix in `[-3, +3]` (no ambient RNG, overflow-free in `i32`).
fn deterministic_matrix_i8(len: usize, mut seed: u64) -> Vec<i8> {
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        let [residue, ..] = (z % 7).to_le_bytes();
        out.push(i8::from_le_bytes([residue]) - 3);
    }
    out
}

/// Truncates an IEEE-754 `f32` to its top 16 bits (`bf16` bit pattern).
#[inline]
fn f32_to_bf16_bits(val: f32) -> u16 {
    let [hi, lo, ..] = val.to_be_bytes();
    u16::from_be_bytes([hi, lo])
}

fn max_abs_err(actual: &[f32], expected: &[f32]) -> Result<f32, String> {
    if actual.len() != expected.len() {
        return Err(format!(
            "output length mismatch: got {}, expected {}",
            actual.len(),
            expected.len()
        ));
    }
    let mut worst = 0.0_f32;
    for (i, (&a, &e)) in actual.iter().zip(expected.iter()).enumerate() {
        if !a.is_finite() {
            return Err(format!("non-finite output value {a} at index {i}"));
        }
        let d = (a - e).abs();
        if d > worst {
            worst = d;
        }
    }
    Ok(worst)
}

fn sampled_row_indices_count(total_rows: usize, max_rows: usize) -> Vec<usize> {
    let count = max_rows.min(total_rows);
    let stride = (total_rows / count.max(1)).max(1);
    (0..count).map(|r| r * stride).collect()
}

fn sampled_row_indices(total_rows: usize) -> Vec<usize> {
    sampled_row_indices_count(total_rows, SAMPLED_VERIFY_ROWS)
}

/// Checks finiteness across the entire output buffer and computes exact `max_abs_err` over
/// `expected_rows` (`(row_index, expected_row_values)`).
fn max_abs_err_sampled_rows(
    actual: &[f32],
    expected_rows: &[(usize, Vec<f32>)],
    cols: usize,
) -> Result<f32, String> {
    for (i, &a) in actual.iter().enumerate() {
        if !a.is_finite() {
            return Err(format!("non-finite output value {a} at index {i}"));
        }
    }
    let mut worst = 0.0_f32;
    for (row, expected) in expected_rows {
        let start = row.checked_mul(cols).ok_or("sampled row offset overflow")?;
        let end = start.checked_add(cols).ok_or("sampled row end overflow")?;
        if end > actual.len() || expected.len() != cols {
            return Err(format!(
                "sampled row {row} out of bounds (actual len={}, cols={cols}, expected len={})",
                actual.len(),
                expected.len()
            ));
        }
        for (&a, &e) in actual[start..end].iter().zip(expected.iter()) {
            let d = (a - e).abs();
            if d > worst {
                worst = d;
            }
        }
    }
    Ok(worst)
}

/// Checks finiteness across the entire IEEE-754 binary16 (`u16`) output buffer and computes exact
/// `max_abs_err` over `expected_rows` using `f16_to_f32`.
fn max_abs_err_f16_sampled_rows(
    actual_f16: &[u16],
    expected_rows: &[(usize, Vec<f32>)],
    cols: usize,
) -> Result<f32, String> {
    for (i, &bits) in actual_f16.iter().enumerate() {
        let val = f16_to_f32(bits);
        if !val.is_finite() {
            return Err(format!("non-finite fp16 output value {val} (0x{bits:04x}) at index {i}"));
        }
    }
    let mut worst = 0.0_f32;
    for (row, expected) in expected_rows {
        let start = row.checked_mul(cols).ok_or("sampled row offset overflow")?;
        let end = start.checked_add(cols).ok_or("sampled row end overflow")?;
        if end > actual_f16.len() || expected.len() != cols {
            return Err(format!(
                "sampled fp16 row {row} out of bounds (actual len={}, cols={cols}, expected len={})",
                actual_f16.len(),
                expected.len()
            ));
        }
        for (&bits, &e) in actual_f16[start..end].iter().zip(expected.iter()) {
            let d = (f16_to_f32(bits) - e).abs();
            if d > worst {
                worst = d;
            }
        }
    }
    Ok(worst)
}

/// Computes exact worst-case integer difference over `expected_rows` for `i32` MatMul output.
fn max_abs_err_i32_sampled_rows(
    actual: &[i32],
    expected_rows: &[(usize, Vec<i32>)],
    cols: usize,
) -> Result<u64, String> {
    let mut worst = 0u64;
    for (row, expected) in expected_rows {
        let start = row.checked_mul(cols).ok_or("sampled row offset overflow")?;
        let end = start.checked_add(cols).ok_or("sampled row end overflow")?;
        if end > actual.len() || expected.len() != cols {
            return Err(format!(
                "sampled i32 row {row} out of bounds (actual len={}, cols={cols}, expected len={})",
                actual.len(),
                expected.len()
            ));
        }
        for (&a, &e) in actual[start..end].iter().zip(expected.iter()) {
            let d = u64::from(a.abs_diff(e));
            if d > worst {
                worst = d;
            }
        }
    }
    Ok(worst)
}

/// Computes a single exact FP32 output row `row` of `C[m, n] = A[m, k] * B[k, n]`.
fn cpu_matmul_row_f32(a: &[f32], b: &[f32], row: usize, n: usize, k: usize) -> Vec<f32> {
    let mut c_row = vec![0.0_f32; n];
    let a_row = &a[row * k..(row + 1) * k];
    for kk in 0..k {
        let av = a_row[kk];
        let b_row = &b[kk * n..(kk + 1) * n];
        for j in 0..n {
            c_row[j] += av * b_row[j];
        }
    }
    c_row
}

/// Computes a single exact INT32 output row `row` of `C[m, n] = A_i8[m, k] * B_i8[k, n]`.
fn cpu_matmul_row_i8_to_i32(a: &[i8], b: &[i8], row: usize, n: usize, k: usize) -> Vec<i32> {
    let mut c_row = vec![0i32; n];
    let a_row = &a[row * k..(row + 1) * k];
    for kk in 0..k {
        let av = i32::from(a_row[kk]);
        let b_row = &b[kk * n..(kk + 1) * n];
        for j in 0..n {
            c_row[j] += av * i32::from(b_row[j]);
        }
    }
    c_row
}

/// Computes a single exact FP32 output row `row` of non-causal scaled dot-product attention.
fn cpu_attention_row_f32(
    q: &[f32],
    k: &[f32],
    v: &[f32],
    row: usize,
    seq_len: usize,
    head_dim: usize,
    scale: f32,
) -> Vec<f32> {
    let mut out_row = vec![0.0_f32; head_dim];
    let mut scores = vec![0.0_f32; seq_len];
    let q_row = &q[row * head_dim..(row + 1) * head_dim];
    let mut row_max = f32::NEG_INFINITY;
    for j in 0..seq_len {
        let k_row = &k[j * head_dim..(j + 1) * head_dim];
        let mut dot = 0.0_f32;
        for d in 0..head_dim {
            dot += q_row[d] * k_row[d];
        }
        let s = dot * scale;
        scores[j] = s;
        if s > row_max {
            row_max = s;
        }
    }
    let mut sum_exp = 0.0_f32;
    for s in &mut scores {
        let w = (*s - row_max).exp();
        *s = w;
        sum_exp += w;
    }
    let inv_sum = 1.0_f32 / sum_exp;
    for j in 0..seq_len {
        let p = scores[j] * inv_sum;
        let v_row = &v[j * head_dim..(j + 1) * head_dim];
        for d in 0..head_dim {
            out_row[d] += p * v_row[d];
        }
    }
    out_row
}

fn best_and_median_u64(samples: &mut [u64]) -> Result<(u64, u64), String> {
    samples.sort_unstable();
    let best = *samples.first().ok_or("no timing samples")?;
    let mid = samples.len() / 2;
    let median = if samples.len().is_multiple_of(2) {
        samples[mid - 1].midpoint(samples[mid])
    } else {
        samples[mid]
    };
    Ok((best.max(1), median.max(1)))
}

fn pct_of_floor(achieved: f64, floor: f64) -> f64 {
    if floor > 0.0 { (achieved / floor) * 100.0 } else { 0.0 }
}

/// Exact live-measured Amdahl physical floor (in TFLOPS) for FlashAttention combining
/// GEMM compute throughput (`4 * B * S^2 * D` FLOPs) and SFU softmax `exp2` throughput
/// (`B * S^2` exp2 ops): `T_floor = T_gemm + T_sfu_exp2`.
fn flash_attn_physical_floor_tflops(
    gemm_tflops: f64,
    sfu_gexp2_per_sec: f64,
    batch: u64,
    seq_len: u64,
    head_dim: u64,
) -> f64 {
    // Total GEMM FLOPs = 4 * B * S^2 * D; total softmax exp2 ops = B * S^2.
    // Physical lower-bound time = t_gemm + t_sfu_exp2.
    let exp2_ops = f64_from_u64(batch) * f64_from_u64(seq_len) * f64_from_u64(seq_len);
    let flops = 4.0 * exp2_ops * f64_from_u64(head_dim);
    let t_gemm = flops / (gemm_tflops.max(1e-6) * 1e12);
    let t_exp2 = exp2_ops / (sfu_gexp2_per_sec.max(1e-6) * 1e9);
    flops / ((t_gemm + t_exp2) * 1e12)
}

/// Deterministic FP32 CPU reference MatMul `C[m, n] = A[m, k] * B[k, n]`.
fn cpu_matmul_f32(a: &[f32], b: &[f32], m: usize, n: usize, k: usize) -> Vec<f32> {
    let mut c = vec![0.0_f32; m * n];
    for i in 0..m {
        let a_row = &a[i * k..(i + 1) * k];
        let c_row = &mut c[i * n..(i + 1) * n];
        for kk in 0..k {
            let av = a_row[kk];
            let b_row = &b[kk * n..(kk + 1) * n];
            for j in 0..n {
                c_row[j] += av * b_row[j];
            }
        }
    }
    c
}

/// Deterministic FP32 CPU reference non-causal scaled dot-product attention:
/// `O = Softmax((Q * K^T) * scale) * V`.
fn cpu_attention_f32(
    q: &[f32],
    k: &[f32],
    v: &[f32],
    seq_len: usize,
    head_dim: usize,
    scale: f32,
) -> Vec<f32> {
    let mut out = vec![0.0_f32; seq_len * head_dim];
    let mut scores = vec![0.0_f32; seq_len];

    for i in 0..seq_len {
        let q_row = &q[i * head_dim..(i + 1) * head_dim];
        let mut row_max = f32::NEG_INFINITY;
        for j in 0..seq_len {
            let k_row = &k[j * head_dim..(j + 1) * head_dim];
            let mut dot = 0.0_f32;
            for d in 0..head_dim {
                dot += q_row[d] * k_row[d];
            }
            let s = dot * scale;
            scores[j] = s;
            if s > row_max {
                row_max = s;
            }
        }

        let mut sum_exp = 0.0_f32;
        for s in &mut scores {
            let w = (*s - row_max).exp();
            *s = w;
            sum_exp += w;
        }
        let inv_sum = 1.0_f32 / sum_exp;

        let out_row = &mut out[i * head_dim..(i + 1) * head_dim];
        for j in 0..seq_len {
            let p = scores[j] * inv_sum;
            let v_row = &v[j * head_dim..(j + 1) * head_dim];
            for d in 0..head_dim {
                out_row[d] += p * v_row[d];
            }
        }
    }
    out
}

/// Synthesizes both the unconstrained optimal hardware schedule (`synthesize_schedule`) and the
/// highest-ranked constraint-verified schedule compatible with `emit_compute_msl`'s threadgroup
/// layout on this Metal device. Refuses with an error if no feasible schedule exists.
fn synthesize_metal_schedules(
    spec: ProblemSpec,
    profile: &HardwareProfile,
    max_threads_per_tg: u64,
    max_tg_mem_bytes: u64,
    flash_attn_dims: Option<(u32, u32)>,
) -> Result<(SynthesizedSchedule, SynthesizedSchedule), String> {
    let optimal = synthesize_schedule(spec, profile)
        .map_err(|e| format!("synthesize_schedule failed: {e}"))?;

    // synth::enumerate_verified ranks every tile before truncation. Bound M/N/K
    // choices, stages, DMA modes and consumer/producer warp counts respectively.
    // Inline grows the newest vector in place. Keep its backing bytes off the stack.
    const TOP_K: usize = 2048;
    const RANKED: usize = (8usize * 8 * 6 * 4 * 2 * 4 * 3).next_power_of_two();
    const BYTES: usize = RANKED * core::mem::size_of::<(u128, SynthesizedSchedule)>()
        + TOP_K * core::mem::size_of::<SynthesizedSchedule>()
        + core::mem::align_of::<(u128, SynthesizedSchedule)>();
    static SCRATCH: std::sync::Mutex<Inline<BYTES>> = std::sync::Mutex::new(Inline::new());
    let mut arena = SCRATCH.lock().map_err(|_| "schedule scratch lock poisoned")?;
    arena.reset();
    let erased = Erased::new(&*arena);
    let alloc = erased.handle();
    let top = with alloc = alloc { synthesize_top_k_schedules(spec, profile, TOP_K) }
        .map_err(|e| format!("synthesize_top_k_schedules failed: {e}"))?;

    let dispatch_sched = if let Some((seq_len, head_dim)) = flash_attn_dims {
        let row_bytes = u64::from(head_dim) * 4;
        let src_bit = if row_bytes > 128 {
            row_bytes.ilog2()
        } else {
            7
        };
        let fits_fa = |s: &SynthesizedSchedule, thread_cap: u64| -> bool {
            let eff_tk = s.tile_k.min(seq_len.max(1));
            let smem_bytes = 8 * u128::from(eff_tk) * u128::from(head_dim);
            let swizzle_ok = u32::from(s.swizzle_shift) + u32::from(s.swizzle_bits) <= src_bit;
            u64::from(s.tile_m) <= thread_cap
                && smem_bytes <= u128::from(max_tg_mem_bytes)
                && swizzle_ok
        };
        top.iter()
            .copied()
            .find(|s| fits_fa(s, max_threads_per_tg.min(64)))
            .or_else(|| {
                top.iter()
                    .copied()
                    .find(|s| fits_fa(s, max_threads_per_tg.min(256)))
            })
    } else {
        let fits_mm = |s: &SynthesizedSchedule, thread_cap: u64| -> bool {
            let threads = u64::from(s.tile_m) * u64::from(s.tile_n);
            let smem_bytes = 4 * u128::from(s.tile_k) * (u128::from(s.tile_m) + u128::from(s.tile_n));
            threads > 0 && threads <= thread_cap && smem_bytes <= u128::from(max_tg_mem_bytes)
        };
        top.iter()
            .copied()
            .find(|s| fits_mm(s, max_threads_per_tg.min(256)))
            .or_else(|| top.iter().copied().find(|s| fits_mm(s, max_threads_per_tg)))
    };
    top.drop_with(alloc);
    let dispatch_sched = dispatch_sched.ok_or_else(|| {
        format!(
            "no synthesized schedule fits Metal limits (max_threads_per_tg={max_threads_per_tg}, max_tg_mem_bytes={max_tg_mem_bytes})"
        )
    })?;

    Ok((optimal, dispatch_sched))
}

fn format_placement(p: Placement) -> &'static str {
    match p {
        Placement::Cpu => "CPU",
        Placement::Gpu => "GPU",
        Placement::Npu => "ANE",
    }
}

/// Benchmarks cold vs. warm `MTLBinaryArchive` AGX machine-code pipeline caching using the
/// `MatMul 512x512x512` shader emitted from Stage A AIR by `blaze_gpu_emit`.
fn run_agx_archive_benchmark(
    metal: &MetalDevice,
    live_profile: &HardwareProfile,
) -> Result<(), String> {
    let (m, n, k) = (512u32, 512u32, 512u32);
    let kernel_name = "air_matmul_512x512_agx_cache";
    let info = metal.info();
    let max_threads_per_tg = info.max_threads_per_threadgroup;
    let max_tg_mem_bytes = info.max_threadgroup_memory_bytes;

    let arena = Inline::<65_536>::new();
    let erased = Erased::new(&arena);
    let alloc = erased.handle();

    let mut graph = ComputeGraph::new();
    let mut msl_src = String::new();
    let emitted = (|| {
        with alloc = alloc {
            let a_id = graph.input(0, Shape::d2(m, k), ScalarTy::F16, NumericPolicy::FLASH_F32);
            let b_id = graph.input(1, Shape::d2(k, n), ScalarTy::F16, NumericPolicy::FLASH_F32);
            let c_id = graph.matmul(a_id, b_id, false, NumericPolicy::FLASH_F32);
            graph.set_output(c_id);
            graph.verify().map_err(|e| format!("AGX archive bench: AIR verify failed: {e}"))?;
            let _ = optimize_graph(&mut graph);
        }
        let spec = ProblemSpec { m, n, k, elem_bytes: 4, goal: SynthGoal::MaxThroughput };
        let (_opt_sched, dispatch_sched) =
            synthesize_metal_schedules(spec, live_profile, max_threads_per_tg, max_tg_mem_bytes, None)?;
        emit_compute_msl(&graph, Some(&dispatch_sched), kernel_name, &mut msl_src)
            .map_err(|e| format!("AGX archive bench: emit_compute_msl failed: {e}"))
    })();
    graph.drop_with(alloc);
    emitted?;

    // Claim a fresh directory so parallel runs cannot delete or warm each other's archive.
    let dir = std::env::temp_dir().join(format!("blaze_agx_bench_{}", std::process::id()));
    let archive = dir.join("cache.metallib");
    let path = archive.to_str().ok_or("MTLBinaryArchive path is not UTF-8")?;
    std::fs::create_dir(&dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    let measured = (|| {
        let (_cold_kernel, cold) = metal.compile_msl_cached(&msl_src, kernel_name, path)
            .map_err(|e| format!("MTLBinaryArchive cold compile_msl_cached failed: {e}"))?;
        if cold.cache_hit {
            return Err("MTLBinaryArchive cold pass unexpectedly reported a cache hit".to_owned());
        }
        let (_warm_kernel, warm) = metal.compile_msl_cached(&msl_src, kernel_name, path)
            .map_err(|e| format!("MTLBinaryArchive warm compile_msl_cached failed: {e}"))?;
        Ok((cold, warm))
    })();
    match std::fs::remove_file(&archive) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && measured.is_err() => {}
        Err(e) => eprintln!("remove {}: {e}", archive.display()),
    }
    if let Err(e) = std::fs::remove_dir(&dir) {
        eprintln!("remove {}: {e}", dir.display());
    }
    let (cold_stats, warm_stats) = measured?;
    if !warm_stats.cache_hit {
        return Err(
            "MTLBinaryArchive warm pass unexpectedly reported cache_hit == false".to_owned()
        );
    }

    let cold_ms = f64_from_u64(cold_stats.compile_elapsed_ns) / 1e6;
    let warm_ms = f64_from_u64(warm_stats.compile_elapsed_ns) / 1e6;
    let speedup = cold_ms / warm_ms.max(1e-6);
    let archive_bytes = warm_stats.archive_bytes.max(cold_stats.archive_bytes);

    let mut out = std::io::stdout().lock();
    drop(writeln!(
        out,
        "MTLBinaryArchive: cold={cold_ms:.2} ms -> warm={warm_ms:.2} ms ({speedup:.1}x faster, AGX archive={archive_bytes} B)"
    ));
    Ok(())
}

/// Binds the MIL tensor's row stride over the ANE runtime's byte-addressed IOSurface.
struct AneTensorSurface {
    abi: AneTensorAbi,
    buffer: IoSurfaceBuf,
}

impl AneTensorSurface {
    fn new(abi: AneTensorAbi) -> Result<Self, String> {
        let total_bytes = usize::try_from(abi.total_bytes)
            .map_err(|_| "ANE IOSurface byte count exceeds the host address space")?;
        let cols = to_usize(abi.w);
        let stride_bytes = to_usize(abi.row_stride_bytes);
        if cols == 0
            || abi.elem_count == 0
            || !abi.elem_count.is_multiple_of(cols)
            || !abi.row_stride_bytes.is_multiple_of(ANE_IOSURFACE_ROW_ALIGN)
            || abi.row_stride_bytes / ANE_FP16_BYTES < abi.w
            || (abi.elem_count / cols).checked_mul(stride_bytes) != Some(total_bytes)
            || total_bytes > isize::MAX.unsigned_abs() / 2
        {
            return Err(format!("invalid ANE FP16 surface layout: {abi:?}"));
        }
        let buffer = IoSurfaceBuf::new_bytes(total_bytes).map_err(|err| err.to_string())?;
        Ok(Self { abi, buffer })
    }

    fn write_f32_as_f16(&mut self, data: &[f32]) -> Result<(), String> {
        let cols = to_usize(self.abi.w);
        let stride = to_usize(self.abi.row_stride_bytes / ANE_FP16_BYTES);
        if data.len() != self.abi.elem_count {
            return Err("ANE IOSurface input length differs from its logical tensor".into());
        }
        if stride == cols {
            return self.buffer.write_f32_as_f16(data).map_err(|err| err.to_string());
        }
        let mut padded = vec![0.0; self.buffer.elem_count()];
        for (src, dst) in data.chunks_exact(cols).zip(padded.chunks_exact_mut(stride)) {
            dst[..cols].copy_from_slice(src);
        }
        self.buffer.write_f32_as_f16(&padded).map_err(|err| err.to_string())
    }

    fn read_f16_as_f32(&self, out: &mut [f32]) -> Result<(), String> {
        let cols = to_usize(self.abi.w);
        let stride = to_usize(self.abi.row_stride_bytes / ANE_FP16_BYTES);
        if out.len() != self.abi.elem_count {
            return Err("ANE IOSurface output length differs from its logical tensor".into());
        }
        if stride == cols {
            return self.buffer.read_f16_as_f32(out).map_err(|err| err.to_string());
        }
        let mut padded = vec![0.0; self.buffer.elem_count()];
        self.buffer.read_f16_as_f32(&mut padded).map_err(|err| err.to_string())?;
        for (src, dst) in padded.chunks_exact(stride).zip(out.chunks_exact_mut(cols)) {
            dst.copy_from_slice(&src[..cols]);
        }
        Ok(())
    }
}

/// Runs Workload A (`MatMul`: `M x K` * `K x N`) across CPU, live Metal GPU, and live Apple ANE.
fn run_matmul_benchmark(
    metal: &MetalDevice,
    live_profile: &HardwareProfile,
    gpu_cost: &DeviceCostModel,
    m: u32,
    n: u32,
    k: u32,
) -> Result<BenchmarkRow, String> {
    check_matmul_size(1, m, n, k)?;
    let workload = format!("MatMul {m}x{n}x{k}");
    let kernel_name = format!("air_matmul_{m}x{n}");
    let info = metal.info();
    let max_threads_per_tg = info.max_threads_per_threadgroup;
    let max_tg_mem_bytes = info.max_threadgroup_memory_bytes;

    // 1. Build Stage A AIR graph (FP16 tensor storage + FLASH_F32 numeric contract -> dual MSL + MIL).
    let arena = Inline::<65_536>::new();
    let erased = Erased::new(&arena);
    let alloc = erased.handle();

    let mut graph = LinearGuard::new(ComputeGraph::new(), |g: ComputeGraph| g.drop_with(alloc));
    with alloc = alloc {
        let a_id = graph.input(0, Shape::d2(m, k), ScalarTy::F16, NumericPolicy::FLASH_F32);
        let b_id = graph.input(1, Shape::d2(k, n), ScalarTy::F16, NumericPolicy::FLASH_F32);
        let c_id = graph.matmul(a_id, b_id, false, NumericPolicy::FLASH_F32);
        graph.set_output(c_id);
        graph.verify().map_err(|e| format!("{workload}: AIR verify failed: {e}"))?;
        let _ = optimize_graph(&mut graph);
    }

    let flops = f64_from_u64(graph.estimated_flops());
    let cpu_cost = DeviceCostModel::APPLE_M_CPU;
    let ane_cost = NpuCostModel::APPLE_M4_ANE;
    let place_lat =
        choose_placement_3way(&graph, &cpu_cost, gpu_cost, &ane_cost, PlacementGoal::MinLatency);
    let place_eng =
        choose_placement_3way(&graph, &cpu_cost, gpu_cost, &ane_cost, PlacementGoal::MinEnergy);

    // 2. Synthesize schedule from the live-probed Metal `HardwareProfile`.
    let spec = ProblemSpec { m, n, k, elem_bytes: 4, goal: SynthGoal::MaxThroughput };
    let (opt_sched, dispatch_sched) =
        synthesize_metal_schedules(spec, live_profile, max_threads_per_tg, max_tg_mem_bytes, None)?;

    // 3. Emit MSL 2.4, CoreML MIL 1.3, and NVIDIA PTX 8.7 (Hopper + Blackwell) from the same Stage A graph.
    let mut msl_src = String::new();
    emit_compute_msl(&graph, Some(&dispatch_sched), &kernel_name, &mut msl_src)
        .map_err(|e| format!("{workload}: emit_compute_msl failed: {e}"))?;

    let mut mil_src = String::new();
    let ane_proof = check_npu_eligible(&graph, ane_cost.sram_bytes)
        .map_err(|e| format!("{workload}: ANE eligibility failed: {e}"))?;
    emit_ane_mil(&graph, &ane_proof, &mut mil_src)
        .map_err(|e| format!("{workload}: emit_ane_mil failed: {e}"))?;
    let a_abi = ane_input_abi(&graph, &ane_proof, 0)
        .map_err(|e| format!("{workload}: ANE input A ABI failed: {e}"))?;
    let b_abi = ane_input_abi(&graph, &ane_proof, 1)
        .map_err(|e| format!("{workload}: ANE input B ABI failed: {e}"))?;
    let c_abi = ane_output_abi(&graph, &ane_proof, 0)
        .map_err(|e| format!("{workload}: ANE output C ABI failed: {e}"))?;

    let mut ptx_sm90a = String::new();
    emit_compute_ptx(
        &graph,
        Some(&dispatch_sched),
        &kernel_name,
        ComputePtxOpts::HOPPER,
        &mut ptx_sm90a,
    )
    .map_err(|e| format!("{workload}: emit_compute_ptx(HOPPER) failed: {e}"))?;

    let mut ptx_sm100a = String::new();
    emit_compute_ptx(
        &graph,
        Some(&dispatch_sched),
        &kernel_name,
        ComputePtxOpts::BLACKWELL,
        &mut ptx_sm100a,
    )
    .map_err(|e| format!("{workload}: emit_compute_ptx(BLACKWELL) failed: {e}"))?;

    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(
            out,
            "[{workload}] synthesized opt=({}x{}x{}, swizzle=({},{})) dispatch=({}x{}x{}, swizzle=({},{})) | MSL={} B | MIL={} B | PTX_sm90a={} B | PTX_sm100a={} B | placement(lat={}, energy={})",
            opt_sched.tile_m,
            opt_sched.tile_n,
            opt_sched.tile_k,
            opt_sched.swizzle_bits,
            opt_sched.swizzle_shift,
            dispatch_sched.tile_m,
            dispatch_sched.tile_n,
            dispatch_sched.tile_k,
            dispatch_sched.swizzle_bits,
            dispatch_sched.swizzle_shift,
            msl_src.len(),
            mil_src.len(),
            ptx_sm90a.len(),
            ptx_sm100a.len(),
            format_placement(place_lat.chosen),
            format_placement(place_eng.chosen),
        ));
    }

    // Well-scaled deterministic inputs so dot products stay well inside FP16 dynamic range.
    let (mu, nu, ku) = (to_usize(m), to_usize(n), to_usize(k));
    let sampled_cpu = m >= 1024 || n >= 1024 || k >= 1024;
    let input_scale = if sampled_cpu { 0.025 } else { 0.05 };
    let a_data = deterministic_matrix(mu * ku, 0x1001 + u64::from(m), input_scale);
    let b_data = deterministic_matrix(ku * nu, 0x2002 + u64::from(n), input_scale);

    // 4a. CPU Oracle (full oracle + 3 timed runs for < 1024; exact 32-row sampled verification for >= 1024).
    let (cpu_out_full, cpu_out_sampled, cpu_timing) = if sampled_cpu {
        let rows: Vec<(usize, Vec<f32>)> = sampled_row_indices(mu)
            .into_iter()
            .map(|r| (r, cpu_matmul_row_f32(&a_data, &b_data, r, nu, ku)))
            .collect();
        (None, Some(rows), None)
    } else {
        let cpu_out = cpu_matmul_f32(&a_data, &b_data, mu, nu, ku);
        let mut cpu_ns_samples = [0u64; 3];
        for slot in &mut cpu_ns_samples {
            let t0 = Instant::now();
            let tmp = cpu_matmul_f32(&a_data, &b_data, mu, nu, ku);
            *slot = u64::try_from(t0.elapsed().as_nanos())
                .map_err(|_| "CPU timing exceeds u64 nanoseconds")?;
            core::hint::black_box(&tmp);
        }
        let cpu_med_ns = best_and_median_u64(&mut cpu_ns_samples)?.1;
        let cpu_ms = f64_from_u64(cpu_med_ns) / 1e6;
        let cpu_gflops = flops / f64_from_u64(cpu_med_ns);
        (Some(cpu_out), None, Some((cpu_ms, cpu_gflops)))
    };

    // 4b. Live Metal GPU execution of emitted `blaze_gpu_emit` MSL 2.4 shader (NO FALLBACK).
    let kernel = metal
        .compile_msl(&msl_src, &kernel_name)
        .map_err(|e| format!("{workload}: Metal compile_msl failed: {e}"))?;

    let mut a_buf = metal
        .new_buffer_shared(a_data.len() * core::mem::size_of::<f32>())
        .map_err(|e| format!("{workload}: Metal a_buf alloc failed: {e}"))?;
    a_buf.try_as_mut_slice::<f32>()
        .map_err(|e| format!("{workload}: map a_buf: {e}"))?
        .copy_from_slice(&a_data);

    let mut b_buf = metal
        .new_buffer_shared(b_data.len() * core::mem::size_of::<f32>())
        .map_err(|e| format!("{workload}: Metal b_buf alloc failed: {e}"))?;
    b_buf.try_as_mut_slice::<f32>()
        .map_err(|e| format!("{workload}: map b_buf: {e}"))?
        .copy_from_slice(&b_data);

    let c_buf = metal
        .new_buffer_shared(mu * nu * core::mem::size_of::<f32>())
        .map_err(|e| format!("{workload}: Metal c_buf alloc failed: {e}"))?;

    let root = AirMatMulRoot {
        in0: a_buf.gpu_address(),
        in1: b_buf.gpu_address(),
        out0: c_buf.gpu_address(),
        dim0: m,
        dim1: n,
        dim2: k,
        _pad: 0,
    };
    let root_buf = metal
        .new_buffer_from_bytes(root.as_bytes())
        .map_err(|e| format!("{workload}: Metal root upload failed: {e}"))?;

    let resident = [&a_buf, &b_buf, &c_buf];
    let (threadgroups, threads_per_tg) = msl_dispatch_grid(&graph, Some(&dispatch_sched));

    for _ in 0..WARMUP_RUNS {
        metal
            .dispatch_root(&kernel, &root_buf, &resident, threadgroups, threads_per_tg)
            .map_err(|e| format!("{workload}: Metal warmup dispatch failed: {e}"))?;
    }
    let mut gpu_ns_samples = [0u64; TIMED_RUNS];
    for (i, slot) in gpu_ns_samples.iter_mut().enumerate() {
        let timing = metal
            .dispatch_root(&kernel, &root_buf, &resident, threadgroups, threads_per_tg)
            .map_err(|e| format!("{workload}: Metal timed dispatch {i} failed: {e}"))?;
        *slot = timing.gpu_elapsed_ns;
    }
    let gpu_med_ns = best_and_median_u64(&mut gpu_ns_samples)?.1;
    let gpu_ms = f64_from_u64(gpu_med_ns) / 1e6;
    let gpu_tflops = flops / (f64_from_u64(gpu_med_ns) * 1e3);

    let gpu_out = c_buf
        .try_as_slice::<f32>()
        .map_err(|e| format!("{workload}: map c_buf: {e}"))?;
    let gpu_max_err = if let Some(expected) = cpu_out_full.as_deref() {
        max_abs_err(gpu_out, expected)?
    } else {
        let rows = cpu_out_sampled.as_deref().ok_or("missing CPU reference rows")?;
        max_abs_err_sampled_rows(gpu_out, rows, nu)?
    };
    if gpu_max_err >= 1e-3 {
        return Err(format!(
            "{workload}: Metal GPU verification FAILED (max_abs_err={gpu_max_err:.6e} >= 1e-3)"
        ));
    }

    // 4c. Live Apple ANE execution of emitted `blaze_gpu_emit` CoreML MIL 1.3 program (NO FALLBACK).
    let ane_prog = AneProgram::compile_mil(&mil_src)
        .map_err(|e| format!("{workload}: ANE compile_mil failed: {e}"))?;

    // Pack row-major [1, 1, M, K] and [1, 1, K, N] directly into fp16 IOSurfaces (zero transpose).
    let mut surf_a = AneTensorSurface::new(a_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf A alloc failed: {e}"))?;
    surf_a
        .write_f32_as_f16(&a_data)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf A write failed: {e}"))?;

    let mut surf_b = AneTensorSurface::new(b_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf B alloc failed: {e}"))?;
    surf_b
        .write_f32_as_f16(&b_data)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf B write failed: {e}"))?;

    let mut surf_c = AneTensorSurface::new(c_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf C alloc failed: {e}"))?;

    for _ in 0..WARMUP_RUNS {
        ane_prog
            .evaluate(&[&surf_a.buffer, &surf_b.buffer], &[&mut surf_c.buffer])
            .map_err(|e| format!("{workload}: ANE warmup evaluate failed: {e}"))?;
    }
    let mut ane_ns_samples = [0u64; TIMED_RUNS];
    for (i, slot) in ane_ns_samples.iter_mut().enumerate() {
        let timing = ane_prog
            .evaluate(&[&surf_a.buffer, &surf_b.buffer], &[&mut surf_c.buffer])
            .map_err(|e| format!("{workload}: ANE timed evaluate {i} failed: {e}"))?;
        *slot = timing.elapsed_ns;
    }
    let ane_med_ns = best_and_median_u64(&mut ane_ns_samples)?.1;
    let ane_ms = f64_from_u64(ane_med_ns) / 1e6;
    let ane_tflops = flops / (f64_from_u64(ane_med_ns) * 1e3);

    let mut ane_out = vec![0.0_f32; mu * nu];
    surf_c
        .read_f16_as_f32(&mut ane_out)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf C read failed: {e}"))?;
    let ane_max_err = if let Some(expected) = cpu_out_full.as_deref() {
        max_abs_err(&ane_out, expected)?
    } else {
        let rows = cpu_out_sampled.as_deref().ok_or("missing CPU reference rows")?;
        max_abs_err_sampled_rows(&ane_out, rows, nu)?
    };
    if ane_max_err >= 5e-2 {
        return Err(format!(
            "{workload}: Apple ANE verification FAILED (max_abs_err={ane_max_err:.6e} >= 5e-2)"
        ));
    }

    Ok(BenchmarkRow {
        workload,
        placement_lat: place_lat.chosen,
        placement_energy: place_eng.chosen,
        flops,
        cpu_timing,
        gpu_ms,
        gpu_tflops,
        gpu_max_err,
        ane_ms,
        ane_tflops,
        ane_max_err,
    })
}

/// Runs Workload B (`FusedFlashAttention`: unfused `QK^T -> Scale -> Softmax -> PV` fused via
/// `blaze_gpu_emit::optimize_graph`) across CPU, live Metal GPU, and live Apple ANE.
fn run_flash_attention_benchmark(
    metal: &MetalDevice,
    live_profile: &HardwareProfile,
    gpu_cost: &DeviceCostModel,
    seq_len: u32,
    head_dim: u32,
) -> Result<BenchmarkRow, String> {
    check_tensor_size(1, seq_len, head_dim)?;
    let workload = format!("FlashAttn S={seq_len} D={head_dim}");
    let kernel_name = format!("air_flash_attn_s{seq_len}_d{head_dim}");
    let scale = 1.0_f32 / to_f32(head_dim).sqrt();
    let info = metal.info();
    let max_threads_per_tg = info.max_threads_per_threadgroup;
    let max_tg_mem_bytes = info.max_threadgroup_memory_bytes;

    // 1. Build unfused `MatMul(Q, K^T) -> Scale(1/sqrt(D)) -> Softmax -> MatMul(P, V)` Stage A graph
    //    and fuse via `optimize_graph` e-graph pass!
    let arena = Inline::<65_536>::new();
    let erased = Erased::new(&arena);
    let alloc = erased.handle();

    let mut graph = LinearGuard::new(ComputeGraph::new(), |g: ComputeGraph| g.drop_with(alloc));
    let stats = with alloc = alloc {
        let qkv_shape = Shape::d2(seq_len, head_dim);
        let q_id = graph.input(0, qkv_shape, ScalarTy::F16, NumericPolicy::FLASH_F32);
        let k_id = graph.input(1, qkv_shape, ScalarTy::F16, NumericPolicy::FLASH_F32);
        let v_id = graph.input(2, qkv_shape, ScalarTy::F16, NumericPolicy::FLASH_F32);

        let qk = graph.matmul(q_id, k_id, true, NumericPolicy::FLASH_F32);
        let scaled = graph.scale(qk, scale, NumericPolicy::FLASH_F32);
        let probs = graph.softmax(scaled, 1, NumericPolicy::FLASH_F32);
        let out_id = graph.matmul(probs, v_id, false, NumericPolicy::FLASH_F32);
        graph.set_output(out_id);
        graph.verify().map_err(|e| format!("{workload}: pre-fusion AIR verify failed: {e}"))?;
        optimize_graph(&mut graph)
    };
    graph.verify().map_err(|e| format!("{workload}: post-fusion AIR verify failed: {e}"))?;
    if stats.flash_attention_fused != 1 {
        return Err(format!(
            "{workload}: expected e-graph FlashAttention fusion count == 1, got {}",
            stats.flash_attention_fused
        ));
    }
    let out_node = graph
        .outputs()
        .first()
        .and_then(|&id| graph.node(id))
        .ok_or_else(|| format!("{workload}: missing output node"))?;
    if !matches!(out_node.op, ComputeOp::FusedFlashAttention { .. }) {
        return Err(format!(
            "{workload}: expected fused output op to be FusedFlashAttention, got {:?}",
            out_node.op
        ));
    }

    let flops = f64_from_u64(graph.estimated_flops());
    let cpu_cost = DeviceCostModel::APPLE_M_CPU;
    let ane_cost = NpuCostModel::APPLE_M4_ANE;
    let place_lat =
        choose_placement_3way(&graph, &cpu_cost, gpu_cost, &ane_cost, PlacementGoal::MinLatency);
    let place_eng =
        choose_placement_3way(&graph, &cpu_cost, gpu_cost, &ane_cost, PlacementGoal::MinEnergy);

    // 2. Synthesize schedule from the live-probed Metal `HardwareProfile`.
    let spec = ProblemSpec {
        m: seq_len,
        n: seq_len,
        k: head_dim,
        elem_bytes: 4,
        goal: SynthGoal::MaxThroughput,
    };
    let (opt_sched, dispatch_sched) = synthesize_metal_schedules(
        spec,
        live_profile,
        max_threads_per_tg,
        max_tg_mem_bytes,
        Some((seq_len, head_dim)),
    )?;

    // 3. Emit MSL 2.4, CoreML MIL 1.3, and NVIDIA PTX 8.7 (Hopper + Blackwell) from the same fused Stage A graph.
    let mut msl_src = String::new();
    emit_compute_msl(&graph, Some(&dispatch_sched), &kernel_name, &mut msl_src)
        .map_err(|e| format!("{workload}: emit_compute_msl failed: {e}"))?;

    let mut mil_src = String::new();
    let ane_proof = check_npu_eligible(&graph, ane_cost.sram_bytes)
        .map_err(|e| format!("{workload}: ANE eligibility failed: {e}"))?;
    emit_ane_mil(&graph, &ane_proof, &mut mil_src)
        .map_err(|e| format!("{workload}: emit_ane_mil failed: {e}"))?;
    let q_abi = ane_input_abi(&graph, &ane_proof, 0)
        .map_err(|e| format!("{workload}: ANE input Q ABI failed: {e}"))?;
    let k_abi = ane_input_abi(&graph, &ane_proof, 1)
        .map_err(|e| format!("{workload}: ANE input K ABI failed: {e}"))?;
    let v_abi = ane_input_abi(&graph, &ane_proof, 2)
        .map_err(|e| format!("{workload}: ANE input V ABI failed: {e}"))?;
    let out_abi = ane_output_abi(&graph, &ane_proof, 0)
        .map_err(|e| format!("{workload}: ANE output ABI failed: {e}"))?;

    let mut ptx_sm90a = String::new();
    emit_compute_ptx(
        &graph,
        Some(&dispatch_sched),
        &kernel_name,
        ComputePtxOpts::HOPPER,
        &mut ptx_sm90a,
    )
    .map_err(|e| format!("{workload}: emit_compute_ptx(HOPPER) failed: {e}"))?;

    let mut ptx_sm100a = String::new();
    emit_compute_ptx(
        &graph,
        Some(&dispatch_sched),
        &kernel_name,
        ComputePtxOpts::BLACKWELL,
        &mut ptx_sm100a,
    )
    .map_err(|e| format!("{workload}: emit_compute_ptx(BLACKWELL) failed: {e}"))?;

    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(
            out,
            "[{workload}] e-graph fused (hbm_saved={} KiB) | opt=({}x{}x{}) dispatch=({}x{}x{}, swizzle=({},{})) | MSL={} B | MIL={} B | PTX_sm90a={} B | PTX_sm100a={} B | placement(lat={}, energy={})",
            stats.hbm_bytes_saved / 1024,
            opt_sched.tile_m,
            opt_sched.tile_n,
            opt_sched.tile_k,
            dispatch_sched.tile_m,
            dispatch_sched.tile_n,
            dispatch_sched.tile_k,
            dispatch_sched.swizzle_bits,
            dispatch_sched.swizzle_shift,
            msl_src.len(),
            mil_src.len(),
            ptx_sm90a.len(),
            ptx_sm100a.len(),
            format_placement(place_lat.chosen),
            format_placement(place_eng.chosen),
        ));
    }

    let (su, du) = (to_usize(seq_len), to_usize(head_dim));
    let q_data = deterministic_matrix(su * du, 0x3003 + u64::from(seq_len), 0.25);
    let k_data = deterministic_matrix(su * du, 0x4004 + u64::from(seq_len), 0.25);
    let v_data = deterministic_matrix(su * du, 0x5005 + u64::from(seq_len), 0.25);

    // 4a. CPU Oracle (full oracle + 3 timed runs for < 1024; exact 32-row sampled verification for >= 1024).
    let sampled_cpu = seq_len >= 1024;
    let (cpu_out_full, cpu_out_sampled, cpu_timing) = if sampled_cpu {
        let rows: Vec<(usize, Vec<f32>)> = sampled_row_indices(su)
            .into_iter()
            .map(|r| (r, cpu_attention_row_f32(&q_data, &k_data, &v_data, r, su, du, scale)))
            .collect();
        (None, Some(rows), None)
    } else {
        let cpu_out = cpu_attention_f32(&q_data, &k_data, &v_data, su, du, scale);
        let mut cpu_ns_samples = [0u64; 3];
        for slot in &mut cpu_ns_samples {
            let t0 = Instant::now();
            let tmp = cpu_attention_f32(&q_data, &k_data, &v_data, su, du, scale);
            *slot = u64::try_from(t0.elapsed().as_nanos())
                .map_err(|_| "CPU timing exceeds u64 nanoseconds")?;
            core::hint::black_box(&tmp);
        }
        let cpu_med_ns = best_and_median_u64(&mut cpu_ns_samples)?.1;
        let cpu_ms = f64_from_u64(cpu_med_ns) / 1e6;
        let cpu_gflops = flops / f64_from_u64(cpu_med_ns);
        (Some(cpu_out), None, Some((cpu_ms, cpu_gflops)))
    };

    // 4b. Live Metal GPU execution of emitted `blaze_gpu_emit` FusedFlashAttention MSL 2.4 shader.
    let kernel = metal
        .compile_msl(&msl_src, &kernel_name)
        .map_err(|e| format!("{workload}: Metal compile_msl failed: {e}"))?;

    let mut q_buf = metal
        .new_buffer_shared(q_data.len() * core::mem::size_of::<f32>())
        .map_err(|e| format!("{workload}: Metal q_buf alloc failed: {e}"))?;
    q_buf.try_as_mut_slice::<f32>()
        .map_err(|e| format!("{workload}: map q_buf: {e}"))?
        .copy_from_slice(&q_data);

    let mut k_buf = metal
        .new_buffer_shared(k_data.len() * core::mem::size_of::<f32>())
        .map_err(|e| format!("{workload}: Metal k_buf alloc failed: {e}"))?;
    k_buf.try_as_mut_slice::<f32>()
        .map_err(|e| format!("{workload}: map k_buf: {e}"))?
        .copy_from_slice(&k_data);

    let mut v_buf = metal
        .new_buffer_shared(v_data.len() * core::mem::size_of::<f32>())
        .map_err(|e| format!("{workload}: Metal v_buf alloc failed: {e}"))?;
    v_buf.try_as_mut_slice::<f32>()
        .map_err(|e| format!("{workload}: map v_buf: {e}"))?
        .copy_from_slice(&v_data);

    let out_buf = metal
        .new_buffer_shared(su * du * core::mem::size_of::<f32>())
        .map_err(|e| format!("{workload}: Metal out_buf alloc failed: {e}"))?;

    let root = AirFlashAttnRoot {
        in0: q_buf.gpu_address(),
        in1: k_buf.gpu_address(),
        in2: v_buf.gpu_address(),
        out0: out_buf.gpu_address(),
        dim0: seq_len,
        dim1: head_dim,
        dim2: 0,
        _pad: 0,
    };
    let root_buf = metal
        .new_buffer_from_bytes(root.as_bytes())
        .map_err(|e| format!("{workload}: Metal root upload failed: {e}"))?;

    let resident = [&q_buf, &k_buf, &v_buf, &out_buf];
    let (threadgroups, threads_per_tg) = msl_dispatch_grid(&graph, Some(&dispatch_sched));

    for _ in 0..WARMUP_RUNS {
        metal
            .dispatch_root(&kernel, &root_buf, &resident, threadgroups, threads_per_tg)
            .map_err(|e| format!("{workload}: Metal warmup dispatch failed: {e}"))?;
    }
    let mut gpu_ns_samples = [0u64; TIMED_RUNS];
    for (i, slot) in gpu_ns_samples.iter_mut().enumerate() {
        let timing = metal
            .dispatch_root(&kernel, &root_buf, &resident, threadgroups, threads_per_tg)
            .map_err(|e| format!("{workload}: Metal timed dispatch {i} failed: {e}"))?;
        *slot = timing.gpu_elapsed_ns;
    }
    let gpu_med_ns = best_and_median_u64(&mut gpu_ns_samples)?.1;
    let gpu_ms = f64_from_u64(gpu_med_ns) / 1e6;
    let gpu_tflops = flops / (f64_from_u64(gpu_med_ns) * 1e3);

    let gpu_out = out_buf
        .try_as_slice::<f32>()
        .map_err(|e| format!("{workload}: map out_buf: {e}"))?;
    let gpu_max_err = if let Some(expected) = cpu_out_full.as_deref() {
        max_abs_err(gpu_out, expected)?
    } else {
        let rows = cpu_out_sampled.as_deref().ok_or("missing CPU reference rows")?;
        max_abs_err_sampled_rows(gpu_out, rows, du)?
    };
    if gpu_max_err >= 1e-3 {
        return Err(format!(
            "{workload}: Metal GPU verification FAILED (max_abs_err={gpu_max_err:.6e} >= 1e-3)"
        ));
    }

    // 4c. Live Apple ANE execution of emitted `blaze_gpu_emit` CoreML MIL 1.3 `scaled_dot_product_attention`.
    let ane_prog = AneProgram::compile_mil(&mil_src)
        .map_err(|e| format!("{workload}: ANE compile_mil failed: {e}"))?;

    // Pack row-major [1, 1, S, D] directly into fp16 IOSurfaces (zero transpose).
    let mut surf_q = AneTensorSurface::new(q_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf Q alloc failed: {e}"))?;
    surf_q
        .write_f32_as_f16(&q_data)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf Q write failed: {e}"))?;

    let mut surf_k = AneTensorSurface::new(k_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf K alloc failed: {e}"))?;
    surf_k
        .write_f32_as_f16(&k_data)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf K write failed: {e}"))?;

    let mut surf_v = AneTensorSurface::new(v_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf V alloc failed: {e}"))?;
    surf_v
        .write_f32_as_f16(&v_data)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf V write failed: {e}"))?;

    let mut surf_out = AneTensorSurface::new(out_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf Out alloc failed: {e}"))?;

    for _ in 0..WARMUP_RUNS {
        ane_prog
            .evaluate(&[&surf_q.buffer, &surf_k.buffer, &surf_v.buffer], &[&mut surf_out.buffer])
            .map_err(|e| format!("{workload}: ANE warmup evaluate failed: {e}"))?;
    }
    let mut ane_ns_samples = [0u64; TIMED_RUNS];
    for (i, slot) in ane_ns_samples.iter_mut().enumerate() {
        let timing = ane_prog
            .evaluate(&[&surf_q.buffer, &surf_k.buffer, &surf_v.buffer], &[&mut surf_out.buffer])
            .map_err(|e| format!("{workload}: ANE timed evaluate {i} failed: {e}"))?;
        *slot = timing.elapsed_ns;
    }
    let ane_med_ns = best_and_median_u64(&mut ane_ns_samples)?.1;
    let ane_ms = f64_from_u64(ane_med_ns) / 1e6;
    let ane_tflops = flops / (f64_from_u64(ane_med_ns) * 1e3);

    let mut ane_out = vec![0.0_f32; su * du];
    surf_out
        .read_f16_as_f32(&mut ane_out)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf Out read failed: {e}"))?;
    let ane_max_err = if let Some(expected) = cpu_out_full.as_deref() {
        max_abs_err(&ane_out, expected)?
    } else {
        let rows = cpu_out_sampled.as_deref().ok_or("missing CPU reference rows")?;
        max_abs_err_sampled_rows(&ane_out, rows, du)?
    };
    if ane_max_err >= 2e-2 {
        return Err(format!(
            "{workload}: Apple ANE verification FAILED (max_abs_err={ane_max_err:.6e} >= 2e-2)"
        ));
    }

    Ok(BenchmarkRow {
        workload,
        placement_lat: place_lat.chosen,
        placement_energy: place_eng.chosen,
        flops,
        cpu_timing,
        gpu_ms,
        gpu_tflops,
        gpu_max_err,
        ane_ms,
        ane_tflops,
        ane_max_err,
    })
}

/// Decodes an OCP/Metal FP8 E4M3 byte (`metal_fp8_e4m3_format`) to exact `f32`.
#[inline]
fn fp8_e4m3_to_f32(bits: u8) -> f32 {
    let sign = if (bits & 0x80) != 0 { -1.0_f32 } else { 1.0_f32 };
    let exp = i32::from((bits >> 3) & 0x0F);
    let mant = f32::from(bits & 0x07);
    if exp == 0 {
        sign * (mant * 0.125_f32) * 2.0_f32.powi(-6)
    } else {
        sign * (1.0_f32 + mant * 0.125_f32) * 2.0_f32.powi(exp - 7)
    }
}

/// Deterministic SplitMix64 FP8 E4M3 (`metal_fp8_e4m3_format`) bytes in `[-0.1171875, +0.1171875]`.
fn deterministic_matrix_fp8_e4m3(len: usize, mut seed: u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        let [hi, mid, ..] = z.to_be_bytes();
        let sign = hi & 0x80;
        // exp in {1, 2, 3} => 2^-6 .. 2^-4 (~0.0156 .. 0.1172), overflow-free over K=4096.
        let [residue, ..] = ((z >> 40) % 3).to_le_bytes();
        let exp = (1 + residue) << 3;
        let mant = mid & 7;
        out.push(sign | exp | mant);
    }
    out
}

#[derive(Clone, Copy)]
enum MatMulBenchKind {
    Fp32Strict,
    Fp32Relaxed,
    Fp16,
    Bf16ToFp32,
    Fp8E4M3,
    Int8ToInt32,
}

#[derive(Clone, Copy)]
enum FlashAttnBenchKind {
    Fp32Strict,
    Fp32Relaxed,
    Fp16,
}

/// Runs one Section-2 Metal 4.1 Neural Accelerator `MatMul` workload directly from
/// `blaze_gpu_emit::emit_compute_msl_for_target(..., MslTarget::Msl41NeuralAccelerator, mode, ...)`,
/// compiled with `MetalLanguageVersion::V4_1`, dispatched through Aaltonen's single-root-pointer
/// `[[buffer(0)]]`, and numerically verified on 16 sampled rows against an exact CPU oracle.
fn run_msl41_matmul_benchmark(
    metal: &MetalDevice,
    probe: &LiveMetalProbeReport,
    dims: (u32, u32, u32),
    kind: MatMulBenchKind,
    workload: &str,
    kernel_name: &str,
) -> Result<TheoreticalFloorRow, String> {
    let (m, n, k) = dims;
    check_matmul_size(1, m, n, k)?;
    // Each generated INT8 product has magnitude at most 3 * 3.
    if matches!(kind, MatMulBenchKind::Int8ToInt32) && i64::from(k) * 9 > i64::from(i32::MAX) {
        return Err(format!("{workload}: INT8 dot product could overflow i32"));
    }
    let (mode, scalar_ty, policy, elem_bytes, is_int_ops, floor, floor_label) = match kind {
        MatMulBenchKind::Fp32Strict => (
            Msl41ElemMode::Fp32Strict,
            ScalarTy::F32,
            NumericPolicy::STRICT,
            4u8,
            false,
            probe.peak_matrix_tflops,
            "Matrix_8x8",
        ),
        MatMulBenchKind::Fp32Relaxed => (
            Msl41ElemMode::Fp32Relaxed,
            ScalarTy::F32,
            NumericPolicy::FLASH_F32,
            4u8,
            false,
            probe.peak_na_fp32_relaxed_tflops,
            "NA_FP32_RLX",
        ),
        MatMulBenchKind::Fp16 => (
            Msl41ElemMode::Fp16,
            ScalarTy::F16,
            NumericPolicy::FLASH_F32,
            2u8,
            false,
            probe.peak_na_fp16_tflops,
            "NA_FP16",
        ),
        MatMulBenchKind::Bf16ToFp32 => (
            Msl41ElemMode::Bf16ToFp32,
            ScalarTy::Bf16,
            NumericPolicy::FLASH_F32,
            2u8,
            false,
            probe.peak_na_fp16_tflops,
            "NA_FP16",
        ),
        MatMulBenchKind::Fp8E4M3 => (
            Msl41ElemMode::Fp8E4M3,
            ScalarTy::Fp8,
            NumericPolicy::FLASH_F32,
            1u8,
            false,
            probe.peak_na_fp16_tflops,
            "NA_FP16",
        ),
        MatMulBenchKind::Int8ToInt32 => (
            Msl41ElemMode::Int8ToInt32,
            ScalarTy::I32,
            NumericPolicy::STRICT,
            1u8,
            true,
            probe.peak_na_int8_tops,
            "NA_INT8",
        ),
    };

    let arena = Inline::<65_536>::new();
    let erased = Erased::new(&arena);
    let alloc = erased.handle();

    let mut graph = ComputeGraph::new();
    let mut msl_src = String::new();
    let emitted = (|| -> Result<_, String> {
        with alloc = alloc {
            let a_id = graph.input(0, Shape::d2(m, k), scalar_ty, policy);
            let b_id = graph.input(1, Shape::d2(k, n), scalar_ty, policy);
            let c_id = graph.matmul(a_id, b_id, false, policy);
            graph.set_output(c_id);
            graph.verify().map_err(|e| format!("{workload}: AIR verify failed: {e}"))?;
            let _ = optimize_graph(&mut graph);
        }
        let spec = ProblemSpec { m, n, k, elem_bytes, goal: SynthGoal::MaxThroughput };
        let sched = synthesize_schedule(spec, &probe.profile)
            .map_err(|e| format!("{workload}: synthesize_schedule failed: {e}"))?;
        let target = MslTarget::Msl41NeuralAccelerator;
        emit_compute_msl_for_target(&graph, Some(&sched), kernel_name, target, mode, &mut msl_src)
            .map_err(|e| format!("{workload}: emit_compute_msl_for_target failed: {e}"))?;
        let grid = msl_dispatch_grid_for_target(&graph, Some(&sched), target, mode, 1);
        Ok((sched, grid))
    })();
    graph.drop_with(alloc);
    let (sched, (threadgroups, threads_per_tg)) = emitted?;

    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(
            out,
            "[{workload}] tile=({}x{}x{}), l2_swizzle_m={}, neural_accel={} | MSL4.1={} B | grid={threadgroups:?} tpg={threads_per_tg:?}",
            sched.tile_m,
            sched.tile_n,
            sched.tile_k,
            sched.l2_swizzle_group_m,
            sched.use_neural_accelerator,
            msl_src.len(),
        ));
    }

    let kernel = metal
        .compile_msl_with_version(&msl_src, kernel_name, MetalLanguageVersion::V4_1)
        .map_err(|e| format!("{workload}: Metal compile_msl_with_version(V4_1) failed: {e}"))?;

    let (mu, nu, ku) = (to_usize(m), to_usize(n), to_usize(k));
    let sample_rows = sampled_row_indices_count(mu, FLOOR_SAMPLED_VERIFY_ROWS);
    let ops = 2.0 * f64::from(m) * f64::from(n) * f64::from(k);

    let (a_buf, b_buf, c_buf, expected_f32, expected_i32) = match kind {
        MatMulBenchKind::Fp32Strict | MatMulBenchKind::Fp32Relaxed => {
            let a_data = deterministic_matrix(mu * ku, 0xA101 + u64::from(m), 0.02);
            let b_data = deterministic_matrix(ku * nu, 0xB202 + u64::from(n), 0.02);
            let expected: Vec<(usize, Vec<f32>)> = sample_rows
                .iter()
                .map(|&r| (r, cpu_matmul_row_f32(&a_data, &b_data, r, nu, ku)))
                .collect();

            let mut a_buf = metal
                .new_buffer_shared(mu * ku * core::mem::size_of::<f32>())
                .map_err(|e| format!("{workload}: Metal a_buf alloc failed: {e}"))?;
            a_buf.try_as_mut_slice::<f32>()
                .map_err(|e| format!("{workload}: map a_buf: {e}"))?
                .copy_from_slice(&a_data);

            let mut b_buf = metal
                .new_buffer_shared(ku * nu * core::mem::size_of::<f32>())
                .map_err(|e| format!("{workload}: Metal b_buf alloc failed: {e}"))?;
            b_buf.try_as_mut_slice::<f32>()
                .map_err(|e| format!("{workload}: map b_buf: {e}"))?
                .copy_from_slice(&b_data);

            let c_buf = metal
                .new_buffer_shared(mu * nu * core::mem::size_of::<f32>())
                .map_err(|e| format!("{workload}: Metal c_buf alloc failed: {e}"))?;

            (a_buf, b_buf, c_buf, Some(expected), None)
        }
        MatMulBenchKind::Fp16 => {
            let a_data = deterministic_matrix(mu * ku, 0xC303 + u64::from(m), 0.02);
            let b_data = deterministic_matrix(ku * nu, 0xD404 + u64::from(n), 0.02);
            let expected: Vec<(usize, Vec<f32>)> = sample_rows
                .iter()
                .map(|&r| (r, cpu_matmul_row_f32(&a_data, &b_data, r, nu, ku)))
                .collect();

            let mut a_buf = metal
                .new_buffer_shared(mu * ku * core::mem::size_of::<u16>())
                .map_err(|e| format!("{workload}: Metal a_buf(f16) alloc failed: {e}"))?;
            let mapped = a_buf.try_as_mut_slice::<u16>()
                .map_err(|e| format!("{workload}: map a_buf: {e}"))?;
            for (dst, &src) in mapped.iter_mut().zip(a_data.iter()) {
                *dst = f32_to_f16(src);
            }

            let mut b_buf = metal
                .new_buffer_shared(ku * nu * core::mem::size_of::<u16>())
                .map_err(|e| format!("{workload}: Metal b_buf(f16) alloc failed: {e}"))?;
            let mapped = b_buf.try_as_mut_slice::<u16>()
                .map_err(|e| format!("{workload}: map b_buf: {e}"))?;
            for (dst, &src) in mapped.iter_mut().zip(b_data.iter()) {
                *dst = f32_to_f16(src);
            }

            let c_buf = metal
                .new_buffer_shared(mu * nu * core::mem::size_of::<u16>())
                .map_err(|e| format!("{workload}: Metal c_buf(f16) alloc failed: {e}"))?;

            (a_buf, b_buf, c_buf, Some(expected), None)
        }
        MatMulBenchKind::Bf16ToFp32 => {
            let a_data = deterministic_matrix(mu * ku, 0xE505 + u64::from(m), 0.02);
            let b_data = deterministic_matrix(ku * nu, 0xF606 + u64::from(n), 0.02);
            let expected: Vec<(usize, Vec<f32>)> = sample_rows
                .iter()
                .map(|&r| (r, cpu_matmul_row_f32(&a_data, &b_data, r, nu, ku)))
                .collect();

            let mut a_buf = metal
                .new_buffer_shared(mu * ku * core::mem::size_of::<u16>())
                .map_err(|e| format!("{workload}: Metal a_buf(bf16) alloc failed: {e}"))?;
            let mapped = a_buf.try_as_mut_slice::<u16>()
                .map_err(|e| format!("{workload}: map a_buf: {e}"))?;
            for (dst, &src) in mapped.iter_mut().zip(a_data.iter()) {
                *dst = f32_to_bf16_bits(src);
            }

            let mut b_buf = metal
                .new_buffer_shared(ku * nu * core::mem::size_of::<u16>())
                .map_err(|e| format!("{workload}: Metal b_buf(bf16) alloc failed: {e}"))?;
            let mapped = b_buf.try_as_mut_slice::<u16>()
                .map_err(|e| format!("{workload}: map b_buf: {e}"))?;
            for (dst, &src) in mapped.iter_mut().zip(b_data.iter()) {
                *dst = f32_to_bf16_bits(src);
            }

            let c_buf = metal
                .new_buffer_shared(mu * nu * core::mem::size_of::<f32>())
                .map_err(|e| format!("{workload}: Metal c_buf(f32) alloc failed: {e}"))?;

            (a_buf, b_buf, c_buf, Some(expected), None)
        }
        MatMulBenchKind::Fp8E4M3 => {
            let a_bits = deterministic_matrix_fp8_e4m3(mu * ku, 0x5505 + u64::from(m));
            let b_bits = deterministic_matrix_fp8_e4m3(ku * nu, 0x6606 + u64::from(n));
            let a_q: Vec<f32> = a_bits.iter().map(|&b| fp8_e4m3_to_f32(b)).collect();
            let b_q: Vec<f32> = b_bits.iter().map(|&b| fp8_e4m3_to_f32(b)).collect();
            let expected: Vec<(usize, Vec<f32>)> = sample_rows
                .iter()
                .map(|&r| (r, cpu_matmul_row_f32(&a_q, &b_q, r, nu, ku)))
                .collect();

            let mut a_buf = metal
                .new_buffer_shared(mu * ku)
                .map_err(|e| format!("{workload}: Metal a_buf(fp8) alloc failed: {e}"))?;
            a_buf.try_as_mut_slice::<u8>()
                .map_err(|e| format!("{workload}: map a_buf: {e}"))?
                .copy_from_slice(&a_bits);

            let mut b_buf = metal
                .new_buffer_shared(ku * nu)
                .map_err(|e| format!("{workload}: Metal b_buf(fp8) alloc failed: {e}"))?;
            b_buf.try_as_mut_slice::<u8>()
                .map_err(|e| format!("{workload}: map b_buf: {e}"))?
                .copy_from_slice(&b_bits);

            let c_buf = metal
                .new_buffer_shared(mu * nu * core::mem::size_of::<u16>())
                .map_err(|e| format!("{workload}: Metal c_buf(f16) alloc failed: {e}"))?;

            (a_buf, b_buf, c_buf, Some(expected), None)
        }
        MatMulBenchKind::Int8ToInt32 => {
            let a_data = deterministic_matrix_i8(mu * ku, 0x7707 + u64::from(m));
            let b_data = deterministic_matrix_i8(ku * nu, 0x8808 + u64::from(n));
            let expected: Vec<(usize, Vec<i32>)> = sample_rows
                .iter()
                .map(|&r| (r, cpu_matmul_row_i8_to_i32(&a_data, &b_data, r, nu, ku)))
                .collect();

            let mut a_buf = metal
                .new_buffer_shared(mu * ku * core::mem::size_of::<i8>())
                .map_err(|e| format!("{workload}: Metal a_buf(i8) alloc failed: {e}"))?;
            a_buf.try_as_mut_slice::<i8>()
                .map_err(|e| format!("{workload}: map a_buf: {e}"))?
                .copy_from_slice(&a_data);

            let mut b_buf = metal
                .new_buffer_shared(ku * nu * core::mem::size_of::<i8>())
                .map_err(|e| format!("{workload}: Metal b_buf(i8) alloc failed: {e}"))?;
            b_buf.try_as_mut_slice::<i8>()
                .map_err(|e| format!("{workload}: map b_buf: {e}"))?
                .copy_from_slice(&b_data);

            let c_buf = metal
                .new_buffer_shared(mu * nu * core::mem::size_of::<i32>())
                .map_err(|e| format!("{workload}: Metal c_buf(i32) alloc failed: {e}"))?;

            (a_buf, b_buf, c_buf, None, Some(expected))
        }
    };

    let root = AirMatMulRoot {
        in0: a_buf.gpu_address(),
        in1: b_buf.gpu_address(),
        out0: c_buf.gpu_address(),
        dim0: m,
        dim1: n,
        dim2: k,
        _pad: 0,
    };
    let root_buf = metal
        .new_buffer_from_bytes(root.as_bytes())
        .map_err(|e| format!("{workload}: Metal root upload failed: {e}"))?;

    let resident = [&a_buf, &b_buf, &c_buf];
    for _ in 0..WARMUP_RUNS {
        metal
            .dispatch_root(&kernel, &root_buf, &resident, threadgroups, threads_per_tg)
            .map_err(|e| format!("{workload}: Metal warmup dispatch failed: {e}"))?;
    }
    let mut gpu_ns_samples = [0u64; TIMED_RUNS];
    for (i, slot) in gpu_ns_samples.iter_mut().enumerate() {
        let timing = metal
            .dispatch_root(&kernel, &root_buf, &resident, threadgroups, threads_per_tg)
            .map_err(|e| format!("{workload}: Metal timed dispatch {i} failed: {e}"))?;
        *slot = timing.gpu_elapsed_ns;
    }

    let (best_ns, med_ns) = best_and_median_u64(&mut gpu_ns_samples)?;
    let best_ms = f64_from_u64(best_ns) / 1e6;
    let best_tops = ops / (f64_from_u64(best_ns) * 1e3);
    let med_ms = f64_from_u64(med_ns) / 1e6;
    let med_tops = ops / (f64_from_u64(med_ns) * 1e3);
    let floor_pct = pct_of_floor(best_tops, floor);

    let max_err_str = match kind {
        MatMulBenchKind::Fp32Strict => {
            let err = max_abs_err_sampled_rows(
                c_buf.try_as_slice::<f32>().map_err(|e| format!("{workload}: map c_buf: {e}"))?,
                expected_f32.as_deref().ok_or("missing CPU reference rows")?,
                nu,
            )?;
            if err >= 1e-3 {
                return Err(format!(
                    "{workload}: Metal 4.1 verification FAILED (max_abs_err={err:.6e} >= 1e-3)"
                ));
            }
            format!("{err:.2e}")
        }
        MatMulBenchKind::Fp32Relaxed => {
            let err = max_abs_err_sampled_rows(
                c_buf.try_as_slice::<f32>().map_err(|e| format!("{workload}: map c_buf: {e}"))?,
                expected_f32.as_deref().ok_or("missing CPU reference rows")?,
                nu,
            )?;
            if err >= 5e-2 {
                return Err(format!(
                    "{workload}: Metal 4.1 verification FAILED (max_abs_err={err:.6e} >= 5e-2)"
                ));
            }
            format!("{err:.2e}")
        }
        MatMulBenchKind::Fp16 | MatMulBenchKind::Fp8E4M3 => {
            let err = max_abs_err_f16_sampled_rows(
                c_buf.try_as_slice::<u16>().map_err(|e| format!("{workload}: map c_buf: {e}"))?,
                expected_f32.as_deref().ok_or("missing CPU reference rows")?,
                nu,
            )?;
            if err >= 1e-1 {
                return Err(format!(
                    "{workload}: Metal 4.1 FP16/FP8 verification FAILED (max_abs_err={err:.6e} >= 1e-1)"
                ));
            }
            format!("{err:.2e}")
        }
        MatMulBenchKind::Bf16ToFp32 => {
            let err = max_abs_err_sampled_rows(
                c_buf.try_as_slice::<f32>().map_err(|e| format!("{workload}: map c_buf: {e}"))?,
                expected_f32.as_deref().ok_or("missing CPU reference rows")?,
                nu,
            )?;
            if err >= 1e-1 {
                return Err(format!(
                    "{workload}: Metal 4.1 BF16->FP32 verification FAILED (max_abs_err={err:.6e} >= 1e-1)"
                ));
            }
            format!("{err:.2e}")
        }
        MatMulBenchKind::Int8ToInt32 => {
            let err = max_abs_err_i32_sampled_rows(
                c_buf.try_as_slice::<i32>().map_err(|e| format!("{workload}: map c_buf: {e}"))?,
                expected_i32.as_deref().ok_or("missing CPU reference rows")?,
                nu,
            )?;
            if err != 0 {
                return Err(format!(
                    "{workload}: Metal 4.1 INT8->INT32 exact verification FAILED (max_abs_err={err} != 0)"
                ));
            }
            "0 (exact)".to_owned()
        }
    };

    Ok(TheoreticalFloorRow {
        workload: workload.to_owned(),
        ops,
        is_int_ops,
        best_ms,
        best_tops,
        med_ms,
        med_tops,
        floor_pct,
        floor_label,
        max_err_str,
    })
}

/// Runs one Section-2 Metal 4.1 `cooperative_tensor` FlashAttention-3 workload built from an
/// unfused `QK^T -> Scale -> Softmax -> PV` Stage A graph fused by `optimize_graph`, compiled with
/// `MetalLanguageVersion::V4_1`, and verified on 8 sampled rows of head 0 & head `batch - 1`.
fn run_msl41_flash_attn_benchmark(
    metal: &MetalDevice,
    probe: &LiveMetalProbeReport,
    dims: (u16, u32, u32),
    kind: FlashAttnBenchKind,
    workload: &str,
    kernel_name: &str,
) -> Result<TheoreticalFloorRow, String> {
    let (batch, seq_len, head_dim) = dims;
    check_tensor_size(u32::from(batch), seq_len, head_dim)?;
    let (mode, scalar_ty, elem_bytes, input_scale, tol, floor, floor_label) = match kind {
        FlashAttnBenchKind::Fp32Strict => (
            Msl41ElemMode::Fp32Strict,
            ScalarTy::F32,
            4u8,
            0.25_f32,
            2e-3_f32,
            flash_attn_physical_floor_tflops(
                probe.peak_matrix_tflops,
                probe.peak_sfu_gexp2_per_sec,
                u64::from(batch),
                u64::from(seq_len),
                u64::from(head_dim),
            ),
            "FP32+SFU floor",
        ),
        FlashAttnBenchKind::Fp32Relaxed => (
            Msl41ElemMode::Fp32Relaxed,
            ScalarTy::F32,
            4u8,
            0.2_f32,
            5e-2_f32,
            flash_attn_physical_floor_tflops(
                probe.peak_na_fp32_relaxed_tflops,
                probe.peak_sfu_gexp2_per_sec,
                u64::from(batch),
                u64::from(seq_len),
                u64::from(head_dim),
            ),
            "FP32rlx+SFU floor",
        ),
        FlashAttnBenchKind::Fp16 => (
            Msl41ElemMode::Fp16,
            ScalarTy::F16,
            2u8,
            0.2_f32,
            3e-2_f32,
            flash_attn_physical_floor_tflops(
                probe.peak_na_fp16_tflops,
                probe.peak_sfu_gexp2_per_sec,
                u64::from(batch),
                u64::from(seq_len),
                u64::from(head_dim),
            ),
            "FP16+SFU floor",
        ),
    };

    let scale = 1.0_f32 / to_f32(head_dim).sqrt();

    let arena = Inline::<65_536>::new();
    let erased = Erased::new(&arena);
    let alloc = erased.handle();

    let mut graph = LinearGuard::new(ComputeGraph::new(), |g: ComputeGraph| g.drop_with(alloc));
    let stats = with alloc = alloc {
        let qkv_shape = Shape::d2(seq_len, head_dim);
        let q_id = graph.input(0, qkv_shape, scalar_ty, NumericPolicy::FLASH_F32);
        let k_id = graph.input(1, qkv_shape, scalar_ty, NumericPolicy::FLASH_F32);
        let v_id = graph.input(2, qkv_shape, scalar_ty, NumericPolicy::FLASH_F32);

        let qk = graph.matmul(q_id, k_id, true, NumericPolicy::FLASH_F32);
        let scaled = graph.scale(qk, scale, NumericPolicy::FLASH_F32);
        let probs = graph.softmax(scaled, 1, NumericPolicy::FLASH_F32);
        let out_id = graph.matmul(probs, v_id, false, NumericPolicy::FLASH_F32);
        graph.set_output(out_id);
        graph.verify().map_err(|e| format!("{workload}: pre-fusion AIR verify failed: {e}"))?;
        optimize_graph(&mut graph)
    };
    graph.verify().map_err(|e| format!("{workload}: post-fusion AIR verify failed: {e}"))?;
    if stats.flash_attention_fused != 1 {
        return Err(format!(
            "{workload}: expected e-graph FlashAttention fusion count == 1, got {}",
            stats.flash_attention_fused
        ));
    }
    let out_node = graph
        .outputs()
        .first()
        .and_then(|&id| graph.node(id))
        .ok_or_else(|| format!("{workload}: missing output node"))?;
    if !matches!(out_node.op, ComputeOp::FusedFlashAttention { .. }) {
        return Err(format!(
            "{workload}: expected fused output op to be FusedFlashAttention, got {:?}",
            out_node.op
        ));
    }

    let spec = ProblemSpec {
        m: seq_len,
        n: seq_len,
        k: head_dim,
        elem_bytes,
        goal: SynthGoal::MaxThroughput,
    };
    let sched = synthesize_schedule(spec, &probe.profile)
        .map_err(|e| format!("{workload}: synthesize_schedule failed: {e}"))?;

    let mut msl_src = String::new();
    emit_compute_msl_for_target(
        &graph,
        Some(&sched),
        kernel_name,
        MslTarget::Msl41NeuralAccelerator,
        mode,
        &mut msl_src,
    )
    .map_err(|e| format!("{workload}: emit_compute_msl_for_target failed: {e}"))?;

    let (threadgroups, threads_per_tg) = msl_dispatch_grid_for_target(
        &graph,
        Some(&sched),
        MslTarget::Msl41NeuralAccelerator,
        mode,
        batch.into(),
    );

    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(
            out,
            "[{workload}] e-graph fused (hbm_saved={} KiB/head) | tile=({}x{}x{}), l2_swizzle_m={}, neural_accel={} | MSL4.1={} B | grid={threadgroups:?} tpg={threads_per_tg:?}",
            stats.hbm_bytes_saved / 1024,
            sched.tile_m,
            sched.tile_n,
            sched.tile_k,
            sched.l2_swizzle_group_m,
            sched.use_neural_accelerator,
            msl_src.len(),
        ));
    }

    let kernel = metal
        .compile_msl_with_version(&msl_src, kernel_name, MetalLanguageVersion::V4_1)
        .map_err(|e| format!("{workload}: Metal compile_msl_with_version(V4_1) failed: {e}"))?;

    let (bu, su, du) = (usize::from(batch), to_usize(seq_len), to_usize(head_dim));
    let head_elems = su * du;
    let total_elems = bu * head_elems;

    let q_data = deterministic_matrix(total_elems, 0x3103 + u64::from(head_dim), input_scale);
    let k_data = deterministic_matrix(total_elems, 0x4204 + u64::from(head_dim), input_scale);
    let v_data = deterministic_matrix(total_elems, 0x5305 + u64::from(head_dim), input_scale);

    // Exact FP32 CPU attention oracle on 8 sampled rows of head 0 and head `batch - 1` (head 15).
    let sample_rows = sampled_row_indices_count(su, FLOOR_FA_SAMPLED_ROWS_PER_HEAD);
    let verified_heads = [0usize, bu.saturating_sub(1)];
    let mut expected_rows: Vec<(usize, Vec<f32>)> =
        Vec::with_capacity(verified_heads.len() * sample_rows.len());
    for &h in &verified_heads {
        let base = h * head_elems;
        let q_h = &q_data[base..base + head_elems];
        let k_h = &k_data[base..base + head_elems];
        let v_h = &v_data[base..base + head_elems];
        for &r in &sample_rows {
            let global_row = h * su + r;
            expected_rows
                .push((global_row, cpu_attention_row_f32(q_h, k_h, v_h, r, su, du, scale)));
        }
    }

    let (q_buf, k_buf, v_buf, out_buf) = match kind {
        FlashAttnBenchKind::Fp32Strict | FlashAttnBenchKind::Fp32Relaxed => {
            let mut q_buf = metal
                .new_buffer_shared(total_elems * core::mem::size_of::<f32>())
                .map_err(|e| format!("{workload}: Metal q_buf alloc failed: {e}"))?;
            q_buf.try_as_mut_slice::<f32>()
                .map_err(|e| format!("{workload}: map q_buf: {e}"))?
                .copy_from_slice(&q_data);

            let mut k_buf = metal
                .new_buffer_shared(total_elems * core::mem::size_of::<f32>())
                .map_err(|e| format!("{workload}: Metal k_buf alloc failed: {e}"))?;
            k_buf.try_as_mut_slice::<f32>()
                .map_err(|e| format!("{workload}: map k_buf: {e}"))?
                .copy_from_slice(&k_data);

            let mut v_buf = metal
                .new_buffer_shared(total_elems * core::mem::size_of::<f32>())
                .map_err(|e| format!("{workload}: Metal v_buf alloc failed: {e}"))?;
            v_buf.try_as_mut_slice::<f32>()
                .map_err(|e| format!("{workload}: map v_buf: {e}"))?
                .copy_from_slice(&v_data);

            let out_buf = metal
                .new_buffer_shared(total_elems * core::mem::size_of::<f32>())
                .map_err(|e| format!("{workload}: Metal out_buf alloc failed: {e}"))?;

            (q_buf, k_buf, v_buf, out_buf)
        }
        FlashAttnBenchKind::Fp16 => {
            let mut q_buf = metal
                .new_buffer_shared(total_elems * core::mem::size_of::<u16>())
                .map_err(|e| format!("{workload}: Metal q_buf(f16) alloc failed: {e}"))?;
            let mapped = q_buf.try_as_mut_slice::<u16>()
                .map_err(|e| format!("{workload}: map q_buf: {e}"))?;
            for (dst, &src) in mapped.iter_mut().zip(q_data.iter()) {
                *dst = f32_to_f16(src);
            }

            let mut k_buf = metal
                .new_buffer_shared(total_elems * core::mem::size_of::<u16>())
                .map_err(|e| format!("{workload}: Metal k_buf(f16) alloc failed: {e}"))?;
            let mapped = k_buf.try_as_mut_slice::<u16>()
                .map_err(|e| format!("{workload}: map k_buf: {e}"))?;
            for (dst, &src) in mapped.iter_mut().zip(k_data.iter()) {
                *dst = f32_to_f16(src);
            }

            let mut v_buf = metal
                .new_buffer_shared(total_elems * core::mem::size_of::<u16>())
                .map_err(|e| format!("{workload}: Metal v_buf(f16) alloc failed: {e}"))?;
            let mapped = v_buf.try_as_mut_slice::<u16>()
                .map_err(|e| format!("{workload}: map v_buf: {e}"))?;
            for (dst, &src) in mapped.iter_mut().zip(v_data.iter()) {
                *dst = f32_to_f16(src);
            }

            let out_buf = metal
                .new_buffer_shared(total_elems * core::mem::size_of::<u16>())
                .map_err(|e| format!("{workload}: Metal out_buf(f16) alloc failed: {e}"))?;

            (q_buf, k_buf, v_buf, out_buf)
        }
    };

    let root = AirFlashAttnRoot {
        in0: q_buf.gpu_address(),
        in1: k_buf.gpu_address(),
        in2: v_buf.gpu_address(),
        out0: out_buf.gpu_address(),
        dim0: seq_len,
        dim1: head_dim,
        dim2: u32::from(batch),
        _pad: 0,
    };
    let root_buf = metal
        .new_buffer_from_bytes(root.as_bytes())
        .map_err(|e| format!("{workload}: Metal root upload failed: {e}"))?;

    let resident = [&q_buf, &k_buf, &v_buf, &out_buf];
    for _ in 0..WARMUP_RUNS {
        metal
            .dispatch_root(&kernel, &root_buf, &resident, threadgroups, threads_per_tg)
            .map_err(|e| format!("{workload}: Metal warmup dispatch failed: {e}"))?;
    }
    let mut gpu_ns_samples = [0u64; TIMED_RUNS];
    for (i, slot) in gpu_ns_samples.iter_mut().enumerate() {
        let timing = metal
            .dispatch_root(&kernel, &root_buf, &resident, threadgroups, threads_per_tg)
            .map_err(|e| format!("{workload}: Metal timed dispatch {i} failed: {e}"))?;
        *slot = timing.gpu_elapsed_ns;
    }

    let ops =
        4.0 * f64::from(batch) * f64::from(seq_len) * f64::from(seq_len) * f64::from(head_dim);
    let (best_ns, med_ns) = best_and_median_u64(&mut gpu_ns_samples)?;
    let best_ms = f64_from_u64(best_ns) / 1e6;
    let best_tops = ops / (f64_from_u64(best_ns) * 1e3);
    let med_ms = f64_from_u64(med_ns) / 1e6;
    let med_tops = ops / (f64_from_u64(med_ns) * 1e3);
    let floor_pct = pct_of_floor(best_tops, floor);

    let err = match kind {
        FlashAttnBenchKind::Fp32Strict | FlashAttnBenchKind::Fp32Relaxed => {
            let output = out_buf
                .try_as_slice::<f32>()
                .map_err(|e| format!("{workload}: map out_buf: {e}"))?;
            max_abs_err_sampled_rows(output, &expected_rows, du)?
        }
        FlashAttnBenchKind::Fp16 => {
            let output = out_buf
                .try_as_slice::<u16>()
                .map_err(|e| format!("{workload}: map out_buf: {e}"))?;
            max_abs_err_f16_sampled_rows(output, &expected_rows, du)?
        }
    };
    if err >= tol {
        return Err(format!(
            "{workload}: Metal 4.1 FlashAttn-3 verification FAILED (max_abs_err={err:.6e} >= {tol:.1e})"
        ));
    }

    Ok(TheoreticalFloorRow {
        workload: workload.to_owned(),
        ops,
        is_int_ops: false,
        best_ms,
        best_tops,
        med_ms,
        med_tops,
        floor_pct,
        floor_label,
        max_err_str: format!("{err:.2e}"),
    })
}

/// Runs Section-2 Row 8 (`MatMul FP16 2048³` live on the 16-core `h17g` Apple Neural Engine)
/// via `blaze_gpu_emit::emit_ane_mil` + `AneProgram::compile_mil` and verifies 16 sampled rows against
/// an exact FP32 CPU oracle.
fn run_large_ane_matmul_benchmark(
    m: u32,
    n: u32,
    k: u32,
    workload: &str,
) -> Result<TheoreticalFloorRow, String> {
    check_matmul_size(1, m, n, k)?;
    let arena = Inline::<65_536>::new();
    let erased = Erased::new(&arena);
    let alloc = erased.handle();

    let mut graph = LinearGuard::new(ComputeGraph::new(), |g: ComputeGraph| g.drop_with(alloc));
    with alloc = alloc {
        let a_id = graph.input(0, Shape::d2(m, k), ScalarTy::F16, NumericPolicy::FLASH_F32);
        let b_id = graph.input(1, Shape::d2(k, n), ScalarTy::F16, NumericPolicy::FLASH_F32);
        let c_id = graph.matmul(a_id, b_id, false, NumericPolicy::FLASH_F32);
        graph.set_output(c_id);
        graph.verify().map_err(|e| format!("{workload}: AIR verify failed: {e}"))?;
        let _ = optimize_graph(&mut graph);
    }

    let ane_cost = NpuCostModel::APPLE_M4_ANE;
    let mut mil_src = String::new();
    let ane_proof = check_npu_eligible(&graph, ane_cost.sram_bytes)
        .map_err(|e| format!("{workload}: ANE eligibility failed: {e}"))?;
    emit_ane_mil(&graph, &ane_proof, &mut mil_src)
        .map_err(|e| format!("{workload}: emit_ane_mil failed: {e}"))?;
    let a_abi = ane_input_abi(&graph, &ane_proof, 0)
        .map_err(|e| format!("{workload}: ANE input A ABI failed: {e}"))?;
    let b_abi = ane_input_abi(&graph, &ane_proof, 1)
        .map_err(|e| format!("{workload}: ANE input B ABI failed: {e}"))?;
    let c_abi = ane_output_abi(&graph, &ane_proof, 0)
        .map_err(|e| format!("{workload}: ANE output C ABI failed: {e}"))?;

    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(
            out,
            "[{workload}] MIL={} B | sram_budget={} MiB",
            mil_src.len(),
            ane_cost.sram_bytes / (1024 * 1024),
        ));
    }

    let ane_prog = AneProgram::compile_mil(&mil_src)
        .map_err(|e| format!("{workload}: ANE compile_mil failed: {e}"))?;

    let (mu, nu, ku) = (to_usize(m), to_usize(n), to_usize(k));
    let a_data = deterministic_matrix(mu * ku, 0x9109 + u64::from(m), 0.02);
    let b_data = deterministic_matrix(ku * nu, 0x920A + u64::from(n), 0.02);
    let sample_rows = sampled_row_indices_count(mu, FLOOR_SAMPLED_VERIFY_ROWS);
    let expected_rows: Vec<(usize, Vec<f32>)> =
        sample_rows.iter().map(|&r| (r, cpu_matmul_row_f32(&a_data, &b_data, r, nu, ku))).collect();

    let mut surf_a = AneTensorSurface::new(a_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf A alloc failed: {e}"))?;
    surf_a
        .write_f32_as_f16(&a_data)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf A write failed: {e}"))?;

    let mut surf_b = AneTensorSurface::new(b_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf B alloc failed: {e}"))?;
    surf_b
        .write_f32_as_f16(&b_data)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf B write failed: {e}"))?;

    let mut surf_c = AneTensorSurface::new(c_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf C alloc failed: {e}"))?;

    for _ in 0..WARMUP_RUNS {
        ane_prog
            .evaluate(&[&surf_a.buffer, &surf_b.buffer], &[&mut surf_c.buffer])
            .map_err(|e| format!("{workload}: ANE warmup evaluate failed: {e}"))?;
    }
    let mut ane_ns_samples = [0u64; TIMED_RUNS];
    for (i, slot) in ane_ns_samples.iter_mut().enumerate() {
        let timing = ane_prog
            .evaluate(&[&surf_a.buffer, &surf_b.buffer], &[&mut surf_c.buffer])
            .map_err(|e| format!("{workload}: ANE timed evaluate {i} failed: {e}"))?;
        *slot = timing.elapsed_ns;
    }

    let ops = 2.0 * f64::from(m) * f64::from(n) * f64::from(k);
    let (best_ns, med_ns) = best_and_median_u64(&mut ane_ns_samples)?;
    let best_ms = f64_from_u64(best_ns) / 1e6;
    let best_tops = ops / (f64_from_u64(best_ns) * 1e3);
    let med_ms = f64_from_u64(med_ns) / 1e6;
    let med_tops = ops / (f64_from_u64(med_ns) * 1e3);
    let floor_pct = pct_of_floor(best_tops, ANE_PEAK_FP16_TFLOPS);

    let mut ane_out = vec![0.0_f32; mu * nu];
    surf_c
        .read_f16_as_f32(&mut ane_out)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf C read failed: {e}"))?;
    let err = max_abs_err_sampled_rows(&ane_out, &expected_rows, nu)?;
    if err >= 5e-2 {
        return Err(format!(
            "{workload}: Apple ANE verification FAILED (max_abs_err={err:.6e} >= 5e-2)"
        ));
    }

    Ok(TheoreticalFloorRow {
        workload: workload.to_owned(),
        ops,
        is_int_ops: false,
        best_ms,
        best_tops,
        med_ms,
        med_tops,
        floor_pct,
        floor_label: "ANE 19T FP16",
        max_err_str: format!("{err:.2e}"),
    })
}

/// Emits strict CoreML MIL 1.3 (`<ios18>`) for a batched FP16 matrix multiply
/// `[1, batch, m, k] * [1, batch, k, n] -> [1, batch, m, n]` targeting the Apple Neural Engine.
fn emit_batched_ane_matmul_mil(batch: u32, m: u32, n: u32, k: u32) -> String {
    format!(
        "program(1.3)\n\
[buildInfo = dict<string, string>({{{{\"coremlc-component-MIL\", \"3510.10.1\"}}, {{\"coremlc-version\", \"3505.4.1\"}}, {{\"coremltools-component-milinternal\", \"\"}}, {{\"coremltools-version\", \"9.0\"}}}})]\n\
{{\n\
    func main<ios18>(tensor<fp16, [1, {batch}, {m}, {k}]> in0, tensor<fp16, [1, {batch}, {k}, {n}]> in1) {{\n\
        bool v0_tx = const()[name=string(\"v0_tx\"), val=bool(false)];\n\
        bool v0_ty = const()[name=string(\"v0_ty\"), val=bool(false)];\n\
        tensor<fp16, [1, {batch}, {m}, {n}]> v0 = matmul(transpose_x=v0_tx, transpose_y=v0_ty, x=in0, y=in1)[name=string(\"v0\")];\n\
    }} -> (v0);\n\
}}\n"
    )
}

/// Runs a batched `[1, B, M, K] * [1, B, K, N]` FP16 MatMul live on the 16-core `h17g` Apple
/// Neural Engine via CoreML MIL 1.3 (`AneProgram::compile_mil`), verifies sampled rows across
/// batch 0 and batch `B - 1` against an exact FP32 CPU oracle (`max_err < 5e-2`), and compares
/// against Apple's true 19.0 TFLOPS FP16 ANE compute ceiling (38 TOPS is INT8).
fn run_batched_ane_matmul_benchmark(
    batch: u32,
    m: u32,
    n: u32,
    k: u32,
    workload: &str,
) -> Result<TheoreticalFloorRow, String> {
    check_matmul_size(batch, m, n, k)?;
    let mil_src = emit_batched_ane_matmul_mil(batch, m, n, k);
    let a_abi = ane_tensor_abi_for(Shape::d4(1, batch, m, k));
    let b_abi = ane_tensor_abi_for(Shape::d4(1, batch, k, n));
    let c_abi = ane_tensor_abi_for(Shape::d4(1, batch, m, n));

    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(
            out,
            "[{workload}] MIL={} B | shape=[1, {batch}, {m}, {k}] x [1, {batch}, {k}, {n}]",
            mil_src.len(),
        ));
    }

    let ane_prog = AneProgram::compile_mil(&mil_src)
        .map_err(|e| format!("{workload}: ANE compile_mil failed: {e}"))?;

    let (bu, mu, nu, ku) = (to_usize(batch), to_usize(m), to_usize(n), to_usize(k));
    let a_mat_elems = mu * ku;
    let b_mat_elems = ku * nu;
    let c_mat_elems = mu * nu;
    let a_data = deterministic_matrix(bu * a_mat_elems, 0x930B + u64::from(batch), 0.02);
    let b_data = deterministic_matrix(bu * b_mat_elems, 0x940C + u64::from(m), 0.02);

    let sample_rows = sampled_row_indices_count(mu, FLOOR_FA_SAMPLED_ROWS_PER_HEAD);
    let verified_batches = [0usize, bu.saturating_sub(1)];
    let mut expected_rows: Vec<(usize, Vec<f32>)> =
        Vec::with_capacity(verified_batches.len() * sample_rows.len());
    for &b in &verified_batches {
        let a_b = &a_data[b * a_mat_elems..(b + 1) * a_mat_elems];
        let b_b = &b_data[b * b_mat_elems..(b + 1) * b_mat_elems];
        for &r in &sample_rows {
            let global_row = b * mu + r;
            expected_rows.push((global_row, cpu_matmul_row_f32(a_b, b_b, r, nu, ku)));
        }
    }

    let mut surf_a = AneTensorSurface::new(a_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf A alloc failed: {e}"))?;
    surf_a
        .write_f32_as_f16(&a_data)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf A write failed: {e}"))?;

    let mut surf_b = AneTensorSurface::new(b_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf B alloc failed: {e}"))?;
    surf_b
        .write_f32_as_f16(&b_data)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf B write failed: {e}"))?;

    let mut surf_c = AneTensorSurface::new(c_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf C alloc failed: {e}"))?;

    for _ in 0..WARMUP_RUNS {
        ane_prog
            .evaluate(&[&surf_a.buffer, &surf_b.buffer], &[&mut surf_c.buffer])
            .map_err(|e| format!("{workload}: ANE warmup evaluate failed: {e}"))?;
    }
    let mut ane_ns_samples = [0u64; TIMED_RUNS];
    for (i, slot) in ane_ns_samples.iter_mut().enumerate() {
        let timing = ane_prog
            .evaluate(&[&surf_a.buffer, &surf_b.buffer], &[&mut surf_c.buffer])
            .map_err(|e| format!("{workload}: ANE timed evaluate {i} failed: {e}"))?;
        *slot = timing.elapsed_ns;
    }

    let ops = 2.0 * f64::from(batch) * f64::from(m) * f64::from(n) * f64::from(k);
    let (best_ns, med_ns) = best_and_median_u64(&mut ane_ns_samples)?;
    let best_ms = f64_from_u64(best_ns) / 1e6;
    let best_tops = ops / (f64_from_u64(best_ns) * 1e3);
    let med_ms = f64_from_u64(med_ns) / 1e6;
    let med_tops = ops / (f64_from_u64(med_ns) * 1e3);
    let floor_pct = pct_of_floor(best_tops, ANE_PEAK_FP16_TFLOPS);

    let mut ane_out = vec![0.0_f32; bu * c_mat_elems];
    surf_c
        .read_f16_as_f32(&mut ane_out)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf C read failed: {e}"))?;
    let err = max_abs_err_sampled_rows(&ane_out, &expected_rows, nu)?;
    if err >= 5e-2 {
        return Err(format!(
            "{workload}: Apple ANE batched verification FAILED (max_abs_err={err:.6e} >= 5e-2)"
        ));
    }

    Ok(TheoreticalFloorRow {
        workload: workload.to_owned(),
        ops,
        is_int_ops: false,
        best_ms,
        best_tops,
        med_ms,
        med_tops,
        floor_pct,
        floor_label: "ANE 19T FP16",
        max_err_str: format!("{err:.2e}"),
    })
}

/// Emits CoreML MIL 1.3 text for `layers` chained native Apple ANE `1x1 conv` projections
/// `x: [1, C, 1, S] -> out: [1, C, 1, S]` using `@model_path/weights/weight.bin`.
fn emit_ane_conv1x1_mil(c: u32, s: u32, layers: usize) -> String {
    use core::fmt::Write as _;
    let mut mil = String::with_capacity(1024);
    let _ = writeln!(mil, "program(1.3)");
    let _ = writeln!(
        mil,
        "[buildInfo = dict<string, string>({{{{\"coremlc-component-MIL\", \"3510.2.1\"}}, {{\"coremlc-version\", \"3505.4.1\"}}, {{\"coremltools-component-milinternal\", \"\"}}, {{\"coremltools-version\", \"9.0\"}}}})]"
    );
    let _ = writeln!(mil, "{{");
    let _ = writeln!(mil, "    func main<ios18>(tensor<fp16, [1, {c}, 1, {s}]> x) {{");
    let _ =
        writeln!(mil, "        string pt = const()[name=string(\"pt\"), val=string(\"valid\")];");
    let _ = writeln!(
        mil,
        "        tensor<int32, [2]> st = const()[name=string(\"st\"), val=tensor<int32, [2]>([1, 1])];"
    );
    let _ = writeln!(
        mil,
        "        tensor<int32, [4]> pd = const()[name=string(\"pd\"), val=tensor<int32, [4]>([0, 0, 0, 0])];"
    );
    let _ = writeln!(
        mil,
        "        tensor<int32, [2]> dl = const()[name=string(\"dl\"), val=tensor<int32, [2]>([1, 1])];"
    );
    let _ = writeln!(mil, "        int32 gr = const()[name=string(\"gr\"), val=int32(1)];");
    let _ = writeln!(
        mil,
        "        tensor<fp16, [{c}, {c}, 1, 1]> w = const()[name=string(\"w\"), val=tensor<fp16, [{c}, {c}, 1, 1]>(BLOBFILE(path=string(\"@model_path/weights/weight.bin\"), offset=uint64(64)))];"
    );
    for l in 0..layers {
        let prev = if l == 0 { "x".to_owned() } else { format!("c{}", l - 1) };
        let cur = if l + 1 == layers { "out".to_owned() } else { format!("c{l}") };
        let _ = writeln!(
            mil,
            "        tensor<fp16, [1, {c}, 1, {s}]> {cur} = conv(dilations=dl, groups=gr, pad=pd, pad_type=pt, strides=st, weight=w, x={prev})[name=string(\"l{l}\")];"
        );
    }
    let _ = writeln!(mil, "    }} -> (out);");
    let _ = writeln!(mil, "}}");
    mil
}

/// Runs a live native Apple ANE `1x1 conv` (`BLOBFILE` FP16 weights) workload and verifies
/// sampled spatial columns against an exact multi-layer CPU FP64 oracle.
fn run_ane_conv1x1_benchmark(
    c: u32,
    s: u32,
    layers: usize,
    workload: &str,
) -> Result<TheoreticalFloorRow, String> {
    check_tensor_size(1, c, c)?;
    check_tensor_size(1, c, s)?;
    if layers == 0 {
        return Err(format!("{workload}: expected at least one convolution layer"));
    }
    let cu = to_usize(c);
    let su = to_usize(s);
    let mil = emit_ane_conv1x1_mil(c, s, layers);
    let x_abi = ane_tensor_abi_for(Shape::d4(1, c, 1, s));
    let y_abi = ane_tensor_abi_for(Shape::d4(1, c, 1, s));
    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(
            out,
            "[{workload}] MIL={} B | shape=[1, {c}, 1, {s}] x {layers} layer(s) 1x1 conv (BLOBFILE fp16)",
            mil.len(),
        ));
    }

    // Spectral-norm-safe deterministic weights so 8 chained layers stay well-conditioned in FP16.
    let w_scale = 0.75_f32 / to_f32(c).sqrt();
    let w_raw = deterministic_matrix(cu * cu, 0xC001 + u64::from(c), w_scale);
    let mut w_q = Vec::with_capacity(cu * cu);
    let data_bytes = cu * cu * 2;
    let hdr = build_fp16_weight_blob_header(data_bytes)
        .map_err(|e| format!("{workload}: build_fp16_weight_blob_header failed: {e}"))?;
    let mut blob = Vec::with_capacity(ANE_WEIGHT_BLOB_HEADER_BYTES + data_bytes);
    blob.extend_from_slice(&hdr);
    for &v in &w_raw {
        let bits = f32_to_f16(v);
        blob.extend_from_slice(&bits.to_le_bytes());
        w_q.push(f16_to_f32(bits));
    }

    let x_raw = deterministic_matrix(cu * su, 0xD002 + u64::from(s), 0.5_f32);
    let mut x_q = Vec::with_capacity(cu * su);
    for &v in &x_raw {
        x_q.push(f16_to_f32(f32_to_f16(v)));
    }

    // Exact FP64 multi-layer CPU oracle on 4 sampled spatial columns across all C channels.
    let sample_cols = [0usize, su / 3, (2 * su) / 3, su - 1];
    let mut expected_cols: Vec<(usize, Vec<f32>)> = Vec::with_capacity(sample_cols.len());
    for &col in &sample_cols {
        let mut cur = vec![0.0_f64; cu];
        for ch in 0..cu {
            cur[ch] = f64::from(x_q[ch * su + col]);
        }
        let mut next = vec![0.0_f64; cu];
        for _ in 0..layers {
            for co in 0..cu {
                let w_row = &w_q[co * cu..(co + 1) * cu];
                let mut acc = 0.0_f64;
                for ci in 0..cu {
                    acc += f64::from(w_row[ci]) * cur[ci];
                }
                next[co] = acc;
            }
            core::mem::swap(&mut cur, &mut next);
        }
        let mut expected = Vec::with_capacity(cu);
        for value in cur {
            let rounded = round_f32(value);
            if !rounded.is_finite() {
                return Err(format!("{workload}: CPU reference exceeds FP32 at column {col}"));
            }
            expected.push(rounded);
        }
        expected_cols.push((col, expected));
    }

    let prog = AneProgram::compile_mil_with_weights(&mil, &blob)
        .map_err(|e| format!("{workload}: AneProgram::compile_mil_with_weights failed: {e}"))?;
    let mut surf_x = AneTensorSurface::new(x_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf X alloc failed: {e}"))?;
    let mut surf_y = AneTensorSurface::new(y_abi)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf Y alloc failed: {e}"))?;
    surf_x
        .write_f32_as_f16(&x_q)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf X write failed: {e}"))?;

    for _ in 0..WARMUP_RUNS {
        prog.evaluate(&[&surf_x.buffer], &[&mut surf_y.buffer])
            .map_err(|e| format!("{workload}: ANE warmup evaluate failed: {e}"))?;
    }
    let mut ane_ns_samples = [0u64; TIMED_RUNS];
    for (i, slot) in ane_ns_samples.iter_mut().enumerate() {
        let timing = prog
            .evaluate(&[&surf_x.buffer], &[&mut surf_y.buffer])
            .map_err(|e| format!("{workload}: ANE timed evaluate {i} failed: {e}"))?;
        *slot = timing.elapsed_ns;
    }

    let ops = f64_from_usize(layers) * 2.0 * f64::from(c) * f64::from(c) * f64::from(s);
    let (best_ns, med_ns) = best_and_median_u64(&mut ane_ns_samples)?;
    let best_ms = f64_from_u64(best_ns) / 1e6;
    let best_tops = ops / (f64_from_u64(best_ns) * 1e3);
    let med_ms = f64_from_u64(med_ns) / 1e6;
    let med_tops = ops / (f64_from_u64(med_ns) * 1e3);
    let floor_pct = pct_of_floor(best_tops, ANE_PEAK_FP16_TFLOPS);

    let mut ane_out = vec![0.0_f32; cu * su];
    surf_y
        .read_f16_as_f32(&mut ane_out)
        .map_err(|e| format!("{workload}: ANE IoSurfaceBuf Y read failed: {e}"))?;

    let mut worst = 0.0_f32;
    for &(col, ref exp_col) in &expected_cols {
        for (ch, &exp_v) in exp_col.iter().enumerate() {
            let got = ane_out[ch * su + col];
            if !got.is_finite() {
                return Err(format!("{workload}: non-finite ANE output at ch={ch} col={col}"));
            }
            let d = (got - exp_v).abs();
            if d > worst {
                worst = d;
            }
        }
    }
    if worst >= 5e-2 {
        return Err(format!(
            "{workload}: Apple ANE 1x1 conv verification FAILED (max_abs_err={worst:.6e} >= 5e-2)"
        ));
    }

    Ok(TheoreticalFloorRow {
        workload: workload.to_owned(),
        ops,
        is_int_ops: false,
        best_ms,
        best_tops,
        med_ms,
        med_tops,
        floor_pct,
        floor_label: "ANE 19T FP16",
        max_err_str: format!("{worst:.2e}"),
    })
}

fn run_all() -> Result<(), String> {
    // -----------------------------------------------------------------------
    // Step 1: Live Hardware Discovery & Metal GPU Microbenchmark Probing
    // -----------------------------------------------------------------------
    let metal = MetalDevice::system_default()
        .map_err(|e| format!("MetalDevice::system_default failed: {e}"))?;
    let ane_info =
        AneDeviceInfo::query().map_err(|e| format!("AneDeviceInfo::query failed: {e}"))?;
    if !ane_info.has_ane {
        return Err("Apple Neural Engine (ANE) is not available on this host".to_owned());
    }
    let probe = probe_metal_gpu(&metal).map_err(|e| format!("probe_metal_gpu failed: {e}"))?;

    let dev = &probe.device;
    let ram_gib = f64_from_u64(dev.recommended_max_working_set_bytes) / (1024.0 * 1024.0 * 1024.0);

    // Verify auto-synthesized M5 Max schedule for 4096^3 FP16 from live-probed profile.
    let na_4096_spec =
        ProblemSpec { m: 4096, n: 4096, k: 4096, elem_bytes: 2, goal: SynthGoal::MaxThroughput };
    let na_4096_sched = synthesize_schedule(na_4096_spec, &probe.profile)
        .map_err(|e| format!("synthesize_schedule(4096x4096x4096 FP16) failed: {e}"))?;
    let has_na_unit = probe.profile.neural_accelerator().is_some();

    // Wire Helion LateConfig + TileLang infer_tile_layouts + bind_config + Futhark FlattenedKernelSet
    // directly over the live-probed Metal `SynthesizedSchedule`.
    let live_target = TargetModel {
        shared_mem_bytes: u32::try_from(
            dev.max_threadgroup_memory_bytes.max(na_4096_sched.shared_bytes_used),
        )
        .map_err(|_| "Metal threadgroup memory exceeds u32")?
        .max(TargetModel::APPLE_M4.shared_mem_bytes),
        max_threads_per_group: u32::try_from(dev.max_threads_per_threadgroup)
            .map_err(|_| "Metal threadgroup thread limit exceeds u32")?
            .max(TargetModel::APPLE_M4.max_threads_per_group),
        ..TargetModel::APPLE_M4
    };
    let late_cfg_4096 = LateConfig::from_synthesized(&na_4096_sched, 2, OptGoal::MaxThroughput);
    let gemm_nest_4096 = LoopNest::matmul_canonical(4096, 4096, 4096)
        .map_err(|e| format!("LoopNest::matmul_canonical(4096) failed: {e:?}"))?;
    let bound_4096 = bind_config(&gemm_nest_4096, late_cfg_4096, &live_target)
        .map_err(|e| format!("Helion bind_config(4096) failed: {e:?}"))?;
    let mut layout_graph_4096 = LayoutGraph::new();
    let n_a = layout_graph_4096
        .add_node(LayoutNode {
            rows: late_cfg_4096.tile_m,
            cols: late_cfg_4096.tile_k,
            elem_bytes: 2,
            space: SpaceKind::Shared,
            constraint: LayoutConstraintKind::Strict(bound_4096.tile_a()),
        })
        .map_err(|e| format!("LayoutGraph add_node A failed: {e:?}"))?;
    let n_b = layout_graph_4096
        .add_node(LayoutNode {
            rows: late_cfg_4096.tile_n,
            cols: late_cfg_4096.tile_k,
            elem_bytes: 2,
            space: SpaceKind::Shared,
            constraint: LayoutConstraintKind::Strict(bound_4096.tile_b()),
        })
        .map_err(|e| format!("LayoutGraph add_node B failed: {e:?}"))?;
    let n_c = layout_graph_4096
        .add_node(LayoutNode {
            rows: late_cfg_4096.tile_m,
            cols: late_cfg_4096.tile_n,
            elem_bytes: 2,
            space: SpaceKind::Global,
            constraint: LayoutConstraintKind::Free,
        })
        .map_err(|e| format!("LayoutGraph add_node C failed: {e:?}"))?;
    layout_graph_4096
        .add_edge(n_a, n_c, LayoutEdgeKind::MatMulA)
        .map_err(|e| format!("LayoutGraph add_edge A failed: {e:?}"))?;
    layout_graph_4096
        .add_edge(n_b, n_c, LayoutEdgeKind::MatMulB)
        .map_err(|e| format!("LayoutGraph add_edge B failed: {e:?}"))?;
    let inferred_4096 = infer_tile_layouts(&layout_graph_4096, &live_target)
        .map_err(|e| format!("TileLang infer_tile_layouts(4096) failed: {e:?}"))?;
    let flat_set_4096 = FlattenedKernelSet::build(4096, 4096, 2, &live_target)
        .map_err(|e| format!("FlattenedKernelSet::build(4096) failed: {e:?}"))?;
    let flat_fa_ver = flat_set_4096
        .select_version(16, 4096, &live_target)
        .map_err(|e| format!("FlattenedKernelSet::select_version(16, 4096) failed: {e:?}"))?;
    let flat_small_ver = flat_set_4096
        .select_version(2048, 16, &live_target)
        .map_err(|e| format!("FlattenedKernelSet::select_version(2048, 16) failed: {e:?}"))?;

    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(
            out,
            "=== Blaze 2040 Live 3-Engine Apple Silicon Benchmark & M5 Max Theoretical-Floor Dashboard ==="
        ));
        drop(writeln!(
            out,
            "Metal GPU      : {} (unified_mem={}, max_working_set={:.1} GiB, tg_mem={} B, max_threads_tg={})",
            dev.name.as_str(),
            dev.has_unified_memory,
            ram_gib,
            dev.max_threadgroup_memory_bytes,
            dev.max_threads_per_threadgroup,
        ));
        drop(writeln!(
            out,
            "Live MetalProbe: DRAM_BW={:.1} GB/s | FP32={:.2} TFLOPS | Matrix_8x8={:.2} TFLOPS | NA_FP16={:.2} TFLOPS | NA_INT8={:.2} TOPS | NA_FP32_RLX={:.2} TFLOPS | SFU_EXP2={:.0} G/s | dispatch={:.1} us | SRAM_lat={:.1} ns | DRAM_lat={:.1} ns | ridge={} FLOP/B",
            probe.peak_bandwidth_gbps,
            probe.peak_fp32_tflops,
            probe.peak_matrix_tflops,
            probe.peak_na_fp16_tflops,
            probe.peak_na_int8_tops,
            probe.peak_na_fp32_relaxed_tflops,
            probe.peak_sfu_gexp2_per_sec,
            f64_from_u64(probe.dispatch_overhead_ns) / 1000.0,
            probe.sram_latency_ns,
            probe.dram_latency_ns,
            probe.profile.roofline_ridge_point(),
        ));
        drop(writeln!(
            out,
            "Auto-Synth 4096x4096x4096 FP16: tile=({}x{}), l2_swizzle_m={}, neural_accel={} (profile_na={})",
            na_4096_sched.tile_m,
            na_4096_sched.tile_n,
            na_4096_sched.l2_swizzle_group_m,
            na_4096_sched.use_neural_accelerator,
            has_na_unit,
        ));
        drop(writeln!(
            out,
            "Unified PL Bind: bound_wg={:?} sram={} B tv={}x{} | TileLang_nodes={} | Futhark(FA={:?}, decode={:?})",
            bound_4096.workgroup_size(),
            bound_4096.shared_bytes_used(),
            bound_4096.tv_layout().num_threads(),
            bound_4096.tv_layout().vals_per_thread(),
            inferred_4096.num_nodes,
            flat_fa_ver,
            flat_small_ver,
        ));
        drop(writeln!(
            out,
            "Apple ANE      : has_ane={} | count={} | cores={} | arch={} | sub_type={}",
            ane_info.has_ane,
            ane_info.num_anes,
            ane_info.num_ane_cores,
            ane_info.arch_type.as_str(),
            ane_info.sub_type.as_str(),
        ));
    }

    // -----------------------------------------------------------------------
    // Step 1b: Live `MTLBinaryArchive` Cold vs. Warm AGX Cache Benchmark
    // -----------------------------------------------------------------------
    run_agx_archive_benchmark(&metal, &probe.profile)?;
    drop(writeln!(std::io::stdout().lock()));

    // -----------------------------------------------------------------------
    // Section 1: Stage A AIR -> Schedule Synth -> MSL/MIL/PTX -> Live 3-Engine Run
    // -----------------------------------------------------------------------
    let gpu_cost = cost_model_from_profile("live-metal-gpu", &probe.profile);

    let rows = [
        run_matmul_benchmark(&metal, &probe.profile, &gpu_cost, 256, 256, 256)?,
        run_matmul_benchmark(&metal, &probe.profile, &gpu_cost, 512, 512, 512)?,
        run_matmul_benchmark(&metal, &probe.profile, &gpu_cost, 1024, 1024, 1024)?,
        run_flash_attention_benchmark(&metal, &probe.profile, &gpu_cost, 256, 64)?,
        run_flash_attention_benchmark(&metal, &probe.profile, &gpu_cost, 512, 64)?,
        run_flash_attention_benchmark(&metal, &probe.profile, &gpu_cost, 1024, 64)?,
    ];

    // -----------------------------------------------------------------------
    // Section 1 Markdown Summary Table
    // -----------------------------------------------------------------------
    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(out));
        drop(writeln!(
            out,
            "| Workload | MFLOPs | Placement (Lat/Eng) | CPU (ms / GFLOPS) | Metal GPU (ms / TFLOPS / max_err) | Apple ANE (ms / TFLOPS / max_err) | GPU vs CPU | ANE vs CPU |"
        ));
        drop(writeln!(out, "|---|---:|:---:|---:|---:|---:|---:|---:|"));
        for r in &rows {
            let (cpu_col, gpu_vs_cpu, ane_vs_cpu) = match r.cpu_timing {
                Some((cpu_ms, cpu_gflops)) => (
                    format!("{cpu_ms:.3} ms / {cpu_gflops:.1}"),
                    format!("{:.1}x", cpu_ms / r.gpu_ms.max(1e-9)),
                    format!("{:.1}x", cpu_ms / r.ane_ms.max(1e-9)),
                ),
                None => ("sampled".to_owned(), "—".to_owned(), "—".to_owned()),
            };
            drop(writeln!(
                out,
                "| {} | {:.2} | {} / {} | {} | {:.3} ms / {:.3} / {:.2e} | {:.3} ms / {:.3} / {:.2e} | {} | {} |",
                r.workload,
                r.flops / 1e6,
                format_placement(r.placement_lat),
                format_placement(r.placement_energy),
                cpu_col,
                r.gpu_ms,
                r.gpu_tflops,
                r.gpu_max_err,
                r.ane_ms,
                r.ane_tflops,
                r.ane_max_err,
                gpu_vs_cpu,
                ane_vs_cpu,
            ));
        }
        drop(writeln!(out));
        drop(writeln!(
            out,
            "ALL {} LIVE 3-ENGINE WORKLOADS COMPILED, EXECUTED, AND PASSED CROSS-ENGINE VERIFICATION.",
            rows.len()
        ));
    }

    // -----------------------------------------------------------------------
    // Section 2: Theoretical-Floor Live Metal 4.1 Neural Accelerator Suite & Large ANE Scaling
    // -----------------------------------------------------------------------
    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(out));
        drop(writeln!(
            out,
            "=== Section 2: Theoretical-Floor Live Metal 4.1 Neural Accelerator Suite & Large ANE Scaling ==="
        ));
    }

    let floor_rows = [
        run_msl41_matmul_benchmark(
            &metal,
            &probe,
            (4096, 4096, 4096),
            MatMulBenchKind::Fp32Strict,
            "MatMul FP32 Strict 4096³",
            "air_msl41_matmul_fp32_strict_4096",
        )?,
        run_msl41_matmul_benchmark(
            &metal,
            &probe,
            (4096, 4096, 4096),
            MatMulBenchKind::Fp32Relaxed,
            "MatMul FP32 Relaxed 4096³",
            "air_msl41_matmul_fp32_relaxed_4096",
        )?,
        run_msl41_matmul_benchmark(
            &metal,
            &probe,
            (4096, 4096, 4096),
            MatMulBenchKind::Fp16,
            "MatMul FP16 4096³",
            "air_msl41_matmul_fp16_4096",
        )?,
        run_msl41_matmul_benchmark(
            &metal,
            &probe,
            (4096, 4096, 4096),
            MatMulBenchKind::Bf16ToFp32,
            "MatMul BF16->FP32 4096³",
            "air_msl41_matmul_bf16_fp32_4096",
        )?,
        run_msl41_matmul_benchmark(
            &metal,
            &probe,
            (4096, 4096, 4096),
            MatMulBenchKind::Fp8E4M3,
            "MatMul FP8 E4M3 4096³",
            "air_msl41_matmul_fp8_e4m3_4096",
        )?,
        run_msl41_matmul_benchmark(
            &metal,
            &probe,
            (4096, 4096, 4096),
            MatMulBenchKind::Int8ToInt32,
            "MatMul INT8->INT32 4096³",
            "air_msl41_matmul_int8_i32_4096",
        )?,
        run_msl41_flash_attn_benchmark(
            &metal,
            &probe,
            (16, 4096, 64),
            FlashAttnBenchKind::Fp32Strict,
            "FlashAttn-3 FP32 B=16 S=4096 D=64",
            "air_msl41_fa3_fp32_b16_s4096_d64",
        )?,
        run_msl41_flash_attn_benchmark(
            &metal,
            &probe,
            (16, 4096, 128),
            FlashAttnBenchKind::Fp32Relaxed,
            "FlashAttn-3 FP32 Relaxed B=16 S=4096 D=128",
            "air_msl41_fa3_fp32_rlx_b16_s4096_d128",
        )?,
        run_msl41_flash_attn_benchmark(
            &metal,
            &probe,
            (16, 4096, 128),
            FlashAttnBenchKind::Fp16,
            "FlashAttn-3 FP16 B=16 S=4096 D=128",
            "air_msl41_fa3_fp16_b16_s4096_d128",
        )?,
        run_large_ane_matmul_benchmark(2048, 2048, 2048, "MatMul FP16 2048³ on Apple ANE h17g")?,
        run_batched_ane_matmul_benchmark(
            8,
            1024,
            1024,
            1024,
            "Batched MatMul FP16 B=8 1024³ on Apple ANE h17g",
        )?,
        run_ane_conv1x1_benchmark(
            2048,
            4096,
            1,
            "Native 1x1 Conv FP16 C=2048 S=4096 on Apple ANE h17g",
        )?,
        run_ane_conv1x1_benchmark(
            2048,
            2048,
            8,
            "8x-Chained 1x1 Conv FP16 2048³ on Apple ANE h17g",
        )?,
    ];

    {
        let mut out = std::io::stdout().lock();
        drop(writeln!(out));
        drop(writeln!(
            out,
            "| Workload | GFLOPs/GOPs | Best (ms / TFLOPS) | Median (ms / TFLOPS) | % of M5 Max Floor | Verified max_err |"
        ));
        drop(writeln!(out, "|---|---:|---:|---:|---:|---:|"));
        for r in &floor_rows {
            let (ops_unit, rate_unit) =
                if r.is_int_ops { ("GOPs", "TOPS") } else { ("GFLOPs", "TFLOPS") };
            drop(writeln!(
                out,
                "| {} | {:.2} {} | {:.3} ms / {:.2} {} | {:.3} ms / {:.2} {} | {:.1}% ({}) | {} |",
                r.workload,
                r.ops / 1e9,
                ops_unit,
                r.best_ms,
                r.best_tops,
                rate_unit,
                r.med_ms,
                r.med_tops,
                rate_unit,
                r.floor_pct,
                r.floor_label,
                r.max_err_str,
            ));
        }
        drop(writeln!(out));
        drop(writeln!(
            out,
            "ALL {} SECTION-2 THEORETICAL-FLOOR WORKLOADS COMPILED, EXECUTED, AND PASSED EXACT CPU ORACLE VERIFICATION.",
            floor_rows.len()
        ));
    }

    Ok(())
}

fn main() -> ExitCode {
    match run_all() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            drop(writeln!(std::io::stderr().lock(), "error: {err}"));
            ExitCode::FAILURE
        }
    }
}
