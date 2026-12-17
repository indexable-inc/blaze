//! Live Apple Silicon Metal GPU microbenchmark suite feeding real measured hardware metrics
//! into `blaze_hw_probe::calibrate_profile`.
//!
//! Runs seven live Metal compute probes directly on the GPU:
//! 1. Dispatch overhead (median of 64 no-op dispatches).
//! 2. Streaming `float4` triad memory bandwidth across `64 KiB`, `1 MiB`, `16 MiB`, and `64 MiB`.
//! 3. Dense 8-way independent FP32 `fma` compute throughput (32,768 FLOPs/thread × 262,144 threads).
//! 4. Threadgroup SRAM vs cache vs device-memory dependent pointer-chase latency.
//! 5. Hardware `simdgroup_float8x8` matrix unit throughput (2,097,152 FLOPs/simdgroup × 16,384 simdgroups).
//! 6. Metal 4.0 Neural Accelerator `mpp::tensor_ops::matmul2d` FP16 (`128×64`), INT8→INT32
//!    (`64×64`), and FP32 relaxed-precision (`128×64`) peak throughput on `4096×4096×4096` GEMM
//!    with L2 2D group swizzle (`group_m = 8`).
//! 7. Special-function unit (`fast::exp2`) throughput (4,096 ops/thread × 262,144 threads).

use bstd::int::{Cast, Int, Narrowed};
use bstd::safety::FiniteF64;
use blaze_hw_probe::{
    DeviceMeta, HardwareProfile, MatrixUnit, NeuralAccelerator, ProbeKind, ProbeMeasurement,
    calibrate_profile,
};

use crate::error::{ErrorMsg, SiliconError};
use crate::fp16::{counter_f64, trunc_u32};
use crate::metal::{MetalBuf, MetalBuffer, MetalDevice, MetalDeviceInfo, MetalDispatchTiming, MetalLanguageVersion};

const KIB: usize = 1024;
const MIB: usize = 1024 * 1024;

/// 64-entry dispatch overhead sample count.
const DISPATCH_ITERS: usize = 64;

/// Streaming bandwidth sweep working sets (bytes per array; triad moves `3 * ws` bytes).
const BW_WORKING_SETS: [usize; 4] = [64 * KIB, MIB, 16 * MIB, 64 * MIB];

/// FP32 compute roofline parameters: 2048 unrolled steps × 8 independent FMA chains × 2 FLOPs = 32,768 FLOPs/thread.
const FP32_THREADS: usize = 262_144;
const FP32_FLOPS_PER_THREAD: u32 = 2_048 * 8 * 2;
const FP32_WARMUP_RUNS: usize = 2;
const FP32_RUNS: usize = 5;

/// Hardware `simdgroup_float8x8` matrix-unit parameters:
/// 512 iterations × 4 independent `simdgroup_multiply_accumulate` × (2 × 8 × 8 × 8) = 2,097,152 FLOPs/simdgroup.
const MATRIX_SIMDGROUPS: usize = 16_384;
const MATRIX_MAX_SG_PER_TG: usize = 8;
const MATRIX_ITERS: u64 = 512;
const MATRIX_OPS_PER_ITER: u64 = 4;
const MATRIX_FLOPS_PER_OP: u64 = 2 * 8 * 8 * 8;
const MATRIX_FLOPS_PER_SIMDGROUP: u64 = MATRIX_ITERS * MATRIX_OPS_PER_ITER * MATRIX_FLOPS_PER_OP;
const MATRIX_WARMUP_RUNS: usize = 2;
const MATRIX_RUNS: usize = 5;

/// Dependent pointer-chase step counts (chosen to exceed GPU timer granularity while staying fast).
const SRAM_PERM_LEN: usize = 1024;
const SRAM_CHASE_STEPS: u32 = 65_536;
const L2_WORKING_SET: usize = 256 * KIB;
const L2_CHASE_STEPS: u32 = 16_384;
const DRAM_WORKING_SET: usize = 16 * MIB;
/// 128-byte Apple Silicon cache-line stride in `u32` elements (`128 / 4 = 32`).
const CACHE_LINE_U32_STRIDE: usize = 32;
// Every dispatch restarts at zero. Traverse the entire cycle so warmup and
// timed runs don't repeatedly hit the same cache-resident prefix.
const DRAM_CHASE_STEPS: usize = DRAM_WORKING_SET / (CACHE_LINE_U32_STRIDE * 4);

/// Metal 4.0 Neural Accelerator (`mpp::tensor_ops::matmul2d`) roofline probe parameters:
/// `4096×4096×4096` GEMM = `2 * 4096^3 = 137,438,953,472` ops.
const NA_DIM: usize = 4096;
const NA_TOTAL_OPS: u64 = {
    let dim = Cast::<usize, u64>::widen(NA_DIM);
    2 * dim * dim * dim
};
const NA_FP16_TILE_M: usize = 128;
const NA_FP16_TILE_N: usize = 64;
const NA_INT8_TILE_M: usize = 64;
const NA_INT8_TILE_N: usize = 128;
const NA_FP32_RLX_TILE_M: usize = 64;
const NA_FP32_RLX_TILE_N: usize = 128;
const NA_THREADS_PER_TG: usize = 128;
const NA_WARMUP_RUNS: usize = 4;
const NA_TIMED_RUNS: usize = 8;
const NA_FP32_RLX_TIMED_RUNS: usize = 6;
/// IEEE-754 FP16 `2^-7 = 0.0078125`, so `4096 * (2^-7)^2 = 0.25` stays strictly normal.
const NA_FP16_INIT_BITS: u16 = 0x2400;
/// `2^-7 = 0.0078125`, exact in FP16/BF16/FP32 so `4096 * (2^-7)^2 = 0.25` stays strictly normal.
const NA_FP32_INIT_VAL: f32 = 0.007_812_5;

/// Special-function unit (`fast::exp2`) roofline parameters:
/// 512 iterations × 8 independent `fast::exp2` chains = 4,096 ops/thread across 262,144 threads
/// (`1,073,741,824` `fast::exp2` ops per dispatch).
const SFU_THREADS: usize = 262_144;
const SFU_ITERS: u64 = 512;
const SFU_LANES: u64 = 8;
const SFU_OPS_PER_THREAD: u64 = SFU_ITERS * SFU_LANES;
const SFU_WARMUP_RUNS: usize = 2;
const SFU_RUNS: usize = 5;

const MSL_NOOP: &str = r#"
#include <metal_stdlib>
using namespace metal;

kernel void bench_noop(
    device uint* out [[buffer(0)]],
    uint gid [[thread_position_in_grid]]
) {
    if (gid == 0u) {
        out[0] = 1u;
    }
}
"#;

const MSL_TRIAD: &str = r#"
#include <metal_stdlib>
using namespace metal;

kernel void bench_triad(
    device const float4* a [[buffer(0)]],
    device const float4* b [[buffer(1)]],
    device float4* c [[buffer(2)]],
    device const uint* params [[buffer(3)]],
    uint gid [[thread_position_in_grid]]
) {
    uint n = params[0];
    uint stride = params[1];
    for (uint i = gid; i < n; i += stride) {
        c[i] = a[i] + 2.0f * b[i];
    }
}
"#;

const MSL_FP32_FMA: &str = r#"
#include <metal_stdlib>
using namespace metal;

kernel void bench_fp32_fma(
    device const float* inp [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]
) {
    uint idx = gid & 1023u;
    float x = inp[idx];
    float m = inp[idx + 1024u];
    float c = inp[idx + 2048u];
    float a0 = x + 0.1f;
    float a1 = x + 0.2f;
    float a2 = x + 0.3f;
    float a3 = x + 0.4f;
    float a4 = x + 0.5f;
    float a5 = x + 0.6f;
    float a6 = x + 0.7f;
    float a7 = x + 0.8f;
    for (uint i = 0u; i < 512u; ++i) {
        a0 = fma(a0, m, c); a1 = fma(a1, m, c); a2 = fma(a2, m, c); a3 = fma(a3, m, c);
        a4 = fma(a4, m, c); a5 = fma(a5, m, c); a6 = fma(a6, m, c); a7 = fma(a7, m, c);
        a0 = fma(a0, m, c); a1 = fma(a1, m, c); a2 = fma(a2, m, c); a3 = fma(a3, m, c);
        a4 = fma(a4, m, c); a5 = fma(a5, m, c); a6 = fma(a6, m, c); a7 = fma(a7, m, c);
        a0 = fma(a0, m, c); a1 = fma(a1, m, c); a2 = fma(a2, m, c); a3 = fma(a3, m, c);
        a4 = fma(a4, m, c); a5 = fma(a5, m, c); a6 = fma(a6, m, c); a7 = fma(a7, m, c);
        a0 = fma(a0, m, c); a1 = fma(a1, m, c); a2 = fma(a2, m, c); a3 = fma(a3, m, c);
        a4 = fma(a4, m, c); a5 = fma(a5, m, c); a6 = fma(a6, m, c); a7 = fma(a7, m, c);
    }
    out[gid] = a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7;
}
"#;

const MSL_SRAM_CHASE: &str = r#"
#include <metal_stdlib>
using namespace metal;

kernel void bench_sram_chase(
    device const uint* init_perm [[buffer(0)]],
    device uint* out [[buffer(1)]],
    device const uint* params [[buffer(2)]],
    uint tid [[thread_index_in_threadgroup]]
) {
    threadgroup uint table[1024];
    if (tid == 0u) {
        for (uint i = 0u; i < 1024u; ++i) {
            table[i] = init_perm[i];
        }
        uint steps = params[0];
        uint idx = 0u;
        for (uint s = 0u; s < steps; ++s) {
            idx = table[idx];
        }
        out[0] = idx;
    }
}
"#;

const MSL_DRAM_CHASE: &str = r#"
#include <metal_stdlib>
using namespace metal;

kernel void bench_dram_chase(
    device const uint* chain [[buffer(0)]],
    device uint* out [[buffer(1)]],
    device const uint* params [[buffer(2)]],
    uint gid [[thread_position_in_grid]]
) {
    if (gid == 0u) {
        uint steps = params[0];
        uint idx = 0u;
        for (uint s = 0u; s < steps; ++s) {
            idx = chain[idx];
        }
        out[0] = idx;
    }
}
"#;

const MSL_SIMDGROUP_MMA: &str = r#"
#include <metal_stdlib>
#include <metal_simdgroup_matrix>
using namespace metal;

kernel void bench_simdgroup_mma(
    device const float* inp [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint sg_id [[simdgroup_index_in_threadgroup]],
    uint sg_per_tg [[simdgroups_per_threadgroup]],
    uint lane [[thread_index_in_simdgroup]]
) {
    threadgroup float scratch[8 * 64];
    simdgroup_float8x8 a0, a1, b0, b1;
    simdgroup_float8x8 c0, c1, c2, c3;
    simdgroup_load(a0, inp, 8);
    simdgroup_load(a1, inp + 64, 8);
    simdgroup_load(b0, inp + 128, 8);
    simdgroup_load(b1, inp + 192, 8);
    simdgroup_load(c0, inp + 256, 8);
    simdgroup_load(c1, inp + 320, 8);
    simdgroup_load(c2, inp + 384, 8);
    simdgroup_load(c3, inp + 448, 8);

    for (uint i = 0u; i < 512u; ++i) {
        simdgroup_multiply_accumulate(c0, a0, b0, c0);
        simdgroup_multiply_accumulate(c1, a0, b1, c1);
        simdgroup_multiply_accumulate(c2, a1, b0, c2);
        simdgroup_multiply_accumulate(c3, a1, b1, c3);
    }

    threadgroup float* sg_buf = scratch + sg_id * 64u;
    float acc = 0.0f;

    simdgroup_store(c0, sg_buf, 8);
    simdgroup_barrier(mem_flags::mem_threadgroup);
    if (lane < 32u) {
        acc += sg_buf[lane] + sg_buf[lane + 32u];
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);

    simdgroup_store(c1, sg_buf, 8);
    simdgroup_barrier(mem_flags::mem_threadgroup);
    if (lane < 32u) {
        acc += sg_buf[lane] + sg_buf[lane + 32u];
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);

    simdgroup_store(c2, sg_buf, 8);
    simdgroup_barrier(mem_flags::mem_threadgroup);
    if (lane < 32u) {
        acc += sg_buf[lane] + sg_buf[lane + 32u];
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);

    simdgroup_store(c3, sg_buf, 8);
    simdgroup_barrier(mem_flags::mem_threadgroup);
    if (lane < 32u) {
        acc += sg_buf[lane] + sg_buf[lane + 32u];
    }

    float sg_sum = simd_sum(acc);
    if (lane == 0u) {
        out[tg_id * sg_per_tg + sg_id] = sg_sum;
    }
}
"#;

const MSL_NA_FP16: &str = r#"
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;

struct NaFp16Args {
    device half* a;
    device half* b;
    device half* c;
    uint m;
    uint n;
    uint k;
};

kernel void bench_na_fp16(
    constant NaFp16Args& args [[buffer(0)]],
    uint2 tgid [[threadgroup_position_in_grid]],
    uint2 tgs [[threadgroups_per_grid]]
) {
    constexpr uint GROUP_M = 8u;
    uint num_n = tgs.x;
    uint num_m = tgs.y;
    uint linear = tgid.y * num_n + tgid.x;
    uint tiles_per_group = GROUP_M * num_n;
    uint group_id = linear / tiles_per_group;
    uint first_m = group_id * GROUP_M;
    uint group_size_m = min(GROUP_M, num_m - first_m);
    uint in_group = linear - group_id * tiles_per_group;
    uint tile_m_idx = first_m + (in_group % group_size_m);
    uint tile_n_idx = in_group / group_size_m;

    int row = int(tile_m_idx * 128u);
    int col = int(tile_n_idx * 64u);

    auto tA = tensor<device half, dextents<int32_t, 2>, tensor_inline>(
        args.a, dextents<int32_t, 2>(int(args.k), int(args.m)));
    auto tB = tensor<device half, dextents<int32_t, 2>, tensor_inline>(
        args.b, dextents<int32_t, 2>(int(args.n), int(args.k)));
    auto tC = tensor<device half, dextents<int32_t, 2>, tensor_inline>(
        args.c, dextents<int32_t, 2>(int(args.n), int(args.m)));

    constexpr auto desc = matmul2d_descriptor(
        128,
        64,
        static_cast<int>(dynamic_extent),
        false,
        false,
        false,
        matmul2d_descriptor::mode::multiply);
    matmul2d<desc, execution_simdgroups<4>> op;

    auto sA = tA.slice<dynamic_extent, 128>(0, row);
    auto sB = tB.slice<64, dynamic_extent>(col, 0);
    auto sC = tC.slice<64, 128>(col, row);
    op.run(sA, sB, sC);
}
"#;

const MSL_NA_INT8: &str = r#"
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;

struct NaInt8Args {
    device int8_t* a;
    device int8_t* b;
    device int32_t* c;
    uint m;
    uint n;
    uint k;
};

kernel void bench_na_int8(
    constant NaInt8Args& args [[buffer(0)]],
    uint2 tgid [[threadgroup_position_in_grid]],
    uint2 tgs [[threadgroups_per_grid]]
) {
    constexpr uint GROUP_M = 16u;
    uint num_n = tgs.x;
    uint num_m = tgs.y;
    uint linear = tgid.y * num_n + tgid.x;
    uint tiles_per_group = GROUP_M * num_n;
    uint group_id = linear / tiles_per_group;
    uint first_m = group_id * GROUP_M;
    uint group_size_m = min(GROUP_M, num_m - first_m);
    uint in_group = linear - group_id * tiles_per_group;
    uint tile_m_idx = first_m + (in_group % group_size_m);
    uint tile_n_idx = in_group / group_size_m;

    int row = int(tile_m_idx * 64u);
    int col = int(tile_n_idx * 128u);

    auto tA = tensor<device int8_t, dextents<int32_t, 2>, tensor_inline>(
        args.a, dextents<int32_t, 2>(int(args.k), int(args.m)));
    auto tB = tensor<device int8_t, dextents<int32_t, 2>, tensor_inline>(
        args.b, dextents<int32_t, 2>(int(args.n), int(args.k)));
    auto tC = tensor<device int32_t, dextents<int32_t, 2>, tensor_inline>(
        args.c, dextents<int32_t, 2>(int(args.n), int(args.m)));

    constexpr auto desc = matmul2d_descriptor(
        64,
        128,
        static_cast<int>(dynamic_extent),
        false,
        false,
        false,
        matmul2d_descriptor::mode::multiply);
    matmul2d<desc, execution_simdgroups<4>> op;

    auto sA = tA.slice<dynamic_extent, 64>(0, row);
    auto sB = tB.slice<128, dynamic_extent>(col, 0);
    auto sC = tC.slice<128, 64>(col, row);
    op.run(sA, sB, sC);
}
"#;

const MSL_NA_FP32_RLX: &str = r#"
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;

struct NaFp32Args {
    device float* a;
    device float* b;
    device float* c;
    uint m;
    uint n;
    uint k;
};

kernel void bench_na_fp32_rlx(
    constant NaFp32Args& args [[buffer(0)]],
    uint2 tgid [[threadgroup_position_in_grid]],
    uint2 tgs [[threadgroups_per_grid]]
) {
    constexpr uint GROUP_M = 8u;
    uint num_n = tgs.x;
    uint num_m = tgs.y;
    uint linear = tgid.y * num_n + tgid.x;
    uint tiles_per_group = GROUP_M * num_n;
    uint group_id = linear / tiles_per_group;
    uint first_m = group_id * GROUP_M;
    uint group_size_m = min(GROUP_M, num_m - first_m);
    uint in_group = linear - group_id * tiles_per_group;
    uint tile_m_idx = first_m + (in_group % group_size_m);
    uint tile_n_idx = in_group / group_size_m;

    int row = int(tile_m_idx * 64u);
    int col = int(tile_n_idx * 128u);

    auto tA = tensor<device float, dextents<int32_t, 2>, tensor_inline>(
        args.a, dextents<int32_t, 2>(int(args.k), int(args.m)));
    auto tB = tensor<device float, dextents<int32_t, 2>, tensor_inline>(
        args.b, dextents<int32_t, 2>(int(args.n), int(args.k)));
    auto tC = tensor<device float, dextents<int32_t, 2>, tensor_inline>(
        args.c, dextents<int32_t, 2>(int(args.n), int(args.m)));

    constexpr auto desc = matmul2d_descriptor(
        64,
        128,
        static_cast<int>(dynamic_extent),
        false,
        false,
        true,
        matmul2d_descriptor::mode::multiply);
    matmul2d<desc, execution_simdgroups<4>> op;

    auto sA = tA.slice<dynamic_extent, 64>(0, row);
    auto sB = tB.slice<128, dynamic_extent>(col, 0);
    auto sC = tC.slice<128, 64>(col, row);
    op.run(sA, sB, sC);
}
"#;

const MSL_SFU_EXP2: &str = r#"
#include <metal_stdlib>
using namespace metal;

kernel void bench_sfu_exp2(
    device const float* inp [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]
) {
    float base = inp[gid & 1023u] - float(gid & 255u) * 1.0e-5f;
    float x0 = base - 0.01f;
    float x1 = base - 0.02f;
    float x2 = base - 0.03f;
    float x3 = base - 0.04f;
    float x4 = base - 0.05f;
    float x5 = base - 0.06f;
    float x6 = base - 0.07f;
    float x7 = base - 0.08f;
    for (uint i = 0u; i < 512u; ++i) {
        x0 = fast::exp2(x0 * 0.001f - 0.5f);
        x1 = fast::exp2(x1 * 0.001f - 0.5f);
        x2 = fast::exp2(x2 * 0.001f - 0.5f);
        x3 = fast::exp2(x3 * 0.001f - 0.5f);
        x4 = fast::exp2(x4 * 0.001f - 0.5f);
        x5 = fast::exp2(x5 * 0.001f - 0.5f);
        x6 = fast::exp2(x6 * 0.001f - 0.5f);
        x7 = fast::exp2(x7 * 0.001f - 0.5f);
    }
    out[gid] = x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7;
}
"#;

/// Single-root-pointer (`[[buffer(0)]]`) argument block shared by `bench_na_fp16`, `bench_na_int8`,
/// and `bench_na_fp32_rlx`.
#[repr(C)]
#[derive(Clone, Copy)]
struct NaGemmRootArgs {
    a_ptr: u64,
    b_ptr: u64,
    c_ptr: u64,
    m: u32,
    n: u32,
    k: u32,
    _pad: u32,
}

const _: () = {
    use core::mem::offset_of;
    let _: [(); 40] = [(); core::mem::size_of::<NaGemmRootArgs>()];
    let _: [(); 0] = [(); offset_of!(NaGemmRootArgs, a_ptr)];
    let _: [(); 8] = [(); offset_of!(NaGemmRootArgs, b_ptr)];
    let _: [(); 16] = [(); offset_of!(NaGemmRootArgs, c_ptr)];
    let _: [(); 24] = [(); offset_of!(NaGemmRootArgs, m)];
    let _: [(); 28] = [(); offset_of!(NaGemmRootArgs, n)];
    let _: [(); 32] = [(); offset_of!(NaGemmRootArgs, k)];
    let _: [(); 36] = [(); offset_of!(NaGemmRootArgs, _pad)];
};

// SAFETY: Integer fields accept all bit patterns. Layout assertions above
// account for every byte, including the explicit trailing pad.
unsafe impl crate::abi::Pod for NaGemmRootArgs {}

fn probe_narrow_error(err: Narrowed) -> SiliconError {
    SiliconError::ProbeCalibrationFailed(ErrorMsg::from_fmt(format_args!(
        "Metal probe parameter outside kernel limits: {err}"
    )))
}

fn probe_range_error() -> SiliconError {
    SiliconError::ProbeCalibrationFailed(ErrorMsg::from_str_trunc(
        "Metal probe buffer extent or parameter outside kernel limits",
    ))
}

impl NaGemmRootArgs {
    fn buffer(
        device: &MetalDevice,
        resident: [&MetalBuffer; 3],
    ) -> Result<MetalBuf<Self>, SiliconError> {
        let [a_ptr, b_ptr, c_ptr] = resident.map(MetalBuffer::gpu_address);
        if a_ptr == 0 || b_ptr == 0 || c_ptr == 0 {
            return Err(SiliconError::MetalBufferFailed(ErrorMsg::from_str_trunc(
                "Metal GEMM requires nonzero GPU addresses for all three buffers",
            )));
        }
        let dim = NA_DIM.narrow::<u32>().map_err(probe_narrow_error)?;
        device.new_typed_buffer_from_slice(&[Self {
            a_ptr,
            b_ptr,
            c_ptr,
            m: dim,
            n: dim,
            k: dim,
            _pad: 0,
        }])
    }
}

/// Measured live Metal GPU capabilities, raw benchmark summary, and calibrated
/// `blaze-hw-probe` [`HardwareProfile`].
#[derive(Clone, Copy)]
pub struct LiveMetalProbeReport {
    pub device: MetalDeviceInfo,
    pub profile: HardwareProfile,
    pub peak_bandwidth_gbps: f64,
    pub peak_fp32_tflops: f64,
    pub peak_matrix_tflops: f64,
    pub peak_na_fp16_tflops: f64,
    pub peak_na_int8_tops: f64,
    pub peak_na_fp32_relaxed_tflops: f64,
    pub peak_sfu_gexp2_per_sec: f64,
    pub dispatch_overhead_ns: u64,
    pub dram_latency_ns: f64,
    pub sram_latency_ns: f64,
}

#[inline]
fn gpu_elapsed_ns(timing: MetalDispatchTiming) -> Result<u64, SiliconError> {
    if timing.gpu_elapsed_ns == 0 {
        return Err(SiliconError::ProbeCalibrationFailed(ErrorMsg::from_str_trunc(
            "Metal probe completed without a measurable GPU duration",
        )));
    }
    Ok(timing.gpu_elapsed_ns)
}

#[inline]
fn round_positive_f64_to_u32(val: f64) -> u32 {
    if let Some(positive) = FiniteF64::new(val).filter(|v| v.get() > 0.0) {
        let rounded = positive.get() + 0.5;
        trunc_u32(rounded).unwrap_or(u32::MAX)
    } else {
        0
    }
}

/// Measures live Metal 4.0 Neural Accelerator peak FP16 (TFLOPS) and INT8→INT32 (TOPS) throughput
/// using `mpp::tensor_ops::matmul2d` on `4096×4096×4096` GEMM with L2 2D group swizzle.
pub fn probe_metal4_neural_accel(device: &MetalDevice) -> Result<(f64, f64), SiliconError> {
    let elem_count = NA_DIM * NA_DIM;

    // 6a. FP16 (`half × half -> half`), 128×64 tile, 4 simdgroups, L2 group_m = 8.
    let fp16_kernel =
        device.compile_msl_with_version(MSL_NA_FP16, "bench_na_fp16", MetalLanguageVersion::V4_0)?;
    let mut fp16_a = device.new_buffer_shared(elem_count * 2)?;
    let mut fp16_b = device.new_buffer_shared(elem_count * 2)?;
    let fp16_c = device.new_buffer_shared(elem_count * 2)?;
    fp16_a.try_as_mut_slice::<u16>()?.fill(NA_FP16_INIT_BITS);
    fp16_b.try_as_mut_slice::<u16>()?.fill(NA_FP16_INIT_BITS);

    let fp16_resident = [&fp16_a, &fp16_b, &fp16_c];
    let fp16_root = NaGemmRootArgs::buffer(device, fp16_resident)?;
    let fp16_tgs = [NA_DIM / NA_FP16_TILE_N, NA_DIM / NA_FP16_TILE_M, 1];
    let fp16_tpg = [NA_THREADS_PER_TG, 1, 1];
    for _ in 0..NA_WARMUP_RUNS {
        device.dispatch_root(
            &fp16_kernel,
            fp16_root.raw_buffer_ref(),
            &fp16_resident,
            fp16_tgs,
            fp16_tpg,
        )?;
    }
    let mut fp16_best_ns = u64::MAX;
    for _ in 0..NA_TIMED_RUNS {
        let t = device.dispatch_root(
            &fp16_kernel,
            fp16_root.raw_buffer_ref(),
            &fp16_resident,
            fp16_tgs,
            fp16_tpg,
        )?;
        fp16_best_ns = fp16_best_ns.min(gpu_elapsed_ns(t)?);
    }
    let peak_na_fp16_tflops = counter_f64(NA_TOTAL_OPS) / (counter_f64(fp16_best_ns) * 1_000.0);

    // Release FP16 buffers before allocating INT8/INT32 buffers to bound peak footprint.
    drop(fp16_root);
    drop(fp16_a);
    drop(fp16_b);
    drop(fp16_c);

    // 6b. INT8→INT32 (`int8_t × int8_t -> int32_t`), 64×64 tile, 4 simdgroups, L2 group_m = 8.
    let int8_kernel =
        device.compile_msl_with_version(MSL_NA_INT8, "bench_na_int8", MetalLanguageVersion::V4_0)?;
    let mut int8_a = device.new_buffer_shared(elem_count)?;
    let mut int8_b = device.new_buffer_shared(elem_count)?;
    let int8_c = device.new_buffer_shared(elem_count * 4)?;
    int8_a.try_as_mut_slice::<i8>()?.fill(1i8);
    int8_b.try_as_mut_slice::<i8>()?.fill(1i8);

    let int8_resident = [&int8_a, &int8_b, &int8_c];
    let int8_root = NaGemmRootArgs::buffer(device, int8_resident)?;
    let int8_tgs = [NA_DIM / NA_INT8_TILE_N, NA_DIM / NA_INT8_TILE_M, 1];
    let int8_tpg = [NA_THREADS_PER_TG, 1, 1];
    for _ in 0..NA_WARMUP_RUNS {
        device.dispatch_root(
            &int8_kernel,
            int8_root.raw_buffer_ref(),
            &int8_resident,
            int8_tgs,
            int8_tpg,
        )?;
    }
    let mut int8_best_ns = u64::MAX;
    for _ in 0..NA_TIMED_RUNS {
        let t = device.dispatch_root(
            &int8_kernel,
            int8_root.raw_buffer_ref(),
            &int8_resident,
            int8_tgs,
            int8_tpg,
        )?;
        int8_best_ns = int8_best_ns.min(gpu_elapsed_ns(t)?);
    }
    let peak_na_int8_tops = counter_f64(NA_TOTAL_OPS) / (counter_f64(int8_best_ns) * 1_000.0);

    Ok((peak_na_fp16_tflops, peak_na_int8_tops))
}

/// Measures live Metal 4.0 Neural Accelerator relaxed-precision FP32 (`float × float -> float`,
/// `relaxed_precision = true`) peak throughput (TFLOPS) using `mpp::tensor_ops::matmul2d` on
/// `4096×4096×4096` GEMM with `128×64` tiles, 4 simdgroups, and L2 2D group swizzle (`group_m = 8`).
pub fn probe_metal4_fp32_relaxed(device: &MetalDevice) -> Result<f64, SiliconError> {
    let elem_count = NA_DIM * NA_DIM;

    // 6c. FP32 relaxed (`float × float -> float`), 128×64 tile, 4 simdgroups, L2 group_m = 8.
    let fp32_kernel = device.compile_msl_with_version(
        MSL_NA_FP32_RLX,
        "bench_na_fp32_rlx",
        MetalLanguageVersion::V4_0,
    )?;
    let mut fp32_a = device.new_buffer_shared(elem_count * 4)?;
    let mut fp32_b = device.new_buffer_shared(elem_count * 4)?;
    let fp32_c = device.new_buffer_shared(elem_count * 4)?;
    fp32_a.try_as_mut_slice::<f32>()?.fill(NA_FP32_INIT_VAL);
    fp32_b.try_as_mut_slice::<f32>()?.fill(NA_FP32_INIT_VAL);

    let fp32_resident = [&fp32_a, &fp32_b, &fp32_c];
    let fp32_root = NaGemmRootArgs::buffer(device, fp32_resident)?;
    let fp32_tgs = [NA_DIM / NA_FP32_RLX_TILE_N, NA_DIM / NA_FP32_RLX_TILE_M, 1];
    let fp32_tpg = [NA_THREADS_PER_TG, 1, 1];
    for _ in 0..NA_WARMUP_RUNS {
        device.dispatch_root(
            &fp32_kernel,
            fp32_root.raw_buffer_ref(),
            &fp32_resident,
            fp32_tgs,
            fp32_tpg,
        )?;
    }
    let mut fp32_best_ns = u64::MAX;
    for _ in 0..NA_FP32_RLX_TIMED_RUNS {
        let t = device.dispatch_root(
            &fp32_kernel,
            fp32_root.raw_buffer_ref(),
            &fp32_resident,
            fp32_tgs,
            fp32_tpg,
        )?;
        fp32_best_ns = fp32_best_ns.min(gpu_elapsed_ns(t)?);
    }
    let peak_na_fp32_relaxed_tflops = counter_f64(NA_TOTAL_OPS) / (counter_f64(fp32_best_ns) * 1_000.0);

    // Release 3 × 64 MiB FP32 buffers immediately to keep peak footprint bounded.
    drop(fp32_root);
    drop(fp32_a);
    drop(fp32_b);
    drop(fp32_c);

    Ok(peak_na_fp32_relaxed_tflops)
}

/// Populates a single full-period cyclic permutation over a power-of-two slot count
/// spaced by `stride` elements using a Hull-Dobell LCG (`a % 4 == 1`, odd `c`).
fn fill_full_period_cycle(buf: &mut [u32], stride: usize) -> Result<(), SiliconError> {
    if stride == 0 || buf.len() % stride != 0 {
        return Err(probe_range_error());
    }
    // Once the entire buffer fits u32, every masked slot times stride fits too.
    let len = buf.len().narrow::<u32>().map_err(probe_narrow_error)?;
    let stride_words = stride.narrow::<u32>().map_err(probe_narrow_error)?;
    let slots = len / stride_words;
    if !slots.is_power_of_two() {
        return Err(probe_range_error());
    }
    for (k, slot) in (0..slots).zip(buf.iter_mut().step_by(stride)) {
        let next = k.wrapping_mul(1_664_525).wrapping_add(1_013_904_223) & (slots - 1);
        *slot = next * stride_words;
    }
    Ok(())
}

/// Runs all seven live Metal compute microbenchmarks on `device` (six MSL 2.4 probes including
/// SFU `fast::exp2` plus Metal 4.0 Neural Accelerator FP16, INT8, and relaxed FP32
/// `mpp::tensor_ops::matmul2d`) and calibrates a real [`HardwareProfile`] via
/// `blaze_hw_probe::calibrate_profile`.
pub fn probe_metal_gpu(device: &MetalDevice) -> Result<LiveMetalProbeReport, SiliconError> {
    let device_info = device.info();

    let mut measurements = [ProbeMeasurement {
        kind: ProbeKind::LaunchOverhead,
        elapsed_ns: 1,
        bytes_moved: 0,
        flops_done: 0,
    }; BW_WORKING_SETS.len() + 5];
    let [launch, bandwidth @ .., compute, sram, l2, dram] = &mut measurements;

    // 1. Dispatch overhead: median of 64 no-op kernel dispatches.
    let noop_kernel = device.compile_msl(MSL_NOOP, "bench_noop")?;
    let noop_out = device.new_buffer_shared(16)?;
    let noop_bufs = [&noop_out];
    for _ in 0..4 {
        device.dispatch_buffers(&noop_kernel, &noop_bufs, [1, 1, 1], [1, 1, 1])?;
    }
    let mut dispatch_samples = [0u64; DISPATCH_ITERS];
    for slot in &mut dispatch_samples {
        let t = device.dispatch_buffers(&noop_kernel, &noop_bufs, [1, 1, 1], [1, 1, 1])?;
        *slot = gpu_elapsed_ns(t)?;
    }
    dispatch_samples.sort_unstable();
    let dispatch_overhead_ns =
        *dispatch_samples.get(DISPATCH_ITERS / 2).ok_or_else(probe_range_error)?;
    *launch = ProbeMeasurement {
        kind: ProbeKind::LaunchOverhead,
        elapsed_ns: dispatch_overhead_ns,
        bytes_moved: 0,
        flops_done: 0,
    };

    // 2. Streaming float4 triad memory bandwidth across 64 KiB, 1 MiB, 16 MiB, 64 MiB.
    let triad_kernel = device.compile_msl(MSL_TRIAD, "bench_triad")?;
    let max_ws = *BW_WORKING_SETS.iter().max().ok_or_else(probe_range_error)?;
    let mut buf_a = device.new_buffer_shared(max_ws)?;
    let mut buf_b = device.new_buffer_shared(max_ws)?;
    let buf_c = device.new_buffer_shared(max_ws)?;
    let mut triad_params = device.new_buffer_shared(16)?;

    buf_a.try_as_mut_slice::<f32>()?.fill(1.0f32);
    buf_b.try_as_mut_slice::<f32>()?.fill(0.5f32);

    let triad_tg = 256usize.min(triad_kernel.max_total_threads_per_threadgroup().max(1));
    let mut peak_bandwidth_gbps: f64 = 0.0;

    for (&ws, measurement) in BW_WORKING_SETS.iter().zip(bandwidth.iter_mut()) {
        let n_float4 = ws / 16;
        let groups = (n_float4 / triad_tg).clamp(1, 16_384);
        let total_threads = groups * triad_tg;
        {
            let [count, stride, _, _] = triad_params.try_as_mut_slice::<u32>()? else {
                return Err(probe_range_error());
            };
            *count = n_float4.narrow::<u32>().map_err(probe_narrow_error)?;
            *stride = total_threads.narrow::<u32>().map_err(probe_narrow_error)?;
        }
        let bufs = [&buf_a, &buf_b, &buf_c, &triad_params];
        // Warmup run.
        device.dispatch_buffers(&triad_kernel, &bufs, [groups, 1, 1], [triad_tg, 1, 1])?;

        let mut best_ns = u64::MAX;
        for _ in 0..3 {
            let t =
                device.dispatch_buffers(&triad_kernel, &bufs, [groups, 1, 1], [triad_tg, 1, 1])?;
            best_ns = best_ns.min(gpu_elapsed_ns(t)?);
        }
        let ws = ws.widen_to::<u64>();
        let bytes_moved = ws.saturating_mul(3);
        let gbps = counter_f64(bytes_moved) / counter_f64(best_ns);
        if gbps > peak_bandwidth_gbps {
            peak_bandwidth_gbps = gbps;
        }
        *measurement = ProbeMeasurement {
            kind: ProbeKind::BandwidthSweep { working_set_bytes: ws, stride_bytes: 16 },
            elapsed_ns: best_ns,
            bytes_moved,
            flops_done: (ws / 4).saturating_mul(2),
        };
    }

    // Release large triad buffers before allocating pointer-chase working sets.
    drop(buf_a);
    drop(buf_b);
    drop(buf_c);

    // 3. FP32 compute throughput: 8-way independent FMA loop across 262,144 threads.
    let fp32_kernel = device.compile_msl(MSL_FP32_FMA, "bench_fp32_fma")?;
    let mut fp32_in = device.new_buffer_shared(3072 * 4)?;
    let fp32_out = device.new_buffer_shared(FP32_THREADS * 4)?;
    {
        let mut chunks = fp32_in.try_as_mut_slice::<f32>()?.chunks_exact_mut(1024);
        let (Some(x), Some(m), Some(c), None) =
            (chunks.next(), chunks.next(), chunks.next(), chunks.next())
        else {
            return Err(probe_range_error());
        };
        for (i, slot) in (0u16..=u16::MAX).zip(x.iter_mut()) {
            *slot = 0.5 + f32::from(i) * 0.0001;
        }
        m.fill(1.000_001f32);
        c.fill(0.000_001f32);
    }

    let fp32_tg = 256usize.min(fp32_kernel.max_total_threads_per_threadgroup().max(1));
    let fp32_groups = (FP32_THREADS / fp32_tg).max(1);
    let fp32_actual_threads = (fp32_groups * fp32_tg).widen_to::<u64>();
    let fp32_bufs = [&fp32_in, &fp32_out];

    // Warmup runs.
    for _ in 0..FP32_WARMUP_RUNS {
        device.dispatch_buffers(&fp32_kernel, &fp32_bufs, [fp32_groups, 1, 1], [fp32_tg, 1, 1])?;
    }

    let mut fp32_best_ns = u64::MAX;
    for _ in 0..FP32_RUNS {
        let t =
            device.dispatch_buffers(&fp32_kernel, &fp32_bufs, [fp32_groups, 1, 1], [fp32_tg, 1, 1])?;
        fp32_best_ns = fp32_best_ns.min(gpu_elapsed_ns(t)?);
    }
    let fp32_total_flops = fp32_actual_threads.saturating_mul(u64::from(FP32_FLOPS_PER_THREAD));
    let peak_fp32_tflops = counter_f64(fp32_total_flops) / (counter_f64(fp32_best_ns) * 1_000.0);

    *compute = ProbeMeasurement {
        kind: ProbeKind::ComputeRoofline { flops_per_elem: FP32_FLOPS_PER_THREAD },
        elapsed_ns: fp32_best_ns,
        bytes_moved: fp32_actual_threads.saturating_mul(4),
        flops_done: fp32_total_flops,
    };

    let warp_lanes = fp32_kernel.thread_execution_width().max(1).narrow::<u16>()
        .map_err(probe_narrow_error)?;
    drop(fp32_in);
    drop(fp32_out);

    // 4a. Threadgroup SRAM pointer-chase latency (1024-entry cyclic permutation in `threadgroup uint`).
    let sram_kernel = device.compile_msl(MSL_SRAM_CHASE, "bench_sram_chase")?;
    let mut sram_perm = device.new_buffer_shared(SRAM_PERM_LEN * 4)?;
    let chase_out = device.new_buffer_shared(16)?;
    let mut chase_params = device.new_buffer_shared(16)?;
    fill_full_period_cycle(sram_perm.try_as_mut_slice::<u32>()?, 1)?;
    *chase_params.try_as_mut_slice::<u32>()?.first_mut().ok_or_else(probe_range_error)? =
        SRAM_CHASE_STEPS;

    let sram_bufs = [&sram_perm, &chase_out, &chase_params];
    device.dispatch_buffers(&sram_kernel, &sram_bufs, [1, 1, 1], [1, 1, 1])?;
    let mut sram_best_ns = u64::MAX;
    for _ in 0..3 {
        let t = device.dispatch_buffers(&sram_kernel, &sram_bufs, [1, 1, 1], [1, 1, 1])?;
        sram_best_ns = sram_best_ns.min(gpu_elapsed_ns(t)?);
    }
    let sram_latency_ns = counter_f64(sram_best_ns) / f64::from(SRAM_CHASE_STEPS);
    *sram = ProbeMeasurement {
        kind: ProbeKind::LatencyLadder { working_set_bytes: (SRAM_PERM_LEN * 4).widen_to::<u64>() },
        elapsed_ns: sram_best_ns,
        bytes_moved: u64::from(SRAM_CHASE_STEPS).saturating_mul(8),
        flops_done: 0,
    };

    // 4b. Cache-tier (256 KiB) and DRAM-tier (16 MiB) device-memory pointer-chase latency.
    let dram_kernel = device.compile_msl(MSL_DRAM_CHASE, "bench_dram_chase")?;

    let mut l2_chain = device.new_buffer_shared(L2_WORKING_SET)?;
    fill_full_period_cycle(l2_chain.try_as_mut_slice::<u32>()?, CACHE_LINE_U32_STRIDE)?;
    *chase_params.try_as_mut_slice::<u32>()?.first_mut().ok_or_else(probe_range_error)? =
        L2_CHASE_STEPS;
    let l2_bufs = [&l2_chain, &chase_out, &chase_params];
    device.dispatch_buffers(&dram_kernel, &l2_bufs, [1, 1, 1], [1, 1, 1])?;
    let mut l2_best_ns = u64::MAX;
    for _ in 0..3 {
        let t = device.dispatch_buffers(&dram_kernel, &l2_bufs, [1, 1, 1], [1, 1, 1])?;
        l2_best_ns = l2_best_ns.min(gpu_elapsed_ns(t)?);
    }
    *l2 = ProbeMeasurement {
        kind: ProbeKind::LatencyLadder { working_set_bytes: L2_WORKING_SET.widen_to::<u64>() },
        elapsed_ns: l2_best_ns,
        bytes_moved: u64::from(L2_CHASE_STEPS).saturating_mul(8),
        flops_done: 0,
    };
    drop(l2_chain);

    let mut dram_chain = device.new_buffer_shared(DRAM_WORKING_SET)?;
    fill_full_period_cycle(dram_chain.try_as_mut_slice::<u32>()?, CACHE_LINE_U32_STRIDE)?;
    let dram_steps = DRAM_CHASE_STEPS.narrow::<u32>().map_err(probe_narrow_error)?;
    *chase_params.try_as_mut_slice::<u32>()?.first_mut().ok_or_else(probe_range_error)? = dram_steps;
    let dram_bufs = [&dram_chain, &chase_out, &chase_params];
    device.dispatch_buffers(&dram_kernel, &dram_bufs, [1, 1, 1], [1, 1, 1])?;
    let mut dram_best_ns = u64::MAX;
    for _ in 0..3 {
        let t = device.dispatch_buffers(&dram_kernel, &dram_bufs, [1, 1, 1], [1, 1, 1])?;
        dram_best_ns = dram_best_ns.min(gpu_elapsed_ns(t)?);
    }
    let dram_latency_ns = counter_f64(dram_best_ns) / f64::from(dram_steps);
    *dram = ProbeMeasurement {
        kind: ProbeKind::LatencyLadder { working_set_bytes: DRAM_WORKING_SET.widen_to::<u64>() },
        elapsed_ns: dram_best_ns,
        bytes_moved: u64::from(dram_steps).saturating_mul(8),
        flops_done: 0,
    };
    drop(dram_chain);

    // 5. Hardware `simdgroup_float8x8` matrix-unit throughput across 16,384 simdgroups (~34.36 GFLOP).
    let mat_kernel = device.compile_msl(MSL_SIMDGROUP_MMA, "bench_simdgroup_mma")?;
    let mut mat_in = device.new_buffer_shared(512 * 4)?;
    {
        let mut chunks = mat_in.try_as_mut_slice::<f32>()?.chunks_exact_mut(256);
        let (Some(ab), Some(acc), None) = (chunks.next(), chunks.next(), chunks.next()) else {
            return Err(probe_range_error());
        };
        for (i, slot) in (0u16..=u16::MAX).zip(ab.iter_mut()) {
            *slot = 0.01f32 + f32::from(i) * 0.000_01f32;
        }
        for (i, slot) in (0u16..=u16::MAX).zip(acc.iter_mut()) {
            *slot = 0.001f32 + f32::from(i) * 0.000_01f32;
        }
    }
    let mat_exec_width = mat_kernel.thread_execution_width().max(1);
    let mat_max_tg = mat_kernel.max_total_threads_per_threadgroup().max(mat_exec_width);
    let max_tg_for_scratch = mat_exec_width.saturating_mul(MATRIX_MAX_SG_PER_TG);
    let target_tg = 256usize.min(mat_max_tg).min(max_tg_for_scratch);
    let mat_tg = (target_tg / mat_exec_width).max(1) * mat_exec_width;
    let mat_sg_per_tg = (mat_tg / mat_exec_width).max(1);
    let mat_groups = (MATRIX_SIMDGROUPS / mat_sg_per_tg
        + usize::from(MATRIX_SIMDGROUPS % mat_sg_per_tg != 0))
        .max(1);
    let mat_actual_simdgroups = mat_groups * mat_sg_per_tg;
    let mat_out = device.new_buffer_shared(mat_actual_simdgroups * 4)?;
    let mat_bufs = [&mat_in, &mat_out];

    for _ in 0..MATRIX_WARMUP_RUNS {
        device.dispatch_buffers(&mat_kernel, &mat_bufs, [mat_groups, 1, 1], [mat_tg, 1, 1])?;
    }

    let mut mat_best_ns = u64::MAX;
    for _ in 0..MATRIX_RUNS {
        let t =
            device.dispatch_buffers(&mat_kernel, &mat_bufs, [mat_groups, 1, 1], [mat_tg, 1, 1])?;
        mat_best_ns = mat_best_ns.min(gpu_elapsed_ns(t)?);
    }
    let mat_total_flops = mat_actual_simdgroups.widen_to::<u64>().saturating_mul(MATRIX_FLOPS_PER_SIMDGROUP);
    let peak_matrix_tflops = counter_f64(mat_total_flops) / (counter_f64(mat_best_ns) * 1_000.0);
    drop(mat_in);
    drop(mat_out);

    let peak_matrix_tflops_u32 = round_positive_f64_to_u32(peak_matrix_tflops);

    // 6. Metal 4.0 Neural Accelerator FP16 (`128×64`), INT8→INT32 (`64×64`), and FP32 relaxed
    //    (`128×64`, `relaxed_precision = true`) peak throughput.
    let (peak_na_fp16_tflops, peak_na_int8_tops) = probe_metal4_neural_accel(device)?;
    let peak_na_fp32_relaxed_tflops = probe_metal4_fp32_relaxed(device)?;

    // 7. Special-function unit (`fast::exp2`) throughput: 512 iters × 8 independent lanes across
    //    262,144 threads (`1,073,741,824` `fast::exp2` ops per dispatch).
    let sfu_kernel = device.compile_msl(MSL_SFU_EXP2, "bench_sfu_exp2")?;
    let sfu_tg = 256usize.min(sfu_kernel.max_total_threads_per_threadgroup().max(1));
    let sfu_groups = (SFU_THREADS / sfu_tg).max(1);
    let sfu_actual_threads = sfu_groups * sfu_tg;
    let mut sfu_in = device.new_buffer_shared(1024 * 4)?;
    {
        let inp = sfu_in.try_as_mut_slice::<f32>()?;
        for (i, slot) in (0u16..=u16::MAX).zip(inp.iter_mut()) {
            *slot = -0.000_1f32 * f32::from(i);
        }
    }
    let sfu_out = device.new_buffer_shared(sfu_actual_threads * 4)?;
    let sfu_bufs = [&sfu_in, &sfu_out];

    for _ in 0..SFU_WARMUP_RUNS {
        device.dispatch_buffers(&sfu_kernel, &sfu_bufs, [sfu_groups, 1, 1], [sfu_tg, 1, 1])?;
    }
    let mut sfu_best_ns = u64::MAX;
    for _ in 0..SFU_RUNS {
        let t =
            device.dispatch_buffers(&sfu_kernel, &sfu_bufs, [sfu_groups, 1, 1], [sfu_tg, 1, 1])?;
        sfu_best_ns = sfu_best_ns.min(gpu_elapsed_ns(t)?);
    }
    let sfu_total_ops = sfu_actual_threads.widen_to::<u64>().saturating_mul(SFU_OPS_PER_THREAD);
    let peak_sfu_gexp2_per_sec = counter_f64(sfu_total_ops) / counter_f64(sfu_best_ns);
    drop(sfu_in);
    drop(sfu_out);

    let max_threads_per_group = device_info.max_threads_per_threadgroup.max(1).narrow::<u16>()
        .map_err(probe_narrow_error)?;
    let meta = DeviceMeta {
        warp_lanes,
        max_threads_per_group,
        max_regs_per_thread: 128,
        has_async_dma: false,
        has_warp_spec: false,
        unified_memory: device_info.has_unified_memory,
        has_explicit_sram: device_info.max_threadgroup_memory_bytes > 0,
        sram_word_bytes: 4,
        coalescing_bytes: 128,
        main_mem_bytes: if device_info.recommended_max_working_set_bytes > 0 {
            Some(device_info.recommended_max_working_set_bytes)
        } else {
            None
        },
        matrix_unit: Some(MatrixUnit {
            tile_m: 8,
            tile_n: 8,
            tile_k: 8,
            peak_tflops: peak_matrix_tflops_u32,
        }),
    };

    let mut profile = calibrate_profile(&measurements, meta)?;
    profile.try_set_neural_accelerator(NeuralAccelerator {
        peak_fp16_tflops: round_positive_f64_to_u32(peak_na_fp16_tflops),
        peak_int8_tops: round_positive_f64_to_u32(peak_na_int8_tops),
        preferred_tile_m: 128,
        preferred_tile_n: 64,
    }).map_err(|err| {
        SiliconError::ProbeCalibrationFailed(ErrorMsg::from_fmt(format_args!(
            "cannot record neural accelerator: {err}"
        )))
    })?;

    Ok(LiveMetalProbeReport {
        device: device_info,
        profile,
        peak_bandwidth_gbps,
        peak_fp32_tflops,
        peak_matrix_tflops,
        peak_na_fp16_tflops,
        peak_na_int8_tops,
        peak_na_fp32_relaxed_tflops,
        peak_sfu_gexp2_per_sec,
        dispatch_overhead_ns,
        dram_latency_ns,
        sram_latency_ns,
    })
}

#[test]
fn probe_rejects_missing_gpu_time_even_with_a_host_duration() {
    let mut timing = MetalDispatchTiming { gpu_elapsed_ns: 0, host_elapsed_ns: 500 };
    assert!(matches!(gpu_elapsed_ns(timing), Err(SiliconError::ProbeCalibrationFailed(_))));
    timing.gpu_elapsed_ns = 100;
    assert!(matches!(gpu_elapsed_ns(timing), Ok(100)));
}

#[test]
fn dram_chase_covers_the_reported_working_set() -> Result<(), SiliconError> {
    assert_eq!(DRAM_CHASE_STEPS * CACHE_LINE_U32_STRIDE * 4, DRAM_WORKING_SET);
    let mut chain = [0u32; 16 * CACHE_LINE_U32_STRIDE];
    fill_full_period_cycle(&mut chain, CACHE_LINE_U32_STRIDE)?;
    let mut index = 0;
    for step in 1..=16 {
        let next = *chain.get(index).ok_or_else(probe_range_error)?;
        index = next.widen_to::<usize>();
        assert_eq!(index % CACHE_LINE_U32_STRIDE, 0);
        assert_eq!(index == 0, step == 16);
    }
    Ok(())
}
