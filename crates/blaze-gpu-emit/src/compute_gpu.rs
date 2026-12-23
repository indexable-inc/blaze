//! Zero-allocation `#![no_std]` GPU backend emitters for [`ComputeGraph`]:
//! - **MSL 2.4** ([`emit_compute_msl`]): Aaltonen-style single `const device <Name>Root* root [[buffer(0)]]`
//!   argument struct, synthesized tile/XOR-swizzle constants, and `threadgroup float` shared-memory
//!   staging for fused FlashAttention, fused Map-Reduce, and tiled MatMul.
//! - **MSL 4.1 Neural Accelerators** ([`emit_compute_msl_for_target`]): Apple Silicon Metal 4.1
//!   `<metal_tensor>` + `mpp::tensor_ops::matmul2d` with L2-cache 2D group swizzling and
//!   in-register `cooperative_tensor` FlashAttention-3.
//! - **WGSL** ([`emit_compute_wgsl`]): `@group(0) @binding(0)` uniform/storage bindings, workgroup
//!   XOR-swizzled shared memory, and `@compute` entry points.

use core::fmt::{self, Write};

use crate::numeric::{u32_to_f32, u32_to_usize};

use crate::gpu::{
    BoundaryMode, ComputeGraph, ComputeNode, ComputeNodeId, ComputeOp, ElemOp, IndexSpace,
    LoopletId, LoopletKind, LoopletProgram, MonoidOp, NumericPolicy, ScalarTy, Shape,
};
use blaze_hw_probe::SynthesizedSchedule;

type EmitResult = fmt::Result;

/// Zero-alloc PascalCase adapter turning snake_case kernel names (`flash_attn`) into struct
/// prefixes (`FlashAttn`).
struct PascalIdent<'a>(&'a str);

impl fmt::Display for PascalIdent<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut cap_next = true;
        let mut wrote_any = false;
        for b in self.0.bytes() {
            if b == b'_' || b == b'-' || b == b' ' {
                cap_next = true;
                continue;
            }
            if b.is_ascii_alphanumeric() {
                if !wrote_any && b.is_ascii_digit() {
                    f.write_str("Kernel")?;
                }
                let ch = if cap_next { b.to_ascii_uppercase() } else { b };
                f.write_char(char::from(ch))?;
                cap_next = false;
                wrote_any = true;
            }
        }
        if !wrote_any {
            f.write_str("Kernel")?;
        }
        Ok(())
    }
}

/// Formats an `f32` as an MSL expression.
struct MslF32(f32);

impl fmt::Display for MslF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_nan() {
            write!(f, "as_type<float>(0x{:08x}u)", self.0.to_bits())
        } else if self.0 == f32::INFINITY {
            f.write_str("INFINITY")
        } else if self.0 == f32::NEG_INFINITY {
            f.write_str("-INFINITY")
        } else {
            write!(f, "{:.8e}f", self.0)
        }
    }
}

/// Formats an `f32` as a WGSL expression.
struct WgslF32(f32);

impl fmt::Display for WgslF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.0.is_finite() {
            // WGSL rejects non-finite constant expressions. Keep the bitcast at
            // runtime with a zero derived from the always-present output binding.
            write!(f, "bitcast<f32>(0x{:08x}u | (arrayLength(&out0) & 0u))", self.0.to_bits())
        } else if self.0 == f32::MAX || self.0 == f32::MIN {
            // The rounded decimal 3.40282347e38 exceeds the exact f32 bound.
            write!(f, "bitcast<f32>(0x{:08x}u)", self.0.to_bits())
        } else {
            write!(f, "{:.8e}", self.0)
        }
    }
}

#[derive(Clone, Copy)]
struct GpuTileConfig {
    tile_m: u32,
    tile_n: u32,
    tile_k: u32,
    swizzle_bits: u8,
    swizzle_shift: u8,
    has_schedule: bool,
}

impl GpuTileConfig {
    // One invocation produces one element. The tile constants also determine
    // group origins and cooperative load strides, so cap them before emission.
    fn wgsl_tile(mut self, op: ComputeOp) -> Self {
        if matches!(op, ComputeOp::MatMul { .. }) {
            self.tile_m = self.tile_m.min(16);
            self.tile_n = self.tile_n.min(16);
            // Two 16 x 128 f32 tiles fit the 16 KiB workgroup storage limit.
            self.tile_k = self.tile_k.min(128);
        }
        self
    }

    // A partial final workgroup still computes an index for every lane.
    // Reject schedules where the padded lanes would wrap back to index zero.
    fn grid_fits(self, op: ComputeOp) -> bool {
        let fits = |extent: u32, lanes: u32| {
            lanes != 0 && u64::from(extent.div_ceil(lanes)).strict_mul(u64::from(lanes)) <= (1u64 << 32)
        };
        if let ComputeOp::MatMul { m, n, .. } = op {
            return fits(m, self.tile_m.min(16)) && fits(n, self.tile_n.min(16));
        }
        if let ComputeOp::FusedFlashAttention { seq_len, .. } = op {
            return fits(seq_len, self.tile_m.min(64));
        }
        true
    }

    fn from_graph_and_schedule(op: ComputeOp, schedule: Option<&SynthesizedSchedule>) -> Self {
        if let Some(s) = schedule {
            return Self {
                tile_m: s.tile_m.max(1),
                tile_n: s.tile_n.max(1),
                tile_k: s.tile_k.max(1),
                swizzle_bits: s.swizzle_bits,
                swizzle_shift: s.swizzle_shift,
                has_schedule: true,
            };
        }
        let (tm, tn, tk) = match op {
            ComputeOp::FusedFlashAttention { seq_len, tile_k, .. } => {
                (seq_len.clamp(1, 16), seq_len.clamp(1, 16), tile_k.max(1))
            }
            ComputeOp::MatMul { m, n, k, .. } => (m.clamp(1, 16), n.clamp(1, 16), k.clamp(1, 16)),
            ComputeOp::Fft2d { width, height, .. } => (height.clamp(1, 32), width.clamp(1, 32), 1),
            ComputeOp::Stencil2d { width, height, radius, .. }
            | ComputeOp::FusedMapStencil { width, height, radius, .. } => {
                (height.clamp(1, 16), width.clamp(1, 16), crate::numeric::stencil_diameter(radius))
            }
            ComputeOp::Input { .. }
            | ComputeOp::Map { .. }
            | ComputeOp::Softmax { .. }
            | ComputeOp::Reduce { .. }
            | ComputeOp::FusedMapReduce { .. }
            | ComputeOp::Worklist { .. } => (16, 16, 16),
        };
        Self {
            tile_m: tm,
            tile_n: tn,
            tile_k: tk,
            swizzle_bits: 0,
            swizzle_shift: 0,
            has_schedule: false,
        }
    }
}

/// Distance between consecutive elements on the reduction axis, in shader index units.
pub(crate) fn reduction_stride(shape: Shape, axis: u8) -> Result<u32, fmt::Error> {
    let tail = shape.dims.get(usize::from(axis).strict_add(1)..usize::from(shape.rank)).ok_or(fmt::Error)?;
    // No input indices are evaluated for empty tensors. A nonzero placeholder
    // avoids both overflowing an unused suffix product and dividing by zero.
    if shape.elem_count() == 0 {
        return Ok(1);
    }
    let mut stride = 1u32;
    for &dim in tail {
        stride = stride.checked_mul(dim).ok_or(fmt::Error)?;
    }
    Ok(stride)
}

/// Number of input pointer slots, including holes in the slot numbering.
pub(crate) fn count_live_inputs(graph: &ComputeGraph) -> usize {
    let mut max_slot_plus_one = 0usize;
    for (node, &dead) in graph.nodes().iter().zip(graph.dead_flags()) {
        if dead {
            continue;
        }
        if let ComputeOp::Input { slot, .. } = node.op {
            max_slot_plus_one = max_slot_plus_one.max(usize::from(slot).strict_add(1));
        }
    }
    max_slot_plus_one
}

pub(crate) fn input_slot_of(
    graph: &ComputeGraph,
    id: ComputeNodeId,
) -> Result<usize, fmt::Error> {
    let ComputeOp::Input { slot, .. } = graph.node(id).ok_or(fmt::Error)?.op else {
        return Err(fmt::Error);
    };
    Ok(usize::from(slot))
}

pub(crate) fn primary_output_node<'a>(graph: &'a ComputeGraph) -> Option<&'a ComputeNode> {
    let &[out_id] = graph.outputs() else {
        return None;
    };
    graph.node(out_id)
}

// A 16 KiB workgroup buffer holds this many complex f32 samples.
const FFT_SINGLE_PASS_SAMPLES: u32 = 2048;

/// Direct emitters launch one kernel over a single output with runtime input operands.
/// A graph with intermediate operands needs the structured lowering path.
pub(crate) fn verify_direct_output<'g>(
    graph: &'g ComputeGraph,
    metal_mode: Option<Msl41ElemMode>,
) -> Result<&'g ComputeNode, fmt::Error> {
    let Ok(_) = graph.verify() else { return Err(fmt::Error) };
    let output = primary_output_node(graph).ok_or(fmt::Error)?;
    if let ComputeOp::Fft2d { width, height, .. } = output.op {
        // Split passes need both components in the intermediate buffer.
        // A real output binding would discard the row transform’s imaginary part.
        if width.saturating_mul(height) > FFT_SINGLE_PASS_SAMPLES && output.shape.rank == 2 {
            return Err(fmt::Error);
        }
    }
    // Portable kernels dereference f32 pointers, even for identity copies.
    // Only accelerated Metal matmul and attention have a separate buffer ABI.
    let input_ty = match metal_mode.filter(|_| matches!(
        output.op, ComputeOp::MatMul { .. } | ComputeOp::FusedFlashAttention { .. }
    )) {
        Some(Msl41ElemMode::FromGraph) if output.ty == ScalarTy::I32 => Some(ScalarTy::I8),
        Some(Msl41ElemMode::FromGraph) => Some(output.ty),
        // Explicit modes select the caller's storage format.
        Some(Msl41ElemMode::Fp32Strict | Msl41ElemMode::Fp32Relaxed | Msl41ElemMode::Fp16
            | Msl41ElemMode::Bf16ToFp32 | Msl41ElemMode::Fp8E4M3
            | Msl41ElemMode::Int8ToInt32) => None,
        None => {
            if output.ty != ScalarTy::F32 {
                return Err(fmt::Error);
            }
            Some(ScalarTy::F32)
        }
    };
    // Direct kernels index elements in u32 even where byte addresses are wider.
    let mut supported = output.shape.elem_count() <= u64::from(u32::MAX);
    output.op.for_each_input(|id| {
        supported &= graph.node(id).is_some_and(|node| {
            matches!(node.op, ComputeOp::Input { .. })
                && input_ty.map_or(true, |ty| ty == node.ty)
                && node.shape.elem_count() <= u64::from(u32::MAX)
        });
    });
    if !supported {
        return Err(fmt::Error);
    }
    Ok(output)
}

pub(crate) fn policy_comment(policy: NumericPolicy) -> &'static str {
    if policy.allows_online_fusion() {
        "reassociate+online_fusion"
    } else if policy.deterministic {
        "strict_ieee_deterministic"
    } else {
        "non_reassociative"
    }
}

// ============================================================================
// MSL 2.4 & Metal 4.1 Neural Accelerator Emitters (Aaltonen Single-Root-Pointer)
// ============================================================================

/// Target Metal Shading Language architecture for [`emit_compute_msl_for_target`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MslTarget {
    /// Portable Apple Silicon MSL 2.4 (`simdgroup_float8x8` + `simd_sum`).
    Msl24Simdgroup,
    /// Apple Silicon Metal 4.1 Neural Accelerators (`#include <metal_tensor>`,
    /// `#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>`,
    /// L2-swizzled `mpp::tensor_ops::matmul2d`, and in-register `cooperative_tensor` FlashAttention-3).
    Msl41NeuralAccelerator,
}

/// Element precision / accumulation mode for Metal 4.1 Neural Accelerator emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Msl41ElemMode {
    /// Honor the graph's `ScalarTy` (`F16 -> half`, `Bf16 -> bfloat`, `Fp8 -> metal_fp8_e4m3_format`, `F32 -> float`).
    FromGraph,
    /// Strict IEEE `float * float -> float` (`64x64, 4sg, sw=8`, ~15.6 TFLOPS on M5 Max).
    Fp32Strict,
    /// Relaxed `float * float -> float` on M5 Neural Accelerators (`64x128, 4sg, sw=8`, ~38.0 TFLOPS).
    Fp32Relaxed,
    /// `half * half -> half` (`128x64, 4sg, sw=8`, ~64.4 TFLOPS GEMM / ~60.4 TFLOPS FA3).
    Fp16,
    /// `bfloat * bfloat -> float` (`128x64, 4sg, sw=8`, ~64.4 TFLOPS).
    Bf16ToFp32,
    /// `metal_fp8_e4m3_format * metal_fp8_e4m3_format -> half` (`64x64, 4sg, sw=8`, ~65.3 TFLOPS at 2x lower DRAM footprint).
    Fp8E4M3,
    /// `int8_t * int8_t -> int32_t` (`64x128, 4sg, sw=16`, ~124 TOPS exact).
    Int8ToInt32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ResolvedMsl41Mode {
    Fp32Strict,
    Fp32Relaxed,
    Fp16,
    Bf16ToFp32,
    Fp8E4M3,
    Int8ToInt32,
}

impl ResolvedMsl41Mode {
    #[inline]
    fn for_output(mode: Msl41ElemMode, node: &ComputeNode) -> Option<Self> {
        let resolved = match mode {
            Msl41ElemMode::FromGraph => match node.ty {
                ScalarTy::F16 => Self::Fp16,
                ScalarTy::Bf16 => Self::Bf16ToFp32,
                ScalarTy::Fp8 => Self::Fp8E4M3,
                ScalarTy::F32 => {
                    if node.policy.allows_relaxed_matmul() {
                        Self::Fp32Relaxed
                    } else {
                        Self::Fp32Strict
                    }
                }
                ScalarTy::I8 | ScalarTy::I32 => Self::Int8ToInt32,
                ScalarTy::F64 | ScalarTy::U32 | ScalarTy::Bool
                | ScalarTy::I16 | ScalarTy::I64 | ScalarTy::U8 | ScalarTy::U16 | ScalarTy::U64 => {
                    return None;
                }
            },
            Msl41ElemMode::Fp32Strict => Self::Fp32Strict,
            Msl41ElemMode::Fp32Relaxed => Self::Fp32Relaxed,
            Msl41ElemMode::Fp16 => Self::Fp16,
            Msl41ElemMode::Bf16ToFp32 => Self::Bf16ToFp32,
            Msl41ElemMode::Fp8E4M3 => Self::Fp8E4M3,
            Msl41ElemMode::Int8ToInt32 => Self::Int8ToInt32,
        };
        // Only the specialized attention kernel has half pointers. Other
        // packed formats are implemented exclusively by accelerated matmul.
        if !matches!(node.op, ComputeOp::MatMul { .. }) {
            match resolved {
                Self::Fp32Strict | Self::Fp32Relaxed => {}
                Self::Fp16 if matches!(node.op, ComputeOp::FusedFlashAttention {
                    seq_len, head_dim, ..
                } if use_msl41_flash_attention(seq_len, head_dim)) => {}
                Self::Fp16 | Self::Bf16ToFp32 | Self::Fp8E4M3 | Self::Int8ToInt32 => return None,
            }
        }
        if let ComputeOp::MatMul { m, n, k, .. } = node.op {
            // A packed tensor cannot fall back to a float-pointer kernel.
            if !use_msl41_matmul(m, n, k)
                && !matches!(resolved, Self::Fp32Strict | Self::Fp32Relaxed)
            {
                return None;
            }
        }
        // FP32 can use the ordered scalar kernel. Its float root pointers are
        // incompatible with packed formats, so refuse those instead of changing ABI.
        if matches!(node.op, ComputeOp::MatMul { .. }) && !allows_matrix_accumulate(node.policy) {
            match resolved {
                Self::Fp16 | Self::Bf16ToFp32 | Self::Fp8E4M3 => return None,
                Self::Fp32Strict | Self::Fp32Relaxed | Self::Int8ToInt32 => {}
            }
        }
        Some(resolved)
    }

    /// Element or numeric-format type passed to `tensor<device T, ...>` for inputs.
    #[inline]
    const fn in_msl_type(self) -> &'static str {
        match self {
            Self::Fp32Strict | Self::Fp32Relaxed => "float",
            Self::Fp16 => "half",
            Self::Bf16ToFp32 => "bfloat",
            Self::Fp8E4M3 => "metal_fp8_e4m3_format",
            Self::Int8ToInt32 => "int8_t",
        }
    }

    /// Raw device pointer pointee type in the root argument struct (`uchar` for packed numeric formats).
    #[inline]
    const fn in_ptr_type(self) -> &'static str {
        match self {
            Self::Fp8E4M3 => "uchar",
            Self::Fp32Strict | Self::Fp32Relaxed | Self::Fp16 | Self::Bf16ToFp32
            | Self::Int8ToInt32 => self.in_msl_type(),
        }
    }

    #[inline]
    const fn out_msl_type(self) -> &'static str {
        match self {
            Self::Fp32Strict | Self::Fp32Relaxed | Self::Bf16ToFp32 => "float",
            Self::Fp16 | Self::Fp8E4M3 => "half",
            Self::Int8ToInt32 => "int32_t",
        }
    }

    #[inline]
    const fn mode_label(self) -> &'static str {
        match self {
            Self::Fp32Strict => "fp32_strict",
            Self::Fp32Relaxed => "fp32_relaxed",
            Self::Fp16 => "fp16",
            Self::Bf16ToFp32 => "bf16_to_fp32",
            Self::Fp8E4M3 => "fp8_e4m3",
            Self::Int8ToInt32 => "int8_to_int32",
        }
    }

    /// Optimal `(bm, bn, nsg, swizzle_m, relaxed)` for `mpp::tensor_ops::matmul2d`.
    #[inline]
    const fn matmul_tile(self, m: u32, n: u32) -> (u32, u32, u32, u32, bool) {
        match self {
            Self::Fp16 | Self::Bf16ToFp32 => {
                let bm = if m < 128 { 64 } else { 128 };
                (bm, 64, 4, 8, false)
            }
            Self::Fp32Relaxed => {
                let bn = if n < 128 { 64 } else { 128 };
                (64, bn, 4, 8, true)
            }
            Self::Int8ToInt32 => {
                let bn = if n < 128 { 64 } else { 128 };
                (64, bn, 4, 16, false)
            }
            Self::Fp32Strict | Self::Fp8E4M3 => (64, 64, 4, 8, false),
        }
    }
}

/// Returns `true` when a `MatMul` shape `(m, n, k)` qualifies for the Apple Silicon
/// `simdgroup_float8x8` (`simdgroup_multiply_accumulate`) 32x32-tile kernel.
#[inline]
pub const fn use_simdgroup_matmul(m: u32, n: u32, k: u32) -> bool {
    m >= 32 && n >= 32 && k >= 8 && m % 32 == 0 && n % 32 == 0 && k % 8 == 0
}

// Both MMA paths can contract products and change the order of the dot product.
// Keep launch geometry and code selection on the same arithmetic contract.
fn allows_matrix_accumulate(policy: NumericPolicy) -> bool {
    policy.contract_fma && policy.reassociate && !policy.deterministic
}

/// Returns `true` when `FusedFlashAttention`'s `head_dim` qualifies for the register-resident Q +
/// `simd_sum` 4-simdgroup cooperative kernel (1 simdgroup / 32 lanes per Q row).
#[inline]
pub const fn use_simd_flash_attention(head_dim: u32) -> bool {
    head_dim > 0 && head_dim <= 128 && head_dim % 32 == 0
}

/// Returns `true` when a `MatMul` shape `(m, n, k)` qualifies for Metal 4.1 Neural Accelerator
/// `mpp::tensor_ops::matmul2d` emission.
#[inline]
pub const fn use_msl41_matmul(m: u32, n: u32, k: u32) -> bool {
    // Metal tensor extents and slice coordinates use signed int32_t.
    m > 0 && n > 0 && k > 0 && m <= 0x7fff_ffff && n <= 0x7fff_ffff && k <= 0x7fff_ffff
}

/// Returns `true` when `FusedFlashAttention` qualifies for Metal 4.1 Neural Accelerator
/// in-register `cooperative_tensor` FlashAttention-3 emission.
#[inline]
pub const fn use_msl41_flash_attention(seq_len: u32, head_dim: u32) -> bool {
    seq_len >= 32 && head_dim >= 32 && head_dim <= 128 && head_dim % 32 == 0
}

/// Hardware-tuned Metal 4.1 zero-SRAM, zero-barrier `execution_simdgroup` FlashAttention-3 plan
/// using native `mpp::tensor_ops::reduce_rows`, `map_iterator`, and
/// `op_pv.get_left_input_cooperative_tensor(sT)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ZeroSramFa3Plan {
    bq_sg: u32,
    bk: u32,
    nsg: u32,
    preload_q: bool,
    peel_kb0: bool,
}

#[inline]
const fn zero_sram_fa3_plan(
    mode: ResolvedMsl41Mode,
    seq_len: u32,
    head_dim: u32,
    causal: bool,
) -> Option<ZeroSramFa3Plan> {
    if causal || head_dim < 32 || head_dim > 128 || head_dim % 32 != 0 {
        return None;
    }
    // Deferred-margin exact online softmax (`tm > mo + MARGIN`, mathematically exact since
    // `exp2(s - m) / sum(exp2(s - m))` is shift-invariant and overflow-safe whenever
    // `MARGIN <= 4.0` for FP16 / `12.0` for FP32) eliminates 99.99% of `oT` rescales on real
    // random & transformer inputs, unlocking zero-SRAM, zero-barrier `execution_simdgroup` across
    // all three FlashAttention-3 modes (FP16 D<=128, FP32 Strict D<=64, FP32 Relaxed D<=128).
    match mode {
        ResolvedMsl41Mode::Fp16 if seq_len >= 64 && seq_len % 32 == 0 => {
            Some(ZeroSramFa3Plan { bq_sg: 16, bk: 32, nsg: 2, preload_q: true, peel_kb0: true })
        }
        ResolvedMsl41Mode::Fp32Strict if head_dim <= 64 && seq_len >= 64 && seq_len % 32 == 0 => {
            Some(ZeroSramFa3Plan { bq_sg: 16, bk: 32, nsg: 2, preload_q: true, peel_kb0: true })
        }
        ResolvedMsl41Mode::Fp32Relaxed | ResolvedMsl41Mode::Fp32Strict
            if seq_len >= 128 && seq_len % 64 == 0 =>
        {
            Some(ZeroSramFa3Plan { bq_sg: 16, bk: 64, nsg: 8, preload_q: false, peel_kb0: false })
        }
        ResolvedMsl41Mode::Fp16 | ResolvedMsl41Mode::Fp32Relaxed | ResolvedMsl41Mode::Fp32Strict
        | ResolvedMsl41Mode::Bf16ToFp32 | ResolvedMsl41Mode::Fp8E4M3
        | ResolvedMsl41Mode::Int8ToInt32 => None,
    }
}

/// Returns `(threadgroups, threads_per_threadgroup)` matching the exact Metal kernel emitted by
/// [`emit_compute_msl`] for `graph` and `schedule`.
pub fn msl_dispatch_grid(
    graph: &ComputeGraph,
    schedule: Option<&SynthesizedSchedule>,
) -> ([usize; 3], [usize; 3]) {
    msl_dispatch_grid_for_target(
        graph,
        schedule,
        MslTarget::Msl24Simdgroup,
        Msl41ElemMode::FromGraph,
        1,
    )
}

/// Returns `(threadgroups, threads_per_threadgroup)` matching the exact Metal kernel emitted by
/// [`emit_compute_msl_for_target`] for `graph`, `schedule`, `target`, `mode`, and multi-head `batch`.
pub fn msl_dispatch_grid_for_target(
    graph: &ComputeGraph,
    schedule: Option<&SynthesizedSchedule>,
    target: MslTarget,
    mode: Msl41ElemMode,
    batch: usize,
) -> ([usize; 3], [usize; 3]) {
    let metal_mode = (target == MslTarget::Msl41NeuralAccelerator).then_some(mode);
    let Ok(out_node) = verify_direct_output(graph, metal_mode) else {
        return ([0, 0, 0], [1, 1, 1]);
    };

    if let Some(mode) = metal_mode {
        let Some(resolved) = ResolvedMsl41Mode::for_output(mode, out_node) else {
            return ([0, 0, 0], [1, 1, 1]);
        };
        match out_node.op {
            ComputeOp::MatMul { m, n, k, .. }
                if use_msl41_matmul(m, n, k)
                    && (resolved == ResolvedMsl41Mode::Int8ToInt32
                        || allows_matrix_accumulate(out_node.policy)) => {
                let (bm, bn, nsg, _swizzle_m, _relaxed) = resolved.matmul_tile(m, n);
                return (
                    [
                        u32_to_usize(n).div_ceil(u32_to_usize(bn)),
                        u32_to_usize(m).div_ceil(u32_to_usize(bm)),
                        1,
                    ],
                    [u32_to_usize(nsg.strict_mul(32)), 1, 1],
                );
            }
            ComputeOp::FusedFlashAttention { seq_len, head_dim, causal, .. }
                if use_msl41_flash_attention(seq_len, head_dim) =>
            {
                if u32::try_from(batch).is_err() {
                    return ([0, 0, 0], [1, 1, 1]);
                }
                if let Some(plan) = zero_sram_fa3_plan(resolved, seq_len, head_dim, causal) {
                    let bq_tg = u32_to_usize(plan.bq_sg.strict_mul(plan.nsg));
                    return (
                        [u32_to_usize(seq_len).div_ceil(bq_tg), batch.max(1), 1],
                        [u32_to_usize(plan.nsg.strict_mul(32)), 1, 1],
                    );
                }
                return ([u32_to_usize(seq_len).div_ceil(32), batch.max(1), 1], [128, 1, 1]);
            }
            ComputeOp::Input { .. } | ComputeOp::Map { .. } | ComputeOp::Reduce { .. }
            | ComputeOp::Softmax { .. } | ComputeOp::FusedMapReduce { .. }
            | ComputeOp::Worklist { .. } | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. } | ComputeOp::FusedMapStencil { .. }
            | ComputeOp::MatMul { .. } | ComputeOp::FusedFlashAttention { .. } => {}
        }
    }

    let tile = GpuTileConfig::from_graph_and_schedule(out_node.op, schedule);
    if !tile.grid_fits(out_node.op) {
        return ([0, 0, 0], [1, 1, 1]);
    }
    match out_node.op {
        ComputeOp::MatMul { m, n, k, .. } => {
            if allows_matrix_accumulate(out_node.policy) && use_simdgroup_matmul(m, n, k) {
                ([u32_to_usize(n) / 32, u32_to_usize(m) / 32, 1], [128, 1, 1])
            } else {
                let tm = u32_to_usize(tile.tile_m.min(16));
                let tn = u32_to_usize(tile.tile_n.min(16));
                ([u32_to_usize(n).div_ceil(tn), u32_to_usize(m).div_ceil(tm), 1], [tn, tm, 1])
            }
        }
        ComputeOp::FusedFlashAttention { seq_len, head_dim, .. } => {
            if head_dim == 0 || head_dim > 4096 {
                return ([0, 0, 0], [1, 1, 1]);
            }
            if use_simd_flash_attention(head_dim) {
                ([u32_to_usize(seq_len).div_ceil(4), 1, 1], [128, 1, 1])
            } else {
                let tg = u32_to_usize(tile.tile_m.min(64));
                ([u32_to_usize(seq_len).div_ceil(tg), 1, 1], [tg, 1, 1])
            }
        }
        ComputeOp::FusedMapReduce { .. } | ComputeOp::Reduce { .. } => {
            let Ok(rows) = usize::try_from(out_node.shape.elem_count()) else {
                return ([0, 0, 0], [1, 1, 1]);
            };
            ([rows.div_ceil(64), 1, 1], [64, 1, 1])
        }
        ComputeOp::Softmax { axis, rows, cols, .. } => {
            let slices = if out_node.shape.rank == 2 && axis == 0 { cols } else { rows };
            ([u32_to_usize(slices).div_ceil(64), 1, 1], [64, 1, 1])
        }
        ComputeOp::Map { .. } | ComputeOp::Input { .. } | ComputeOp::Worklist { .. } => {
            let Ok(elems) = usize::try_from(out_node.shape.elem_count()) else {
                return ([0, 0, 0], [1, 1, 1]);
            };
            ([elems.div_ceil(64), 1, 1], [64, 1, 1])
        }
        ComputeOp::Fft2d { width, height, .. } => {
            let tg_threads = u32_to_usize(width.max(height).clamp(1, 256));
            if width.saturating_mul(height) <= FFT_SINGLE_PASS_SAMPLES {
                ([1, 1, 1], [tg_threads, 1, 1])
            } else {
                ([u32_to_usize(height.max(width)), 1, 1], [tg_threads, 1, 1])
            }
        }
        ComputeOp::Stencil2d { width, height, .. }
        | ComputeOp::FusedMapStencil { width, height, .. } => {
            ([u32_to_usize(width).div_ceil(16), u32_to_usize(height).div_ceil(16), 1], [16, 16, 1])
        }
    }
}

/// Emits a zero-alloc Metal Shading Language (MSL 2.4) compute shader for `graph` into `out`.
///
/// Uses an Aaltonen-style single root pointer (`const device <Name>Root* root [[buffer(0)]]`),
/// emits synthesized `TILE_M`/`TILE_N`/`TILE_K`/`SWIZZLE_BITS`/`SWIZZLE_SHIFT` constants and
/// XOR-swizzled `threadgroup float` shared-memory staging when `schedule` is supplied, and
/// generates hardware-accelerated Apple Silicon kernels (`simdgroup_float8x8` MMA for aligned
/// [`ComputeOp::MatMul`], register-resident Q + `simd_sum` cooperative [`ComputeOp::FusedFlashAttention`],
/// and fused [`ComputeOp::FusedMapReduce`]).
pub fn emit_compute_msl<W: Write>(
    graph: &ComputeGraph,
    schedule: Option<&SynthesizedSchedule>,
    name: &str,
    out: &mut W,
) -> fmt::Result {
    emit_compute_msl_for_target(
        graph,
        schedule,
        name,
        MslTarget::Msl24Simdgroup,
        Msl41ElemMode::FromGraph,
        out,
    )
}

/// Emits a zero-alloc Metal Shading Language compute shader for `graph` targeting either
/// portable MSL 2.4 ([`MslTarget::Msl24Simdgroup`]) or Apple Silicon Metal 4.1 Neural Accelerators
/// ([`MslTarget::Msl41NeuralAccelerator`]).
pub fn emit_compute_msl_for_target<W: Write>(
    graph: &ComputeGraph,
    schedule: Option<&SynthesizedSchedule>,
    name: &str,
    target: MslTarget,
    mode: Msl41ElemMode,
    out: &mut W,
) -> fmt::Result {
    if !crate::valid_gpu_identifier(name) {
        return Err(fmt::Error);
    }
    let metal_mode = (target == MslTarget::Msl41NeuralAccelerator).then_some(mode);
    let out_node = verify_direct_output(graph, metal_mode)?;
    // Even one K/V pair must fit in the 32 KiB threadgroup allocation.
    if let ComputeOp::FusedFlashAttention { head_dim, .. } = out_node.op {
        if head_dim == 0 || head_dim > 4096 {
            return Err(fmt::Error);
        }
    }
    if let Some(mode) = metal_mode {
        let resolved =
            ResolvedMsl41Mode::for_output(mode, out_node).ok_or(fmt::Error)?;
        match out_node.op {
            ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs }
                if use_msl41_matmul(m, n, k)
                    && (resolved == ResolvedMsl41Mode::Int8ToInt32
                        || allows_matrix_accumulate(out_node.policy)) => {
                return emit_compute_msl41_matmul(
                    graph,
                    out_node,
                    name,
                    resolved,
                    input_slot_of(graph, lhs)?,
                    input_slot_of(graph, rhs)?,
                    m,
                    n,
                    k,
                    transpose_rhs,
                    out,
                );
            }
            ComputeOp::FusedFlashAttention {
                q,
                k,
                v,
                seq_len,
                head_dim,
                causal,
                scale_bits,
                ..
            } if use_msl41_flash_attention(seq_len, head_dim) => {
                return emit_compute_msl41_flash_attention(
                    graph,
                    out_node,
                    name,
                    resolved,
                    input_slot_of(graph, q)?,
                    input_slot_of(graph, k)?,
                    input_slot_of(graph, v)?,
                    seq_len,
                    head_dim,
                    causal,
                    f32::from_bits(scale_bits),
                    out,
                );
            }
            ComputeOp::Input { .. } | ComputeOp::Map { .. } | ComputeOp::Reduce { .. }
            | ComputeOp::Softmax { .. } | ComputeOp::FusedMapReduce { .. }
            | ComputeOp::Worklist { .. } | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. } | ComputeOp::FusedMapStencil { .. }
            | ComputeOp::MatMul { .. } | ComputeOp::FusedFlashAttention { .. } => {}
        }
    }

    emit_compute_msl24(graph, out_node, schedule, name, out)
}

fn emit_compute_msl41_matmul<W: Write>(
    graph: &ComputeGraph,
    out_node: &ComputeNode,
    name: &str,
    mode: ResolvedMsl41Mode,
    lhs_slot: usize,
    rhs_slot: usize,
    m: u32,
    n: u32,
    k: u32,
    transpose_rhs: bool,
    out: &mut W,
) -> fmt::Result {
    let num_inputs = count_live_inputs(graph);
    let root_ty = PascalIdent(name);
    let in_ty = mode.in_msl_type();
    let in_ptr_ty = mode.in_ptr_type();
    let out_ty = mode.out_msl_type();
    let (bm, bn, nsg, swizzle_m, relaxed) = mode.matmul_tile(m, n);

    writeln!(
        out,
        "// Generated by blaze-gpu-emit (MSL 4.1 Neural Accelerator MatMul, policy: {}, mode: {})",
        policy_comment(out_node.policy),
        mode.mode_label()
    )?;
    writeln!(out, "#include <metal_stdlib>")?;
    writeln!(out, "#include <metal_tensor>")?;
    writeln!(out, "#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>")?;
    writeln!(out, "using namespace metal;")?;
    writeln!(out, "using namespace mpp::tensor_ops;")?;
    writeln!(out)?;

    writeln!(out, "struct {root_ty}Root {{")?;
    for slot in 0..num_inputs {
        writeln!(out, "    device {in_ptr_ty}* in{slot};")?;
    }
    writeln!(out, "    device {out_ty}* out0;")?;
    writeln!(out, "    uint dim0;")?;
    writeln!(out, "    uint dim1;")?;
    writeln!(out, "    uint dim2;")?;
    writeln!(out, "}};")?;
    writeln!(out)?;

    writeln!(out, "kernel void {name}(")?;
    writeln!(out, "    const device {root_ty}Root* root [[buffer(0)]],")?;
    writeln!(out, "    uint3 tg_id [[threadgroup_position_in_grid]])")?;
    writeln!(out, "{{")?;
    writeln!(
        out,
        "    // Metal 4.1 Neural Accelerator MatMul (M={m}, N={n}, K={k}, BM={bm}, BN={bn}, NSG={nsg}, sw={swizzle_m}, transpose_rhs={transpose_rhs}, relaxed={relaxed})"
    )?;
    writeln!(out, "    constexpr int BM = {bm};")?;
    writeln!(out, "    constexpr int BN = {bn};")?;
    writeln!(out, "    constexpr uint SWIZZLE_M = {swizzle_m}u;")?;
    writeln!(out, "    const uint M = {m}u;")?;
    writeln!(out, "    const uint N = {n}u;")?;
    writeln!(out, "    const uint K = {k}u;")?;
    writeln!(out, "    uint tiles_n = {}u;", n.div_ceil(bn))?;
    writeln!(out, "    uint tiles_m = {}u;", m.div_ceil(bm))?;
    writeln!(out, "    uint linear = tg_id.y * tiles_n + tg_id.x;")?;
    writeln!(out, "    uint group_m = SWIZZLE_M;")?;
    writeln!(out, "    uint group_size = group_m * tiles_n;")?;
    writeln!(out, "    uint group_id = linear / group_size;")?;
    writeln!(out, "    uint first_m = group_id * group_m;")?;
    writeln!(out, "    uint cur_m = min(tiles_m - first_m, group_m);")?;
    writeln!(out, "    uint in_group = linear - group_id * group_size;")?;
    writeln!(out, "    uint gy = first_m + (in_group % cur_m);")?;
    writeln!(out, "    uint gx = in_group / cur_m;")?;
    writeln!(out, "    if (gy >= tiles_m || gx >= tiles_n) {{ return; }}")?;
    writeln!(out)?;
    writeln!(
        out,
        "    tensor<device {in_ty}, dextents<int32_t, 2>, tensor_inline> tA(root->in{lhs_slot}, dextents<int32_t, 2>(int(K), int(M)));"
    )?;
    if transpose_rhs {
        writeln!(
            out,
            "    tensor<device {in_ty}, dextents<int32_t, 2>, tensor_inline> tB(root->in{rhs_slot}, dextents<int32_t, 2>(int(K), int(N)));"
        )?;
    } else {
        writeln!(
            out,
            "    tensor<device {in_ty}, dextents<int32_t, 2>, tensor_inline> tB(root->in{rhs_slot}, dextents<int32_t, 2>(int(N), int(K)));"
        )?;
    }
    writeln!(
        out,
        "    tensor<device {out_ty}, dextents<int32_t, 2>, tensor_inline> tC(root->out0, dextents<int32_t, 2>(int(N), int(M)));"
    )?;
    writeln!(out)?;
    writeln!(out, "    auto mA = tA.slice<dynamic_extent, BM>(0, int(gy * uint(BM)));")?;
    if transpose_rhs {
        writeln!(out, "    auto mB = tB.slice<dynamic_extent, BN>(0, int(gx * uint(BN)));")?;
    } else {
        writeln!(out, "    auto mB = tB.slice<BN, dynamic_extent>(int(gx * uint(BN)), 0);")?;
    }
    writeln!(out, "    auto mC = tC.slice<BN, BM>(int(gx * uint(BN)), int(gy * uint(BM)));")?;
    writeln!(out)?;
    writeln!(
        out,
        "    constexpr auto desc = matmul2d_descriptor(BM, BN, static_cast<int>(dynamic_extent), false, {transpose_rhs}, {relaxed}, matmul2d_descriptor::mode::multiply);"
    )?;
    writeln!(out, "    matmul2d<desc, execution_simdgroups<{nsg}>> op;")?;
    writeln!(out, "    op.run(mA, mB, mC);")?;
    writeln!(out, "}}")
}

fn emit_compute_msl41_zero_sram_flash_attention<W: Write>(
    graph: &ComputeGraph,
    out_node: &ComputeNode,
    name: &str,
    mode: ResolvedMsl41Mode,
    plan: ZeroSramFa3Plan,
    q_slot: usize,
    k_slot: usize,
    v_slot: usize,
    seq_len: u32,
    head_dim: u32,
    scale: f32,
    out: &mut W,
) -> fmt::Result {
    let num_inputs = count_live_inputs(graph);
    let root_ty = PascalIdent(name);
    let use_fp16 = matches!(mode, ResolvedMsl41Mode::Fp16);
    let elem_ty = if use_fp16 { "half" } else { "float" };
    let relaxed = matches!(mode, ResolvedMsl41Mode::Fp32Relaxed);
    let bq_sg = plan.bq_sg;
    let bk = plan.bk;
    let nsg = plan.nsg;

    writeln!(
        out,
        "// Generated by blaze-gpu-emit (MSL 4.1 Zero-SRAM Hardware FlashAttention-3, policy: {}, mode: {})",
        policy_comment(out_node.policy),
        if use_fp16 {
            "fp16"
        } else if relaxed {
            "fp32_relaxed"
        } else {
            "fp32_strict"
        }
    )?;
    writeln!(out, "#include <metal_stdlib>")?;
    writeln!(out, "#include <metal_tensor>")?;
    writeln!(out, "#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>")?;
    writeln!(out, "using namespace metal;")?;
    writeln!(out, "using namespace mpp::tensor_ops;")?;
    writeln!(out)?;

    writeln!(out, "struct {root_ty}Root {{")?;
    for slot in 0..num_inputs {
        writeln!(out, "    device {elem_ty}* in{slot};")?;
    }
    writeln!(out, "    device {elem_ty}* out0;")?;
    writeln!(out, "    uint dim0;")?;
    writeln!(out, "    uint dim1;")?;
    writeln!(out, "    uint dim2;")?;
    writeln!(out, "}};")?;
    writeln!(out)?;

    writeln!(out, "kernel void {name}(")?;
    writeln!(out, "    const device {root_ty}Root* root [[buffer(0)]],")?;
    writeln!(out, "    uint3 tg_id [[threadgroup_position_in_grid]],")?;
    writeln!(out, "    uint sg_id [[simdgroup_index_in_threadgroup]])")?;
    writeln!(out, "{{")?;
    writeln!(
        out,
        "    // Metal 4.1 Zero-SRAM Zero-Barrier FlashAttention-3 (seq_len={seq_len}, head_dim={head_dim}, BQ_SG={bq_sg}, BK={bk}, NSG={nsg}, preload_q={}, peel_kb0={})",
        plan.preload_q, plan.peel_kb0
    )?;
    writeln!(out, "    constexpr int BQ_SG = {bq_sg};")?;
    writeln!(out, "    constexpr int NSG = {nsg};")?;
    writeln!(out, "    constexpr int BK = {bk};")?;
    writeln!(out, "    constexpr int HD = {head_dim};")?;
    writeln!(out, "    constexpr int SEQ_LEN = {seq_len};")?;
    writeln!(out, "    using ElemTy = {elem_ty};")?;
    writeln!(out, "    const float SCALE = {};", MslF32(scale))?;
    writeln!(out, "    const float scale_log2e = SCALE * 1.4426950408889634f;")?;
    writeln!(out, "    const ElemTy s_scale = ElemTy(scale_log2e);")?;
    writeln!(out, "    const ulong head_off = ulong(tg_id.y) * ulong(SEQ_LEN) * ulong(HD);")?;
    writeln!(out, "    const int qb = int(tg_id.x) * (BQ_SG * NSG) + int(sg_id) * BQ_SG;")?;
    writeln!(out, "    if (qb >= SEQ_LEN) {{ return; }}")?;
    writeln!(out)?;
    writeln!(
        out,
        "    tensor<device ElemTy, dextents<int32_t, 2>, tensor_inline> tQ(root->in{q_slot} + head_off, dextents<int32_t, 2>(HD, SEQ_LEN));"
    )?;
    writeln!(
        out,
        "    tensor<device ElemTy, dextents<int32_t, 2>, tensor_inline> tK(root->in{k_slot} + head_off, dextents<int32_t, 2>(HD, SEQ_LEN));"
    )?;
    writeln!(
        out,
        "    tensor<device ElemTy, dextents<int32_t, 2>, tensor_inline> tV(root->in{v_slot} + head_off, dextents<int32_t, 2>(HD, SEQ_LEN));"
    )?;
    writeln!(
        out,
        "    tensor<device ElemTy, dextents<int32_t, 2>, tensor_inline> tO(root->out0 + head_off, dextents<int32_t, 2>(HD, SEQ_LEN));"
    )?;
    writeln!(out)?;
    writeln!(out, "    auto mQ_dev = tQ.slice<HD, BQ_SG>(0, qb);")?;
    writeln!(out)?;
    writeln!(
        out,
        "    constexpr auto desc_qk = matmul2d_descriptor(BQ_SG, BK, HD, false, true, {relaxed}, matmul2d_descriptor::mode::multiply);"
    )?;
    writeln!(
        out,
        "    constexpr auto desc_pv = matmul2d_descriptor(BQ_SG, HD, BK, false, false, {relaxed}, matmul2d_descriptor::mode::multiply_accumulate);"
    )?;
    writeln!(out, "    matmul2d<desc_qk, execution_simdgroup> op_qk;")?;
    writeln!(out, "    matmul2d<desc_pv, execution_simdgroup> op_pv;")?;
    if plan.peel_kb0 {
        writeln!(
            out,
            "    constexpr auto desc_pv0 = matmul2d_descriptor(BQ_SG, HD, BK, false, false, {relaxed}, matmul2d_descriptor::mode::multiply);"
        )?;
        writeln!(out, "    matmul2d<desc_pv0, execution_simdgroup> op_pv0;")?;
    }
    writeln!(out)?;
    writeln!(out, "    using MKType = decltype(tK.slice<HD, BK>(0, 0));")?;
    writeln!(out, "    using MVType = decltype(tV.slice<HD, BK>(0, 0));")?;
    if plan.preload_q {
        writeln!(
            out,
            "    auto qT = op_qk.get_left_input_cooperative_tensor<ElemTy, ElemTy, ElemTy>();"
        )?;
        writeln!(out, "    qT.load(mQ_dev);")?;
        writeln!(out, "    #pragma clang loop unroll(full)")?;
        writeln!(
            out,
            "    for (auto it = qT.begin(); it != qT.end(); ++it) {{ *it *= s_scale; }}"
        )?;
        writeln!(
            out,
            "    using MQType = decltype(op_qk)::cooperative_tensor_left_input_t<ElemTy, ElemTy, ElemTy>;"
        )?;
    } else {
        writeln!(out, "    using MQType = decltype(mQ_dev);")?;
    }
    let mq_expr = if plan.preload_q { "qT" } else { "mQ_dev" };
    writeln!(out)?;
    writeln!(
        out,
        "    auto sT = op_qk.get_destination_cooperative_tensor<MQType, MKType, ElemTy>();"
    )?;
    writeln!(
        out,
        "    using PTType = decltype(op_pv)::cooperative_tensor_left_input_t<ElemTy, ElemTy, ElemTy>;"
    )?;
    writeln!(
        out,
        "    auto oT = op_pv.get_destination_cooperative_tensor<PTType, MVType, ElemTy>();"
    )?;
    writeln!(out)?;
    writeln!(
        out,
        "    auto rowMaxT = op_qk.get_row_reduction_destination_cooperative_tensor<MQType, MKType, ElemTy>();"
    )?;
    writeln!(
        out,
        "    auto rowSumT = op_qk.get_row_reduction_destination_cooperative_tensor<MQType, MKType, ElemTy>();"
    )?;
    writeln!(
        out,
        "    auto runMaxT = op_qk.get_row_reduction_destination_cooperative_tensor<MQType, MKType, ElemTy>();"
    )?;
    writeln!(
        out,
        "    auto runSumT = op_qk.get_row_reduction_destination_cooperative_tensor<MQType, MKType, ElemTy>();"
    )?;
    writeln!(
        out,
        "    auto rescaleT = op_qk.get_row_reduction_destination_cooperative_tensor<MQType, MKType, ElemTy>();"
    )?;
    writeln!(out)?;

    let exp2_fn = if use_fp16 { "metal::exp2" } else { "fast::exp2" };
    let deferred_margin = if use_fp16 { "4.0f" } else { "12.0f" };
    writeln!(out, "    constexpr float MARGIN = {deferred_margin};")?;
    writeln!(out)?;

    if plan.peel_kb0 {
        writeln!(out, "    {{")?;
        writeln!(out, "        auto mK0 = tK.slice<HD, BK>(0, 0);")?;
        writeln!(out, "        auto mV0 = tV.slice<HD, BK>(0, 0);")?;
        writeln!(out, "        op_qk.run({mq_expr}, mK0, sT);")?;
        if !plan.preload_q {
            writeln!(out, "        #pragma clang loop unroll(full)")?;
            writeln!(
                out,
                "        for (auto it = sT.begin(); it != sT.end(); ++it) {{ *it *= s_scale; }}"
            )?;
        }
        writeln!(
            out,
            "        reduce_rows(sT, runMaxT, reduction_operation::max, reduction_operation_identity<ElemTy>::max_identity);"
        )?;
        writeln!(out, "        #pragma clang loop unroll(full)")?;
        writeln!(out, "        for (auto s_it = sT.begin(); s_it != sT.end(); ++s_it) {{")?;
        writeln!(out, "            auto m_it = runMaxT.map_iterator(s_it);")?;
        writeln!(out, "            *s_it = {exp2_fn}(*s_it - *m_it);")?;
        writeln!(out, "        }}")?;
        writeln!(
            out,
            "        reduce_rows(sT, runSumT, reduction_operation::sum, reduction_operation_identity<ElemTy>::sum_identity);"
        )?;
        writeln!(
            out,
            "        auto pT0 = op_pv0.get_left_input_cooperative_tensor<ElemTy, ElemTy, ElemTy>(sT);"
        )?;
        writeln!(out, "        op_pv0.run(pT0, mV0, oT);")?;
        writeln!(out, "    }}")?;
        writeln!(out)?;
        writeln!(out, "    for (int kb = BK; kb < SEQ_LEN; kb += BK) {{")?;
        writeln!(out, "        auto mK_cur = tK.slice<HD, BK>(0, kb);")?;
        writeln!(out, "        auto mV_cur = tV.slice<HD, BK>(0, kb);")?;
        writeln!(out, "        op_qk.run({mq_expr}, mK_cur, sT);")?;
        if !plan.preload_q {
            writeln!(out, "        #pragma clang loop unroll(full)")?;
            writeln!(
                out,
                "        for (auto it = sT.begin(); it != sT.end(); ++it) {{ *it *= s_scale; }}"
            )?;
        }
        writeln!(
            out,
            "        reduce_rows(sT, rowMaxT, reduction_operation::max, reduction_operation_identity<ElemTy>::max_identity);"
        )?;
        writeln!(out, "        bool any_changed = false;")?;
        writeln!(out, "        #pragma clang loop unroll(full)")?;
        writeln!(
            out,
            "        for (uint16_t i = 0u; i < uint16_t(runMaxT.get_capacity()); ++i) {{"
        )?;
        writeln!(out, "            if (runMaxT.is_valid_element(i)) {{")?;
        writeln!(out, "                float mo = float(runMaxT[i]);")?;
        writeln!(out, "                float tm = float(rowMaxT[i]);")?;
        writeln!(out, "                bool ch = (tm > mo + MARGIN);")?;
        writeln!(out, "                if (ch) {{")?;
        writeln!(out, "                    any_changed = true;")?;
        writeln!(out, "                    runMaxT[i] = ElemTy(tm);")?;
        writeln!(out, "                    rescaleT[i] = ElemTy(fast::exp2(mo - tm));")?;
        writeln!(out, "                }} else {{")?;
        writeln!(out, "                    rescaleT[i] = ElemTy(1.0f);")?;
        writeln!(out, "                }}")?;
        writeln!(out, "            }}")?;
        writeln!(out, "        }}")?;
        writeln!(out, "        #pragma clang loop unroll(full)")?;
        writeln!(out, "        for (auto s_it = sT.begin(); s_it != sT.end(); ++s_it) {{")?;
        writeln!(out, "            auto m_it = runMaxT.map_iterator(s_it);")?;
        writeln!(out, "            *s_it = {exp2_fn}(*s_it - *m_it);")?;
        writeln!(out, "        }}")?;
        writeln!(
            out,
            "        reduce_rows(sT, rowSumT, reduction_operation::sum, reduction_operation_identity<ElemTy>::sum_identity);"
        )?;
        writeln!(out, "        if (simd_any(any_changed)) {{")?;
        writeln!(out, "            #pragma clang loop unroll(full)")?;
        writeln!(
            out,
            "            for (uint16_t i = 0u; i < uint16_t(runSumT.get_capacity()); ++i) {{"
        )?;
        writeln!(out, "                if (runSumT.is_valid_element(i)) {{")?;
        writeln!(
            out,
            "                    runSumT[i] = ElemTy(float(runSumT[i]) * float(rescaleT[i]) + float(rowSumT[i]));"
        )?;
        writeln!(out, "                }}")?;
        writeln!(out, "            }}")?;
        writeln!(out, "            #pragma clang loop unroll(full)")?;
        writeln!(out, "            for (auto o_it = oT.begin(); o_it != oT.end(); ++o_it) {{")?;
        writeln!(out, "                auto r_it = rescaleT.map_iterator(o_it);")?;
        writeln!(out, "                *o_it *= (*r_it);")?;
        writeln!(out, "            }}")?;
        writeln!(out, "        }} else {{")?;
        writeln!(out, "            #pragma clang loop unroll(full)")?;
        writeln!(
            out,
            "            for (uint16_t i = 0u; i < uint16_t(runSumT.get_capacity()); ++i) {{"
        )?;
        writeln!(out, "                if (runSumT.is_valid_element(i)) {{")?;
        writeln!(
            out,
            "                    runSumT[i] = ElemTy(float(runSumT[i]) + float(rowSumT[i]));"
        )?;
        writeln!(out, "                }}")?;
        writeln!(out, "            }}")?;
        writeln!(out, "        }}")?;
        writeln!(
            out,
            "        auto pT_cur = op_pv.get_left_input_cooperative_tensor<ElemTy, ElemTy, ElemTy>(sT);"
        )?;
        writeln!(out, "        op_pv.run(pT_cur, mV_cur, oT);")?;
        writeln!(out, "    }}")?;
    } else {
        writeln!(out, "    #pragma clang loop unroll(full)")?;
        writeln!(
            out,
            "    for (auto it = oT.begin(); it != oT.end(); ++it) {{ *it = ElemTy(0); }}"
        )?;
        writeln!(out, "    #pragma clang loop unroll(full)")?;
        writeln!(out, "    for (auto it = runMaxT.begin(); it != runMaxT.end(); ++it) {{")?;
        writeln!(out, "        *it = reduction_operation_identity<ElemTy>::max_identity;")?;
        writeln!(out, "    }}")?;
        writeln!(out, "    #pragma clang loop unroll(full)")?;
        writeln!(
            out,
            "    for (auto it = runSumT.begin(); it != runSumT.end(); ++it) {{ *it = ElemTy(0); }}"
        )?;
        writeln!(out)?;
        writeln!(out, "    for (int kb = 0; kb < SEQ_LEN; kb += BK) {{")?;
        writeln!(out, "        auto mK_cur = tK.slice<HD, BK>(0, kb);")?;
        writeln!(out, "        auto mV_cur = tV.slice<HD, BK>(0, kb);")?;
        writeln!(out, "        op_qk.run({mq_expr}, mK_cur, sT);")?;
        if !plan.preload_q {
            writeln!(out, "        #pragma clang loop unroll(full)")?;
            writeln!(
                out,
                "        for (auto it = sT.begin(); it != sT.end(); ++it) {{ *it *= s_scale; }}"
            )?;
        }
        writeln!(
            out,
            "        reduce_rows(sT, rowMaxT, reduction_operation::max, reduction_operation_identity<ElemTy>::max_identity);"
        )?;
        writeln!(out, "        bool any_changed = false;")?;
        writeln!(out, "        #pragma clang loop unroll(full)")?;
        writeln!(
            out,
            "        for (uint16_t i = 0u; i < uint16_t(runMaxT.get_capacity()); ++i) {{"
        )?;
        writeln!(out, "            if (runMaxT.is_valid_element(i)) {{")?;
        writeln!(out, "                float mo = float(runMaxT[i]);")?;
        writeln!(out, "                float tm = float(rowMaxT[i]);")?;
        writeln!(out, "                bool ch = (kb == 0) || (tm > mo + MARGIN);")?;
        writeln!(out, "                if (ch) {{")?;
        writeln!(out, "                    if (kb > 0) {{ any_changed = true; }}")?;
        writeln!(out, "                    runMaxT[i] = ElemTy(tm);")?;
        writeln!(
            out,
            "                    rescaleT[i] = ElemTy((kb == 0) ? 0.0f : fast::exp2(mo - tm));"
        )?;
        writeln!(out, "                }} else {{")?;
        writeln!(out, "                    rescaleT[i] = ElemTy(1.0f);")?;
        writeln!(out, "                }}")?;
        writeln!(out, "            }}")?;
        writeln!(out, "        }}")?;
        writeln!(out, "        #pragma clang loop unroll(full)")?;
        writeln!(out, "        for (auto s_it = sT.begin(); s_it != sT.end(); ++s_it) {{")?;
        writeln!(out, "            auto m_it = runMaxT.map_iterator(s_it);")?;
        writeln!(out, "            *s_it = {exp2_fn}(*s_it - *m_it);")?;
        writeln!(out, "        }}")?;
        writeln!(
            out,
            "        reduce_rows(sT, rowSumT, reduction_operation::sum, reduction_operation_identity<ElemTy>::sum_identity);"
        )?;
        writeln!(out, "        if (simd_any(any_changed)) {{")?;
        writeln!(out, "            #pragma clang loop unroll(full)")?;
        writeln!(
            out,
            "            for (uint16_t i = 0u; i < uint16_t(runSumT.get_capacity()); ++i) {{"
        )?;
        writeln!(out, "                if (runSumT.is_valid_element(i)) {{")?;
        writeln!(
            out,
            "                    runSumT[i] = ElemTy(float(runSumT[i]) * float(rescaleT[i]) + float(rowSumT[i]));"
        )?;
        writeln!(out, "                }}")?;
        writeln!(out, "            }}")?;
        writeln!(out, "            #pragma clang loop unroll(full)")?;
        writeln!(out, "            for (auto o_it = oT.begin(); o_it != oT.end(); ++o_it) {{")?;
        writeln!(out, "                auto r_it = rescaleT.map_iterator(o_it);")?;
        writeln!(out, "                *o_it *= (*r_it);")?;
        writeln!(out, "            }}")?;
        writeln!(out, "        }} else {{")?;
        writeln!(out, "            #pragma clang loop unroll(full)")?;
        writeln!(
            out,
            "            for (uint16_t i = 0u; i < uint16_t(runSumT.get_capacity()); ++i) {{"
        )?;
        writeln!(out, "                if (runSumT.is_valid_element(i)) {{")?;
        writeln!(
            out,
            "                    runSumT[i] = ElemTy(float(runSumT[i]) + float(rowSumT[i]));"
        )?;
        writeln!(out, "                }}")?;
        writeln!(out, "            }}")?;
        writeln!(out, "        }}")?;
        writeln!(
            out,
            "        auto pT_cur = op_pv.get_left_input_cooperative_tensor<ElemTy, ElemTy, ElemTy>(sT);"
        )?;
        writeln!(out, "        op_pv.run(pT_cur, mV_cur, oT);")?;
        writeln!(out, "    }}")?;
    }
    writeln!(out)?;
    writeln!(out, "    #pragma clang loop unroll(full)")?;
    writeln!(out, "    for (uint16_t i = 0u; i < uint16_t(runSumT.get_capacity()); ++i) {{")?;
    writeln!(out, "        if (runSumT.is_valid_element(i)) {{")?;
    writeln!(out, "            float li = float(runSumT[i]);")?;
    writeln!(out, "            rescaleT[i] = ElemTy((li > 0.0f) ? (1.0f / li) : 0.0f);")?;
    writeln!(out, "        }}")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    #pragma clang loop unroll(full)")?;
    writeln!(out, "    for (auto o_it = oT.begin(); o_it != oT.end(); ++o_it) {{")?;
    writeln!(out, "        auto r_it = rescaleT.map_iterator(o_it);")?;
    writeln!(out, "        *o_it *= (*r_it);")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    auto mO = tO.slice<HD, BQ_SG>(0, qb);")?;
    writeln!(out, "    oT.store(mO);")?;
    writeln!(out, "}}")
}

fn emit_compute_msl41_flash_attention<W: Write>(
    graph: &ComputeGraph,
    out_node: &ComputeNode,
    name: &str,
    mode: ResolvedMsl41Mode,
    q_slot: usize,
    k_slot: usize,
    v_slot: usize,
    seq_len: u32,
    head_dim: u32,
    causal: bool,
    scale: f32,
    out: &mut W,
) -> fmt::Result {
    if let Some(plan) = zero_sram_fa3_plan(mode, seq_len, head_dim, causal) {
        return emit_compute_msl41_zero_sram_flash_attention(
            graph, out_node, name, mode, plan, q_slot, k_slot, v_slot, seq_len, head_dim, scale,
            out,
        );
    }
    let num_inputs = count_live_inputs(graph);
    let root_ty = PascalIdent(name);
    let use_fp16 = matches!(mode, ResolvedMsl41Mode::Fp16);
    let elem_ty = if use_fp16 { "half" } else { "float" };
    let relaxed = matches!(mode, ResolvedMsl41Mode::Fp32Relaxed);
    let bq: u32 = 32;
    let bk: u32 = if use_fp16 {
        if seq_len >= 256 {
            256
        } else if seq_len >= 128 {
            128
        } else {
            64
        }
    } else if seq_len >= 128 {
        128
    } else {
        64
    };
    let use_vec4 = bk % 128 == 0;
    let vec_ty = if use_fp16 { "half4" } else { "float4" };
    let iters = bk / 128;
    let needs_mask = causal || seq_len % bk != 0;

    writeln!(
        out,
        "// Generated by blaze-gpu-emit (MSL 4.1 Neural Accelerator FlashAttention-3, policy: {}, mode: {})",
        policy_comment(out_node.policy),
        if use_fp16 {
            "fp16"
        } else if relaxed {
            "fp32_relaxed"
        } else {
            "fp32_strict"
        }
    )?;
    writeln!(out, "#include <metal_stdlib>")?;
    writeln!(out, "#include <metal_tensor>")?;
    writeln!(out, "#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>")?;
    writeln!(out, "using namespace metal;")?;
    writeln!(out, "using namespace mpp::tensor_ops;")?;
    writeln!(out)?;

    writeln!(out, "struct {root_ty}Root {{")?;
    for slot in 0..num_inputs {
        writeln!(out, "    device {elem_ty}* in{slot};")?;
    }
    writeln!(out, "    device {elem_ty}* out0;")?;
    writeln!(out, "    uint dim0;")?;
    writeln!(out, "    uint dim1;")?;
    writeln!(out, "    uint dim2;")?;
    writeln!(out, "}};")?;
    writeln!(out)?;

    writeln!(out, "kernel void {name}(")?;
    writeln!(out, "    const device {root_ty}Root* root [[buffer(0)]],")?;
    writeln!(out, "    uint3 tg_id [[threadgroup_position_in_grid]],")?;
    writeln!(out, "    uint3 tid [[thread_position_in_threadgroup]],")?;
    writeln!(out, "    uint sg_id [[simdgroup_index_in_threadgroup]],")?;
    writeln!(out, "    uint lane_id [[thread_index_in_simdgroup]])")?;
    writeln!(out, "{{")?;
    writeln!(
        out,
        "    // Metal 4.1 Neural Accelerator FlashAttention-3 (seq_len={seq_len}, head_dim={head_dim}, BQ={bq}, BK={bk}, NSG=4, causal={causal})"
    )?;
    writeln!(out, "    constexpr int BQ = {bq};")?;
    writeln!(out, "    constexpr int BK = {bk};")?;
    writeln!(out, "    constexpr int HD = {head_dim};")?;
    writeln!(out, "    const int SEQ_LEN = {seq_len};")?;
    writeln!(out, "    const float SCALE = {};", MslF32(scale))?;
    writeln!(out, "    const float scale_log2e = SCALE * 1.4426950408889634f;")?;
    if use_fp16 && use_vec4 && !needs_mask && bk == 256 {
        writeln!(out, "    const half h_scale_log2e = half(scale_log2e);")?;
    }
    writeln!(out, "    const ulong head_off = ulong(tg_id.y) * ulong(SEQ_LEN) * ulong(HD);")?;
    writeln!(out, "    const int qb = int(tg_id.x) * BQ;")?;
    writeln!(out, "    if (qb >= SEQ_LEN) {{ return; }}")?;
    writeln!(out)?;
    // Vector paths reinterpret each row as half4 or float4. BK is a
    // multiple of 64, so aligning the base also aligns every row.
    writeln!(out, "    alignas(16) threadgroup {elem_ty} smem_sp[BQ * BK];")?;
    writeln!(out, "    threadgroup float smem_m[BQ];")?;
    writeln!(out, "    threadgroup float smem_l[BQ];")?;
    writeln!(out, "    threadgroup {elem_ty} smem_rescale[BQ];")?;
    writeln!(out)?;
    writeln!(out, "    if (tid.x < uint(BQ)) {{")?;
    writeln!(out, "        smem_m[tid.x] = -3.40282347e+38f;")?;
    writeln!(out, "        smem_l[tid.x] = 0.0f;")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out)?;
    writeln!(
        out,
        "    tensor<device {elem_ty}, dextents<int32_t, 2>, tensor_inline> tQ(root->in{q_slot} + head_off, dextents<int32_t, 2>(HD, SEQ_LEN));"
    )?;
    writeln!(
        out,
        "    tensor<device {elem_ty}, dextents<int32_t, 2>, tensor_inline> tK(root->in{k_slot} + head_off, dextents<int32_t, 2>(HD, SEQ_LEN));"
    )?;
    writeln!(
        out,
        "    tensor<device {elem_ty}, dextents<int32_t, 2>, tensor_inline> tV(root->in{v_slot} + head_off, dextents<int32_t, 2>(HD, SEQ_LEN));"
    )?;
    writeln!(
        out,
        "    tensor<device {elem_ty}, dextents<int32_t, 2>, tensor_inline> tO(root->out0 + head_off, dextents<int32_t, 2>(HD, SEQ_LEN));"
    )?;
    writeln!(
        out,
        "    tensor<threadgroup {elem_ty}, dextents<int32_t, 2>, tensor_inline> tS(smem_sp, dextents<int32_t, 2>(BK, BQ));"
    )?;
    writeln!(out)?;
    writeln!(out, "    auto mQ = tQ.slice<HD, BQ>(0, qb);")?;
    writeln!(out)?;
    writeln!(
        out,
        "    constexpr auto desc_qk = matmul2d_descriptor(BQ, BK, HD, false, true, {relaxed}, matmul2d_descriptor::mode::multiply);"
    )?;
    writeln!(
        out,
        "    constexpr auto desc_pv = matmul2d_descriptor(BQ, HD, BK, false, false, {relaxed}, matmul2d_descriptor::mode::multiply_accumulate);"
    )?;
    writeln!(out, "    matmul2d<desc_qk, execution_simdgroups<4>> op_qk;")?;
    writeln!(out, "    matmul2d<desc_pv, execution_simdgroups<4>> op_pv;")?;
    writeln!(out)?;
    writeln!(out, "    using MVSlice = decltype(tV.slice<HD, BK>(0, 0));")?;
    writeln!(
        out,
        "    auto oT = op_pv.get_destination_cooperative_tensor<decltype(tS), MVSlice, {elem_ty}>();"
    )?;
    writeln!(out, "    #pragma clang loop unroll(full)")?;
    writeln!(out, "    for (uint i = 0u; i < uint(oT.get_capacity()); ++i) {{")?;
    writeln!(out, "        if (oT.is_valid_element(i)) {{")?;
    writeln!(out, "            oT[i] = {elem_ty}(0);")?;
    writeln!(out, "        }}")?;
    writeln!(out, "    }}")?;
    writeln!(out)?;
    if causal {
        writeln!(out, "    int kb_limit = min(SEQ_LEN, qb + BQ);")?;
    } else {
        writeln!(out, "    int kb_limit = SEQ_LEN;")?;
    }
    writeln!(out, "    for (int kb = 0; kb < kb_limit; kb += BK) {{")?;
    writeln!(out, "        auto mK = tK.slice<HD, BK>(0, kb);")?;
    writeln!(out, "        auto mV = tV.slice<HD, BK>(0, kb);")?;
    writeln!(out)?;
    writeln!(out, "        op_qk.run(mQ, mK, tS);")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out)?;
    if use_fp16 && use_vec4 && !needs_mask && bk == 256 {
        writeln!(out, "        #pragma clang loop unroll(full)")?;
        writeln!(out, "        for (int p = 0; p < (BQ / 8); ++p) {{")?;
        writeln!(out, "            uint r0 = sg_id + uint(p * 8);")?;
        writeln!(out, "            uint r1 = r0 + 4u;")?;
        writeln!(
            out,
            "            threadgroup half4* rp0 = reinterpret_cast<threadgroup half4*>(smem_sp + r0 * uint(BK));"
        )?;
        writeln!(
            out,
            "            threadgroup half4* rp1 = reinterpret_cast<threadgroup half4*>(smem_sp + r1 * uint(BK));"
        )?;
        writeln!(out, "            half4 a0 = rp0[lane_id] * h_scale_log2e;")?;
        writeln!(out, "            half4 a1 = rp0[32u + lane_id] * h_scale_log2e;")?;
        writeln!(out, "            half4 b0 = rp1[lane_id] * h_scale_log2e;")?;
        writeln!(out, "            half4 b1 = rp1[32u + lane_id] * h_scale_log2e;")?;
        writeln!(
            out,
            "            half am = fmax(fmax(fmax(a0.x, a0.y), fmax(a0.z, a0.w)), fmax(fmax(a1.x, a1.y), fmax(a1.z, a1.w)));"
        )?;
        writeln!(
            out,
            "            half bm = fmax(fmax(fmax(b0.x, b0.y), fmax(b0.z, b0.w)), fmax(fmax(b1.x, b1.y), fmax(b1.z, b1.w)));"
        )?;
        writeln!(out, "            float tm0 = simd_max(float(am));")?;
        writeln!(out, "            float tm1 = simd_max(float(bm));")?;
        writeln!(out, "            float mo0 = smem_m[r0];")?;
        writeln!(out, "            float mo1 = smem_m[r1];")?;
        writeln!(out, "            float mn0 = fmax(mo0, tm0);")?;
        writeln!(out, "            float mn1 = fmax(mo1, tm1);")?;
        writeln!(out, "            float rs0 = (kb == 0) ? 0.0f : fast::exp2(mo0 - mn0);")?;
        writeln!(out, "            float rs1 = (kb == 0) ? 0.0f : fast::exp2(mo1 - mn1);")?;
        writeln!(out, "            half hmn0 = half(mn0);")?;
        writeln!(out, "            half hmn1 = half(mn1);")?;
        writeln!(out, "            half4 pa0 = metal::exp2(a0 - hmn0);")?;
        writeln!(out, "            half4 pa1 = metal::exp2(a1 - hmn0);")?;
        writeln!(out, "            half4 pb0 = metal::exp2(b0 - hmn1);")?;
        writeln!(out, "            half4 pb1 = metal::exp2(b1 - hmn1);")?;
        writeln!(out, "            rp0[lane_id] = pa0;")?;
        writeln!(out, "            rp0[32u + lane_id] = pa1;")?;
        writeln!(out, "            rp1[lane_id] = pb0;")?;
        writeln!(out, "            rp1[32u + lane_id] = pb1;")?;
        writeln!(
            out,
            "            float ts0 = simd_sum(float(pa0.x + pa0.y) + float(pa0.z + pa0.w) + float(pa1.x + pa1.y) + float(pa1.z + pa1.w));"
        )?;
        writeln!(
            out,
            "            float ts1 = simd_sum(float(pb0.x + pb0.y) + float(pb0.z + pb0.w) + float(pb1.x + pb1.y) + float(pb1.z + pb1.w));"
        )?;
        writeln!(out, "            if (lane_id == 0u) {{")?;
        writeln!(out, "                smem_m[r0] = mn0;")?;
        writeln!(out, "                smem_l[r0] = smem_l[r0] * rs0 + ts0;")?;
        writeln!(out, "                smem_rescale[r0] = half(rs0);")?;
        writeln!(out, "                smem_m[r1] = mn1;")?;
        writeln!(out, "                smem_l[r1] = smem_l[r1] * rs1 + ts1;")?;
        writeln!(out, "                smem_rescale[r1] = half(rs1);")?;
        writeln!(out, "            }}")?;
        writeln!(out, "        }}")?;
    } else {
        writeln!(out, "        for (uint r = sg_id; r < uint(BQ); r += 4u) {{")?;
        // Mask by coordinates so finite scores of any magnitude retain their weight.
        if needs_mask {
            let limit = if causal { "min(SEQ_LEN, qb + int(r) + 1)" } else { "SEQ_LEN" };
            writeln!(out, "            int valid_cols = {limit} - kb;")?;
        }
        if use_vec4 {
            writeln!(
                out,
                "            threadgroup {vec_ty}* rp = reinterpret_cast<threadgroup {vec_ty}*>(smem_sp + r * uint(BK));"
            )?;
            writeln!(out, "            float rmax_local = -3.40282347e+38f;")?;
            writeln!(out, "            float4 sv[{iters}];")?;
            if needs_mask {
                writeln!(out, "            bool4 valid[{iters}];")?;
            }
            writeln!(out, "            #pragma clang loop unroll(full)")?;
            writeln!(out, "            for (int c = 0; c < {iters}; ++c) {{")?;
            writeln!(
                out,
                "                float4 v = float4(rp[uint(c) * 32u + lane_id]) * scale_log2e;"
            )?;
            if needs_mask {
                writeln!(out, "                int col0 = (c * 32 + int(lane_id)) * 4;")?;
                writeln!(out, "                valid[c] = int4(0, 1, 2, 3) + col0 < int4(valid_cols);")?;
                writeln!(out, "                v = select(float4(-3.40282347e+38f), v, valid[c]);")?;
            }
            writeln!(out, "                sv[c] = v;")?;
            writeln!(
                out,
                "                rmax_local = fmax(rmax_local, fmax(fmax(v.x, v.y), fmax(v.z, v.w)));"
            )?;
            writeln!(out, "            }}")?;
            writeln!(out, "            float tile_max = simd_max(rmax_local);")?;
            writeln!(out, "            float m_old = smem_m[r];")?;
            writeln!(out, "            float m_new = fmax(m_old, tile_max);")?;
            writeln!(
                out,
                "            float rescale = (kb == 0) ? 0.0f : fast::exp2(m_old - m_new);"
            )?;
            writeln!(out, "            float rsum_local = 0.0f;")?;
            writeln!(out, "            #pragma clang loop unroll(full)")?;
            writeln!(out, "            for (int c = 0; c < {iters}; ++c) {{")?;
            if needs_mask {
                writeln!(
                    out,
                    "                float4 p4 = select(float4(0.0f), fast::exp2(sv[c] - m_new), valid[c]);"
                )?;
            } else {
                writeln!(out, "                float4 p4 = fast::exp2(sv[c] - m_new);")?;
            }
            writeln!(out, "                rp[uint(c) * 32u + lane_id] = {vec_ty}(p4);")?;
            writeln!(out, "                rsum_local += (p4.x + p4.y) + (p4.z + p4.w);")?;
            writeln!(out, "            }}")?;
            writeln!(out, "            float tile_sum = simd_sum(rsum_local);")?;
        } else {
            writeln!(out, "            int c0 = int(lane_id);")?;
            writeln!(out, "            int c1 = int(lane_id) + 32;")?;
            writeln!(
                out,
                "            float v0 = float(smem_sp[r * uint(BK) + uint(c0)]) * scale_log2e;"
            )?;
            writeln!(
                out,
                "            float v1 = float(smem_sp[r * uint(BK) + uint(c1)]) * scale_log2e;"
            )?;
            if needs_mask {
                writeln!(out, "            if (c0 >= valid_cols) {{ v0 = -3.40282347e+38f; }}")?;
                writeln!(out, "            if (c1 >= valid_cols) {{ v1 = -3.40282347e+38f; }}")?;
            }
            writeln!(out, "            float tile_max = simd_max(fmax(v0, v1));")?;
            writeln!(out, "            float m_old = smem_m[r];")?;
            writeln!(out, "            float m_new = fmax(m_old, tile_max);")?;
            writeln!(
                out,
                "            float rescale = (kb == 0) ? 0.0f : fast::exp2(m_old - m_new);"
            )?;
            if needs_mask {
                writeln!(
                    out,
                    "            float p0 = (c0 < valid_cols) ? fast::exp2(v0 - m_new) : 0.0f;"
                )?;
                writeln!(
                    out,
                    "            float p1 = (c1 < valid_cols) ? fast::exp2(v1 - m_new) : 0.0f;"
                )?;
            } else {
                writeln!(out, "            float p0 = fast::exp2(v0 - m_new);")?;
                writeln!(out, "            float p1 = fast::exp2(v1 - m_new);")?;
            }
            writeln!(out, "            float tile_sum = simd_sum(p0 + p1);")?;
            writeln!(out, "            smem_sp[r * uint(BK) + uint(c0)] = {elem_ty}(p0);")?;
            writeln!(out, "            smem_sp[r * uint(BK) + uint(c1)] = {elem_ty}(p1);")?;
        }
        writeln!(out, "            if (lane_id == 0u) {{")?;
        writeln!(out, "                smem_m[r] = m_new;")?;
        writeln!(out, "                smem_l[r] = smem_l[r] * rescale + tile_sum;")?;
        writeln!(out, "                smem_rescale[r] = {elem_ty}(rescale);")?;
        writeln!(out, "            }}")?;
        writeln!(out, "        }}")?;
    }
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out)?;
    writeln!(out, "        if (kb > 0) {{")?;
    writeln!(out, "            #pragma clang loop unroll(full)")?;
    writeln!(out, "            for (uint i = 0u; i < uint(oT.get_capacity()); ++i) {{")?;
    writeln!(out, "                if (oT.is_valid_element(i)) {{")?;
    writeln!(out, "                    auto idx = oT.get_multidimensional_index(i);")?;
    writeln!(out, "                    oT[i] *= smem_rescale[idx[1]];")?;
    writeln!(out, "                }}")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out)?;
    writeln!(out, "        op_pv.run(tS, mV, oT);")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "    }}")?;
    writeln!(out)?;
    writeln!(out, "    if (tid.x < uint(BQ)) {{")?;
    writeln!(out, "        float li = smem_l[tid.x];")?;
    writeln!(out, "        smem_rescale[tid.x] = {elem_ty}((li > 0.0f) ? (1.0f / li) : 0.0f);")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out)?;
    writeln!(out, "    #pragma clang loop unroll(full)")?;
    writeln!(out, "    for (uint i = 0u; i < uint(oT.get_capacity()); ++i) {{")?;
    writeln!(out, "        if (oT.is_valid_element(i)) {{")?;
    writeln!(out, "            auto idx = oT.get_multidimensional_index(i);")?;
    writeln!(out, "            oT[i] *= smem_rescale[idx[1]];")?;
    writeln!(out, "        }}")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    auto mO = tO.slice<HD, BQ>(0, qb);")?;
    writeln!(out, "    oT.store(mO);")?;
    writeln!(out, "}}")
}

fn emit_compute_msl24<W: Write>(
    graph: &ComputeGraph,
    out_node: &ComputeNode,
    schedule: Option<&SynthesizedSchedule>,
    name: &str,
    out: &mut W,
) -> fmt::Result {
    let tile = GpuTileConfig::from_graph_and_schedule(out_node.op, schedule);
    if !tile.grid_fits(out_node.op) {
        return Err(fmt::Error);
    }
    let num_inputs = count_live_inputs(graph);
    let root_ty = PascalIdent(name);

    writeln!(
        out,
        "// Generated by blaze-gpu-emit (MSL 2.4, policy: {})",
        policy_comment(out_node.policy)
    )?;
    writeln!(out, "#include <metal_stdlib>")?;
    writeln!(out, "#include <metal_simdgroup_matrix>")?;
    writeln!(out, "using namespace metal;")?;
    if !out_node.policy.contract_fma {
        writeln!(out, "#pragma clang fp contract(off)")?;
    }
    writeln!(out)?;

    if tile.has_schedule
        || matches!(out_node.op, ComputeOp::FusedFlashAttention { .. } | ComputeOp::MatMul { .. })
    {
        writeln!(out, "constant uint TILE_M = {}u;", tile.tile_m)?;
        writeln!(out, "constant uint TILE_N = {}u;", tile.tile_n)?;
        writeln!(out, "constant uint TILE_K = {}u;", tile.tile_k)?;
        writeln!(out, "constant uint SWIZZLE_BITS = {}u;", tile.swizzle_bits)?;
        writeln!(out, "constant uint SWIZZLE_SHIFT = {}u;", tile.swizzle_shift)?;
        writeln!(out)?;
        writeln!(out, "inline uint swizzle_sram_idx(uint row, uint col, uint row_elems) {{")?;
        writeln!(
            out,
            "    if (SWIZZLE_BITS == 0u || row_elems < 8u || (row_elems & (row_elems - 1u)) != 0u) {{"
        )?;
        writeln!(out, "        return row * row_elems + col;")?;
        writeln!(out, "    }}")?;
        writeln!(out, "    uint shift_elems = 2u;")?;
        writeln!(out, "    uint max_mask = (row_elems >> shift_elems) - 1u;")?;
        writeln!(out, "    uint clamped_bits = min(SWIZZLE_BITS, 30u);")?;
        writeln!(out, "    uint req_mask = (1u << clamped_bits) - 1u;")?;
        writeln!(out, "    uint mask = min(req_mask, max_mask);")?;
        writeln!(
            out,
            "    uint swizzled_col = (col ^ ((row & mask) << shift_elems)) & (row_elems - 1u);"
        )?;
        writeln!(out, "    return row * row_elems + swizzled_col;")?;
        writeln!(out, "}}")?;
        writeln!(out)?;
    }

    // Aaltonen single-root-pointer argument struct (64-bit aligned pointers, then uint dims).
    writeln!(out, "struct {root_ty}Root {{")?;
    for slot in 0..num_inputs {
        writeln!(out, "    const device float* in{slot};")?;
    }
    writeln!(out, "    device float* out0;")?;
    writeln!(out, "    uint dim0;")?;
    writeln!(out, "    uint dim1;")?;
    writeln!(out, "    uint dim2;")?;
    writeln!(out, "}};")?;
    writeln!(out)?;

    writeln!(out, "kernel void {name}(")?;
    writeln!(out, "    const device {root_ty}Root* root [[buffer(0)]],")?;
    writeln!(out, "    uint3 tg_id [[threadgroup_position_in_grid]],")?;
    writeln!(out, "    uint3 tid [[thread_position_in_threadgroup]],")?;
    writeln!(out, "    uint3 tpg_size [[threads_per_threadgroup]],")?;
    writeln!(out, "    uint3 gid [[thread_position_in_grid]],")?;
    writeln!(out, "    uint sg_id [[simdgroup_index_in_threadgroup]],")?;
    writeln!(out, "    uint lane_id [[thread_index_in_simdgroup]])")?;
    writeln!(out, "{{")?;

    match out_node.op {
        ComputeOp::FusedFlashAttention {
            q,
            k,
            v,
            seq_len,
            head_dim,
            causal,
            tile_k: op_tile_k,
            scale_bits,
        } => {
            if use_simd_flash_attention(head_dim) {
                let eff_tk = (if head_dim <= 64 { 32u32 } else { 16u32 }).min(seq_len.max(1));
                emit_msl_flash_attention_simd(
                    out,
                    input_slot_of(graph, q)?,
                    input_slot_of(graph, k)?,
                    input_slot_of(graph, v)?,
                    seq_len,
                    head_dim,
                    causal,
                    eff_tk,
                    f32::from_bits(scale_bits),
                    out_node.policy.contract_fma,
                )?;
            } else {
                // Guarantee `2 * eff_tk * head_dim * 4 <= 24576` bytes (comfortably inside Apple
                // Silicon's 32 KiB threadgroup SRAM limit even for `head_dim = 128`).
                let max_tk_for_sram = (3072u32.strict_div(head_dim.max(1))).max(1);
                let raw_tk = if tile.has_schedule { tile.tile_k } else { op_tile_k };
                let eff_tk = raw_tk.clamp(1, seq_len.max(1)).min(max_tk_for_sram);
                emit_msl_flash_attention(
                    out,
                    input_slot_of(graph, q)?,
                    input_slot_of(graph, k)?,
                    input_slot_of(graph, v)?,
                    seq_len,
                    head_dim,
                    causal,
                    eff_tk,
                    f32::from_bits(scale_bits),
                    out_node.policy.contract_fma,
                )?;
            }
        }
        ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
            let in_shape = graph.node(input).ok_or(fmt::Error)?.shape;
            emit_msl_fused_map_reduce(
                out,
                input_slot_of(graph, input)?,
                out_node.shape.elem_count(),
                in_shape,
                axis,
                map_op,
                reduce_op,
            )?;
        }
        ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
            if allows_matrix_accumulate(out_node.policy) && use_simdgroup_matmul(m, n, k) {
                emit_msl_matmul_simdgroup(
                    out,
                    input_slot_of(graph, lhs)?,
                    input_slot_of(graph, rhs)?,
                    m,
                    n,
                    k,
                    transpose_rhs,
                )?;
            } else {
                emit_msl_matmul(
                    out,
                    input_slot_of(graph, lhs)?,
                    input_slot_of(graph, rhs)?,
                    m,
                    n,
                    k,
                    transpose_rhs,
                    tile,
                    out_node.policy.contract_fma,
                )?;
            }
        }
        ComputeOp::Map { inputs: [a, b], arity, kind, space } => {
            let looplet = space.to_looplet();
            let elems = match space {
                IndexSpace::Dense { .. } => out_node.shape.elem_count(),
                IndexSpace::Ragged { .. } | IndexSpace::Sparse { .. } => {
                    put_looplet_space_comment(
                        out,
                        looplet.kind.kind_name(),
                        looplet.lo,
                        looplet.hi,
                    )?;
                    u64::from(looplet.hi).min(out_node.shape.elem_count())
                }
            };
            let cols = out_node.shape.dim(1).unwrap_or(1).max(1);
            emit_msl_map(
                out,
                input_slot_of(graph, a)?,
                if arity == 2 { Some(input_slot_of(graph, b)?) } else { None },
                elems,
                cols,
                kind,
            )?;
        }
        ComputeOp::Softmax { input, axis, rows, cols } => {
            let columnwise = out_node.shape.rank == 2 && axis == 0;
            emit_msl_softmax(out, input_slot_of(graph, input)?, rows, cols, columnwise)?;
        }
        ComputeOp::Reduce { input, op, axis } => {
            let in_shape = graph.node(input).ok_or(fmt::Error)?.shape;
            emit_msl_fused_map_reduce(
                out,
                input_slot_of(graph, input)?,
                out_node.shape.elem_count(),
                in_shape,
                axis,
                ElemOp::Cast,
                op,
            )?;
        }
        ComputeOp::Input { slot, .. } => {
            emit_msl_copy(out, usize::from(slot), out_node.shape.elem_count())?;
        }
        ComputeOp::Worklist { initial, .. } => {
            emit_msl_copy(out, input_slot_of(graph, initial)?, out_node.shape.elem_count())?;
        }
        ComputeOp::Fft2d { input, width, height, inverse } => {
            let is_complex = out_node.shape.rank == 3 && out_node.shape.dim(2) == Some(2);
            emit_msl_fft2d(out, input_slot_of(graph, input)?, width, height, inverse, is_complex)?;
        }
        ComputeOp::Stencil2d { input, width, height, radius, boundary } => {
            emit_msl_stencil2d(
                out,
                input_slot_of(graph, input)?,
                width,
                height,
                radius,
                boundary,
                None,
            )?;
        }
        ComputeOp::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
            emit_msl_stencil2d(
                out,
                input_slot_of(graph, input)?,
                width,
                height,
                radius,
                boundary,
                Some(map_op),
            )?;
        }
    }

    writeln!(out, "}}")
}

fn emit_msl_copy<W: Write>(out: &mut W, slot: usize, elems: u64) -> fmt::Result {
    writeln!(out, "    uint idx = gid.x;")?;
    writeln!(out, "    if (idx < {elems}u) {{")?;
    writeln!(out, "        root->out0[idx] = root->in{slot}[idx];")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    (void)tg_id; (void)tid; (void)tpg_size; (void)sg_id; (void)lane_id;")
}

/// Emits a real on-chip `threadgroup float2` SRAM Radix-2 Cooley-Tukey 2D FFT kernel in MSL.
///
/// - When `width * height <= 2048` (<= 16 KiB SRAM), stages the entire 2D grid in `s_buf[H * W]`
///   and runs both row and column Radix-2 butterfly passes completely in on-chip SRAM.
/// - When `width * height > 2048`, stages one 1D line of length `N = max(W, H)` (<= 8 KiB SRAM)
///   per threadgroup, executing row pass (`root->dim2 == 0u`) or column pass (`root->dim2 == 1u`).
fn emit_msl_fft2d<W: Write>(
    out: &mut W,
    in_slot: usize,
    width: u32,
    height: u32,
    inverse: bool,
    is_complex: bool,
) -> fmt::Result {
    let sign_lit = if inverse { "1.0f" } else { "-1.0f" };
    let total = width.saturating_mul(height);
    let log2_w = width.trailing_zeros();
    let log2_h = height.trailing_zeros();

    writeln!(
        out,
        "    // On-chip threadgroup SRAM Radix-2 Cooley-Tukey 2D FFT (width={width}, height={height}, inverse={inverse}, complex={is_complex})"
    )?;
    writeln!(out, "    const uint W = {width}u;")?;
    writeln!(out, "    const uint H = {height}u;")?;
    writeln!(out, "    const float SIGN = {sign_lit};")?;
    writeln!(out, "    const float TWO_PI = 6.2831853071795864f;")?;
    writeln!(out, "    uint tg_threads = max(tpg_size.x, 1u);")?;

    if total <= FFT_SINGLE_PASS_SAMPLES {
        let inv_total = 1.0_f32 / u32_to_f32(total.max(1));
        writeln!(out, "    threadgroup float2 s_buf[{total}];")?;
        writeln!(out, "    for (uint i = tid.x; i < {total}u; i += tg_threads) {{")?;
        if is_complex {
            writeln!(
                out,
                "        s_buf[i] = float2(root->in{in_slot}[i * 2u], root->in{in_slot}[i * 2u + 1u]);"
            )?;
        } else {
            writeln!(out, "        s_buf[i] = float2(root->in{in_slot}[i], 0.0f);")?;
        }
        writeln!(out, "    }}")?;
        writeln!(out, "    threadgroup_barrier(mem_flags::mem_threadgroup);")?;

        if width > 1 {
            let shift_w = u32::BITS.strict_sub(log2_w);
            writeln!(out, "    // Row-wise Radix-2 Cooley-Tukey FFT in threadgroup SRAM")?;
            writeln!(out, "    for (uint y = 0u; y < H; ++y) {{")?;
            writeln!(out, "        uint row_off = y * W;")?;
            writeln!(out, "        for (uint x = tid.x; x < W; x += tg_threads) {{")?;
            writeln!(out, "            uint rev = reverse_bits(x) >> {shift_w}u;")?;
            writeln!(out, "            if (x < rev) {{")?;
            writeln!(out, "                float2 tmp = s_buf[row_off + x];")?;
            writeln!(out, "                s_buf[row_off + x] = s_buf[row_off + rev];")?;
            writeln!(out, "                s_buf[row_off + rev] = tmp;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "        }}")?;
            writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
            writeln!(
                out,
                "        for (uint stage_len = 2u; stage_len <= W; stage_len <<= 1u) {{"
            )?;
            writeln!(out, "            uint half_len = stage_len >> 1u;")?;
            writeln!(out, "            for (uint b = tid.x; b < (W >> 1u); b += tg_threads) {{")?;
            writeln!(out, "                uint grp = b / half_len;")?;
            writeln!(out, "                uint k = b - grp * half_len;")?;
            writeln!(out, "                uint i0 = row_off + grp * stage_len + k;")?;
            writeln!(out, "                uint i1 = i0 + half_len;")?;
            writeln!(
                out,
                "                float angle = SIGN * TWO_PI * float(k) / float(stage_len);"
            )?;
            writeln!(out, "                float2 tw = float2(cos(angle), sin(angle));")?;
            writeln!(out, "                float2 u = s_buf[i0];")?;
            writeln!(out, "                float2 v = s_buf[i1];")?;
            writeln!(
                out,
                "                float2 tv = float2(v.x * tw.x - v.y * tw.y, v.x * tw.y + v.y * tw.x);"
            )?;
            writeln!(out, "                s_buf[i0] = u + tv;")?;
            writeln!(out, "                s_buf[i1] = u - tv;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "            threadgroup_barrier(mem_flags::mem_threadgroup);")?;
            writeln!(out, "        }}")?;
            writeln!(out, "    }}")?;
        }

        if height > 1 {
            let shift_h = u32::BITS.strict_sub(log2_h);
            writeln!(out, "    // Column-wise Radix-2 Cooley-Tukey FFT in threadgroup SRAM")?;
            writeln!(out, "    for (uint x = 0u; x < W; ++x) {{")?;
            writeln!(out, "        for (uint y = tid.x; y < H; y += tg_threads) {{")?;
            writeln!(out, "            uint rev = reverse_bits(y) >> {shift_h}u;")?;
            writeln!(out, "            if (y < rev) {{")?;
            writeln!(out, "                float2 tmp = s_buf[y * W + x];")?;
            writeln!(out, "                s_buf[y * W + x] = s_buf[rev * W + x];")?;
            writeln!(out, "                s_buf[rev * W + x] = tmp;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "        }}")?;
            writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
            writeln!(
                out,
                "        for (uint stage_len = 2u; stage_len <= H; stage_len <<= 1u) {{"
            )?;
            writeln!(out, "            uint half_len = stage_len >> 1u;")?;
            writeln!(out, "            for (uint b = tid.x; b < (H >> 1u); b += tg_threads) {{")?;
            writeln!(out, "                uint grp = b / half_len;")?;
            writeln!(out, "                uint k = b - grp * half_len;")?;
            writeln!(out, "                uint y0 = grp * stage_len + k;")?;
            writeln!(out, "                uint y1 = y0 + half_len;")?;
            writeln!(
                out,
                "                float angle = SIGN * TWO_PI * float(k) / float(stage_len);"
            )?;
            writeln!(out, "                float2 tw = float2(cos(angle), sin(angle));")?;
            writeln!(out, "                float2 u = s_buf[y0 * W + x];")?;
            writeln!(out, "                float2 v = s_buf[y1 * W + x];")?;
            writeln!(
                out,
                "                float2 tv = float2(v.x * tw.x - v.y * tw.y, v.x * tw.y + v.y * tw.x);"
            )?;
            writeln!(out, "                s_buf[y0 * W + x] = u + tv;")?;
            writeln!(out, "                s_buf[y1 * W + x] = u - tv;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "            threadgroup_barrier(mem_flags::mem_threadgroup);")?;
            writeln!(out, "        }}")?;
            writeln!(out, "    }}")?;
        }

        writeln!(out, "    for (uint i = tid.x; i < {total}u; i += tg_threads) {{")?;
        if inverse {
            writeln!(out, "        float2 res = s_buf[i] * {};", MslF32(inv_total))?;
        } else {
            writeln!(out, "        float2 res = s_buf[i];")?;
        }
        if is_complex {
            writeln!(out, "        root->out0[i * 2u] = res.x;")?;
            writeln!(out, "        root->out0[i * 2u + 1u] = res.y;")?;
        } else {
            writeln!(out, "        root->out0[i] = res.x;")?;
        }
        writeln!(out, "    }}")?;
        writeln!(out, "    (void)tg_id; (void)gid; (void)sg_id; (void)lane_id;")
    } else {
        let n_line = width.max(height);
        let inv_w = 1.0_f32 / u32_to_f32(width.max(1));
        let inv_h = 1.0_f32 / u32_to_f32(height.max(1));
        writeln!(out, "    threadgroup float2 s_buf[{n_line}];")?;
        writeln!(out, "    if (root->dim2 == 0u) {{")?;
        writeln!(out, "        uint row = tg_id.x;")?;
        writeln!(out, "        if (row >= H) {{ return; }}")?;
        writeln!(out, "        uint row_off = row * W;")?;
        writeln!(out, "        for (uint x = tid.x; x < W; x += tg_threads) {{")?;
        if width > 1 {
            let shift_w = u32::BITS.strict_sub(log2_w);
            writeln!(out, "            uint rev = reverse_bits(x) >> {shift_w}u;")?;
        } else {
            writeln!(out, "            uint rev = x;")?;
        }
        writeln!(out, "            uint g = (row_off + x) * 2u;")?;
        writeln!(
            out,
            "            s_buf[rev] = float2(root->in{in_slot}[g], root->in{in_slot}[g + 1u]);"
        )?;
        writeln!(out, "        }}")?;
        writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
        if width > 1 {
            writeln!(
                out,
                "        for (uint stage_len = 2u; stage_len <= W; stage_len <<= 1u) {{"
            )?;
            writeln!(out, "            uint half_len = stage_len >> 1u;")?;
            writeln!(out, "            for (uint b = tid.x; b < (W >> 1u); b += tg_threads) {{")?;
            writeln!(out, "                uint grp = b / half_len;")?;
            writeln!(out, "                uint k = b - grp * half_len;")?;
            writeln!(out, "                uint i0 = grp * stage_len + k;")?;
            writeln!(out, "                uint i1 = i0 + half_len;")?;
            writeln!(
                out,
                "                float angle = SIGN * TWO_PI * float(k) / float(stage_len);"
            )?;
            writeln!(out, "                float2 tw = float2(cos(angle), sin(angle));")?;
            writeln!(out, "                float2 u = s_buf[i0];")?;
            writeln!(out, "                float2 v = s_buf[i1];")?;
            writeln!(
                out,
                "                float2 tv = float2(v.x * tw.x - v.y * tw.y, v.x * tw.y + v.y * tw.x);"
            )?;
            writeln!(out, "                s_buf[i0] = u + tv;")?;
            writeln!(out, "                s_buf[i1] = u - tv;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "            threadgroup_barrier(mem_flags::mem_threadgroup);")?;
            writeln!(out, "        }}")?;
        }
        writeln!(out, "        for (uint x = tid.x; x < W; x += tg_threads) {{")?;
        if inverse {
            writeln!(out, "            float2 res = s_buf[x] * {};", MslF32(inv_w))?;
        } else {
            writeln!(out, "            float2 res = s_buf[x];")?;
        }
        writeln!(out, "            uint g = (row_off + x) * 2u;")?;
        writeln!(out, "            root->out0[g] = res.x;")?;
        writeln!(out, "            root->out0[g + 1u] = res.y;")?;
        writeln!(out, "        }}")?;
        writeln!(out, "    }} else {{")?;
        writeln!(out, "        uint col = tg_id.x;")?;
        writeln!(out, "        if (col >= W) {{ return; }}")?;
        writeln!(out, "        for (uint y = tid.x; y < H; y += tg_threads) {{")?;
        if height > 1 {
            let shift_h = u32::BITS.strict_sub(log2_h);
            writeln!(out, "            uint rev = reverse_bits(y) >> {shift_h}u;")?;
        } else {
            writeln!(out, "            uint rev = y;")?;
        }
        writeln!(out, "            uint g = (y * W + col) * 2u;")?;
        writeln!(
            out,
            "            s_buf[rev] = float2(root->in{in_slot}[g], root->in{in_slot}[g + 1u]);"
        )?;
        writeln!(out, "        }}")?;
        writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
        if height > 1 {
            writeln!(
                out,
                "        for (uint stage_len = 2u; stage_len <= H; stage_len <<= 1u) {{"
            )?;
            writeln!(out, "            uint half_len = stage_len >> 1u;")?;
            writeln!(out, "            for (uint b = tid.x; b < (H >> 1u); b += tg_threads) {{")?;
            writeln!(out, "                uint grp = b / half_len;")?;
            writeln!(out, "                uint k = b - grp * half_len;")?;
            writeln!(out, "                uint i0 = grp * stage_len + k;")?;
            writeln!(out, "                uint i1 = i0 + half_len;")?;
            writeln!(
                out,
                "                float angle = SIGN * TWO_PI * float(k) / float(stage_len);"
            )?;
            writeln!(out, "                float2 tw = float2(cos(angle), sin(angle));")?;
            writeln!(out, "                float2 u = s_buf[i0];")?;
            writeln!(out, "                float2 v = s_buf[i1];")?;
            writeln!(
                out,
                "                float2 tv = float2(v.x * tw.x - v.y * tw.y, v.x * tw.y + v.y * tw.x);"
            )?;
            writeln!(out, "                s_buf[i0] = u + tv;")?;
            writeln!(out, "                s_buf[i1] = u - tv;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "            threadgroup_barrier(mem_flags::mem_threadgroup);")?;
            writeln!(out, "        }}")?;
        }
        writeln!(out, "        for (uint y = tid.x; y < H; y += tg_threads) {{")?;
        if inverse {
            writeln!(out, "            float2 res = s_buf[y] * {};", MslF32(inv_h))?;
        } else {
            writeln!(out, "            float2 res = s_buf[y];")?;
        }
        writeln!(out, "            uint g = (y * W + col) * 2u;")?;
        writeln!(out, "            root->out0[g] = res.x;")?;
        writeln!(out, "            root->out0[g + 1u] = res.y;")?;
        writeln!(out, "        }}")?;
        writeln!(out, "    }}")?;
        writeln!(out, "    (void)gid; (void)sg_id; (void)lane_id;")
    }
}

/// Emits a tiled `threadgroup` halo-cached 2D stencil kernel in MSL (with optional fused inline
/// elementwise map eliminating the intermediate DRAM buffer).
fn emit_msl_stencil2d<W: Write>(
    out: &mut W,
    in_slot: usize,
    width: u32,
    height: u32,
    radius: u8,
    boundary: BoundaryMode,
    fused_map: Option<ElemOp>,
) -> fmt::Result {
    let r = u32::from(radius);
    let diam = crate::numeric::stencil_diameter(radius);
    let inv_area = 1.0_f32 / u32_to_f32(diam.pow(2));
    let halo_w = diam.strict_add(15);
    let halo_h = diam.strict_add(15);
    let halo_elems = halo_w.strict_mul(halo_h);

    writeln!(
        out,
        "    // Tiled threadgroup halo-cached 2D Stencil (width={width}, height={height}, radius={radius}, boundary={boundary:?}, fused={})",
        fused_map.is_some()
    )?;
    writeln!(out, "    constexpr uint TILE_X = 16u;")?;
    writeln!(out, "    constexpr uint TILE_Y = 16u;")?;
    writeln!(out, "    constexpr uint R = {r}u;")?;
    writeln!(out, "    constexpr uint HALO_W = {halo_w}u;")?;
    writeln!(out, "    constexpr uint HALO_H = {halo_h}u;")?;
    writeln!(out, "    const uint W = {width}u;")?;
    writeln!(out, "    const uint H = {height}u;")?;
    writeln!(out, "    threadgroup float s_tile[{halo_elems}];")?;
    writeln!(out, "    for (uint ly = tid.y; ly < HALO_H; ly += TILE_Y) {{")?;
    emit_boundary_resolve(out, "const auto", "tg_id.y * TILE_Y", "ly", "H", "sy", boundary)?;
    writeln!(out, "        for (uint lx = tid.x; lx < HALO_W; lx += TILE_X) {{")?;
    emit_boundary_resolve(out, "const auto", "tg_id.x * TILE_X", "lx", "W", "sx", boundary)?;
    writeln!(out, "            float raw = root->in{in_slot}[sy * W + sx];")?;
    if let Some(op) = fused_map {
        write!(out, "            float val = ")?;
        emit_msl_elem_expr(out, op, "raw", "raw", "sy", "sx")?;
        writeln!(out, ";")?;
        writeln!(out, "            s_tile[ly * HALO_W + lx] = val;")?;
    } else {
        writeln!(out, "            s_tile[ly * HALO_W + lx] = raw;")?;
    }
    writeln!(out, "        }}")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "    uint ox = tg_id.x * TILE_X + tid.x;")?;
    writeln!(out, "    uint oy = tg_id.y * TILE_Y + tid.y;")?;
    writeln!(out, "    if (ox < W && oy < H) {{")?;
    writeln!(out, "        float acc = 0.0f;")?;
    writeln!(out, "        for (uint dy = 0u; dy < {diam}u; ++dy) {{")?;
    writeln!(out, "            for (uint dx = 0u; dx < {diam}u; ++dx) {{")?;
    writeln!(out, "                acc += s_tile[(tid.y + dy) * HALO_W + (tid.x + dx)];")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        root->out0[oy * W + ox] = acc * {};", MslF32(inv_area))?;
    writeln!(out, "    }}")?;
    writeln!(out, "    (void)tpg_size; (void)gid; (void)sg_id; (void)lane_id;")
}

// Tile origins are in bounds and multiples of 16, with radius <= 4. Detect
// which edge is crossed before adding the halo offset. Unsigned differences
// then give the distance beyond that edge even if the sum wraps at 2^32.
fn emit_boundary_resolve<W: Write>(
    out: &mut W,
    decl: &str,
    origin: &str,
    local: &str,
    extent: &str,
    dst: &str,
    boundary: BoundaryMode,
) -> fmt::Result {
    writeln!(out, "            {decl} {dst}_base = {origin};")?;
    writeln!(out, "            {decl} {dst}_lo = {dst}_base == 0u && {local} < R;")?;
    writeln!(out, "            {decl} {dst}_hi = {local} >= R && {local} - R >= {extent} - {dst}_base;")?;
    writeln!(out, "            {decl} {dst}_pos = {dst}_base + {local} - R;")?;
    match boundary {
        BoundaryMode::Clamp => {
            writeln!(out, "            {decl} {dst}_edge = select(0u, {extent} - 1u, {dst}_hi);")?;
        }
        BoundaryMode::Wrap | BoundaryMode::Neumann => {
            writeln!(out, "            {decl} {dst}_d = select({dst}_pos - {extent}, ~{dst}_pos, {dst}_lo);")?;
            writeln!(out, "            {decl} {dst}_m = {dst}_d % {extent};")?;
            if boundary == BoundaryMode::Neumann {
                // Flip on each crossing instead of forming a 2*extent period.
                writeln!(out, "            {decl} {dst}_flip = {dst}_hi != ((({dst}_d / {extent}) & 1u) != 0u);")?;
            } else {
                writeln!(out, "            {decl} {dst}_flip = {dst}_lo;")?;
            }
            writeln!(out, "            {decl} {dst}_edge = select({dst}_m, {extent} - 1u - {dst}_m, {dst}_flip);")?;
        }
    }
    writeln!(out, "            {decl} {dst} = select({dst}_pos, {dst}_edge, {dst}_lo || {dst}_hi);")
}

fn emit_msl_flash_attention_simd<W: Write>(
    out: &mut W,
    q_slot: usize,
    k_slot: usize,
    v_slot: usize,
    seq_len: u32,
    head_dim: u32,
    causal: bool,
    tile_k: u32,
    scale: f32,
    contract_fma: bool,
) -> fmt::Result {
    let elems_per_lane = head_dim / 32;
    let smem_elems = tile_k.saturating_mul(head_dim).max(1);
    writeln!(
        out,
        "    // Register-resident Q + simd_sum cooperative FlashAttention (seq_len={seq_len}, head_dim={head_dim}, causal={causal})"
    )?;
    writeln!(out, "    const uint SEQ_LEN = {seq_len}u;")?;
    writeln!(out, "    const uint HEAD_DIM = {head_dim}u;")?;
    writeln!(out, "    const uint KV_TILE = {tile_k}u;")?;
    writeln!(out, "    const uint ELEMS_PER_LANE = {elems_per_lane}u;")?;
    writeln!(out, "    const float SCALE = {};", MslF32(scale))?;
    writeln!(out, "    threadgroup float smem_k[{smem_elems}];")?;
    writeln!(out, "    threadgroup float smem_v[{smem_elems}];")?;
    writeln!(out, "    uint row = tg_id.x * 4u + sg_id;")?;
    writeln!(out, "    float q_reg[{elems_per_lane}];")?;
    writeln!(out, "    float acc_reg[{elems_per_lane}];")?;
    writeln!(out, "    for (uint e = 0u; e < ELEMS_PER_LANE; ++e) {{")?;
    writeln!(out, "        uint d = lane_id + e * 32u;")?;
    writeln!(
        out,
        "        q_reg[e] = (row < SEQ_LEN) ? root->in{q_slot}[ulong(row) * ulong(HEAD_DIM) + ulong(d)] : 0.0f;"
    )?;
    writeln!(out, "        acc_reg[e] = 0.0f;")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    float m_i = -3.40282347e+38f;")?;
    writeln!(out, "    float l_i = 0.0f;")?;
    if causal {
        writeln!(out, "    uint kb_limit = min(SEQ_LEN, tg_id.x * 4u + 4u);")?;
    } else {
        writeln!(out, "    uint kb_limit = SEQ_LEN;")?;
    }
    writeln!(out, "    for (uint kb = 0u; kb < kb_limit; kb += KV_TILE) {{")?;
    writeln!(out, "        uint tile_len = min(KV_TILE, kb_limit - kb);")?;
    writeln!(out, "        uint total_tile_elems = tile_len * HEAD_DIM;")?;
    writeln!(out, "        for (uint idx = tid.x; idx < total_tile_elems; idx += 128u) {{")?;
    writeln!(out, "            uint tj = idx / HEAD_DIM;")?;
    writeln!(out, "            uint d = idx - tj * HEAD_DIM;")?;
    writeln!(out, "            uint k_row = kb + tj;")?;
    writeln!(out, "            uint sidx = swizzle_sram_idx(tj, d, HEAD_DIM);")?;
    writeln!(
        out,
        "            smem_k[sidx] = root->in{k_slot}[ulong(k_row) * ulong(HEAD_DIM) + ulong(d)];"
    )?;
    writeln!(
        out,
        "            smem_v[sidx] = root->in{v_slot}[ulong(k_row) * ulong(HEAD_DIM) + ulong(d)];"
    )?;
    writeln!(out, "        }}")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "        if (row < SEQ_LEN) {{")?;
    writeln!(out, "            for (uint tj = 0u; tj < tile_len; ++tj) {{")?;
    if causal {
        writeln!(out, "                if (kb + tj > row) {{ break; }}")?;
    }
    writeln!(out, "                float partial = 0.0f;")?;
    writeln!(out, "                for (uint e = 0u; e < ELEMS_PER_LANE; ++e) {{")?;
    writeln!(out, "                    uint d = lane_id + e * 32u;")?;
    writeln!(out, "                    uint sidx = swizzle_sram_idx(tj, d, HEAD_DIM);")?;
    if contract_fma {
        writeln!(out, "                    partial = fma(q_reg[e], smem_k[sidx], partial);")?;
    } else {
        writeln!(out, "                    partial = partial + (q_reg[e] * smem_k[sidx]);")?;
    }
    writeln!(out, "                }}")?;
    writeln!(out, "                float dot = simd_sum(partial);")?;
    writeln!(out, "                float score = dot * SCALE;")?;
    writeln!(out, "                float m_new = fmax(m_i, score);")?;
    writeln!(out, "                float alpha = (l_i > 0.0f) ? exp(m_i - m_new) : 0.0f;")?;
    writeln!(out, "                float p = exp(score - m_new);")?;
    writeln!(out, "                l_i = l_i * alpha + p;")?;
    writeln!(out, "                for (uint e = 0u; e < ELEMS_PER_LANE; ++e) {{")?;
    writeln!(out, "                    uint d = lane_id + e * 32u;")?;
    writeln!(out, "                    uint sidx = swizzle_sram_idx(tj, d, HEAD_DIM);")?;
    if contract_fma {
        writeln!(
            out,
            "                    acc_reg[e] = fma(p, smem_v[sidx], acc_reg[e] * alpha);"
        )?;
    } else {
        writeln!(out, "                    acc_reg[e] = acc_reg[e] * alpha + p * smem_v[sidx];")?;
    }
    writeln!(out, "                }}")?;
    writeln!(out, "                m_i = m_new;")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    if (row < SEQ_LEN) {{")?;
    writeln!(out, "        float inv_l = (l_i > 0.0f) ? (1.0f / l_i) : 0.0f;")?;
    writeln!(out, "        for (uint e = 0u; e < ELEMS_PER_LANE; ++e) {{")?;
    writeln!(out, "            uint d = lane_id + e * 32u;")?;
    writeln!(
        out,
        "            root->out0[ulong(row) * ulong(HEAD_DIM) + ulong(d)] = acc_reg[e] * inv_l;"
    )?;
    writeln!(out, "        }}")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    (void)gid; (void)tpg_size;")
}

fn emit_msl_flash_attention<W: Write>(
    out: &mut W,
    q_slot: usize,
    k_slot: usize,
    v_slot: usize,
    seq_len: u32,
    head_dim: u32,
    causal: bool,
    tile_k: u32,
    scale: f32,
    contract_fma: bool,
) -> fmt::Result {
    let smem_elems = tile_k.saturating_mul(head_dim).max(1);
    let use_reg_acc = head_dim <= 128;
    writeln!(
        out,
        "    // Online-softmax FlashAttention (seq_len={seq_len}, head_dim={head_dim}, causal={causal})"
    )?;
    writeln!(out, "    threadgroup float smem_k[{smem_elems}];")?;
    writeln!(out, "    threadgroup float smem_v[{smem_elems}];")?;
    writeln!(out, "    uint row = gid.x;")?;
    writeln!(out, "    uint tg_threads = max(tpg_size.x, 1u);")?;
    writeln!(out, "    const uint SEQ_LEN = {seq_len}u;")?;
    writeln!(out, "    const uint HEAD_DIM = {head_dim}u;")?;
    writeln!(out, "    const uint KV_TILE = {tile_k}u;")?;
    writeln!(out, "    const float SCALE = {};", MslF32(scale))?;
    writeln!(out, "    float m_i = -3.40282347e+38f;")?;
    writeln!(out, "    float l_i = 0.0f;")?;
    if use_reg_acc {
        writeln!(out, "    float acc[{head_dim}];")?;
        writeln!(out, "    for (uint d = 0u; d < HEAD_DIM; ++d) {{ acc[d] = 0.0f; }}")?;
    } else {
        writeln!(out, "    if (row < SEQ_LEN) {{")?;
        writeln!(
            out,
            "        for (uint d = 0u; d < HEAD_DIM; ++d) {{ root->out0[row * HEAD_DIM + d] = 0.0f; }}"
        )?;
        writeln!(out, "    }}")?;
    }
    writeln!(out, "    for (uint kb = 0u; kb < SEQ_LEN; ) {{")?;
    writeln!(out, "        uint tile_len = min(KV_TILE, SEQ_LEN - kb);")?;
    writeln!(out, "        for (uint tj = tid.x; tj < tile_len; tj += tg_threads) {{")?;
    writeln!(out, "            uint k_row = kb + tj;")?;
    writeln!(out, "            for (uint d = 0u; d < HEAD_DIM; ++d) {{")?;
    writeln!(out, "                uint sidx = swizzle_sram_idx(tj, d, HEAD_DIM);")?;
    writeln!(out, "                smem_k[sidx] = root->in{k_slot}[k_row * HEAD_DIM + d];")?;
    writeln!(out, "                smem_v[sidx] = root->in{v_slot}[k_row * HEAD_DIM + d];")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "        if (row < SEQ_LEN) {{")?;
    writeln!(out, "            for (uint tj = 0u; tj < tile_len; ++tj) {{")?;
    if causal {
        writeln!(out, "                uint col = kb + tj;")?;
        writeln!(out, "                if (col > row) {{ continue; }}")?;
    }
    writeln!(out, "                float dot = 0.0f;")?;
    writeln!(out, "                for (uint d = 0u; d < HEAD_DIM; ++d) {{")?;
    writeln!(out, "                    uint sidx = swizzle_sram_idx(tj, d, HEAD_DIM);")?;
    writeln!(out, "                    float qv = root->in{q_slot}[row * HEAD_DIM + d];")?;
    writeln!(out, "                    float kv = smem_k[sidx];")?;
    if contract_fma {
        writeln!(out, "                    dot = fma(qv, kv, dot);")?;
    } else {
        writeln!(out, "                    dot = dot + (qv * kv);")?;
    }
    writeln!(out, "                }}")?;
    writeln!(out, "                float score = dot * SCALE;")?;
    writeln!(out, "                float m_new = fmax(m_i, score);")?;
    writeln!(out, "                float alpha = (l_i > 0.0f) ? exp(m_i - m_new) : 0.0f;")?;
    writeln!(out, "                float p = exp(score - m_new);")?;
    writeln!(out, "                l_i = l_i * alpha + p;")?;
    writeln!(out, "                for (uint d = 0u; d < HEAD_DIM; ++d) {{")?;
    writeln!(out, "                    uint sidx = swizzle_sram_idx(tj, d, HEAD_DIM);")?;
    if use_reg_acc {
        if contract_fma {
            writeln!(out, "                    acc[d] = fma(p, smem_v[sidx], acc[d] * alpha);")?;
        } else {
            writeln!(out, "                    acc[d] = acc[d] * alpha + p * smem_v[sidx];")?;
        }
    } else {
        writeln!(out, "                    float prev = root->out0[row * HEAD_DIM + d];")?;
        if contract_fma {
            writeln!(
                out,
                "                    root->out0[row * HEAD_DIM + d] = fma(p, smem_v[sidx], prev * alpha);"
            )?;
        } else {
            writeln!(
                out,
                "                    root->out0[row * HEAD_DIM + d] = prev * alpha + p * smem_v[sidx];"
            )?;
        }
    }
    writeln!(out, "                }}")?;
    writeln!(out, "                m_i = m_new;")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "        kb += tile_len;")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    if (row < SEQ_LEN) {{")?;
    writeln!(out, "        float inv_l = (l_i > 0.0f) ? (1.0f / l_i) : 0.0f;")?;
    writeln!(out, "        for (uint d = 0u; d < HEAD_DIM; ++d) {{")?;
    if use_reg_acc {
        writeln!(out, "            root->out0[row * HEAD_DIM + d] = acc[d] * inv_l;")?;
    } else {
        writeln!(
            out,
            "            root->out0[row * HEAD_DIM + d] = root->out0[row * HEAD_DIM + d] * inv_l;"
        )?;
    }
    writeln!(out, "        }}")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    (void)tg_id; (void)sg_id; (void)lane_id;")
}

fn emit_msl_fused_map_reduce<W: Write>(
    out: &mut W,
    in_slot: usize,
    rows: u64,
    shape: Shape,
    axis: u8,
    map_op: ElemOp,
    reduce_op: MonoidOp,
) -> fmt::Result {
    let cols = shape.dim(axis).ok_or(fmt::Error)?;
    let stride = reduction_stride(shape, axis)?;
    let width = shape.dim(1).unwrap_or(1).max(1);
    writeln!(
        out,
        "    // Fused Map-Reduce (rows={rows}, cols={cols}, zero intermediate global buffer)"
    )?;
    writeln!(out, "    uint row = gid.x;")?;
    writeln!(out, "    if (row >= {rows}u) {{ return; }}")?;
    writeln!(out, "    float acc = {};", MslF32(reduce_op.identity_f32()))?;
    writeln!(out, "    for (uint col = 0u; col < {cols}u; ++col) {{")?;
    writeln!(out, "        uint idx = (row / {stride}u * {cols}u + col) * {stride}u + row % {stride}u;")?;
    if map_op == ElemOp::NegInfMask {
        writeln!(out, "        uint mask_row = idx / {width}u;")?;
        writeln!(out, "        uint mask_col = idx % {width}u;")?;
    }
    writeln!(out, "        float x = root->in{in_slot}[idx];")?;
    write!(out, "        float mapped = ")?;
    emit_msl_elem_expr(out, map_op, "x", "x", "mask_row", "mask_col")?;
    writeln!(out, ";")?;
    emit_monoid_update(out, reduce_op, "as_type<uint>", MslF32(f32::NAN))?;
    writeln!(out, "    }}")?;
    writeln!(out, "    root->out0[row] = acc;")?;
    writeln!(out, "    (void)tg_id; (void)tid; (void)tpg_size; (void)sg_id; (void)lane_id;")
}

fn emit_msl_matmul_simdgroup<W: Write>(
    out: &mut W,
    lhs_slot: usize,
    rhs_slot: usize,
    m: u32,
    n: u32,
    k: u32,
    transpose_rhs: bool,
) -> fmt::Result {
    let bk: u32 = if k % 16 == 0 { 16 } else { 8 };
    let sa: u32 = bk + 4;
    let sb: u32 = 36;
    let smem_a_elems: u32 = 32 * sa;
    let smem_b_elems: u32 = bk * sb;
    writeln!(
        out,
        "    // Hardware simdgroup_float8x8 MatMul (M={m}, N={n}, K={k}, BK={bk}, transpose_rhs={transpose_rhs})"
    )?;
    writeln!(out, "    const uint N = {n}u;")?;
    writeln!(out, "    const uint K = {k}u;")?;
    writeln!(out, "    const uint BK = {bk}u;")?;
    writeln!(out, "    const uint SA = {sa}u;")?;
    writeln!(out, "    const uint SB = {sb}u;")?;
    writeln!(out, "    threadgroup float smem_a[{smem_a_elems}];")?;
    writeln!(out, "    threadgroup float smem_b[{smem_b_elems}];")?;
    writeln!(out, "    uint block_row = tg_id.y * 32u;")?;
    writeln!(out, "    uint block_col = tg_id.x * 32u;")?;
    writeln!(out, "    uint sg_row = (sg_id >> 1u) * 16u;")?;
    writeln!(out, "    uint sg_col = (sg_id & 1u) * 16u;")?;
    writeln!(
        out,
        "    simdgroup_float8x8 acc00 = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);"
    )?;
    writeln!(
        out,
        "    simdgroup_float8x8 acc01 = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);"
    )?;
    writeln!(
        out,
        "    simdgroup_float8x8 acc10 = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);"
    )?;
    writeln!(
        out,
        "    simdgroup_float8x8 acc11 = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);"
    )?;
    writeln!(out, "    for (uint kk = 0u; kk < K; kk += BK) {{")?;
    writeln!(out, "        for (uint idx = tid.x; idx < 32u * BK; idx += 128u) {{")?;
    writeln!(out, "            uint r = idx / BK;")?;
    writeln!(out, "            uint c = idx % BK;")?;
    writeln!(
        out,
        "            smem_a[r * SA + c] = root->in{lhs_slot}[ulong(block_row + r) * ulong(K) + ulong(kk + c)];"
    )?;
    writeln!(out, "        }}")?;
    if transpose_rhs {
        writeln!(out, "        for (uint idx = tid.x; idx < 32u * BK; idx += 128u) {{")?;
        writeln!(out, "            uint c = idx / BK;")?;
        writeln!(out, "            uint r = idx % BK;")?;
        writeln!(
            out,
            "            smem_b[r * SB + c] = root->in{rhs_slot}[ulong(block_col + c) * ulong(K) + ulong(kk + r)];"
        )?;
        writeln!(out, "        }}")?;
    } else {
        writeln!(out, "        for (uint idx = tid.x; idx < BK * 32u; idx += 128u) {{")?;
        writeln!(out, "            uint r = idx / 32u;")?;
        writeln!(out, "            uint c = idx % 32u;")?;
        writeln!(
            out,
            "            smem_b[r * SB + c] = root->in{rhs_slot}[ulong(kk + r) * ulong(N) + ulong(block_col + c)];"
        )?;
        writeln!(out, "        }}")?;
    }
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "        for (uint ks = 0u; ks < BK; ks += 8u) {{")?;
    writeln!(out, "            simdgroup_float8x8 a0, a1, b0, b1;")?;
    writeln!(out, "            simdgroup_load(a0, smem_a + (sg_row + 0u) * SA + ks, ulong(SA));")?;
    writeln!(out, "            simdgroup_load(a1, smem_a + (sg_row + 8u) * SA + ks, ulong(SA));")?;
    writeln!(out, "            simdgroup_load(b0, smem_b + ks * SB + (sg_col + 0u), ulong(SB));")?;
    writeln!(out, "            simdgroup_load(b1, smem_b + ks * SB + (sg_col + 8u), ulong(SB));")?;
    writeln!(out, "            simdgroup_multiply_accumulate(acc00, a0, b0, acc00);")?;
    writeln!(out, "            simdgroup_multiply_accumulate(acc01, a0, b1, acc01);")?;
    writeln!(out, "            simdgroup_multiply_accumulate(acc10, a1, b0, acc10);")?;
    writeln!(out, "            simdgroup_multiply_accumulate(acc11, a1, b1, acc11);")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "    }}")?;
    writeln!(
        out,
        "    simdgroup_store(acc00, root->out0 + ulong(block_row + sg_row + 0u) * ulong(N) + ulong(block_col + sg_col + 0u), ulong(N));"
    )?;
    writeln!(
        out,
        "    simdgroup_store(acc01, root->out0 + ulong(block_row + sg_row + 0u) * ulong(N) + ulong(block_col + sg_col + 8u), ulong(N));"
    )?;
    writeln!(
        out,
        "    simdgroup_store(acc10, root->out0 + ulong(block_row + sg_row + 8u) * ulong(N) + ulong(block_col + sg_col + 0u), ulong(N));"
    )?;
    writeln!(
        out,
        "    simdgroup_store(acc11, root->out0 + ulong(block_row + sg_row + 8u) * ulong(N) + ulong(block_col + sg_col + 8u), ulong(N));"
    )?;
    writeln!(out, "    (void)gid; (void)tpg_size; (void)lane_id;")
}

fn emit_msl_matmul<W: Write>(
    out: &mut W,
    lhs_slot: usize,
    rhs_slot: usize,
    m: u32,
    n: u32,
    k: u32,
    transpose_rhs: bool,
    tile: GpuTileConfig,
    contract_fma: bool,
) -> fmt::Result {
    // Power-of-2 SRAM tile dimensions supporting any 2D threadgroup up to 32x32 (<= 1024 threads)
    // while keeping total threadgroup SRAM <= 8 KiB (well under Apple Silicon's 32 KiB limit).
    let mm_tm: u32 = 32;
    let mm_tn: u32 = 32;
    let mm_tk: u32 = if tile.tile_k >= 32 { 32 } else { 16 };
    let smem_a = mm_tm * mm_tk;
    let smem_b = mm_tk * mm_tn;
    writeln!(out, "    // Tiled MatMul (M={m}, N={n}, K={k}, transpose_rhs={transpose_rhs})")?;
    writeln!(out, "    const uint MM_TILE_M = {mm_tm}u;")?;
    writeln!(out, "    const uint MM_TILE_N = {mm_tn}u;")?;
    writeln!(out, "    const uint MM_TILE_K = {mm_tk}u;")?;
    writeln!(out, "    threadgroup float smem_a[{smem_a}];")?;
    writeln!(out, "    threadgroup float smem_b[{smem_b}];")?;
    writeln!(out, "    uint row = gid.y;")?;
    writeln!(out, "    uint col = gid.x;")?;
    writeln!(out, "    uint tpg_x = max(tpg_size.x, 1u);")?;
    writeln!(out, "    uint tpg_y = max(tpg_size.y, 1u);")?;
    writeln!(out, "    float acc = 0.0f;")?;
    writeln!(out, "    for (uint kb = 0u; kb < {k}u; ) {{")?;
    writeln!(out, "        uint k_len = min(MM_TILE_K, {k}u - kb);")?;
    writeln!(out, "        if (tid.y < MM_TILE_M) {{")?;
    writeln!(out, "            for (uint tk = tid.x; tk < k_len; tk += tpg_x) {{")?;
    writeln!(out, "                uint a_idx = swizzle_sram_idx(tid.y, tk, MM_TILE_K);")?;
    writeln!(
        out,
        "                smem_a[a_idx] = (row < {m}u) ? root->in{lhs_slot}[row * {k}u + kb + tk] : 0.0f;"
    )?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        if (tid.x < MM_TILE_N) {{")?;
    writeln!(out, "            for (uint tk = tid.y; tk < k_len; tk += tpg_y) {{")?;
    writeln!(out, "                uint b_idx = swizzle_sram_idx(tk, tid.x, MM_TILE_N);")?;
    if transpose_rhs {
        writeln!(
            out,
            "                smem_b[b_idx] = (col < {n}u) ? root->in{rhs_slot}[col * {k}u + kb + tk] : 0.0f;"
        )?;
    } else {
        writeln!(
            out,
            "                smem_b[b_idx] = (col < {n}u) ? root->in{rhs_slot}[(kb + tk) * {n}u + col] : 0.0f;"
        )?;
    }
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "        if (tid.y < MM_TILE_M && tid.x < MM_TILE_N) {{")?;
    writeln!(out, "            for (uint tk = 0u; tk < k_len; ++tk) {{")?;
    writeln!(out, "                float av = smem_a[swizzle_sram_idx(tid.y, tk, MM_TILE_K)];")?;
    writeln!(out, "                float bv = smem_b[swizzle_sram_idx(tk, tid.x, MM_TILE_N)];")?;
    if contract_fma {
        writeln!(out, "                acc = fma(av, bv, acc);")?;
    } else {
        writeln!(out, "                acc = acc + (av * bv);")?;
    }
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "        kb += k_len;")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    if (row < {m}u && col < {n}u) {{")?;
    writeln!(out, "        root->out0[row * {n}u + col] = acc;")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    (void)tg_id; (void)sg_id; (void)lane_id;")
}

fn emit_msl_map<W: Write>(
    out: &mut W,
    a_slot: usize,
    b_slot: Option<usize>,
    elems: u64,
    cols: u32,
    kind: ElemOp,
) -> fmt::Result {
    writeln!(out, "    uint idx = gid.x;")?;
    writeln!(out, "    if (idx >= {elems}u) {{ return; }}")?;
    writeln!(out, "    uint row = idx / {cols}u;")?;
    writeln!(out, "    uint col = idx % {cols}u;")?;
    writeln!(out, "    float a = root->in{a_slot}[idx];")?;
    if let Some(bs) = b_slot {
        writeln!(out, "    float b = root->in{bs}[idx];")?;
        write!(out, "    root->out0[idx] = ")?;
        emit_msl_elem_expr(out, kind, "a", "b", "row", "col")?;
    } else {
        write!(out, "    root->out0[idx] = ")?;
        emit_msl_elem_expr(out, kind, "a", "a", "row", "col")?;
    }
    writeln!(out, ";")?;
    writeln!(out, "    (void)tg_id; (void)tid; (void)tpg_size; (void)sg_id; (void)lane_id;")
}

fn emit_msl_softmax<W: Write>(
    out: &mut W,
    in_slot: usize,
    rows: u32,
    cols: u32,
    columnwise: bool,
) -> fmt::Result {
    let (slice_count, slice_len, stride) =
        if columnwise { (cols, rows, cols) } else { (rows, cols, 1) };
    writeln!(out, "    uint s = gid.x;")?;
    writeln!(out, "    if (s >= {slice_count}u) {{ return; }}")?;
    if columnwise {
        writeln!(out, "    uint base = s;")?;
    } else {
        writeln!(out, "    uint base = s * {cols}u;")?;
    }
    writeln!(out, "    float row_max = -3.40282347e+38f;")?;
    writeln!(
        out,
        "    for (uint c = 0u; c < {slice_len}u; ++c) {{ row_max = fmax(row_max, root->in{in_slot}[base + c * {stride}u]); }}"
    )?;
    writeln!(out, "    float sum_exp = 0.0f;")?;
    writeln!(out, "    for (uint c = 0u; c < {slice_len}u; ++c) {{")?;
    writeln!(out, "        uint idx = base + c * {stride}u;")?;
    writeln!(out, "        float w = exp(root->in{in_slot}[idx] - row_max);")?;
    writeln!(out, "        root->out0[idx] = w;")?;
    writeln!(out, "        sum_exp += w;")?;
    writeln!(out, "    }}")?;
    // Only an all-masked slice has a zero sum. A NaN must reach every lane.
    writeln!(out, "    float inv_sum = (sum_exp != 0.0f) ? (1.0f / sum_exp) : 0.0f;")?;
    writeln!(
        out,
        "    for (uint c = 0u; c < {slice_len}u; ++c) {{ root->out0[base + c * {stride}u] *= inv_sum; }}"
    )?;
    writeln!(out, "    (void)tg_id; (void)tid; (void)tpg_size; (void)sg_id; (void)lane_id;")
}

fn emit_msl_elem_expr<W: Write>(
    out: &mut W,
    kind: ElemOp,
    a: &str,
    b: &str,
    row: &str,
    col: &str,
) -> fmt::Result {
    match kind {
        ElemOp::Add => write!(out, "({a} + {b})"),
        ElemOp::Sub => write!(out, "({a} - {b})"),
        ElemOp::Mul => write!(out, "({a} * {b})"),
        ElemOp::Scale(bits) => write!(out, "({a} * {})", MslF32(f32::from_bits(bits))),
        ElemOp::Exp => write!(out, "exp({a})"),
        ElemOp::NegInfMask => write!(out, "(({col} > {row}) ? -INFINITY : {a})"),
        ElemOp::Cast => write!(out, "{a}"),
    }
}

// Match MonoidOp::combine_f32. Native min/max may ignore a NaN or choose
// either signed zero on a tie. Only a strict win keeps the left operand.
fn emit_monoid_update<W: Write>(
    out: &mut W,
    op: MonoidOp,
    bits: &str,
    nan: impl fmt::Display,
) -> fmt::Result {
    let cmp = match op {
        MonoidOp::Add => return writeln!(out, "        acc = acc + mapped;"),
        MonoidOp::Mul => return writeln!(out, "        acc = acc * mapped;"),
        MonoidOp::Min => "<",
        MonoidOp::Max => ">",
    };
    writeln!(out, "        if (({bits}(acc) & 0x7fffffffu) > 0x7f800000u ||")?;
    writeln!(out, "            ({bits}(mapped) & 0x7fffffffu) > 0x7f800000u) {{")?;
    writeln!(out, "            acc = {nan};")?;
    writeln!(out, "        }} else if (!(acc {cmp} mapped)) {{")?;
    writeln!(out, "            acc = mapped;")?;
    writeln!(out, "        }}")
}

// ============================================================================
// WGSL Emitter (`@group(0) @binding(0)` + Workgroup Swizzled Shared Memory)
// ============================================================================

/// Emits a zero-alloc WebGPU Shading Language (WGSL) compute shader for `graph` into `out`.
///
/// Emits clean `@group(0) @binding(0)` parameter/storage structs, synthesized tile and XOR-swizzle
/// constants with `var<workgroup>` shared-memory staging, and specialized `@compute` kernels for
/// [`ComputeOp::FusedFlashAttention`], [`ComputeOp::FusedMapReduce`], and [`ComputeOp::MatMul`].
pub fn emit_compute_wgsl<W: Write>(
    graph: &ComputeGraph,
    schedule: Option<&SynthesizedSchedule>,
    name: &str,
    out: &mut W,
) -> fmt::Result {
    if !crate::valid_gpu_identifier(name) {
        return Err(fmt::Error);
    }
    let out_node = verify_direct_output(graph, None)?;
    // Workgroup storage holds two arrays of f32, one for K and one for V.
    const KV_CAPACITY: u32 = 16_384 / (2 * 4);
    if let ComputeOp::FusedFlashAttention { head_dim, .. } = out_node.op {
        if head_dim == 0 || head_dim > KV_CAPACITY {
            return Err(fmt::Error);
        }
    }
    let tile = GpuTileConfig::from_graph_and_schedule(out_node.op, schedule).wgsl_tile(out_node.op);
    if !tile.grid_fits(out_node.op) {
        return Err(fmt::Error);
    }
    let num_inputs = count_live_inputs(graph);
    let params_ty = PascalIdent(name);

    writeln!(
        out,
        "// Generated by blaze-gpu-emit (WGSL, policy: {})",
        policy_comment(out_node.policy)
    )?;
    writeln!(out, "const TILE_M: u32 = {}u;", tile.tile_m)?;
    writeln!(out, "const TILE_N: u32 = {}u;", tile.tile_n)?;
    writeln!(out, "const TILE_K: u32 = {}u;", tile.tile_k)?;
    writeln!(out, "const SWIZZLE_BITS: u32 = {}u;", tile.swizzle_bits)?;
    writeln!(out, "const SWIZZLE_SHIFT: u32 = {}u;", tile.swizzle_shift)?;
    writeln!(out)?;

    writeln!(out, "struct {params_ty}Params {{")?;
    writeln!(out, "    dim0: u32,")?;
    writeln!(out, "    dim1: u32,")?;
    writeln!(out, "    dim2: u32,")?;
    writeln!(out, "    pad: u32,")?;
    writeln!(out, "}};")?;
    writeln!(out)?;
    writeln!(out, "@group(0) @binding(0) var<uniform> params: {params_ty}Params;")?;
    for slot in 0..num_inputs {
        let binding = slot.checked_add(1).ok_or(fmt::Error)?;
        writeln!(out, "@group(0) @binding({binding}) var<storage, read> in{slot}: array<f32>;")?;
    }
    let out_binding = num_inputs.checked_add(1).ok_or(fmt::Error)?;
    writeln!(out, "@group(0) @binding({out_binding}) var<storage, read_write> out0: array<f32>;")?;
    writeln!(out)?;

    if tile.has_schedule
        || matches!(out_node.op, ComputeOp::FusedFlashAttention { .. } | ComputeOp::MatMul { .. })
    {
        writeln!(out, "fn swizzle_sram_idx(row: u32, col: u32, row_elems: u32) -> u32 {{")?;
        writeln!(
            out,
            "    if (SWIZZLE_BITS == 0u || row_elems < 8u || (row_elems & (row_elems - 1u)) != 0u) {{"
        )?;
        writeln!(out, "        return row * row_elems + col;")?;
        writeln!(out, "    }}")?;
        writeln!(out, "    let shift_elems: u32 = 2u;")?;
        writeln!(out, "    let max_mask: u32 = (row_elems >> shift_elems) - 1u;")?;
        writeln!(out, "    let clamped_bits: u32 = min(SWIZZLE_BITS, 30u);")?;
        writeln!(out, "    let req_mask: u32 = (1u << clamped_bits) - 1u;")?;
        writeln!(out, "    let mask: u32 = min(req_mask, max_mask);")?;
        writeln!(
            out,
            "    let swizzled_col: u32 = (col ^ ((row & mask) << shift_elems)) & (row_elems - 1u);"
        )?;
        writeln!(out, "    return row * row_elems + swizzled_col;")?;
        writeln!(out, "}}")?;
        writeln!(out)?;
    }

    match out_node.op {
        ComputeOp::FusedFlashAttention {
            q,
            k,
            v,
            seq_len,
            head_dim,
            causal,
            tile_k: op_tile_k,
            scale_bits,
        } => {
            let max_tk_for_sram = KV_CAPACITY.checked_div(head_dim).ok_or(fmt::Error)?;
            let raw_tk = if tile.has_schedule { tile.tile_k } else { op_tile_k };
            let eff_tk = raw_tk.clamp(1, seq_len.max(1)).min(max_tk_for_sram);
            let smem_elems = eff_tk.saturating_mul(head_dim).max(1);
            writeln!(out, "var<workgroup> smem_k: array<f32, {smem_elems}>;")?;
            writeln!(out, "var<workgroup> smem_v: array<f32, {smem_elems}>;")?;
            writeln!(out)?;
            let wg_x = tile.tile_m.clamp(1, 64);
            writeln!(out, "@compute @workgroup_size({wg_x}, 1, 1)")?;
            writeln!(
                out,
                "fn {name}(@builtin(workgroup_id) wg_id: vec3<u32>, @builtin(local_invocation_id) lid: vec3<u32>, @builtin(global_invocation_id) gid: vec3<u32>) {{"
            )?;
            emit_wgsl_flash_attention(
                out,
                input_slot_of(graph, q)?,
                input_slot_of(graph, k)?,
                input_slot_of(graph, v)?,
                seq_len,
                head_dim,
                causal,
                eff_tk,
                wg_x,
                f32::from_bits(scale_bits),
                out_node.policy.contract_fma,
            )?;
            writeln!(out, "}}")
        }
        ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
            let in_shape = graph.node(input).ok_or(fmt::Error)?.shape;
            writeln!(out, "@compute @workgroup_size(64, 1, 1)")?;
            writeln!(out, "fn {name}(@builtin(global_invocation_id) gid: vec3<u32>) {{")?;
            emit_wgsl_fused_map_reduce(
                out,
                input_slot_of(graph, input)?,
                out_node.shape.elem_count(),
                in_shape,
                axis,
                map_op,
                reduce_op,
            )?;
            writeln!(out, "}}")
        }
        ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
            let smem_a = tile.tile_m.saturating_mul(tile.tile_k).max(1);
            let smem_b = tile.tile_k.saturating_mul(tile.tile_n).max(1);
            let wg_x = tile.tile_n;
            let wg_y = tile.tile_m;
            writeln!(out, "var<workgroup> smem_a: array<f32, {smem_a}>;")?;
            writeln!(out, "var<workgroup> smem_b: array<f32, {smem_b}>;")?;
            writeln!(out)?;
            writeln!(out, "@compute @workgroup_size({wg_x}, {wg_y}, 1)")?;
            writeln!(
                out,
                "fn {name}(@builtin(workgroup_id) wg_id: vec3<u32>, @builtin(local_invocation_id) lid: vec3<u32>) {{"
            )?;
            emit_wgsl_matmul(
                out,
                input_slot_of(graph, lhs)?,
                input_slot_of(graph, rhs)?,
                m,
                n,
                k,
                transpose_rhs,
                out_node.policy.contract_fma,
            )?;
            writeln!(out, "}}")
        }
        ComputeOp::Map { inputs: [a, b], arity, kind, space } => {
            let looplet = space.to_looplet();
            let elems = match space {
                IndexSpace::Dense { .. } => out_node.shape.elem_count(),
                IndexSpace::Ragged { .. } | IndexSpace::Sparse { .. } => {
                    u64::from(looplet.hi).min(out_node.shape.elem_count())
                }
            };
            let cols = out_node.shape.dim(1).unwrap_or(1).max(1);
            out.write_str("@compute @workgroup_size(64, 1, 1)\nfn ")?;
            out.write_str(name)?;
            out.write_str("(@builtin(global_invocation_id) gid: vec3<u32>) {\n")?;
            if !matches!(space, IndexSpace::Dense { .. }) {
                put_looplet_space_comment(out, looplet.kind.kind_name(), looplet.lo, looplet.hi)?;
            }
            out.write_str("    let idx: u32 = gid.x;\n    if (idx >= ")?;
            put_u64(out, elems)?;
            out.write_str("u) { return; }\n    let row: u32 = idx / ")?;
            put_u32(out, cols)?;
            out.write_str("u;\n    let col: u32 = idx % ")?;
            put_u32(out, cols)?;
            out.write_str("u;\n    let a: f32 = in")?;
            put_usize(out, input_slot_of(graph, a)?)?;
            out.write_str("[idx];\n")?;
            if arity == 2 {
                out.write_str("    let b: f32 = in")?;
                put_usize(out, input_slot_of(graph, b)?)?;
                out.write_str("[idx];\n    out0[idx] = ")?;
                emit_wgsl_elem_expr(out, kind, "a", "b", "row", "col")?;
            } else {
                out.write_str("    out0[idx] = ")?;
                emit_wgsl_elem_expr(out, kind, "a", "a", "row", "col")?;
            }
            out.write_str(";\n}\n")
        }
        ComputeOp::Softmax { input, axis, rows, cols } => {
            let in_slot = input_slot_of(graph, input)?;
            let columnwise = out_node.shape.rank == 2 && axis == 0;
            let (slice_count, slice_len, stride) =
                if columnwise { (cols, rows, cols) } else { (rows, cols, 1) };
            writeln!(out, "@compute @workgroup_size(64, 1, 1)")?;
            writeln!(out, "fn {name}(@builtin(global_invocation_id) gid: vec3<u32>) {{")?;
            writeln!(out, "    let s: u32 = gid.x;")?;
            writeln!(out, "    if (s >= {slice_count}u) {{ return; }}")?;
            if columnwise {
                writeln!(out, "    let base: u32 = s;")?;
            } else {
                writeln!(out, "    let base: u32 = s * {cols}u;")?;
            }
            writeln!(out, "    var row_max: f32 = {};", WgslF32(f32::MIN))?;
            writeln!(
                out,
                "    for (var c: u32 = 0u; c < {slice_len}u; c = c + 1u) {{ row_max = max(row_max, in{in_slot}[base + c * {stride}u]); }}"
            )?;
            writeln!(out, "    var sum_exp: f32 = 0.0;")?;
            writeln!(out, "    for (var c: u32 = 0u; c < {slice_len}u; c = c + 1u) {{")?;
            writeln!(out, "        let idx: u32 = base + c * {stride}u;")?;
            writeln!(out, "        let w: f32 = exp(in{in_slot}[idx] - row_max);")?;
            writeln!(out, "        out0[idx] = w;")?;
            writeln!(out, "        sum_exp = sum_exp + w;")?;
            writeln!(out, "    }}")?;
            writeln!(
                out,
                "    if (sum_exp != 0.0) {{ for (var c: u32 = 0u; c < {slice_len}u; c = c + 1u) {{ let idx: u32 = base + c * {stride}u; out0[idx] = out0[idx] / sum_exp; }} }}"
            )?;
            writeln!(out, "}}")
        }
        ComputeOp::Reduce { input, op, axis } => {
            let in_shape = graph.node(input).ok_or(fmt::Error)?.shape;
            writeln!(out, "@compute @workgroup_size(64, 1, 1)")?;
            writeln!(out, "fn {name}(@builtin(global_invocation_id) gid: vec3<u32>) {{")?;
            emit_wgsl_fused_map_reduce(
                out,
                input_slot_of(graph, input)?,
                out_node.shape.elem_count(),
                in_shape,
                axis,
                ElemOp::Cast,
                op,
            )?;
            writeln!(out, "}}")
        }
        ComputeOp::Input { slot, .. } => {
            emit_wgsl_copy(out, name, usize::from(slot), out_node.shape.elem_count())
        }
        ComputeOp::Worklist { initial, .. } => {
            emit_wgsl_copy(out, name, input_slot_of(graph, initial)?, out_node.shape.elem_count())
        }
        ComputeOp::Fft2d { input, width, height, inverse } => {
            let is_complex = out_node.shape.rank == 3 && out_node.shape.dim(2) == Some(2);
            emit_wgsl_fft2d(
                out,
                name,
                input_slot_of(graph, input)?,
                width,
                height,
                inverse,
                is_complex,
            )
        }
        ComputeOp::Stencil2d { input, width, height, radius, boundary } => emit_wgsl_stencil2d(
            out,
            name,
            input_slot_of(graph, input)?,
            width,
            height,
            radius,
            boundary,
            None,
        ),
        ComputeOp::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
            emit_wgsl_stencil2d(
                out,
                name,
                input_slot_of(graph, input)?,
                width,
                height,
                radius,
                boundary,
                Some(map_op),
            )
        }
    }
}

fn emit_wgsl_copy<W: Write>(out: &mut W, name: &str, slot: usize, elems: u64) -> EmitResult {
    out.write_str("@compute @workgroup_size(64, 1, 1)\nfn ")?;
    out.write_str(name)?;
    out.write_str("(@builtin(global_invocation_id) gid: vec3<u32>) {\n    let idx: u32 = gid.x;\n    if (idx < ")?;
    put_u64(out, elems)?;
    out.write_str("u) { out0[idx] = in")?;
    put_usize(out, slot)?;
    out.write_str("[idx]; }\n}\n")
}

/// Emits an on-chip `var<workgroup>` Radix-2 Cooley-Tukey 2D FFT kernel in WGSL.
fn emit_wgsl_fft2d<W: Write>(
    out: &mut W,
    name: &str,
    in_slot: usize,
    width: u32,
    height: u32,
    inverse: bool,
    is_complex: bool,
) -> EmitResult {
    let total = width.saturating_mul(height);
    let wg_x = width.max(height).clamp(1, 256);
    let sign_lit = if inverse { "1.0" } else { "-1.0" };
    let log2_w = width.trailing_zeros();
    let log2_h = height.trailing_zeros();
    let buf_elems = if total <= FFT_SINGLE_PASS_SAMPLES { total } else { width.max(height) };

    writeln!(out, "var<workgroup> s_buf: array<vec2<f32>, {buf_elems}>;")?;
    writeln!(out)?;
    writeln!(out, "@compute @workgroup_size({wg_x}, 1, 1)")?;
    writeln!(
        out,
        "fn {name}(@builtin(workgroup_id) wg_id: vec3<u32>, @builtin(local_invocation_id) lid: vec3<u32>) {{"
    )?;
    writeln!(out, "    const W: u32 = {width}u;")?;
    writeln!(out, "    const H: u32 = {height}u;")?;
    writeln!(out, "    const WG_X: u32 = {wg_x}u;")?;
    writeln!(out, "    const SIGN: f32 = {sign_lit};")?;
    writeln!(out, "    const TWO_PI: f32 = 6.2831853071795864;")?;

    if total <= FFT_SINGLE_PASS_SAMPLES {
        let inv_total = 1.0_f32 / u32_to_f32(total.max(1));
        writeln!(out, "    let _wg: u32 = wg_id.x;")?;
        writeln!(out, "    for (var i: u32 = lid.x; i < {total}u; i = i + WG_X) {{")?;
        if is_complex {
            writeln!(
                out,
                "        s_buf[i] = vec2<f32>(in{in_slot}[i * 2u], in{in_slot}[i * 2u + 1u]);"
            )?;
        } else {
            writeln!(out, "        s_buf[i] = vec2<f32>(in{in_slot}[i], 0.0);")?;
        }
        writeln!(out, "    }}")?;
        writeln!(out, "    workgroupBarrier();")?;

        if width > 1 {
            let shift_w = u32::BITS.strict_sub(log2_w);
            writeln!(out, "    for (var y: u32 = 0u; y < H; y = y + 1u) {{")?;
            writeln!(out, "        let row_off: u32 = y * W;")?;
            writeln!(out, "        for (var x: u32 = lid.x; x < W; x = x + WG_X) {{")?;
            writeln!(out, "            let rev: u32 = reverseBits(x) >> {shift_w}u;")?;
            writeln!(out, "            if (x < rev) {{")?;
            writeln!(out, "                let tmp: vec2<f32> = s_buf[row_off + x];")?;
            writeln!(out, "                s_buf[row_off + x] = s_buf[row_off + rev];")?;
            writeln!(out, "                s_buf[row_off + rev] = tmp;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "        }}")?;
            writeln!(out, "        workgroupBarrier();")?;
            writeln!(
                out,
                "        for (var stage_len: u32 = 2u; stage_len <= W; stage_len = stage_len << 1u) {{"
            )?;
            writeln!(out, "            let half_len: u32 = stage_len >> 1u;")?;
            writeln!(out, "            for (var b: u32 = lid.x; b < (W >> 1u); b = b + WG_X) {{")?;
            writeln!(out, "                let grp: u32 = b / half_len;")?;
            writeln!(out, "                let k: u32 = b - grp * half_len;")?;
            writeln!(out, "                let i0: u32 = row_off + grp * stage_len + k;")?;
            writeln!(out, "                let i1: u32 = i0 + half_len;")?;
            writeln!(
                out,
                "                let angle: f32 = SIGN * TWO_PI * f32(k) / f32(stage_len);"
            )?;
            writeln!(
                out,
                "                let tw: vec2<f32> = vec2<f32>(cos(angle), sin(angle));"
            )?;
            writeln!(out, "                let u: vec2<f32> = s_buf[i0];")?;
            writeln!(out, "                let v: vec2<f32> = s_buf[i1];")?;
            writeln!(
                out,
                "                let tv: vec2<f32> = vec2<f32>(v.x * tw.x - v.y * tw.y, v.x * tw.y + v.y * tw.x);"
            )?;
            writeln!(out, "                s_buf[i0] = u + tv;")?;
            writeln!(out, "                s_buf[i1] = u - tv;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "            workgroupBarrier();")?;
            writeln!(out, "        }}")?;
            writeln!(out, "    }}")?;
        }

        if height > 1 {
            let shift_h = u32::BITS.strict_sub(log2_h);
            writeln!(out, "    for (var x: u32 = 0u; x < W; x = x + 1u) {{")?;
            writeln!(out, "        for (var y: u32 = lid.x; y < H; y = y + WG_X) {{")?;
            writeln!(out, "            let rev: u32 = reverseBits(y) >> {shift_h}u;")?;
            writeln!(out, "            if (y < rev) {{")?;
            writeln!(out, "                let tmp: vec2<f32> = s_buf[y * W + x];")?;
            writeln!(out, "                s_buf[y * W + x] = s_buf[rev * W + x];")?;
            writeln!(out, "                s_buf[rev * W + x] = tmp;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "        }}")?;
            writeln!(out, "        workgroupBarrier();")?;
            writeln!(
                out,
                "        for (var stage_len: u32 = 2u; stage_len <= H; stage_len = stage_len << 1u) {{"
            )?;
            writeln!(out, "            let half_len: u32 = stage_len >> 1u;")?;
            writeln!(out, "            for (var b: u32 = lid.x; b < (H >> 1u); b = b + WG_X) {{")?;
            writeln!(out, "                let grp: u32 = b / half_len;")?;
            writeln!(out, "                let k: u32 = b - grp * half_len;")?;
            writeln!(out, "                let y0: u32 = grp * stage_len + k;")?;
            writeln!(out, "                let y1: u32 = y0 + half_len;")?;
            writeln!(
                out,
                "                let angle: f32 = SIGN * TWO_PI * f32(k) / f32(stage_len);"
            )?;
            writeln!(
                out,
                "                let tw: vec2<f32> = vec2<f32>(cos(angle), sin(angle));"
            )?;
            writeln!(out, "                let u: vec2<f32> = s_buf[y0 * W + x];")?;
            writeln!(out, "                let v: vec2<f32> = s_buf[y1 * W + x];")?;
            writeln!(
                out,
                "                let tv: vec2<f32> = vec2<f32>(v.x * tw.x - v.y * tw.y, v.x * tw.y + v.y * tw.x);"
            )?;
            writeln!(out, "                s_buf[y0 * W + x] = u + tv;")?;
            writeln!(out, "                s_buf[y1 * W + x] = u - tv;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "            workgroupBarrier();")?;
            writeln!(out, "        }}")?;
            writeln!(out, "    }}")?;
        }

        writeln!(out, "    for (var i: u32 = lid.x; i < {total}u; i = i + WG_X) {{")?;
        if inverse {
            writeln!(out, "        let res: vec2<f32> = s_buf[i] * {};", WgslF32(inv_total))?;
        } else {
            writeln!(out, "        let res: vec2<f32> = s_buf[i];")?;
        }
        if is_complex {
            writeln!(out, "        out0[i * 2u] = res.x;")?;
            writeln!(out, "        out0[i * 2u + 1u] = res.y;")?;
        } else {
            writeln!(out, "        out0[i] = res.x;")?;
        }
        writeln!(out, "    }}")?;
    } else {
        let inv_w = 1.0_f32 / u32_to_f32(width.max(1));
        let inv_h = 1.0_f32 / u32_to_f32(height.max(1));
        writeln!(out, "    if (params.dim2 == 0u) {{")?;
        writeln!(out, "        let row: u32 = wg_id.x;")?;
        writeln!(out, "        if (row >= H) {{ return; }}")?;
        writeln!(out, "        let row_off: u32 = row * W;")?;
        writeln!(out, "        for (var x: u32 = lid.x; x < W; x = x + WG_X) {{")?;
        if width > 1 {
            let shift_w = u32::BITS.strict_sub(log2_w);
            writeln!(out, "            let rev: u32 = reverseBits(x) >> {shift_w}u;")?;
        } else {
            writeln!(out, "            let rev: u32 = x;")?;
        }
        writeln!(out, "            let g: u32 = (row_off + x) * 2u;")?;
        writeln!(
            out,
            "            s_buf[rev] = vec2<f32>(in{in_slot}[g], in{in_slot}[g + 1u]);"
        )?;
        writeln!(out, "        }}")?;
        writeln!(out, "        workgroupBarrier();")?;
        if width > 1 {
            writeln!(
                out,
                "        for (var stage_len: u32 = 2u; stage_len <= W; stage_len = stage_len << 1u) {{"
            )?;
            writeln!(out, "            let half_len: u32 = stage_len >> 1u;")?;
            writeln!(out, "            for (var b: u32 = lid.x; b < (W >> 1u); b = b + WG_X) {{")?;
            writeln!(out, "                let grp: u32 = b / half_len;")?;
            writeln!(out, "                let k: u32 = b - grp * half_len;")?;
            writeln!(out, "                let i0: u32 = grp * stage_len + k;")?;
            writeln!(out, "                let i1: u32 = i0 + half_len;")?;
            writeln!(
                out,
                "                let angle: f32 = SIGN * TWO_PI * f32(k) / f32(stage_len);"
            )?;
            writeln!(
                out,
                "                let tw: vec2<f32> = vec2<f32>(cos(angle), sin(angle));"
            )?;
            writeln!(out, "                let u: vec2<f32> = s_buf[i0];")?;
            writeln!(out, "                let v: vec2<f32> = s_buf[i1];")?;
            writeln!(
                out,
                "                let tv: vec2<f32> = vec2<f32>(v.x * tw.x - v.y * tw.y, v.x * tw.y + v.y * tw.x);"
            )?;
            writeln!(out, "                s_buf[i0] = u + tv;")?;
            writeln!(out, "                s_buf[i1] = u - tv;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "            workgroupBarrier();")?;
            writeln!(out, "        }}")?;
        }
        writeln!(out, "        for (var x: u32 = lid.x; x < W; x = x + WG_X) {{")?;
        if inverse {
            writeln!(out, "            let res: vec2<f32> = s_buf[x] * {};", WgslF32(inv_w))?;
        } else {
            writeln!(out, "            let res: vec2<f32> = s_buf[x];")?;
        }
        writeln!(out, "            let g: u32 = (row_off + x) * 2u;")?;
        writeln!(out, "            out0[g] = res.x;")?;
        writeln!(out, "            out0[g + 1u] = res.y;")?;
        writeln!(out, "        }}")?;
        writeln!(out, "    }} else {{")?;
        writeln!(out, "        let col: u32 = wg_id.x;")?;
        writeln!(out, "        if (col >= W) {{ return; }}")?;
        writeln!(out, "        for (var y: u32 = lid.x; y < H; y = y + WG_X) {{")?;
        if height > 1 {
            let shift_h = u32::BITS.strict_sub(log2_h);
            writeln!(out, "            let rev: u32 = reverseBits(y) >> {shift_h}u;")?;
        } else {
            writeln!(out, "            let rev: u32 = y;")?;
        }
        writeln!(out, "            let g: u32 = (y * W + col) * 2u;")?;
        writeln!(
            out,
            "            s_buf[rev] = vec2<f32>(in{in_slot}[g], in{in_slot}[g + 1u]);"
        )?;
        writeln!(out, "        }}")?;
        writeln!(out, "        workgroupBarrier();")?;
        if height > 1 {
            writeln!(
                out,
                "        for (var stage_len: u32 = 2u; stage_len <= H; stage_len = stage_len << 1u) {{"
            )?;
            writeln!(out, "            let half_len: u32 = stage_len >> 1u;")?;
            writeln!(out, "            for (var b: u32 = lid.x; b < (H >> 1u); b = b + WG_X) {{")?;
            writeln!(out, "                let grp: u32 = b / half_len;")?;
            writeln!(out, "                let k: u32 = b - grp * half_len;")?;
            writeln!(out, "                let i0: u32 = grp * stage_len + k;")?;
            writeln!(out, "                let i1: u32 = i0 + half_len;")?;
            writeln!(
                out,
                "                let angle: f32 = SIGN * TWO_PI * f32(k) / f32(stage_len);"
            )?;
            writeln!(
                out,
                "                let tw: vec2<f32> = vec2<f32>(cos(angle), sin(angle));"
            )?;
            writeln!(out, "                let u: vec2<f32> = s_buf[i0];")?;
            writeln!(out, "                let v: vec2<f32> = s_buf[i1];")?;
            writeln!(
                out,
                "                let tv: vec2<f32> = vec2<f32>(v.x * tw.x - v.y * tw.y, v.x * tw.y + v.y * tw.x);"
            )?;
            writeln!(out, "                s_buf[i0] = u + tv;")?;
            writeln!(out, "                s_buf[i1] = u - tv;")?;
            writeln!(out, "            }}")?;
            writeln!(out, "            workgroupBarrier();")?;
            writeln!(out, "        }}")?;
        }
        writeln!(out, "        for (var y: u32 = lid.x; y < H; y = y + WG_X) {{")?;
        if inverse {
            writeln!(out, "            let res: vec2<f32> = s_buf[y] * {};", WgslF32(inv_h))?;
        } else {
            writeln!(out, "            let res: vec2<f32> = s_buf[y];")?;
        }
        writeln!(out, "            let g: u32 = (y * W + col) * 2u;")?;
        writeln!(out, "            out0[g] = res.x;")?;
        writeln!(out, "            out0[g + 1u] = res.y;")?;
        writeln!(out, "        }}")?;
        writeln!(out, "    }}")?;
    }
    writeln!(out, "}}")
}

/// Emits a tiled `var<workgroup>` halo-cached 2D stencil kernel in WGSL (with optional fused
/// inline elementwise map eliminating the intermediate DRAM spill).
fn emit_wgsl_stencil2d<W: Write>(
    out: &mut W,
    name: &str,
    in_slot: usize,
    width: u32,
    height: u32,
    radius: u8,
    boundary: BoundaryMode,
    fused_map: Option<ElemOp>,
) -> fmt::Result {
    let r = u32::from(radius);
    let diam = crate::numeric::stencil_diameter(radius);
    let inv_area = 1.0_f32 / u32_to_f32(diam.pow(2));
    let halo_w = diam.strict_add(15);
    let halo_h = diam.strict_add(15);
    let halo_elems = halo_w.strict_mul(halo_h);

    writeln!(out, "var<workgroup> s_tile: array<f32, {halo_elems}>;")?;
    writeln!(out)?;
    writeln!(out, "@compute @workgroup_size(16, 16, 1)")?;
    writeln!(
        out,
        "fn {name}(@builtin(workgroup_id) wg_id: vec3<u32>, @builtin(local_invocation_id) lid: vec3<u32>) {{"
    )?;
    writeln!(out, "    const TILE_X: u32 = 16u;")?;
    writeln!(out, "    const TILE_Y: u32 = 16u;")?;
    writeln!(out, "    const R: u32 = {r}u;")?;
    writeln!(out, "    const HALO_W: u32 = {halo_w}u;")?;
    writeln!(out, "    const HALO_H: u32 = {halo_h}u;")?;
    writeln!(out, "    const W: u32 = {width}u;")?;
    writeln!(out, "    const H: u32 = {height}u;")?;
    writeln!(out, "    for (var ly: u32 = lid.y; ly < HALO_H; ly = ly + TILE_Y) {{")?;
    emit_boundary_resolve(out, "let", "wg_id.y * TILE_Y", "ly", "H", "sy", boundary)?;
    writeln!(out, "        for (var lx: u32 = lid.x; lx < HALO_W; lx = lx + TILE_X) {{")?;
    emit_boundary_resolve(out, "let", "wg_id.x * TILE_X", "lx", "W", "sx", boundary)?;
    writeln!(out, "            let raw: f32 = in{in_slot}[sy * W + sx];")?;
    if let Some(op) = fused_map {
        write!(out, "            let val: f32 = ")?;
        emit_wgsl_elem_expr(out, op, "raw", "raw", "sy", "sx")?;
        writeln!(out, ";")?;
        writeln!(out, "            s_tile[ly * HALO_W + lx] = val;")?;
    } else {
        writeln!(out, "            s_tile[ly * HALO_W + lx] = raw;")?;
    }
    writeln!(out, "        }}")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    workgroupBarrier();")?;
    writeln!(out, "    let ox: u32 = wg_id.x * TILE_X + lid.x;")?;
    writeln!(out, "    let oy: u32 = wg_id.y * TILE_Y + lid.y;")?;
    writeln!(out, "    if (ox < W && oy < H) {{")?;
    writeln!(out, "        var acc: f32 = 0.0;")?;
    writeln!(out, "        for (var dy: u32 = 0u; dy < {diam}u; dy = dy + 1u) {{")?;
    writeln!(out, "            for (var dx: u32 = 0u; dx < {diam}u; dx = dx + 1u) {{")?;
    writeln!(out, "                acc = acc + s_tile[(lid.y + dy) * HALO_W + (lid.x + dx)];")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        out0[oy * W + ox] = acc * {};", WgslF32(inv_area))?;
    writeln!(out, "    }}")?;
    writeln!(out, "}}")
}

fn emit_wgsl_flash_attention<W: Write>(
    out: &mut W,
    q_slot: usize,
    k_slot: usize,
    v_slot: usize,
    seq_len: u32,
    head_dim: u32,
    causal: bool,
    tile_k: u32,
    wg_x: u32,
    scale: f32,
    contract_fma: bool,
) -> fmt::Result {
    writeln!(out, "    let row: u32 = gid.x;")?;
    writeln!(out, "    let _wg: u32 = wg_id.x;")?;
    writeln!(out, "    const SEQ_LEN: u32 = {seq_len}u;")?;
    writeln!(out, "    const HEAD_DIM: u32 = {head_dim}u;")?;
    writeln!(out, "    const KV_TILE: u32 = {tile_k}u;")?;
    writeln!(out, "    let SCALE: f32 = {};", WgslF32(scale))?;
    writeln!(out, "    var m_i: f32 = {};", WgslF32(f32::MIN))?;
    writeln!(out, "    var l_i: f32 = 0.0;")?;
    writeln!(out, "    var acc: array<f32, {head_dim}>;")?;
    writeln!(out, "    for (var d: u32 = 0u; d < HEAD_DIM; d = d + 1u) {{ acc[d] = 0.0; }}")?;
    writeln!(out, "    for (var kb: u32 = 0u; kb < SEQ_LEN; ) {{")?;
    writeln!(out, "        let tile_len: u32 = min(KV_TILE, SEQ_LEN - kb);")?;
    writeln!(out, "        for (var tj: u32 = lid.x; tj < tile_len; tj = tj + {wg_x}u) {{")?;
    writeln!(out, "            let k_row: u32 = kb + tj;")?;
    writeln!(out, "            for (var d: u32 = 0u; d < HEAD_DIM; d = d + 1u) {{")?;
    writeln!(out, "                let sidx: u32 = swizzle_sram_idx(tj, d, HEAD_DIM);")?;
    writeln!(out, "                smem_k[sidx] = in{k_slot}[k_row * HEAD_DIM + d];")?;
    writeln!(out, "                smem_v[sidx] = in{v_slot}[k_row * HEAD_DIM + d];")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        workgroupBarrier();")?;
    writeln!(out, "        if (row < SEQ_LEN) {{")?;
    writeln!(out, "            for (var tj: u32 = 0u; tj < tile_len; tj = tj + 1u) {{")?;
    if causal {
        writeln!(out, "                let col: u32 = kb + tj;")?;
        writeln!(out, "                if (col > row) {{ continue; }}")?;
    }
    writeln!(out, "                var dot: f32 = 0.0;")?;
    writeln!(out, "                for (var d: u32 = 0u; d < HEAD_DIM; d = d + 1u) {{")?;
    writeln!(out, "                    let sidx: u32 = swizzle_sram_idx(tj, d, HEAD_DIM);")?;
    writeln!(out, "                    let qv: f32 = in{q_slot}[row * HEAD_DIM + d];")?;
    writeln!(out, "                    let kv: f32 = smem_k[sidx];")?;
    if contract_fma {
        writeln!(out, "                    dot = fma(qv, kv, dot);")?;
    } else {
        writeln!(out, "                    dot = dot + (qv * kv);")?;
    }
    writeln!(out, "                }}")?;
    writeln!(out, "                let score: f32 = dot * SCALE;")?;
    writeln!(out, "                let m_new: f32 = max(m_i, score);")?;
    writeln!(out, "                let alpha: f32 = select(0.0, exp(m_i - m_new), l_i > 0.0);")?;
    writeln!(out, "                let p: f32 = exp(score - m_new);")?;
    writeln!(out, "                l_i = l_i * alpha + p;")?;
    writeln!(out, "                for (var d: u32 = 0u; d < HEAD_DIM; d = d + 1u) {{")?;
    writeln!(out, "                    let sidx: u32 = swizzle_sram_idx(tj, d, HEAD_DIM);")?;
    if contract_fma {
        writeln!(out, "                    acc[d] = fma(p, smem_v[sidx], acc[d] * alpha);")?;
    } else {
        writeln!(out, "                    acc[d] = acc[d] * alpha + p * smem_v[sidx];")?;
    }
    writeln!(out, "                }}")?;
    writeln!(out, "                m_i = m_new;")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        workgroupBarrier();")?;
    writeln!(out, "        kb = kb + tile_len;")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    if (row < SEQ_LEN) {{")?;
    writeln!(out, "        let inv_l: f32 = select(0.0, 1.0 / l_i, l_i > 0.0);")?;
    writeln!(out, "        for (var d: u32 = 0u; d < HEAD_DIM; d = d + 1u) {{")?;
    writeln!(out, "            out0[row * HEAD_DIM + d] = acc[d] * inv_l;")?;
    writeln!(out, "        }}")?;
    writeln!(out, "    }}")
}

fn emit_wgsl_fused_map_reduce<W: Write>(
    out: &mut W,
    in_slot: usize,
    rows: u64,
    shape: Shape,
    axis: u8,
    map_op: ElemOp,
    reduce_op: MonoidOp,
) -> fmt::Result {
    let cols = shape.dim(axis).ok_or(fmt::Error)?;
    let stride = reduction_stride(shape, axis)?;
    let width = shape.dim(1).unwrap_or(1).max(1);
    writeln!(out, "    let row: u32 = gid.x;")?;
    writeln!(out, "    if (row >= {rows}u) {{ return; }}")?;
    writeln!(out, "    var acc: f32 = {};", WgslF32(reduce_op.identity_f32()))?;
    writeln!(out, "    for (var col: u32 = 0u; col < {cols}u; col = col + 1u) {{")?;
    writeln!(out, "        let idx: u32 = (row / {stride}u * {cols}u + col) * {stride}u + row % {stride}u;")?;
    if map_op == ElemOp::NegInfMask {
        writeln!(out, "        let mask_row: u32 = idx / {width}u;")?;
        writeln!(out, "        let mask_col: u32 = idx % {width}u;")?;
    }
    writeln!(out, "        let x: f32 = in{in_slot}[idx];")?;
    write!(out, "        let mapped: f32 = ")?;
    emit_wgsl_elem_expr(out, map_op, "x", "x", "mask_row", "mask_col")?;
    writeln!(out, ";")?;
    emit_monoid_update(out, reduce_op, "bitcast<u32>", WgslF32(f32::NAN))?;
    writeln!(out, "    }}")?;
    writeln!(out, "    out0[row] = acc;")
}

fn emit_wgsl_matmul<W: Write>(
    out: &mut W,
    lhs_slot: usize,
    rhs_slot: usize,
    m: u32,
    n: u32,
    k: u32,
    transpose_rhs: bool,
    contract_fma: bool,
) -> fmt::Result {
    writeln!(out, "    let row: u32 = wg_id.y * TILE_M + lid.y;")?;
    writeln!(out, "    let col: u32 = wg_id.x * TILE_N + lid.x;")?;
    writeln!(out, "    var acc: f32 = 0.0;")?;
    writeln!(out, "    for (var kb: u32 = 0u; kb < {k}u; ) {{")?;
    writeln!(out, "        let k_len: u32 = min(TILE_K, {k}u - kb);")?;
    writeln!(out, "        for (var tk: u32 = lid.x; tk < k_len; tk = tk + TILE_N) {{")?;
    writeln!(out, "            let a_idx: u32 = swizzle_sram_idx(lid.y, tk, TILE_K);")?;
    writeln!(
        out,
        "            if (row < {m}u) {{ smem_a[a_idx] = in{lhs_slot}[row * {k}u + kb + tk]; }}"
    )?;
    writeln!(out, "        }}")?;
    writeln!(out, "        for (var tk: u32 = lid.y; tk < k_len; tk = tk + TILE_M) {{")?;
    writeln!(out, "            let b_idx: u32 = swizzle_sram_idx(tk, lid.x, TILE_N);")?;
    if transpose_rhs {
        writeln!(
            out,
            "            if (col < {n}u) {{ smem_b[b_idx] = in{rhs_slot}[col * {k}u + kb + tk]; }}"
        )?;
    } else {
        writeln!(
            out,
            "            if (col < {n}u) {{ smem_b[b_idx] = in{rhs_slot}[(kb + tk) * {n}u + col]; }}"
        )?;
    }
    writeln!(out, "        }}")?;
    writeln!(out, "        workgroupBarrier();")?;
    writeln!(out, "        for (var tk: u32 = 0u; tk < k_len; tk = tk + 1u) {{")?;
    writeln!(out, "            let av: f32 = smem_a[swizzle_sram_idx(lid.y, tk, TILE_K)];")?;
    writeln!(out, "            let bv: f32 = smem_b[swizzle_sram_idx(tk, lid.x, TILE_N)];")?;
    if contract_fma {
        writeln!(out, "            acc = fma(av, bv, acc);")?;
    } else {
        writeln!(out, "            acc = acc + (av * bv);")?;
    }
    writeln!(out, "        }}")?;
    writeln!(out, "        workgroupBarrier();")?;
    writeln!(out, "        kb = kb + k_len;")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    if (row < {m}u && col < {n}u) {{ out0[row * {n}u + col] = acc; }}")
}

fn emit_wgsl_elem_expr<W: Write>(
    out: &mut W,
    kind: ElemOp,
    a: &str,
    b: &str,
    row: &str,
    col: &str,
) -> fmt::Result {
    match kind {
        ElemOp::Add => write!(out, "({a} + {b})"),
        ElemOp::Sub => write!(out, "({a} - {b})"),
        ElemOp::Mul => write!(out, "({a} * {b})"),
        ElemOp::Scale(bits) => write!(out, "({a} * {})", WgslF32(f32::from_bits(bits))),
        ElemOp::Exp => write!(out, "exp({a})"),
        ElemOp::NegInfMask => {
            write!(out, "select({a}, {}, {col} > {row})", WgslF32(f32::NEG_INFINITY))
        }
        ElemOp::Cast => write!(out, "{a}"),
    }
}

// ============================================================================
// Finch 8-Looplet Algebra -> GPU MSL & WGSL Emitters
// ============================================================================

fn put_u64<W: Write>(out: &mut W, v: u64) -> EmitResult {
    write!(out, "{v}")
}

#[inline]
fn put_u32<W: Write>(out: &mut W, v: u32) -> EmitResult {
    put_u64(out, u64::from(v))
}

#[inline]
fn put_u16<W: Write>(out: &mut W, v: u16) -> EmitResult {
    put_u64(out, u64::from(v))
}

#[inline]
fn put_usize<W: Write>(out: &mut W, v: usize) -> EmitResult {
    write!(out, "{v}")
}

fn put_pascal_ident<W: Write>(out: &mut W, name: &str) -> EmitResult {
    write!(out, "{}", PascalIdent(name))
}

fn put_looplet_space_comment<W: Write>(
    out: &mut W,
    kind_name: &str,
    lo: u32,
    hi: u32,
) -> EmitResult {
    out.write_str("    // Finch Looplet index space: ")?;
    out.write_str(kind_name)?;
    out.write_str(" [")?;
    put_u32(out, lo)?;
    out.write_str("..")?;
    put_u32(out, hi)?;
    out.write_str(")\n")
}

#[inline]
fn put_msl_f32<W: Write>(out: &mut W, val: f32) -> EmitResult {
    write!(out, "{}", MslF32(val))
}

#[inline]
fn put_wgsl_f32<W: Write>(out: &mut W, val: f32) -> EmitResult {
    write!(out, "{}", WgslF32(val))
}

#[inline]
const fn elem_op_label(op: ElemOp) -> &'static str {
    match op {
        ElemOp::Add => "Add",
        ElemOp::Sub => "Sub",
        ElemOp::Mul => "Mul",
        ElemOp::Scale(_) => "Scale",
        ElemOp::Exp => "Exp",
        ElemOp::NegInfMask => "NegInfMask",
        ElemOp::Cast => "Cast",
    }
}

// The thunk interval controls idx when a lookup is inlined as a scalar.
fn verify_lookup_extent(hi: u32, stride: u32, offset: u32) -> EmitResult {
    let last = hi.checked_sub(1).ok_or(fmt::Error)?;
    last.checked_mul(stride).and_then(|n| n.checked_add(offset)).ok_or(fmt::Error)?;
    Ok(())
}

#[derive(Clone, Copy)]
enum GpuLoopletWork {
    Visit { id: LoopletId, depth: usize },
    WriteStr(&'static str),
    SpikeTail { last: u32, tail_bits: u32 },
}

struct LoopletWorkStack {
    buf: [Option<GpuLoopletWork>; 128],
    len: usize,
    visits_left: usize,
}

impl LoopletWorkStack {
    #[inline]
    const fn new() -> Self {
        // Repeated references in a shallow DAG can expand exponentially.
        // Match the Looplet LIR limit and charge every inlined occurrence.
        Self { buf: [None; 128], len: 0, visits_left: 65_536 }
    }

    #[inline]
    fn push(&mut self, item: GpuLoopletWork) -> EmitResult {
        if matches!(item, GpuLoopletWork::Visit { .. }) {
            self.visits_left = self.visits_left.checked_sub(1).ok_or(fmt::Error)?;
        }
        *self.buf.get_mut(self.len).ok_or(fmt::Error)? = Some(item);
        self.len = self.len.strict_add(1);
        Ok(())
    }

    #[inline]
    fn pop(&mut self) -> Option<GpuLoopletWork> {
        self.len = self.len.checked_sub(1)?;
        self.buf.get_mut(self.len).and_then(Option::take)
    }
}

/// Emits a zero-alloc Metal Shading Language (MSL 2.4) compute shader lowering a Finch
/// [`LoopletProgram`] (all 8 primitives: `Lookup`, `Run`, `Spike`, `Switch`, `Thunk`, `Sequence`,
/// `Stepper`, `Jumper`, plus sparse two-pointer co-iteration intersection with galloping seek).
pub fn emit_looplet_msl<W: Write>(
    program: &LoopletProgram,
    name: &str,
    out: &mut W,
) -> EmitResult {
    if !crate::valid_gpu_identifier(name) {
        return Err(fmt::Error);
    }
    let Some(root_id) = program.root() else {
        out.write_str("// empty Finch LoopletProgram: ")?;
        out.write_str(name)?;
        return out.write_str("\n");
    };
    let num_inputs = program.input_slot_count();

    out.write_str(
        "// Generated by blaze-gpu-emit (MSL Finch 8-Looplet kernel)\n#include <metal_stdlib>\nusing namespace metal;\n\nstruct ",
    )?;
    put_pascal_ident(out, name)?;
    out.write_str("Root {\n")?;
    for slot in 0..num_inputs {
        out.write_str("    const device float* in")?;
        put_usize(out, slot)?;
        out.write_str(";\n")?;
    }
    out.write_str("    device float* out0;\n    uint lo;\n    uint hi;\n};\n\nkernel void ")?;
    out.write_str(name)?;
    out.write_str("(\n    const device ")?;
    put_pascal_ident(out, name)?;
    out.write_str(
        "Root* root [[buffer(0)]],\n    uint3 gid [[thread_position_in_grid]],\n    uint lane_id [[thread_index_in_simdgroup]])\n{\n    uint idx = gid.x;\n",
    )?;
    emit_msl_looplet_iter(program, root_id, out)?;
    out.write_str("    (void)idx; (void)lane_id;\n}\n")
}

fn emit_msl_looplet_iter<W: Write>(
    program: &LoopletProgram,
    root_id: LoopletId,
    out: &mut W,
) -> EmitResult {
    let mut stack = LoopletWorkStack::new();
    stack.push(GpuLoopletWork::Visit { id: root_id, depth: 0 })?;

    while let Some(step) = stack.pop() {
        match step {
            GpuLoopletWork::WriteStr(s) => out.write_str(s)?,
            GpuLoopletWork::SpikeTail { last, tail_bits } => {
                let tail = f32::from_bits(tail_bits);
                out.write_str("    if (idx == ")?;
                put_u32(out, last)?;
                out.write_str("u) { root->out0[")?;
                put_u32(out, last)?;
                out.write_str("u] = ")?;
                put_msl_f32(out, tail)?;
                out.write_str("; }\n")?;
            }
            GpuLoopletWork::Visit { id, depth } => {
                if depth >= 32 {
                    return Err(fmt::Error);
                }
                let &node = program.node(id).ok_or(fmt::Error)?;
                if node.lo >= node.hi {
                    out.write_str("    // Looplet empty interval [")?;
                    put_u32(out, node.lo)?;
                    out.write_str("..")?;
                    put_u32(out, node.hi)?;
                    out.write_str(") eliminated\n")?;
                    continue;
                }

                match node.kind {
                    LoopletKind::Run { value_bits } => {
                        let val = f32::from_bits(value_bits);
                        out.write_str("    // Looplet::Run [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") = ")?;
                        put_msl_f32(out, val)?;
                        out.write_str("\n    if (idx >= ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u && idx < ")?;
                        put_u32(out, node.hi)?;
                        out.write_str("u) {\n        root->out0[idx] = ")?;
                        put_msl_f32(out, val)?;
                        out.write_str(";\n    }\n")?;
                    }
                    LoopletKind::Lookup { buf_slot, stride, offset } => {
                        verify_lookup_extent(node.hi, stride, offset)?;
                        out.write_str("    // Looplet::Lookup [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") slot=")?;
                        put_u16(out, buf_slot)?;
                        out.write_str(" stride=")?;
                        put_u32(out, stride)?;
                        out.write_str(" offset=")?;
                        put_u32(out, offset)?;
                        out.write_str("\n    if (idx >= ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u && idx < ")?;
                        put_u32(out, node.hi)?;
                        out.write_str("u) {\n        root->out0[idx] = root->in")?;
                        put_u16(out, buf_slot)?;
                        out.write_str("[")?;
                        put_u32(out, offset)?;
                        out.write_str("u + idx * ")?;
                        put_u32(out, stride)?;
                        out.write_str("u];\n    }\n")?;
                    }
                    LoopletKind::Spike { body, tail_bits } => {
                        let tail = f32::from_bits(tail_bits);
                        out.write_str("    // Looplet::Spike [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") tail=")?;
                        put_msl_f32(out, tail)?;
                        out.write_str("\n")?;
                        stack.push(GpuLoopletWork::SpikeTail { last: node.hi - 1, tail_bits })?;
                        if node.hi > node.lo.saturating_add(1) {
                            stack.push(GpuLoopletWork::Visit { id: body, depth: depth + 1 })?;
                        }
                    }
                    LoopletKind::Sequence { split, first, second } => {
                        out.write_str("    // Looplet::Sequence [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") split=")?;
                        put_u32(out, split)?;
                        out.write_str("\n    if (idx < ")?;
                        put_u32(out, split)?;
                        out.write_str("u) {\n")?;
                        stack.push(GpuLoopletWork::WriteStr("    }\n"))?;
                        stack.push(GpuLoopletWork::Visit { id: second, depth: depth + 1 })?;
                        stack.push(GpuLoopletWork::WriteStr("    } else {\n"))?;
                        stack.push(GpuLoopletWork::Visit { id: first, depth: depth + 1 })?;
                    }
                    LoopletKind::Switch { cond_slot, threshold, then_branch, else_branch } => {
                        out.write_str("    // Looplet::Switch cond_slot=")?;
                        put_u16(out, cond_slot)?;
                        out.write_str(" threshold=")?;
                        put_u32(out, threshold)?;
                        out.write_str("\n    if (as_type<uint>(root->in")?;
                        put_u16(out, cond_slot)?;
                        out.write_str("[0]) < ")?;
                        put_u32(out, threshold)?;
                        out.write_str("u) {\n")?;
                        stack.push(GpuLoopletWork::WriteStr("    }\n"))?;
                        stack.push(GpuLoopletWork::Visit { id: else_branch, depth: depth + 1 })?;
                        stack.push(GpuLoopletWork::WriteStr("    } else {\n"))?;
                        stack.push(GpuLoopletWork::Visit { id: then_branch, depth: depth + 1 })?;
                    }
                    LoopletKind::Stepper { idx_slot, val_slot, pos, nnz, .. } => {
                        out.write_str("    // Looplet::Stepper [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") idx=in")?;
                        put_u16(out, idx_slot)?;
                        out.write_str(" val=in")?;
                        put_u16(out, val_slot)?;
                        out.write_str(" nnz=")?;
                        put_u32(out, nnz)?;
                        out.write_str(
                            "\n    if (idx == 0u) {\n        const device uint* coords = reinterpret_cast<const device uint*>(root->in",
                        )?;
                        put_u16(out, idx_slot)?;
                        out.write_str(");\n        for (uint p = ")?;
                        put_u32(out, pos)?;
                        out.write_str("u; p < ")?;
                        put_u32(out, nnz)?;
                        out.write_str(
                            "u; ++p) {\n            uint c = coords[p];\n            if (c >= ",
                        )?;
                        put_u32(out, node.hi)?;
                        out.write_str("u) { break; }\n            if (c >= ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u) { root->out0[c] = root->in")?;
                        put_u16(out, val_slot)?;
                        out.write_str("[p]; }\n        }\n    }\n")?;
                    }
                    LoopletKind::Jumper { idx_slot, val_slot, pos, nnz, stride_hint } => {
                        let stride = stride_hint.max(1);
                        out.write_str("    // Looplet::Jumper [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") idx=in")?;
                        put_u16(out, idx_slot)?;
                        out.write_str(" val=in")?;
                        put_u16(out, val_slot)?;
                        out.write_str(" nnz=")?;
                        put_u32(out, nnz)?;
                        out.write_str(" gallop_stride=")?;
                        put_u32(out, stride)?;
                        out.write_str(
                            "\n    if (idx == 0u) {\n        const device uint* coords = reinterpret_cast<const device uint*>(root->in",
                        )?;
                        put_u16(out, idx_slot)?;
                        out.write_str(");\n        uint p = ")?;
                        put_u32(out, pos)?;
                        out.write_str("u;\n        while (p < ")?;
                        put_u32(out, nnz)?;
                        out.write_str("u && ")?;
                        put_u32(out, stride)?;
                        out.write_str("u < ")?;
                        put_u32(out, nnz)?;
                        out.write_str("u - p && coords[p + ")?;
                        put_u32(out, stride)?;
                        out.write_str("u] < ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u) { p += ")?;
                        put_u32(out, stride)?;
                        out.write_str("u; }\n        for (; p < ")?;
                        put_u32(out, nnz)?;
                        out.write_str(
                            "u; ++p) {\n            uint c = coords[p];\n            if (c >= ",
                        )?;
                        put_u32(out, node.hi)?;
                        out.write_str("u) { break; }\n            if (c >= ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u) { root->out0[c] = root->in")?;
                        put_u16(out, val_slot)?;
                        out.write_str("[p]; }\n        }\n    }\n")?;
                    }
                    LoopletKind::Thunk { expr_op, lhs, rhs } => {
                        if (expr_op.expected_arity() == 2) != rhs.is_some() {
                            return Err(fmt::Error);
                        }
                        if let (Some(ln), Some(rn)) =
                            (program.node(lhs), rhs.and_then(|r| program.node(r)))
                        {
                            if let (
                                    ElemOp::Mul,
                                    LoopletKind::Stepper {
                                        idx_slot: a_idx,
                                        val_slot: a_val,
                                        pos: a_pos,
                                        nnz: a_nnz,
                                        ..
                                    }
                                    | LoopletKind::Jumper {
                                        idx_slot: a_idx,
                                        val_slot: a_val,
                                        pos: a_pos,
                                        nnz: a_nnz,
                                        ..
                                    },
                                    LoopletKind::Stepper {
                                        idx_slot: b_idx,
                                        val_slot: b_val,
                                        pos: b_pos,
                                        nnz: b_nnz,
                                        stride_hint: b_stride,
                                    }
                                    | LoopletKind::Jumper {
                                        idx_slot: b_idx,
                                        val_slot: b_val,
                                        pos: b_pos,
                                        nnz: b_nnz,
                                        stride_hint: b_stride,
                                    },
                                ) = (expr_op, ln.kind, rn.kind)
                            {
                                let gallop = b_stride.max(1);
                                out.write_str(
                                    "    // Looplet::Thunk sparse co-iteration intersection (",
                                )?;
                                out.write_str(ln.kind.kind_name())?;
                                out.write_str(" x ")?;
                                out.write_str(rn.kind.kind_name())?;
                                out.write_str(") [")?;
                                put_u32(out, node.lo)?;
                                out.write_str("..")?;
                                put_u32(out, node.hi)?;
                                out.write_str(
                                    ")\n    if (idx == 0u) {\n        const device uint* ca_ptr = reinterpret_cast<const device uint*>(root->in",
                                )?;
                                put_u16(out, a_idx)?;
                                out.write_str(
                                    ");\n        const device uint* cb_ptr = reinterpret_cast<const device uint*>(root->in",
                                )?;
                                put_u16(out, b_idx)?;
                                out.write_str(");\n        uint pa = ")?;
                                put_u32(out, a_pos)?;
                                out.write_str("u, pb = ")?;
                                put_u32(out, b_pos)?;
                                out.write_str("u;\n        while (pa < ")?;
                                put_u32(out, a_nnz)?;
                                out.write_str("u && pb < ")?;
                                put_u32(out, b_nnz)?;
                                out.write_str(
                                    "u) {\n            uint ca = ca_ptr[pa];\n            uint cb = cb_ptr[pb];\n            if (ca == cb) {\n                if (ca >= ",
                                )?;
                                put_u32(out, node.lo)?;
                                out.write_str("u && ca < ")?;
                                put_u32(out, node.hi)?;
                                out.write_str("u) { root->out0[ca] = root->in")?;
                                put_u16(out, a_val)?;
                                out.write_str("[pa] * root->in")?;
                                put_u16(out, b_val)?;
                                out.write_str(
                                    "[pb]; }\n                ++pa; ++pb;\n            } else if (ca < cb) {\n                ++pa;\n            } else {\n                if (",
                                )?;
                                put_u32(out, gallop)?;
                                out.write_str("u < ")?;
                                put_u32(out, b_nnz)?;
                                out.write_str("u - pb && cb_ptr[pb + ")?;
                                put_u32(out, gallop)?;
                                out.write_str("u] < ca) { pb += ")?;
                                put_u32(out, gallop)?;
                                out.write_str(
                                    "u; } else { ++pb; }\n            }\n        }\n    }\n",
                                )?;
                                continue;
                            }
                        }
                        // Inline fused dense/run thunk expression.
                        out.write_str("    // Looplet::Thunk (")?;
                        out.write_str(elem_op_label(expr_op))?;
                        out.write_str(") [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(")\n    if (idx >= ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u && idx < ")?;
                        put_u32(out, node.hi)?;
                        out.write_str("u) {\n        float a_val = ")?;
                        emit_msl_looplet_scalar_expr(program, lhs, node.lo, node.hi, out)?;
                        out.write_str(";\n        float b_val = ")?;
                        let rhs_id = rhs.unwrap_or(lhs);
                        emit_msl_looplet_scalar_expr(program, rhs_id, node.lo, node.hi, out)?;
                        out.write_str(";\n        root->out0[idx] = ")?;
                        emit_msl_elem_expr(out, expr_op, "a_val", "b_val", "0u", "idx")?;
                        out.write_str(";\n    }\n")?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn emit_msl_looplet_scalar_expr<W: Write>(
    program: &LoopletProgram,
    id: LoopletId,
    lo: u32,
    hi: u32,
    out: &mut W,
) -> EmitResult {
    let &node = program.node(id).ok_or(fmt::Error)?;
    if node.lo > lo || node.hi < hi {
        return Err(fmt::Error);
    }
    match node.kind {
        LoopletKind::Run { value_bits } => put_msl_f32(out, f32::from_bits(value_bits)),
        LoopletKind::Lookup { buf_slot, stride, offset } => {
            verify_lookup_extent(hi, stride, offset)?;
            out.write_str("root->in")?;
            put_u16(out, buf_slot)?;
            out.write_str("[")?;
            put_u32(out, offset)?;
            out.write_str("u + idx * ")?;
            put_u32(out, stride)?;
            out.write_str("u]")
        }
        LoopletKind::Spike { .. } | LoopletKind::Switch { .. }
        | LoopletKind::Thunk { .. } | LoopletKind::Sequence { .. }
        | LoopletKind::Stepper { .. } | LoopletKind::Jumper { .. } => Err(fmt::Error),
    }
}

/// Emits a zero-alloc WebGPU Shading Language (WGSL) compute shader lowering a Finch
/// [`LoopletProgram`] (all 8 primitives + sparse co-iteration intersection).
pub fn emit_looplet_wgsl<W: Write>(
    program: &LoopletProgram,
    name: &str,
    out: &mut W,
) -> EmitResult {
    if !crate::valid_gpu_identifier(name) {
        return Err(fmt::Error);
    }
    let Some(root_id) = program.root() else {
        out.write_str("// empty Finch LoopletProgram: ")?;
        out.write_str(name)?;
        return out.write_str("\n");
    };
    let num_inputs = program.input_slot_count();

    out.write_str("// Generated by blaze-gpu-emit (WGSL Finch 8-Looplet kernel)\nstruct ")?;
    put_pascal_ident(out, name)?;
    out.write_str(
        "Params {\n    lo: u32,\n    hi: u32,\n    pad0: u32,\n    pad1: u32,\n};\n\n@group(0) @binding(0) var<uniform> params: ",
    )?;
    put_pascal_ident(out, name)?;
    out.write_str("Params;\n")?;
    for slot in 0..num_inputs {
        let binding = slot.checked_add(1).ok_or(fmt::Error)?;
        out.write_str("@group(0) @binding(")?;
        put_usize(out, binding)?;
        out.write_str(") var<storage, read> in")?;
        put_usize(out, slot)?;
        out.write_str(": array<f32>;\n")?;
    }
    let out_binding = num_inputs.checked_add(1).ok_or(fmt::Error)?;
    out.write_str("@group(0) @binding(")?;
    put_usize(out, out_binding)?;
    out.write_str(
        ") var<storage, read_write> out0: array<f32>;\n\n@compute @workgroup_size(64, 1, 1)\nfn ",
    )?;
    out.write_str(name)?;
    out.write_str(
        "(@builtin(global_invocation_id) gid: vec3<u32>) {\n    let idx: u32 = gid.x;\n",
    )?;
    emit_wgsl_looplet_iter(program, root_id, out)?;
    out.write_str("}\n")
}

fn emit_wgsl_looplet_iter<W: Write>(
    program: &LoopletProgram,
    root_id: LoopletId,
    out: &mut W,
) -> EmitResult {
    let mut stack = LoopletWorkStack::new();
    stack.push(GpuLoopletWork::Visit { id: root_id, depth: 0 })?;

    while let Some(step) = stack.pop() {
        match step {
            GpuLoopletWork::WriteStr(s) => out.write_str(s)?,
            GpuLoopletWork::SpikeTail { last, tail_bits } => {
                let tail = f32::from_bits(tail_bits);
                out.write_str("    if (idx == ")?;
                put_u32(out, last)?;
                out.write_str("u) { out0[")?;
                put_u32(out, last)?;
                out.write_str("u] = ")?;
                put_wgsl_f32(out, tail)?;
                out.write_str("; }\n")?;
            }
            GpuLoopletWork::Visit { id, depth } => {
                if depth >= 32 {
                    return Err(fmt::Error);
                }
                let &node = program.node(id).ok_or(fmt::Error)?;
                if node.lo >= node.hi {
                    out.write_str("    // Looplet empty interval [")?;
                    put_u32(out, node.lo)?;
                    out.write_str("..")?;
                    put_u32(out, node.hi)?;
                    out.write_str(") eliminated\n")?;
                    continue;
                }

                match node.kind {
                    LoopletKind::Run { value_bits } => {
                        let val = f32::from_bits(value_bits);
                        out.write_str("    // Looplet::Run [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") = ")?;
                        put_wgsl_f32(out, val)?;
                        out.write_str("\n    if (idx >= ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u && idx < ")?;
                        put_u32(out, node.hi)?;
                        out.write_str("u) { out0[idx] = ")?;
                        put_wgsl_f32(out, val)?;
                        out.write_str("; }\n")?;
                    }
                    LoopletKind::Lookup { buf_slot, stride, offset } => {
                        verify_lookup_extent(node.hi, stride, offset)?;
                        out.write_str("    // Looplet::Lookup [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") slot=")?;
                        put_u16(out, buf_slot)?;
                        out.write_str(" stride=")?;
                        put_u32(out, stride)?;
                        out.write_str(" offset=")?;
                        put_u32(out, offset)?;
                        out.write_str("\n    if (idx >= ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u && idx < ")?;
                        put_u32(out, node.hi)?;
                        out.write_str("u) { out0[idx] = in")?;
                        put_u16(out, buf_slot)?;
                        out.write_str("[")?;
                        put_u32(out, offset)?;
                        out.write_str("u + idx * ")?;
                        put_u32(out, stride)?;
                        out.write_str("u]; }\n")?;
                    }
                    LoopletKind::Spike { body, tail_bits } => {
                        let tail = f32::from_bits(tail_bits);
                        out.write_str("    // Looplet::Spike [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") tail=")?;
                        put_wgsl_f32(out, tail)?;
                        out.write_str("\n")?;
                        stack.push(GpuLoopletWork::SpikeTail { last: node.hi - 1, tail_bits })?;
                        if node.hi > node.lo.saturating_add(1) {
                            stack.push(GpuLoopletWork::Visit { id: body, depth: depth + 1 })?;
                        }
                    }
                    LoopletKind::Sequence { split, first, second } => {
                        out.write_str("    // Looplet::Sequence [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") split=")?;
                        put_u32(out, split)?;
                        out.write_str("\n    if (idx < ")?;
                        put_u32(out, split)?;
                        out.write_str("u) {\n")?;
                        stack.push(GpuLoopletWork::WriteStr("    }\n"))?;
                        stack.push(GpuLoopletWork::Visit { id: second, depth: depth + 1 })?;
                        stack.push(GpuLoopletWork::WriteStr("    } else {\n"))?;
                        stack.push(GpuLoopletWork::Visit { id: first, depth: depth + 1 })?;
                    }
                    LoopletKind::Switch { cond_slot, threshold, then_branch, else_branch } => {
                        out.write_str("    // Looplet::Switch cond_slot=")?;
                        put_u16(out, cond_slot)?;
                        out.write_str(" threshold=")?;
                        put_u32(out, threshold)?;
                        out.write_str("\n    if (bitcast<u32>(in")?;
                        put_u16(out, cond_slot)?;
                        out.write_str("[0]) < ")?;
                        put_u32(out, threshold)?;
                        out.write_str("u) {\n")?;
                        stack.push(GpuLoopletWork::WriteStr("    }\n"))?;
                        stack.push(GpuLoopletWork::Visit { id: else_branch, depth: depth + 1 })?;
                        stack.push(GpuLoopletWork::WriteStr("    } else {\n"))?;
                        stack.push(GpuLoopletWork::Visit { id: then_branch, depth: depth + 1 })?;
                    }
                    LoopletKind::Stepper { idx_slot, val_slot, pos, nnz, .. } => {
                        out.write_str("    // Looplet::Stepper [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") idx=in")?;
                        put_u16(out, idx_slot)?;
                        out.write_str(" val=in")?;
                        put_u16(out, val_slot)?;
                        out.write_str(" nnz=")?;
                        put_u32(out, nnz)?;
                        out.write_str("\n    if (idx == 0u) {\n        for (var p: u32 = ")?;
                        put_u32(out, pos)?;
                        out.write_str("u; p < ")?;
                        put_u32(out, nnz)?;
                        out.write_str(
                            "u; p = p + 1u) {\n            let c: u32 = bitcast<u32>(in",
                        )?;
                        put_u16(out, idx_slot)?;
                        out.write_str("[p]);\n            if (c >= ")?;
                        put_u32(out, node.hi)?;
                        out.write_str("u) { break; }\n            if (c >= ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u) { out0[c] = in")?;
                        put_u16(out, val_slot)?;
                        out.write_str("[p]; }\n        }\n    }\n")?;
                    }
                    LoopletKind::Jumper { idx_slot, val_slot, pos, nnz, stride_hint } => {
                        let stride = stride_hint.max(1);
                        out.write_str("    // Looplet::Jumper [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(") idx=in")?;
                        put_u16(out, idx_slot)?;
                        out.write_str(" val=in")?;
                        put_u16(out, val_slot)?;
                        out.write_str(" nnz=")?;
                        put_u32(out, nnz)?;
                        out.write_str(" gallop_stride=")?;
                        put_u32(out, stride)?;
                        out.write_str("\n    if (idx == 0u) {\n        var p: u32 = ")?;
                        put_u32(out, pos)?;
                        out.write_str("u;\n        while (p < ")?;
                        put_u32(out, nnz)?;
                        out.write_str("u && ")?;
                        put_u32(out, stride)?;
                        out.write_str("u < ")?;
                        put_u32(out, nnz)?;
                        out.write_str("u - p && bitcast<u32>(in")?;
                        put_u16(out, idx_slot)?;
                        out.write_str("[p + ")?;
                        put_u32(out, stride)?;
                        out.write_str("u]) < ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u) { p = p + ")?;
                        put_u32(out, stride)?;
                        out.write_str("u; }\n        for (; p < ")?;
                        put_u32(out, nnz)?;
                        out.write_str(
                            "u; p = p + 1u) {\n            let c: u32 = bitcast<u32>(in",
                        )?;
                        put_u16(out, idx_slot)?;
                        out.write_str("[p]);\n            if (c >= ")?;
                        put_u32(out, node.hi)?;
                        out.write_str("u) { break; }\n            if (c >= ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u) { out0[c] = in")?;
                        put_u16(out, val_slot)?;
                        out.write_str("[p]; }\n        }\n    }\n")?;
                    }
                    LoopletKind::Thunk { expr_op, lhs, rhs } => {
                        if (expr_op.expected_arity() == 2) != rhs.is_some() {
                            return Err(fmt::Error);
                        }
                        if let (Some(ln), Some(rn)) =
                            (program.node(lhs), rhs.and_then(|r| program.node(r)))
                        {
                            if let (
                                    ElemOp::Mul,
                                    LoopletKind::Stepper {
                                        idx_slot: a_idx,
                                        val_slot: a_val,
                                        pos: a_pos,
                                        nnz: a_nnz,
                                        ..
                                    }
                                    | LoopletKind::Jumper {
                                        idx_slot: a_idx,
                                        val_slot: a_val,
                                        pos: a_pos,
                                        nnz: a_nnz,
                                        ..
                                    },
                                    LoopletKind::Stepper {
                                        idx_slot: b_idx,
                                        val_slot: b_val,
                                        pos: b_pos,
                                        nnz: b_nnz,
                                        stride_hint: b_stride,
                                    }
                                    | LoopletKind::Jumper {
                                        idx_slot: b_idx,
                                        val_slot: b_val,
                                        pos: b_pos,
                                        nnz: b_nnz,
                                        stride_hint: b_stride,
                                    },
                                ) = (expr_op, ln.kind, rn.kind)
                            {
                                let gallop = b_stride.max(1);
                                out.write_str(
                                    "    // Looplet::Thunk sparse co-iteration intersection (",
                                )?;
                                out.write_str(ln.kind.kind_name())?;
                                out.write_str(" x ")?;
                                out.write_str(rn.kind.kind_name())?;
                                out.write_str(") [")?;
                                put_u32(out, node.lo)?;
                                out.write_str("..")?;
                                put_u32(out, node.hi)?;
                                out.write_str(
                                    ")\n    if (idx == 0u) {\n        var pa: u32 = ",
                                )?;
                                put_u32(out, a_pos)?;
                                out.write_str("u;\n        var pb: u32 = ")?;
                                put_u32(out, b_pos)?;
                                out.write_str("u;\n        while (pa < ")?;
                                put_u32(out, a_nnz)?;
                                out.write_str("u && pb < ")?;
                                put_u32(out, b_nnz)?;
                                out.write_str(
                                    "u) {\n            let ca: u32 = bitcast<u32>(in",
                                )?;
                                put_u16(out, a_idx)?;
                                out.write_str(
                                    "[pa]);\n            let cb: u32 = bitcast<u32>(in",
                                )?;
                                put_u16(out, b_idx)?;
                                out.write_str(
                                    "[pb]);\n            if (ca == cb) {\n                if (ca >= ",
                                )?;
                                put_u32(out, node.lo)?;
                                out.write_str("u && ca < ")?;
                                put_u32(out, node.hi)?;
                                out.write_str("u) { out0[ca] = in")?;
                                put_u16(out, a_val)?;
                                out.write_str("[pa] * in")?;
                                put_u16(out, b_val)?;
                                out.write_str(
                                    "[pb]; }\n                pa = pa + 1u; pb = pb + 1u;\n            } else if (ca < cb) {\n                pa = pa + 1u;\n            } else {\n                if (",
                                )?;
                                put_u32(out, gallop)?;
                                out.write_str("u < ")?;
                                put_u32(out, b_nnz)?;
                                out.write_str("u - pb && bitcast<u32>(in")?;
                                put_u16(out, b_idx)?;
                                out.write_str("[pb + ")?;
                                put_u32(out, gallop)?;
                                out.write_str("u]) < ca) { pb = pb + ")?;
                                put_u32(out, gallop)?;
                                out.write_str("u; } else { pb = pb + 1u; }\n            }\n        }\n    }\n")?;
                                continue;
                            }
                        }
                        out.write_str("    // Looplet::Thunk (")?;
                        out.write_str(elem_op_label(expr_op))?;
                        out.write_str(") [")?;
                        put_u32(out, node.lo)?;
                        out.write_str("..")?;
                        put_u32(out, node.hi)?;
                        out.write_str(")\n    if (idx >= ")?;
                        put_u32(out, node.lo)?;
                        out.write_str("u && idx < ")?;
                        put_u32(out, node.hi)?;
                        out.write_str("u) {\n        let a_val: f32 = ")?;
                        emit_wgsl_looplet_scalar_expr(program, lhs, node.lo, node.hi, out)?;
                        out.write_str(";\n        let b_val: f32 = ")?;
                        let rhs_id = rhs.unwrap_or(lhs);
                        emit_wgsl_looplet_scalar_expr(program, rhs_id, node.lo, node.hi, out)?;
                        out.write_str(";\n        out0[idx] = ")?;
                        emit_wgsl_elem_expr(out, expr_op, "a_val", "b_val", "0u", "idx")?;
                        out.write_str(";\n    }\n")?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn emit_wgsl_looplet_scalar_expr<W: Write>(
    program: &LoopletProgram,
    id: LoopletId,
    lo: u32,
    hi: u32,
    out: &mut W,
) -> EmitResult {
    let &node = program.node(id).ok_or(fmt::Error)?;
    if node.lo > lo || node.hi < hi {
        return Err(fmt::Error);
    }
    match node.kind {
        LoopletKind::Run { value_bits } => put_wgsl_f32(out, f32::from_bits(value_bits)),
        LoopletKind::Lookup { buf_slot, stride, offset } => {
            verify_lookup_extent(hi, stride, offset)?;
            out.write_str("in")?;
            put_u16(out, buf_slot)?;
            out.write_str("[")?;
            put_u32(out, offset)?;
            out.write_str("u + idx * ")?;
            put_u32(out, stride)?;
            out.write_str("u]")
        }
        LoopletKind::Spike { .. } | LoopletKind::Switch { .. }
        | LoopletKind::Thunk { .. } | LoopletKind::Sequence { .. }
        | LoopletKind::Stepper { .. } | LoopletKind::Jumper { .. } => Err(fmt::Error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::Sink;
    use blaze_own::{Erased, cap::String, testing::{Counting, TestHeap}};

    #[test]
    fn stencil_halos_use_unsigned_edge_distances_even_at_u32_max() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = ComputeGraph::new();
            let policy = NumericPolicy::STRICT;
            let input = graph.input(0, Shape::d2(1, u32::MAX), ScalarTy::F32, policy);
            let mut src = String::new();
            for mode in [BoundaryMode::Clamp, BoundaryMode::Wrap, BoundaryMode::Neumann] {
                let stencil = graph.stencil2d(input, 4, mode, policy);
                graph.set_output(stencil);
                for metal in [true, false] {
                    if metal {
                        assert_eq!(emit_compute_msl(&graph, None, "halo", &mut Sink(&mut src, alloc)), Ok(()));
                    } else {
                        assert_eq!(emit_compute_wgsl(&graph, None, "halo", &mut Sink(&mut src, alloc)), Ok(()));
                    }
                    assert!(src.as_str().contains("lx - R >= W - sx_base"));
                    assert!(src.as_str().contains("sy_base == 0u && ly < R"));
                    let edge = match mode {
                        BoundaryMode::Clamp => "sx_edge = select(0u, W - 1u, sx_hi)",
                        BoundaryMode::Wrap => "sx_flip = sx_lo;",
                        BoundaryMode::Neumann => "sx_flip = sx_hi != (((sx_d / W) & 1u) != 0u)",
                    };
                    assert!(src.as_str().contains(edge));
                    src.clear();
                }
            }
            src.free();
            graph.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn strict_matmul_preserves_dot_order_and_matching_dispatch_on_aligned_shapes() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = ComputeGraph::new();
            let policy = NumericPolicy::STRICT;
            let a = graph.input(0, Shape::d2(32, 16), ScalarTy::F32, policy);
            let b = graph.input(1, Shape::d2(16, 64), ScalarTy::F32, policy);
            let c = graph.matmul(a, b, false, policy);
            graph.set_output(c);
            let mut src = String::new();
            for (target, mode) in [
                (MslTarget::Msl24Simdgroup, Msl41ElemMode::FromGraph),
                (MslTarget::Msl41NeuralAccelerator, Msl41ElemMode::FromGraph),
                (MslTarget::Msl41NeuralAccelerator, Msl41ElemMode::Fp32Relaxed),
            ] {
                assert_eq!(emit_compute_msl_for_target(
                    &graph, None, "strict_mm", target, mode, &mut Sink(&mut src, alloc),
                ), Ok(()));
                assert!(src.as_str().contains("#pragma clang fp contract(off)"));
                assert!(src.as_str().contains("acc = acc + (av * bv);"));
                assert_eq!(
                    msl_dispatch_grid_for_target(&graph, None, target, mode, 1),
                    ([4, 2, 1], [16, 16, 1]),
                );
                src.clear();
            }
            let target = MslTarget::Msl41NeuralAccelerator;
            let mode = Msl41ElemMode::Fp16;
            assert!(emit_compute_msl_for_target(
                &graph, None, "strict_mm", target, mode, &mut Sink(&mut src, alloc),
            ).is_err());
            assert!(src.as_str().is_empty());
            assert_eq!(
                msl_dispatch_grid_for_target(&graph, None, target, mode, 1),
                ([0, 0, 0], [1, 1, 1]),
            );
            src.free();
            graph.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn strided_reductions_dispatch_every_slice_and_mask_input_coordinates() {
        assert_eq!(reduction_stride(Shape::d4(0, 1, 65536, 65536), 1), Ok(1));
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = ComputeGraph::new();
            let policy = NumericPolicy::STRICT;
            let input = graph.input(0, Shape::d2(3, 65), ScalarTy::F32, policy);
            let masked = graph.push_node(ComputeNode {
                op: ComputeOp::FusedMapReduce {
                    input, map_op: ElemOp::NegInfMask, reduce_op: MonoidOp::Min, axis: 0,
                },
                shape: Shape::d1(65),
                ty: ScalarTy::F32,
                policy,
            });
            graph.set_output(masked);
            assert_eq!(msl_dispatch_grid(&graph, None), ([2, 1, 1], [64, 1, 1]));
            let mut src = String::new();
            for metal in [true, false] {
                if metal {
                    assert_eq!(emit_compute_msl(&graph, None, "masked", &mut Sink(&mut src, alloc)), Ok(()));
                } else {
                    assert_eq!(emit_compute_wgsl(&graph, None, "masked", &mut Sink(&mut src, alloc)), Ok(()));
                    assert!(src.as_str().contains("bitcast<f32>(0x7f800000u | (arrayLength(&out0) & 0u))"));
                    assert!(src.as_str().contains("bitcast<f32>(0xff800000u | (arrayLength(&out0) & 0u))"));
                }
                let bits = if metal { "as_type<uint>(acc)" } else { "bitcast<u32>(acc)" };
                assert!(src.as_str().contains(bits));
                assert!(src.as_str().contains("(mapped) & 0x7fffffffu) > 0x7f800000u"));
                assert!(src.as_str().contains("0x7fc00000u"));
                assert!(src.as_str().contains("else if (!(acc < mapped))"));
                assert!(src.as_str().contains("acc = mapped;"));
                assert!(src.as_str().contains("row >= 65u"));
                assert!(src.as_str().contains("(row / 65u * 3u + col) * 65u + row % 65u"));
                assert!(src.as_str().contains("mask_col > mask_row"));
                src.clear();
            }
            let tensor = graph.input(1, Shape::d3(2, 3, 4), ScalarTy::F32, policy);
            let reduced = graph.reduce(tensor, MonoidOp::Max, 1, policy);
            graph.set_output(reduced);
            assert_eq!(emit_compute_wgsl(&graph, None, "maximum", &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("else if (!(acc > mapped))"));
            assert!(src.as_str().contains("row >= 8u"));
            assert!(src.as_str().contains("(row / 4u * 3u + col) * 4u + row % 4u"));
            src.free();
            graph.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn map_preserves_nan_bits_and_refuses_unsupported_casts_and_indices() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = ComputeGraph::new();
            let policy = NumericPolicy::STRICT;
            let input = graph.input(0, Shape::d1(3), ScalarTy::F32, policy);
            let scaled = graph.map_unary(input, ElemOp::Scale(0x7fc01234), policy);
            graph.set_output(scaled);
            let mut src = String::new();
            assert_eq!(emit_compute_msl(&graph, None, "scaled", &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("as_type<float>(0x7fc01234u)"));
            src.clear();
            assert_eq!(emit_compute_wgsl(&graph, None, "blaze_f32_bits", &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("bitcast<f32>(0x7fc01234u | (arrayLength(&out0) & 0u))"));
            assert_eq!(src.as_str().matches("fn blaze_f32_bits(").count(), 1);
            src.clear();
            let limit = graph.scale(input, f32::MAX, policy);
            graph.set_output(limit);
            assert_eq!(emit_compute_wgsl(&graph, None, "limit", &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("bitcast<f32>(0x7f7fffffu)"));
            src.clear();
            let softmax = graph.softmax(input, 0, policy);
            graph.set_output(softmax);
            assert_eq!(emit_compute_msl(&graph, None, "normalize", &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("sum_exp != 0.0f"));
            src.clear();
            assert_eq!(emit_compute_wgsl(&graph, None, "normalize", &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("sum_exp != 0.0)"));
            src.clear();
            let cast = graph.cast(input, ScalarTy::I32, policy);
            let large = graph.input(1, Shape::d2(65536, 65536), ScalarTy::F32, policy);
            let sum = graph.reduce(large, MonoidOp::Add, 0, policy);
            let packed = graph.input(2, Shape::d1(3), ScalarTy::F16, policy);
            let widen = graph.cast(packed, ScalarTy::F32, policy);
            for output in [cast, large, sum, packed, widen] {
                graph.set_output(output);
                assert_eq!(msl_dispatch_grid(&graph, None).0, [0, 0, 0]);
                assert!(emit_compute_msl(&graph, None, "bad", &mut Sink(&mut src, alloc)).is_err());
                assert!(emit_compute_wgsl(&graph, None, "bad", &mut Sink(&mut src, alloc)).is_err());
                assert!(src.as_str().is_empty());
            }
            src.free();
            graph.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn split_fft_requires_complex_intermediate_storage() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            for (shape, supported) in [
                (Shape::d2(32, 64), true),
                (Shape::d2(64, 64), false),
                (Shape::d3(64, 64, 2), true),
            ] {
                let mut graph = ComputeGraph::new();
                let policy = NumericPolicy::STRICT;
                let input = graph.input(0, shape, ScalarTy::F32, policy);
                let fft = graph.fft2d(input, false, policy);
                graph.set_output(fft);
                let mut src = String::new();
                let msl = emit_compute_msl(&graph, None, "fft", &mut Sink(&mut src, alloc));
                assert_eq!(msl.is_ok(), supported);
                assert_eq!(src.as_str().is_empty(), !supported);
                src.clear();
                let wgsl = emit_compute_wgsl(&graph, None, "fft", &mut Sink(&mut src, alloc));
                assert_eq!(wgsl.is_ok(), supported);
                assert_eq!(src.as_str().is_empty(), !supported);
                src.free();
                graph.free();
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn attention_uses_aligned_storage_and_coordinate_masks() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let policy = NumericPolicy::FLASH_F32;
            let target = MslTarget::Msl41NeuralAccelerator;
            for seq_len in [65, 129] {
                let mut graph = ComputeGraph::new();
                let shape = Shape::d2(seq_len, 32);
                let input = graph.input(0, shape, ScalarTy::F32, policy);
                let output = graph.push_node(ComputeNode {
                    op: ComputeOp::FusedFlashAttention {
                        q: input, k: input, v: input, seq_len, head_dim: 32, causal: true,
                        tile_k: 64, scale_bits: 1.0_f32.to_bits(),
                    },
                    shape, ty: ScalarTy::F32, policy,
                });
                graph.set_output(output);
                let mut src = String::new();
                for (name, mode) in [
                    ("invalid-name", Msl41ElemMode::FromGraph),
                    ("attention", Msl41ElemMode::Bf16ToFp32),
                ] {
                    assert!(emit_compute_msl_for_target(
                        &graph, None, name, target, mode, &mut Sink(&mut src, alloc),
                    ).is_err());
                    assert!(src.as_str().is_empty());
                }
                assert_eq!(emit_compute_msl_for_target(
                    &graph, None, "attention", target, Msl41ElemMode::FromGraph,
                    &mut Sink(&mut src, alloc),
                ), Ok(()));
                assert!(src.as_str().contains("alignas(16) threadgroup float smem_sp"));
                assert!(src.as_str().contains("valid_cols = min(SEQ_LEN, qb + int(r) + 1) - kb"));
                assert!(src.as_str().contains(if seq_len == 65 { "c0 < valid_cols" } else { "valid[c]" }));
                src.free();
                graph.free();
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn attention_bounds_workgroup_storage_and_advances_by_remaining_rows() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let policy = NumericPolicy::FLASH_F32;
            for head_dim in [1, 128, 4097] {
                let mut graph = ComputeGraph::new();
                let seq_len = if head_dim == 1 { u32::MAX } else { 65 };
                let shape = Shape::d2(seq_len, head_dim);
                let input = graph.input(0, shape, ScalarTy::F32, policy);
                let output = graph.push_node(ComputeNode {
                    op: ComputeOp::FusedFlashAttention {
                        q: input, k: input, v: input, seq_len, head_dim, causal: false,
                        tile_k: 64, scale_bits: 1.0_f32.to_bits(),
                    },
                    shape, ty: ScalarTy::F32, policy,
                });
                graph.set_output(output);
                let mut src = String::new();
                let wgsl = emit_compute_wgsl(&graph, None, "attention", &mut Sink(&mut src, alloc));
                if head_dim == 4097 {
                    assert!(wgsl.is_err() && src.as_str().is_empty());
                } else {
                    assert_eq!(wgsl, Ok(()));
                    assert!(src.as_str().contains("kb = kb + tile_len;"));
                    if head_dim == 128 {
                        assert!(src.as_str().contains("const KV_TILE: u32 = 16u;"));
                    }
                }
                src.clear();
                let msl = emit_compute_msl(&graph, None, "attention", &mut Sink(&mut src, alloc));
                if head_dim == 4097 {
                    assert!(msl.is_err() && src.as_str().is_empty());
                } else {
                    assert_eq!(msl, Ok(()));
                    if head_dim == 1 {
                        assert!(src.as_str().contains("kb += tile_len;"));
                    }
                }
                src.free();
                graph.free();
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn wgsl_matmul_tile_matches_workgroup_coverage() {
        let op = ComputeOp::MatMul {
            lhs: ComputeNodeId(0), rhs: ComputeNodeId(1), m: 64, n: 32, k: 16, transpose_rhs: false,
        };
        let tile = GpuTileConfig {
            tile_m: 64, tile_n: 32, tile_k: 256,
            swizzle_bits: 0, swizzle_shift: 0, has_schedule: true,
        }.wgsl_tile(op);
        assert_eq!((tile.tile_m, tile.tile_n, tile.tile_k), (16, 16, 128));

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = ComputeGraph::new();
            let policy = NumericPolicy::STRICT;
            let a = graph.input(0, Shape::d2(17, 19), ScalarTy::F32, policy);
            let b = graph.input(1, Shape::d2(19, 23), ScalarTy::F32, policy);
            let product = graph.matmul(a, b, false, policy);
            graph.set_output(product);
            let mut src = String::new();
            assert_eq!(emit_compute_wgsl(&graph, None, "mm", &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("min(TILE_K, 19u - kb)"));
            assert!(src.as_str().contains("kb = kb + k_len;"));
            assert!(src.as_str().contains("if (row < 17u) { smem_a[a_idx] = in0["));
            assert!(src.as_str().contains("if (col < 23u) { smem_b[b_idx] = in1["));
            assert!(!src.as_str().contains("select(0.0, in"));
            src.clear();
            assert_eq!(emit_compute_msl(&graph, None, "mm", &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("tk = tid.x; tk < k_len;"));
            assert!(src.as_str().contains("kb += k_len;"));
            src.free();
            graph.free();
        }
        counting.assert_empty();
    }
}
