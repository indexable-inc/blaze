//! Zero-allocation `#![no_std]` Apple Neural Engine (ANE / NPU) backend for [`ComputeGraph`]:
//! - Static eligibility verification ([`check_npu_eligible`]) returning a zero-sized [`NpuProof`]
//!   token (`verify-once`, Rule 74) and refusing dynamic worklists, ragged/sparse index spaces,
//!   unsupported `f64` tensors, or SRAM-budget overflows with typed [`NpuIneligibleReason`] errors
//!   (no silent fallback).
//! - 64-byte row-aligned 4D `NCHW` (`[1, C, 1, S]`) `IOSurface` layout synthesis
//!   ([`IoSurfaceSpec`], [`iosurface_nchw64_for`]) for zero-copy CPU/GPU/ANE unified memory.
//! - Live-executable Apple CoreML MIL 1.3 emitter ([`emit_cir_mil`]) targeting `<ios18>` on Apple
//!   Silicon ANE (`h17g` / M-series):
//!   - Emits strict MIL 1.3 starting directly at `program(1.3)` with `const()`-bound op attributes
//!     and zero comments, using row-major contiguous 4D `[1, 1, rows, cols]` fp16 `IOSurface`
//!     tensors so 2D matrices execute with zero transpose overhead.
//!   - Lowers [`ComputeOp::MatMul`] to dynamic MIL `matmul` (accepting runtime `IOSurface` inputs).
//!   - Lowers non-causal default-scale [`ComputeOp::FusedFlashAttention`] directly to Apple's
//!     native hardware `scaled_dot_product_attention`, and causal / custom-scale variants to the
//!     verified `matmul -> mul -> [causal mask] -> softmax -> matmul` sequence.
//!   - Lowers `Softmax`, `Reduce`, `Map`, and `FusedMapReduce` directly to MIL 1.3 primitives.
//!   - ANE executes IEEE `fp16` on `IOSurface` buffers: `F16`/`Bf16`/`Fp8`/`F32` lower to `fp16`
//!     tensors in MIL, while `F64` is rejected up front by [`check_npu_eligible`].

use core::fmt::{self, Write};

use crate::ir::{
    ComputeGraph, ComputeNode, ComputeOp, ElemOp, IndexSpace, MonoidOp, NodeId, ScalarTy, Shape,
};

/// Mandatory `IOSurface` row alignment in bytes for Apple Neural Engine (ANE) unified memory.
pub const ANE_IOSURFACE_ROW_ALIGN: u32 = 64;

/// Typed reason why a [`ComputeGraph`] cannot execute on an NPU / Apple Neural Engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NpuIneligibleReason {
    /// Graph contains a dynamic wave-front [`ComputeOp::Worklist`] unsupported by static NPU graphs.
    ContainsDynamicWorklist { node: NodeId },
    /// Graph contains a ragged or sparse [`IndexSpace`] unsupported by static dense NPU execution.
    UnsupportedDynamicIndexSpace { node: NodeId, space: IndexSpace },
    /// Graph working set exceeds the target NPU's on-chip SRAM capacity.
    ExceedsSramBudget { required: u64, available: u64 },
    /// Graph contains a scalar type (such as `f64`) unsupported by Apple Neural Engine hardware.
    UnsupportedScalarTy { node: NodeId, ty: ScalarTy },
    /// Graph contains a spectral or stencil op (`Fft2d`, `Stencil2d`, `FusedMapStencil`)
    /// unsupported on static Apple Neural Engine MIL graphs.
    UnsupportedOp { node: NodeId, op: &'static str },
    /// Graph has no live nodes or no declared outputs.
    EmptyGraph,
    /// Graph failed structural, shape, or numeric-contract verification.
    UnverifiedGraph,
}

impl fmt::Display for NpuIneligibleReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ContainsDynamicWorklist { node } => write!(
                f,
                "NPU ineligible: node {node:?} is a dynamic Worklist unsupported on static ANE graphs"
            ),
            Self::UnsupportedDynamicIndexSpace { node, space } => write!(
                f,
                "NPU ineligible: node {node:?} uses dynamic index space {space:?}"
            ),
            Self::ExceedsSramBudget { required, available } => write!(
                f,
                "NPU ineligible: working set ({required} bytes) exceeds on-chip SRAM budget ({available} bytes)"
            ),
            Self::UnsupportedScalarTy { node, ty } => write!(
                f,
                "NPU ineligible: node {node:?} uses scalar type {ty:?} unsupported on ANE"
            ),
            Self::UnsupportedOp { node, op } => write!(
                f,
                "NPU ineligible: node {node:?} op `{op}` is unsupported on static ANE graphs"
            ),
            Self::EmptyGraph => f.write_str("NPU ineligible: graph has no live nodes or outputs"),
            Self::UnverifiedGraph => {
                f.write_str("NPU ineligible: graph failed CIR structural verification")
            }
        }
    }
}

impl core::error::Error for NpuIneligibleReason {}

/// Zero-sized proof token returned by [`check_npu_eligible`] witnessing that a [`ComputeGraph`]
/// is verified, static, dense, non-empty, and within the target NPU's on-chip SRAM budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpuProof {
    _private: (),
}

/// 4D `NCHW` (`[1, C, 1, S]`) 64-byte channel-row-aligned `IOSurface` geometry for zero-copy
/// unified-memory sharing between CPU, Metal GPU, and Apple Neural Engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct IoSurfaceSpec {
    pub slot: u16,
    pub n: u32,
    pub c: u32,
    pub h: u32,
    pub w: u32,
    pub row_stride_bytes: u32,
    pub total_bytes: u64,
}

impl IoSurfaceSpec {
    /// Returns a copy of this `IOSurface` spec bound to runtime buffer `slot`.
    #[inline]
    pub const fn with_slot(mut self, slot: u16) -> Self {
        self.slot = slot;
        self
    }
}

/// Typed error returned by [`emit_cir_mil`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AneEmitError {
    /// Graph is not eligible for static NPU/ANE execution.
    Ineligible(NpuIneligibleReason),
    /// Formatting into the caller-supplied [`Write`] sink failed.
    Fmt,
}

impl From<fmt::Error> for AneEmitError {
    #[inline]
    fn from(_: fmt::Error) -> Self {
        Self::Fmt
    }
}

impl fmt::Display for AneEmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Ineligible(reason) => write!(f, "ANE MIL emission refused: {reason}"),
            Self::Fmt => f.write_str("ANE MIL emission failed: output formatter error"),
        }
    }
}

impl core::error::Error for AneEmitError {}

/// Rounds `bytes` up to the next multiple of [`ANE_IOSURFACE_ROW_ALIGN`] (`64` bytes).
#[inline]
const fn align_up_64_u64(bytes: u64) -> u64 {
    const ALIGN: u64 = 64;
    let rem = bytes % ALIGN;
    if rem == 0 { bytes } else { bytes.saturating_add(ALIGN - rem) }
}

/// Maps a [`ScalarTy`] byte width to `u32`.
#[inline]
const fn scalar_elem_bytes(ty: ScalarTy) -> u32 {
    match ty {
        ScalarTy::Fp8 | ScalarTy::Bool => 1,
        ScalarTy::F16 | ScalarTy::Bf16 => 2,
        ScalarTy::F32 | ScalarTy::I32 | ScalarTy::U32 => 4,
        ScalarTy::F64 => 8,
    }
}

/// Computes the exact 64-byte channel-row-aligned 4D `NCHW` (`[1, C, 1, S]`) `IOSurface` layout
/// for `shape` and element width `elem_bytes`.
///
/// Mapping by tensor rank:
/// - Rank 0 (scalar): `[1, 1, 1, 1]`
/// - Rank 1 (`[S]`): `[1, 1, 1, S]`
/// - Rank 2 (`[S, C]`, e.g. `[seq_len, head_dim]` or `[M, K]`): `[1, C, 1, S]`
/// - Rank 3 (`[H, C, S]`): `[1, C, H, S]`
/// - Rank 4 (`[N, C, H, W]`): `[N, C, H, W]`
///
/// Each channel row of `W` elements is padded up to a multiple of 64 bytes (`row_stride_bytes`),
/// and `total_bytes = N * C * H * row_stride_bytes`.
pub fn iosurface_nchw64_for(shape: Shape, elem_bytes: u32) -> IoSurfaceSpec {
    let (n, c, h, w) = match shape.rank {
        0 => (1, 1, 1, 1),
        1 => (1, 1, 1, shape.dims[0].max(1)),
        2 => (1, shape.dims[1].max(1), 1, shape.dims[0].max(1)),
        3 => (1, shape.dims[1].max(1), shape.dims[0].max(1), shape.dims[2].max(1)),
        _ => (
            shape.dims[0].max(1),
            shape.dims[1].max(1),
            shape.dims[2].max(1),
            shape.dims[3].max(1),
        ),
    };
    let elem = elem_bytes.max(1);
    let raw_row = u64::from(w).saturating_mul(u64::from(elem));
    let aligned_row = align_up_64_u64(raw_row);
    let row_stride_bytes = u32::try_from(aligned_row).unwrap_or(u32::MAX);
    let total_bytes = u64::from(n)
        .saturating_mul(u64::from(c))
        .saturating_mul(u64::from(h))
        .saturating_mul(aligned_row);

    IoSurfaceSpec { slot: 0, n, c, h, w, row_stride_bytes, total_bytes }
}

/// Verifies that `graph` is eligible for static Apple Neural Engine / NPU execution within
/// `sram_bytes` of on-chip SRAM, returning a zero-sized [`NpuProof`] token on success.
///
/// Refuses:
/// - Empty graphs ([`NpuIneligibleReason::EmptyGraph`])
/// - Unverified / malformed graphs ([`NpuIneligibleReason::UnverifiedGraph`])
/// - Dynamic [`ComputeOp::Worklist`] nodes ([`NpuIneligibleReason::ContainsDynamicWorklist`])
/// - Ragged/sparse [`IndexSpace`] nodes ([`NpuIneligibleReason::UnsupportedDynamicIndexSpace`])
/// - `ScalarTy::F64` nodes ([`NpuIneligibleReason::UnsupportedScalarTy`]) — ANE executes IEEE `fp16`
/// - Graphs whose 64-byte-aligned `IOSurface` live working set exceeds `sram_bytes`
///   ([`NpuIneligibleReason::ExceedsSramBudget`]).
pub fn check_npu_eligible(
    graph: &ComputeGraph<'_>,
    sram_bytes: u64,
) -> Result<NpuProof, NpuIneligibleReason> {
    if graph.outputs().is_empty() || graph.live_node_count() == 0 {
        return Err(NpuIneligibleReason::EmptyGraph);
    }
    if graph.verify().is_err() {
        return Err(NpuIneligibleReason::UnverifiedGraph);
    }

    let mut required_sram: u64 = 0;
    for (idx, node) in graph.nodes().iter().enumerate() {
        let id = NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        if graph.is_dead(id) {
            continue;
        }
        if node.ty == ScalarTy::F64 {
            return Err(NpuIneligibleReason::UnsupportedScalarTy { node: id, ty: node.ty });
        }
        match node.op {
            ComputeOp::Worklist { .. } => {
                return Err(NpuIneligibleReason::ContainsDynamicWorklist { node: id });
            }
            ComputeOp::Map {
                space: space @ (IndexSpace::Ragged { .. } | IndexSpace::Sparse { .. }),
                ..
            } => {
                return Err(NpuIneligibleReason::UnsupportedDynamicIndexSpace { node: id, space });
            }
            ComputeOp::Fft2d { .. } => {
                return Err(NpuIneligibleReason::UnsupportedOp { node: id, op: "Fft2d" });
            }
            ComputeOp::Stencil2d { .. } => {
                return Err(NpuIneligibleReason::UnsupportedOp { node: id, op: "Stencil2d" });
            }
            ComputeOp::FusedMapStencil { .. } => {
                return Err(NpuIneligibleReason::UnsupportedOp { node: id, op: "FusedMapStencil" });
            }
            ComputeOp::Input { .. }
            | ComputeOp::Map { space: IndexSpace::Dense { .. }, .. }
            | ComputeOp::MatMul { .. }
            | ComputeOp::Softmax { .. }
            | ComputeOp::Reduce { .. }
            | ComputeOp::FusedFlashAttention { .. }
            | ComputeOp::FusedMapReduce { .. } => {}
        }

        let spec = iosurface_nchw64_for(node.shape, scalar_elem_bytes(node.ty));
        required_sram = required_sram.saturating_add(spec.total_bytes);
    }

    if required_sram > sram_bytes {
        return Err(NpuIneligibleReason::ExceedsSramBudget {
            required: required_sram,
            available: sram_bytes,
        });
    }

    Ok(NpuProof { _private: () })
}

// ============================================================================
// CoreML MIL 1.3 Emitter (Live-Executable Apple Neural Engine <ios18>)
// ============================================================================

/// Zero-alloc SSA variable name formatter (`in<slot>` for inputs, `v<id>` for computed nodes).
struct MilVar<'g, 'a> {
    graph: &'g ComputeGraph<'a>,
    id: NodeId,
}

impl fmt::Display for MilVar<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(node) = self.graph.node(self.id)
            && let ComputeOp::Input { slot, .. } = node.op
        {
            return write!(f, "in{slot}");
        }
        write!(f, "v{}", self.id.0)
    }
}

/// Formats an `f32` as a strict MIL 1.3 `fp16`-compatible decimal float literal.
struct MilF32(f32);

impl fmt::Display for MilF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_nan() {
            f.write_str("0.0")
        } else if self.0 == f32::INFINITY {
            f.write_str("65504.0")
        } else if self.0 == f32::NEG_INFINITY {
            f.write_str("-65504.0")
        } else {
            let clamped = if self.0 > 65504.0 {
                65504.0
            } else if self.0 < -65504.0 {
                -65504.0
            } else {
                self.0
            };
            write!(f, "{clamped:.8}")
        }
    }
}

/// Pure `#![no_std]` inverse square root `1.0 / sqrt(n)` accurate to <= 1 ULP for all `u32 > 0`.
#[inline]
fn inv_sqrt_u32(n: u32) -> f32 {
    if n == 0 {
        return 0.0;
    }
    let x = n as f32;
    let mut y = f32::from_bits(0x5f37_59df_u32.wrapping_sub(x.to_bits() >> 1));
    let half_x = 0.5 * x;
    let mut i = 0u8;
    while i < 4 {
        y = y * (1.5 - half_x * y * y);
        i += 1;
    }
    y
}

/// Maps a CIR [`ScalarTy`] to its Apple Neural Engine MIL 1.3 tensor element type.
///
/// Apple Neural Engine hardware (`h17g` / M-series) executes IEEE `fp16` natively on `IOSurface`
/// buffers for `matmul` and `scaled_dot_product_attention`, so `F16`, `Bf16`, `Fp8`, and `F32`
/// lower to `fp16` in MIL (`F64` is rejected up front by [`check_npu_eligible`]).
#[inline]
const fn mil_scalar_ty(ty: ScalarTy) -> &'static str {
    match ty {
        ScalarTy::F16 | ScalarTy::Bf16 | ScalarTy::Fp8 | ScalarTy::F32 | ScalarTy::F64 => "fp16",
        ScalarTy::I32 | ScalarTy::U32 => "int32",
        ScalarTy::Bool => "bool",
    }
}

#[inline]
const fn mil_reduce_op(op: MonoidOp) -> &'static str {
    match op {
        MonoidOp::Add => "reduce_sum",
        MonoidOp::Mul => "reduce_prod",
        MonoidOp::Min => "reduce_min",
        MonoidOp::Max => "reduce_max",
    }
}

/// Maps a CIR [`Shape`] to row-major contiguous 4D MIL tensor dimensions:
/// - Rank 0 (scalar): `[1, 1, 1, 1]`
/// - Rank 1 (`[len]`): `[1, 1, 1, len]`
/// - Rank 2 (`[rows, cols]`): `[1, 1, rows, cols]` (directly row-major contiguous in `IOSurface`)
/// - Rank 3 (`[d0, d1, d2]`): `[1, d0, d1, d2]`
/// - Rank 4 (`[d0, d1, d2, d3]`): `[d0, d1, d2, d3]`
#[inline]
const fn nz_u32(v: u32) -> u32 {
    if v == 0 { 1 } else { v }
}

#[inline]
const fn mil_shape_4d(shape: Shape) -> [u32; 4] {
    match shape.rank {
        0 => [1, 1, 1, 1],
        1 => [1, 1, 1, nz_u32(shape.dims[0])],
        2 => [1, 1, nz_u32(shape.dims[0]), nz_u32(shape.dims[1])],
        3 => [1, nz_u32(shape.dims[0]), nz_u32(shape.dims[1]), nz_u32(shape.dims[2])],
        _ => [
            nz_u32(shape.dims[0]),
            nz_u32(shape.dims[1]),
            nz_u32(shape.dims[2]),
            nz_u32(shape.dims[3]),
        ],
    }
}

/// Maps a logical CIR axis into the corresponding 4D MIL axis for [`mil_shape_4d`].
#[inline]
const fn mil_axis_4d(in_shape: Shape, axis: u8) -> i32 {
    match in_shape.rank {
        0 | 1 => -1,
        2 => {
            if axis == 0 {
                2
            } else {
                -1
            }
        }
        3 => match axis {
            0 => 1,
            1 => 2,
            _ => -1,
        },
        _ => match axis {
            0 => 0,
            1 => 1,
            2 => 2,
            _ => -1,
        },
    }
}

/// Emits a zero-allocation, live-executable Apple CoreML MIL 1.3 (`<ios18>`) program for `graph`
/// into `out`.
///
/// The emitted MIL starts directly with `program(1.3)` (no comments), binds all op attributes as
/// `const()` SSA values, and uses row-major contiguous 4D `[1, 1, rows, cols]` `fp16` tensors so
/// Apple's live ANE compiler (`_ANEInMemoryModelDescriptor::modelWithMILText:weights:optionsPlist:`)
/// compiles and loads it with zero post-processing.
///
/// Calls [`check_npu_eligible`] first and refuses any dynamic [`ComputeOp::Worklist`],
/// ragged/sparse [`IndexSpace`], `f64` tensor, unverified graph, or SRAM-exceeding graph with a
/// typed [`AneEmitError::Ineligible`] error (never falling back silently).
pub fn emit_cir_mil<W: Write>(
    graph: &ComputeGraph<'_>,
    name: &str,
    sram_bytes: u64,
    out: &mut W,
) -> Result<NpuProof, AneEmitError> {
    let _ = name;
    let proof = check_npu_eligible(graph, sram_bytes).map_err(AneEmitError::Ineligible)?;

    writeln!(out, "program(1.3)")?;
    writeln!(
        out,
        "[buildInfo = dict<string, string>({{{{\"coremlc-component-MIL\", \"3510.10.1\"}}, {{\"coremlc-version\", \"3505.4.1\"}}, {{\"coremltools-component-milinternal\", \"\"}}, {{\"coremltools-version\", \"9.0\"}}}})]"
    )?;
    writeln!(out, "{{")?;

    // Function signature: `func main<ios18>(tensor<fp16, [d0, d1, d2, d3]> in0, ...) {`
    write!(out, "    func main<ios18>(")?;
    let mut first_param = true;
    for (idx, node) in graph.nodes().iter().enumerate() {
        let id = NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        if graph.is_dead(id) {
            continue;
        }
        if let ComputeOp::Input { slot, shape, ty } = node.op {
            if !first_param {
                write!(out, ", ")?;
            }
            first_param = false;
            let [d0, d1, d2, d3] = mil_shape_4d(shape);
            write!(
                out,
                "tensor<{}, [{d0}, {d1}, {d2}, {d3}]> in{slot}",
                mil_scalar_ty(ty),
            )?;
        }
    }
    writeln!(out, ") {{")?;

    // Emit every live compute node in topological order.
    for (idx, node) in graph.nodes().iter().enumerate() {
        let id = NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        if graph.is_dead(id) {
            continue;
        }
        emit_mil_node(graph, id, node, out)?;
    }

    // Function return tuple.
    write!(out, "    }} -> (")?;
    for (i, &out_id) in graph.outputs().iter().enumerate() {
        if i > 0 {
            write!(out, ", ")?;
        }
        let var = MilVar { graph, id: out_id };
        write!(out, "{var}")?;
    }
    writeln!(out, ");")?;
    writeln!(out, "}}")?;

    Ok(proof)
}

fn emit_mil_node<W: Write>(
    graph: &ComputeGraph<'_>,
    id: NodeId,
    node: &ComputeNode,
    out: &mut W,
) -> Result<(), AneEmitError> {
    let ty = mil_scalar_ty(node.ty);
    let out_dims = mil_shape_4d(node.shape);
    let v = id.0;

    match node.op {
        ComputeOp::Input { .. } => Ok(()),

        ComputeOp::MatMul { lhs, rhs, m, n, k: _, transpose_rhs } => {
            let lhs_v = MilVar { graph, id: lhs };
            let rhs_v = MilVar { graph, id: rhs };
            let ty_val = if transpose_rhs { "true" } else { "false" };
            writeln!(
                out,
                "        bool v{v}_tx = const()[name=string(\"v{v}_tx\"), val=bool(false)];"
            )?;
            writeln!(
                out,
                "        bool v{v}_ty = const()[name=string(\"v{v}_ty\"), val=bool({ty_val})];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [1, 1, {m}, {n}]> v{v} = matmul(transpose_x=v{v}_tx, transpose_y=v{v}_ty, x={lhs_v}, y={rhs_v})[name=string(\"v{v}\")];"
            )?;
            Ok(())
        }

        ComputeOp::FusedFlashAttention {
            q,
            k,
            v: v_node,
            seq_len,
            head_dim,
            causal,
            tile_k: _,
            scale_bits,
        } => {
            let q_v = MilVar { graph, id: q };
            let k_v = MilVar { graph, id: k };
            let v_v = MilVar { graph, id: v_node };
            let scale_f32 = f32::from_bits(scale_bits);
            let default_scale = inv_sqrt_u32(head_dim);
            let scale_diff = if scale_f32 > default_scale {
                scale_f32 - default_scale
            } else {
                default_scale - scale_f32
            };
            let is_default_scale = scale_diff <= 1e-4_f32;

            if !causal && is_default_scale {
                writeln!(
                    out,
                    "        tensor<{ty}, [1, 1, {seq_len}, {head_dim}]> v{v} = scaled_dot_product_attention(query={q_v}, key={k_v}, value={v_v})[name=string(\"v{v}\")];"
                )?;
                return Ok(());
            }

            let scale = MilF32(scale_f32);
            writeln!(
                out,
                "        bool v{v}_qk_tx = const()[name=string(\"v{v}_qk_tx\"), val=bool(false)];"
            )?;
            writeln!(
                out,
                "        bool v{v}_qk_ty = const()[name=string(\"v{v}_qk_ty\"), val=bool(true)];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [1, 1, {seq_len}, {seq_len}]> v{v}_qk = matmul(transpose_x=v{v}_qk_tx, transpose_y=v{v}_qk_ty, x={q_v}, y={k_v})[name=string(\"v{v}_qk\")];"
            )?;
            writeln!(
                out,
                "        {ty} v{v}_scale = const()[name=string(\"v{v}_scale\"), val={ty}({scale})];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [1, 1, {seq_len}, {seq_len}]> v{v}_scaled = mul(x=v{v}_qk, y=v{v}_scale)[name=string(\"v{v}_scaled\")];"
            )?;

            let logits_suffix = if causal {
                let scaled_var = SuffixedVar(v, "_scaled");
                emit_mil_causal_mask_add(
                    ty,
                    [1, 1, seq_len, seq_len],
                    v,
                    &scaled_var,
                    "_logits",
                    out,
                )?;
                "_logits"
            } else {
                "_scaled"
            };

            writeln!(
                out,
                "        int32 v{v}_smax = const()[name=string(\"v{v}_smax\"), val=int32(-1)];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [1, 1, {seq_len}, {seq_len}]> v{v}_probs = softmax(axis=v{v}_smax, x=v{v}{logits_suffix})[name=string(\"v{v}_probs\")];"
            )?;
            writeln!(
                out,
                "        bool v{v}_pv_tx = const()[name=string(\"v{v}_pv_tx\"), val=bool(false)];"
            )?;
            writeln!(
                out,
                "        bool v{v}_pv_ty = const()[name=string(\"v{v}_pv_ty\"), val=bool(false)];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [1, 1, {seq_len}, {head_dim}]> v{v} = matmul(transpose_x=v{v}_pv_tx, transpose_y=v{v}_pv_ty, x=v{v}_probs, y={v_v})[name=string(\"v{v}\")];"
            )?;
            Ok(())
        }

        ComputeOp::Softmax { input, axis, .. } => {
            let in_v = MilVar { graph, id: input };
            let in_shape = graph.node(input).map_or(node.shape, |n| n.shape);
            let mil_axis = mil_axis_4d(in_shape, axis);
            let [d0, d1, d2, d3] = out_dims;
            writeln!(
                out,
                "        int32 v{v}_ax = const()[name=string(\"v{v}_ax\"), val=int32({mil_axis})];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v} = softmax(axis=v{v}_ax, x={in_v})[name=string(\"v{v}\")];"
            )?;
            Ok(())
        }

        ComputeOp::Reduce { input, op, axis } => {
            let in_v = MilVar { graph, id: input };
            let in_shape = graph.node(input).map_or(node.shape, |n| n.shape);
            emit_mil_reduce(ty, in_shape, out_dims, axis, op, &in_v, v, out)
        }

        ComputeOp::Map { inputs, arity, kind, .. } => {
            let lhs_v = MilVar { graph, id: inputs[0] };
            let rhs_v = if arity >= 2 {
                MilVar { graph, id: inputs[1] }
            } else {
                MilVar { graph, id: inputs[0] }
            };
            emit_mil_elem_op(kind, ty, out_dims, &lhs_v, &rhs_v, v, "", out)
        }

        ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
            let in_v = MilVar { graph, id: input };
            let in_shape = graph.node(input).map_or(node.shape, |n| n.shape);
            let in_dims = mil_shape_4d(in_shape);
            emit_mil_elem_op(map_op, ty, in_dims, &in_v, &in_v, v, "_mapped", out)?;
            let mapped_name = SuffixedVar(v, "_mapped");
            emit_mil_reduce(ty, in_shape, out_dims, axis, reduce_op, &mapped_name, v, out)
        }

        ComputeOp::Worklist { .. } => {
            Err(AneEmitError::Ineligible(NpuIneligibleReason::ContainsDynamicWorklist { node: id }))
        }
        ComputeOp::Fft2d { .. } => {
            Err(AneEmitError::Ineligible(NpuIneligibleReason::UnsupportedOp {
                node: id,
                op: "Fft2d",
            }))
        }
        ComputeOp::Stencil2d { .. } => {
            Err(AneEmitError::Ineligible(NpuIneligibleReason::UnsupportedOp {
                node: id,
                op: "Stencil2d",
            }))
        }
        ComputeOp::FusedMapStencil { .. } => {
            Err(AneEmitError::Ineligible(NpuIneligibleReason::UnsupportedOp {
                node: id,
                op: "FusedMapStencil",
            }))
        }
    }
}

struct SuffixedVar(u32, &'static str);

impl fmt::Display for SuffixedVar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "v{}{}", self.0, self.1)
    }
}

fn emit_mil_reduce<W: Write, X: fmt::Display>(
    ty: &'static str,
    in_shape: Shape,
    out_dims: [u32; 4],
    axis: u8,
    op: MonoidOp,
    x_var: &X,
    v: u32,
    out: &mut W,
) -> Result<(), AneEmitError> {
    let in_dims = mil_shape_4d(in_shape);
    let mil_axis = mil_axis_4d(in_shape, axis);
    let dim_idx = if mil_axis < 0 { 3usize } else { mil_axis as usize };
    let mut red_dims = in_dims;
    red_dims[dim_idx] = 1;
    let reduce_fn = mil_reduce_op(op);

    writeln!(
        out,
        "        tensor<int32, [1]> v{v}_ax = const()[name=string(\"v{v}_ax\"), val=tensor<int32, [1]>([{mil_axis}])];"
    )?;
    writeln!(
        out,
        "        bool v{v}_kd = const()[name=string(\"v{v}_kd\"), val=bool(true)];"
    )?;
    let [r0, r1, r2, r3] = red_dims;
    if red_dims == out_dims {
        writeln!(
            out,
            "        tensor<{ty}, [{r0}, {r1}, {r2}, {r3}]> v{v} = {reduce_fn}(axes=v{v}_ax, keep_dims=v{v}_kd, x={x_var})[name=string(\"v{v}\")];"
        )?;
    } else {
        let [o0, o1, o2, o3] = out_dims;
        writeln!(
            out,
            "        tensor<{ty}, [{r0}, {r1}, {r2}, {r3}]> v{v}_red = {reduce_fn}(axes=v{v}_ax, keep_dims=v{v}_kd, x={x_var})[name=string(\"v{v}_red\")];"
        )?;
        writeln!(
            out,
            "        tensor<int32, [4]> v{v}_sh = const()[name=string(\"v{v}_sh\"), val=tensor<int32, [4]>([{o0}, {o1}, {o2}, {o3}])];"
        )?;
        writeln!(
            out,
            "        tensor<{ty}, [{o0}, {o1}, {o2}, {o3}]> v{v} = reshape(shape=v{v}_sh, x=v{v}_red)[name=string(\"v{v}\")];"
        )?;
    }
    Ok(())
}

/// Emits a strictly upper-triangular (`col > row => -10000.0`, `col <= row => 0.0`) additive
/// causal mask in MIL 1.3 using `const()`-bound `fill`, `band_part`, `sub`, and `add`.
fn emit_mil_causal_mask_add<W: Write, X: fmt::Display>(
    ty: &'static str,
    dims: [u32; 4],
    v: u32,
    src_var: &X,
    dst_suffix: &'static str,
    out: &mut W,
) -> Result<(), AneEmitError> {
    let [d0, d1, d2, d3] = dims;
    writeln!(
        out,
        "        tensor<int32, [4]> v{v}{dst_suffix}_msh = const()[name=string(\"v{v}{dst_suffix}_msh\"), val=tensor<int32, [4]>([{d0}, {d1}, {d2}, {d3}])];"
    )?;
    writeln!(
        out,
        "        {ty} v{v}{dst_suffix}_mval = const()[name=string(\"v{v}{dst_suffix}_mval\"), val={ty}(-10000.0)];"
    )?;
    writeln!(
        out,
        "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{dst_suffix}_mfill = fill(shape=v{v}{dst_suffix}_msh, value=v{v}{dst_suffix}_mval)[name=string(\"v{v}{dst_suffix}_mfill\")];"
    )?;
    writeln!(
        out,
        "        int32 v{v}{dst_suffix}_mlo = const()[name=string(\"v{v}{dst_suffix}_mlo\"), val=int32(-1)];"
    )?;
    writeln!(
        out,
        "        int32 v{v}{dst_suffix}_mhi = const()[name=string(\"v{v}{dst_suffix}_mhi\"), val=int32(0)];"
    )?;
    writeln!(
        out,
        "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{dst_suffix}_mtril = band_part(lower=v{v}{dst_suffix}_mlo, upper=v{v}{dst_suffix}_mhi, x=v{v}{dst_suffix}_mfill)[name=string(\"v{v}{dst_suffix}_mtril\")];"
    )?;
    writeln!(
        out,
        "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{dst_suffix}_mask = sub(x=v{v}{dst_suffix}_mfill, y=v{v}{dst_suffix}_mtril)[name=string(\"v{v}{dst_suffix}_mask\")];"
    )?;
    writeln!(
        out,
        "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{dst_suffix} = add(x={src_var}, y=v{v}{dst_suffix}_mask)[name=string(\"v{v}{dst_suffix}\")];"
    )?;
    Ok(())
}

fn emit_mil_elem_op<W: Write>(
    kind: ElemOp,
    ty: &'static str,
    dims: [u32; 4],
    lhs_v: &MilVar<'_, '_>,
    rhs_v: &MilVar<'_, '_>,
    v: u32,
    suffix: &'static str,
    out: &mut W,
) -> Result<(), AneEmitError> {
    let [d0, d1, d2, d3] = dims;
    match kind {
        ElemOp::Add => {
            writeln!(
                out,
                "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{suffix} = add(x={lhs_v}, y={rhs_v})[name=string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::Sub => {
            writeln!(
                out,
                "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{suffix} = sub(x={lhs_v}, y={rhs_v})[name=string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::Mul => {
            writeln!(
                out,
                "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{suffix} = mul(x={lhs_v}, y={rhs_v})[name=string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::Scale(bits) => {
            let factor = MilF32(f32::from_bits(bits));
            writeln!(
                out,
                "        {ty} v{v}{suffix}_s = const()[name=string(\"v{v}{suffix}_s\"), val={ty}({factor})];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{suffix} = mul(x={lhs_v}, y=v{v}{suffix}_s)[name=string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::Exp => {
            writeln!(
                out,
                "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{suffix} = exp(x={lhs_v})[name=string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::NegInfMask => {
            emit_mil_causal_mask_add(ty, dims, v, lhs_v, suffix, out)?;
        }
        ElemOp::Cast => {
            writeln!(
                out,
                "        string v{v}{suffix}_dt = const()[name=string(\"v{v}{suffix}_dt\"), val=string(\"{ty}\")];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{suffix} = cast(dtype=v{v}{suffix}_dt, x={lhs_v})[name=string(\"v{v}{suffix}\")];"
            )?;
        }
    }
    Ok(())
}
