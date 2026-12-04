//! Zero-allocation `#![no_std]` Apple Neural Engine (ANE / NPU) backend for [`ComputeGraph`]:
//! - Static eligibility verification ([`check_npu_eligible`]) returning a zero-sized [`NpuProof`]
//!   token (`verify-once`, Rule 74) and refusing dynamic worklists, ragged/sparse index spaces,
//!   or SRAM-budget overflows with typed [`NpuIneligibleReason`] errors (no silent fallback).
//! - 64-byte row-aligned 4D `NCHW` (`[1, C, 1, S]`) `IOSurface` layout synthesis
//!   ([`IoSurfaceSpec`], [`iosurface_nchw64_for`]) for zero-copy CPU/GPU/ANE unified memory.
//! - Apple CoreML MIL 1.3 emitter ([`emit_cir_mil`]) targeting `<ios18>`:
//!   - Lowers [`ComputeOp::MatMul`] to ANE's systolic-array 1×1 `conv` (`strides = [1, 1]`,
//!     `pad_type = "valid"`).
//!   - Lowers [`ComputeOp::FusedFlashAttention`] to MIL's fused `scaled_dot_product_attention`.
//!   - Lowers `Softmax`, `Reduce`, `Map`, and `FusedMapReduce` directly to MIL primitives.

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
// CoreML MIL 1.3 Emitter (Apple Neural Engine, <ios18>, NCHW [1, C, 1, S])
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

/// Formats an `f32` as a valid MIL float literal.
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
            write!(f, "{:.8e}", self.0)
        }
    }
}

#[inline]
const fn mil_scalar_ty(ty: ScalarTy) -> &'static str {
    match ty {
        ScalarTy::F16 | ScalarTy::Bf16 | ScalarTy::Fp8 => "fp16",
        ScalarTy::F32 | ScalarTy::F64 => "fp32",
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

/// Maps a logical CIR reduction axis into the corresponding 4D `NCHW` (`[1, C, 1, S]`) axis.
#[inline]
const fn nchw_axis(in_shape: Shape, axis: u8) -> i32 {
    match in_shape.rank {
        0 | 1 => -1,
        2 => {
            // Shape [rows=S, cols=C] -> NCHW [1, C, 1, S].
            if axis == 0 { -1 } else { 1 }
        }
        3 => {
            // Shape [H, C, S] -> NCHW [1, C, H, S].
            match axis {
                0 => 2,
                1 => 1,
                _ => -1,
            }
        }
        _ => match axis {
            0 => 0,
            1 => 1,
            2 => 2,
            _ => -1,
        },
    }
}

/// Emits a zero-allocation Apple CoreML MIL 1.3 (`<ios18>`) program for `graph` into `out`.
///
/// Calls [`check_npu_eligible`] first and refuses any dynamic [`ComputeOp::Worklist`],
/// ragged/sparse [`IndexSpace`], unverified graph, or SRAM-exceeding graph with a typed
/// [`AneEmitError::Ineligible`] error (never falling back silently).
pub fn emit_cir_mil<W: Write>(
    graph: &ComputeGraph<'_>,
    name: &str,
    sram_bytes: u64,
    out: &mut W,
) -> Result<NpuProof, AneEmitError> {
    let proof = check_npu_eligible(graph, sram_bytes).map_err(AneEmitError::Ineligible)?;

    writeln!(out, "// Generated by blaze-cir (Apple ANE / CoreML MIL 1.3, kernel: {name})")?;
    writeln!(
        out,
        "// IOSurface 4D NCHW [1, C, 1, S] unified-memory layout (row_align = {}B):",
        ANE_IOSURFACE_ROW_ALIGN
    )?;

    // Emit 64-byte aligned IOSurface geometry comments for every live input tensor.
    for (idx, node) in graph.nodes().iter().enumerate() {
        let id = NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        if graph.is_dead(id) {
            continue;
        }
        if let ComputeOp::Input { slot, shape, ty } = node.op {
            let spec = iosurface_nchw64_for(shape, scalar_elem_bytes(ty)).with_slot(slot);
            writeln!(
                out,
                "//   IOSurface input  slot={} (in{}): NCHW=[{}, {}, {}, {}] dtype={} row_stride={}B total={}B align={}",
                spec.slot,
                slot,
                spec.n,
                spec.c,
                spec.h,
                spec.w,
                mil_scalar_ty(ty),
                spec.row_stride_bytes,
                spec.total_bytes,
                ANE_IOSURFACE_ROW_ALIGN,
            )?;
        }
    }

    // Emit 64-byte aligned IOSurface geometry comments for every output tensor.
    for (out_idx, &out_id) in graph.outputs().iter().enumerate() {
        if let Some(node) = graph.node(out_id) {
            let slot = u16::try_from(out_idx).unwrap_or(u16::MAX);
            let spec = iosurface_nchw64_for(node.shape, scalar_elem_bytes(node.ty)).with_slot(slot);
            writeln!(
                out,
                "//   IOSurface output slot={} (out{}): NCHW=[{}, {}, {}, {}] dtype={} row_stride={}B total={}B align={}",
                spec.slot,
                out_idx,
                spec.n,
                spec.c,
                spec.h,
                spec.w,
                mil_scalar_ty(node.ty),
                spec.row_stride_bytes,
                spec.total_bytes,
                ANE_IOSURFACE_ROW_ALIGN,
            )?;
        }
    }

    writeln!(
        out,
        "program(1.3) [buildInfo = dict<string, string>({{{{\"coremlc-component-MIL\", \"blaze-cir\"}}}})] {{"
    )?;

    // Function signature: `func main<ios18>(tensor<ty, [n, c, h, w]> in0, ...) {`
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
            let spec = iosurface_nchw64_for(shape, scalar_elem_bytes(ty)).with_slot(slot);
            write!(
                out,
                "tensor<{}, [{}, {}, {}, {}]> in{}",
                mil_scalar_ty(ty),
                spec.n,
                spec.c,
                spec.h,
                spec.w,
                slot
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
    let out_spec = iosurface_nchw64_for(node.shape, scalar_elem_bytes(node.ty));
    let v = id.0;

    match node.op {
        ComputeOp::Input { .. } => Ok(()),

        ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
            let lhs_v = MilVar { graph, id: lhs };
            let rhs_v = MilVar { graph, id: rhs };
            writeln!(
                out,
                "        // ANE 1x1 conv MatMul: [{m}, {k}] x [{k}, {n}] (transpose_rhs={transpose_rhs})"
            )?;
            // `lhs` has IOSurface NCHW shape [1, k, 1, m] (C_in=k, S=m).
            // Permute `rhs` into ANE 1x1 conv weight [C_out=n, C_in=k, 1, 1].
            let perm = if transpose_rhs { "[3, 1, 2, 0]" } else { "[1, 3, 2, 0]" };
            writeln!(
                out,
                "        tensor<{ty}, [{n}, {k}, 1, 1]> v{v}_w = transpose(x = {rhs_v}, perm = {perm})[name = string(\"v{v}_w\")];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [1, {n}, 1, {m}]> v{v} = conv(x = {lhs_v}, weight = v{v}_w, strides = [1, 1], pad_type = \"valid\", pad = [0, 0, 0, 0], dilations = [1, 1], groups = 1)[name = string(\"v{v}_conv1x1\")];"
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
            tile_k,
            scale_bits,
        } => {
            let q_v = MilVar { graph, id: q };
            let k_v = MilVar { graph, id: k };
            let v_v = MilVar { graph, id: v_node };
            let scale = MilF32(f32::from_bits(scale_bits));
            writeln!(
                out,
                "        // Fused FlashAttention (seq_len={seq_len}, head_dim={head_dim}, causal={causal}, tile_k={tile_k}, scale={scale})"
            )?;
            // Transpose NCHW [1, head_dim, 1, seq_len] -> SDPA [1, 1, seq_len, head_dim].
            writeln!(
                out,
                "        tensor<{ty}, [1, 1, {seq_len}, {head_dim}]> v{v}_q = transpose(x = {q_v}, perm = [0, 2, 3, 1])[name = string(\"v{v}_q\")];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [1, 1, {seq_len}, {head_dim}]> v{v}_k = transpose(x = {k_v}, perm = [0, 2, 3, 1])[name = string(\"v{v}_k\")];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [1, 1, {seq_len}, {head_dim}]> v{v}_v = transpose(x = {v_v}, perm = [0, 2, 3, 1])[name = string(\"v{v}_v\")];"
            )?;
            if causal {
                writeln!(
                    out,
                    "        tensor<{ty}, [1, 1, {seq_len}, {seq_len}]> v{v}_mask = fill(shape = [1, 1, {seq_len}, {seq_len}], value = -65504.0)[name = string(\"v{v}_causal_mask\")];"
                )?;
                writeln!(
                    out,
                    "        tensor<{ty}, [1, 1, {seq_len}, {seq_len}]> v{v}_mask_triu = band_part(x = v{v}_mask, lower = 0, upper = -1)[name = string(\"v{v}_mask_triu\")];"
                )?;
                writeln!(
                    out,
                    "        tensor<{ty}, [1, 1, {seq_len}, {head_dim}]> v{v}_sdpa = scaled_dot_product_attention(query = v{v}_q, key = v{v}_k, value = v{v}_v, attn_mask = v{v}_mask_triu)[name = string(\"v{v}_sdpa\")];"
                )?;
            } else {
                writeln!(
                    out,
                    "        tensor<{ty}, [1, 1, {seq_len}, {seq_len}]> v{v}_mask = fill(shape = [1, 1, {seq_len}, {seq_len}], value = 0.0)[name = string(\"v{v}_mask\")];"
                )?;
                writeln!(
                    out,
                    "        tensor<{ty}, [1, 1, {seq_len}, {head_dim}]> v{v}_sdpa = scaled_dot_product_attention(query = v{v}_q, key = v{v}_k, value = v{v}_v, attn_mask = v{v}_mask)[name = string(\"v{v}_sdpa\")];"
                )?;
            }
            // Transpose SDPA output [1, 1, seq_len, head_dim] back to ANE NCHW [1, head_dim, 1, seq_len].
            writeln!(
                out,
                "        tensor<{ty}, [1, {head_dim}, 1, {seq_len}]> v{v} = transpose(x = v{v}_sdpa, perm = [0, 3, 1, 2])[name = string(\"v{v}_nchw\")];"
            )?;
            Ok(())
        }

        ComputeOp::Softmax { input, axis, rows, cols } => {
            let in_v = MilVar { graph, id: input };
            let in_shape = graph.node(input).map_or(node.shape, |n| n.shape);
            if in_shape.rank == 2 && axis == 1 {
                // Transpose [1, cols, 1, rows] -> [1, 1, rows, cols] so `axis = -1` reduces `cols`.
                writeln!(
                    out,
                    "        tensor<{ty}, [1, 1, {rows}, {cols}]> v{v}_pre = transpose(x = {in_v}, perm = [0, 2, 3, 1])[name = string(\"v{v}_pre\")];"
                )?;
                writeln!(
                    out,
                    "        tensor<{ty}, [1, 1, {rows}, {cols}]> v{v}_sm = softmax(x = v{v}_pre, axis = -1)[name = string(\"v{v}_sm\")];"
                )?;
                writeln!(
                    out,
                    "        tensor<{ty}, [1, {cols}, 1, {rows}]> v{v} = transpose(x = v{v}_sm, perm = [0, 3, 1, 2])[name = string(\"v{v}\")];"
                )?;
            } else {
                let mil_axis = nchw_axis(in_shape, axis);
                writeln!(
                    out,
                    "        tensor<{ty}, [{}, {}, {}, {}]> v{v} = softmax(x = {in_v}, axis = {mil_axis})[name = string(\"v{v}\")];",
                    out_spec.n, out_spec.c, out_spec.h, out_spec.w
                )?;
            }
            Ok(())
        }

        ComputeOp::Reduce { input, op, axis } => {
            let in_v = MilVar { graph, id: input };
            let in_shape = graph.node(input).map_or(node.shape, |n| n.shape);
            let mil_axis = nchw_axis(in_shape, axis);
            let reduce_fn = mil_reduce_op(op);
            writeln!(
                out,
                "        tensor<{ty}, [{}, {}, {}, {}]> v{v} = {reduce_fn}(x = {in_v}, axes = [{mil_axis}], keep_dims = true)[name = string(\"v{v}\")];",
                out_spec.n, out_spec.c, out_spec.h, out_spec.w
            )?;
            Ok(())
        }

        ComputeOp::Map { inputs, arity, kind, .. } => {
            let lhs_v = MilVar { graph, id: inputs[0] };
            let rhs_v = if arity >= 2 {
                MilVar { graph, id: inputs[1] }
            } else {
                MilVar { graph, id: inputs[0] }
            };
            emit_mil_elem_op(
                kind,
                ty,
                out_spec,
                &lhs_v,
                &rhs_v,
                v,
                "",
                out,
            )
        }

        ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
            let in_v = MilVar { graph, id: input };
            let in_node = graph.node(input);
            let in_shape = in_node.map_or(node.shape, |n| n.shape);
            let in_spec = iosurface_nchw64_for(in_shape, scalar_elem_bytes(node.ty));
            let mil_axis = nchw_axis(in_shape, axis);
            let reduce_fn = mil_reduce_op(reduce_op);
            writeln!(
                out,
                "        // FusedMapReduce (SRAM-resident intermediate -> {reduce_fn})"
            )?;
            emit_mil_elem_op(map_op, ty, in_spec, &in_v, &in_v, v, "_mapped", out)?;
            writeln!(
                out,
                "        tensor<{ty}, [{}, {}, {}, {}]> v{v} = {reduce_fn}(x = v{v}_mapped, axes = [{mil_axis}], keep_dims = true)[name = string(\"v{v}\")];",
                out_spec.n, out_spec.c, out_spec.h, out_spec.w
            )?;
            Ok(())
        }

        ComputeOp::Worklist { .. } => {
            Err(AneEmitError::Ineligible(NpuIneligibleReason::ContainsDynamicWorklist { node: id }))
        }
    }
}

fn emit_mil_elem_op<W: Write>(
    kind: ElemOp,
    ty: &'static str,
    spec: IoSurfaceSpec,
    lhs_v: &MilVar<'_, '_>,
    rhs_v: &MilVar<'_, '_>,
    v: u32,
    suffix: &'static str,
    out: &mut W,
) -> Result<(), AneEmitError> {
    let n = spec.n;
    let c = spec.c;
    let h = spec.h;
    let w = spec.w;
    match kind {
        ElemOp::Add => {
            writeln!(
                out,
                "        tensor<{ty}, [{n}, {c}, {h}, {w}]> v{v}{suffix} = add(x = {lhs_v}, y = {rhs_v})[name = string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::Sub => {
            writeln!(
                out,
                "        tensor<{ty}, [{n}, {c}, {h}, {w}]> v{v}{suffix} = sub(x = {lhs_v}, y = {rhs_v})[name = string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::Mul => {
            writeln!(
                out,
                "        tensor<{ty}, [{n}, {c}, {h}, {w}]> v{v}{suffix} = mul(x = {lhs_v}, y = {rhs_v})[name = string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::Scale(bits) => {
            let factor = MilF32(f32::from_bits(bits));
            writeln!(
                out,
                "        {ty} v{v}{suffix}_s = const()[name = string(\"v{v}{suffix}_s\"), val = {ty}({factor})];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [{n}, {c}, {h}, {w}]> v{v}{suffix} = mul(x = {lhs_v}, y = v{v}{suffix}_s)[name = string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::Exp => {
            writeln!(
                out,
                "        tensor<{ty}, [{n}, {c}, {h}, {w}]> v{v}{suffix} = exp(x = {lhs_v})[name = string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::NegInfMask => {
            writeln!(
                out,
                "        tensor<{ty}, [{n}, {c}, {h}, {w}]> v{v}{suffix}_neg = fill(shape = [{n}, {c}, {h}, {w}], value = -65504.0)[name = string(\"v{v}{suffix}_neg\")];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [{n}, {c}, {h}, {w}]> v{v}{suffix} = add(x = {lhs_v}, y = v{v}{suffix}_neg)[name = string(\"v{v}{suffix}\")];"
            )?;
        }
        ElemOp::Cast => {
            writeln!(
                out,
                "        tensor<{ty}, [{n}, {c}, {h}, {w}]> v{v}{suffix} = cast(x = {lhs_v}, dtype = \"{ty}\")[name = string(\"v{v}{suffix}\")];"
            )?;
        }
    }
    Ok(())
}
