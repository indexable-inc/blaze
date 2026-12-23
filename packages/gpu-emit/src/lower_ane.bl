//! Apple Neural Engine eligibility, FP16 IOSurface geometry, and CoreML MIL 1.3 emission.
//!
//! The graph proof binds eligibility to the exact graph contents. Tensor arguments and graph
//! results use the same row-major NCHW geometry as runtime IOSurface buffers.

use core::fmt::{self, Write};

use blaze_ids::ContentId;

use crate::gpu::{
    ComputeGraph, ComputeNode, ComputeNodeId, ComputeOp, ElemOp, IndexSpace, MonoidOp, ScalarTy,
    Shape,
};

/// Mandatory `IOSurface` row alignment in bytes for Apple Neural Engine (ANE) unified memory.
pub const ANE_IOSURFACE_ROW_ALIGN: u32 = 64;

/// Width in bytes of the IEEE FP16 elements used by ANE IOSurfaces.
pub const ANE_FP16_BYTES: u32 = 2;

/// Typed reason why a [`ComputeGraph`] cannot execute on an NPU / Apple Neural Engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NpuIneligibleReason {
    /// Graph contains a dynamic wave-front [`ComputeOp::Worklist`] unsupported by static NPU graphs.
    ContainsDynamicWorklist { node: ComputeNodeId },
    /// Graph contains a ragged or sparse [`IndexSpace`] unsupported by static dense NPU execution.
    UnsupportedDynamicIndexSpace { node: ComputeNodeId, space: IndexSpace },
    /// Graph working set exceeds the target NPU's on-chip SRAM capacity.
    ExceedsSramBudget { required: u64, available: u64 },
    /// Graph contains a scalar type (such as `f64`) unsupported by Apple Neural Engine hardware.
    UnsupportedScalarTy { node: ComputeNodeId, ty: ScalarTy },
    /// An operation or its parameters cannot be represented in the static FP16 MIL graph.
    UnsupportedOp { node: ComputeNodeId, op: &'static str },
    /// ANE cannot bind a zero-extent tensor.
    EmptyTensor { node: ComputeNodeId },
    /// A tensor layout or the combined working set exceeds its integer representation.
    AbiOverflow,
    /// Two live inputs use the same graph slot and would share a MIL argument name.
    DuplicateInputSlot { slot: u16 },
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
            Self::UnsupportedDynamicIndexSpace { node, space } => {
                write!(f, "NPU ineligible: node {node:?} uses dynamic index space {space:?}")
            }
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
            Self::EmptyTensor { node } => {
                write!(f, "NPU ineligible: node {node:?} has a zero-extent tensor")
            }
            Self::AbiOverflow => {
                f.write_str("NPU ineligible: FP16 tensor ABI or working set overflows")
            }
            Self::DuplicateInputSlot { slot } => {
                write!(f, "NPU ineligible: duplicate input slot {slot}")
            }
            Self::EmptyGraph => f.write_str("NPU ineligible: graph has no live nodes or outputs"),
            Self::UnverifiedGraph => {
                f.write_str("NPU ineligible: graph failed compute graph structural verification")
            }
        }
    }
}

impl core::error::Error for NpuIneligibleReason {}

/// Eligibility proof for one exact compute graph and its verified SRAM footprint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpuProof {
    graph_id: ContentId,
    required_sram_bytes: u64,
}

impl NpuProof {
    pub const fn graph_id(&self) -> ContentId {
        self.graph_id
    }

    pub const fn required_sram_bytes(&self) -> u64 {
        self.required_sram_bytes
    }

    pub fn matches_graph(&self, graph: &ComputeGraph) -> bool {
        self.graph_id == graph.content_id()
    }
}

/// Row-major NCHW FP16 geometry shared by MIL and IOSurface bindings.
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq, Hash))]
pub struct AneTensorAbi {
    pub slot: u16,
    pub n: u32,
    pub c: u32,
    pub h: u32,
    pub w: u32,
    pub elem_count: usize,
    pub packed_fp16_bytes: u64,
    pub row_stride_bytes: u32,
    pub total_bytes: u64,
}

impl AneTensorAbi {
    const fn dims(self) -> [u32; 4] {
        [self.n, self.c, self.h, self.w]
    }

    /// Returns a copy of this `IOSurface` spec bound to runtime buffer `slot`.
    #[inline]
    pub const fn with_slot(mut self, slot: u16) -> Self {
        self.slot = slot;
        self
    }
}

/// Typed error returned by [`emit_ane_mil`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AneEmitError {
    /// Graph is not eligible for static NPU/ANE execution.
    Ineligible(NpuIneligibleReason),
    /// The graph contents differ from the eligibility proof.
    ProofGraphMismatch,
    /// The requested input or output slot is absent.
    UnknownSlot { slot: u16 },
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
            Self::ProofGraphMismatch => f.write_str("ANE proof does not match the compute graph"),
            Self::UnknownSlot { slot } => write!(f, "ANE tensor slot {slot} does not exist"),
            Self::Fmt => f.write_str("ANE MIL emission failed: output formatter error"),
        }
    }
}

impl core::error::Error for AneEmitError {}

/// Derives NCHW geometry and the 64-byte-aligned row stride from a logical shape.
///
/// Shapes are right-aligned in NCHW. A scalar is `[1, 1, 1, 1]`, a vector is
/// `[1, 1, 1, w]`, and a matrix is `[1, 1, rows, cols]`.
/// Layout fields saturate on overflow. Eligibility rejects any unrepresentable layout.
pub fn ane_tensor_abi_for(shape: Shape) -> AneTensorAbi {
    let [d0, d1, d2, d3] = shape.dims;
    let [n, c, h, w] = match shape.rank {
        0 => [1, 1, 1, 1],
        1 => [1, 1, 1, d0],
        2 => [1, 1, d0, d1],
        3 => [1, d0, d1, d2],
        _ => [d0, d1, d2, d3],
    };
    let rows = u64::from(n).saturating_mul(u64::from(c)).saturating_mul(u64::from(h));
    let elems = rows.saturating_mul(u64::from(w));
    let fp16_bytes = u64::from(ANE_FP16_BYTES);
    let align = u64::from(ANE_IOSURFACE_ROW_ALIGN);
    let stride = crate::numeric::ceil_div_u64(u64::from(w) * fp16_bytes, align) * align;
    AneTensorAbi {
        slot: 0,
        n,
        c,
        h,
        w,
        elem_count: usize::try_from(elems).unwrap_or(usize::MAX),
        packed_fp16_bytes: elems.saturating_mul(fp16_bytes),
        row_stride_bytes: u32::try_from(stride).unwrap_or(u32::MAX),
        total_bytes: rows.saturating_mul(stride),
    }
}

/// Verifies a static dense graph and accounts for live tensors and expanded MIL intermediates.
pub fn check_npu_eligible(
    graph: &ComputeGraph,
    sram_bytes: u64,
) -> Result<NpuProof, NpuIneligibleReason> {
    if graph.outputs().is_empty() || graph.live_node_count() == 0 {
        return Err(NpuIneligibleReason::EmptyGraph);
    }
    let Ok(verified) = graph.verify() else {
        return Err(NpuIneligibleReason::UnverifiedGraph);
    };
    if graph.outputs().len() > usize::from(u16::MAX) + 1 {
        return Err(NpuIneligibleReason::AbiOverflow);
    }

    let mut required_sram: u64 = 0;
    const SLOT_WORD_BITS: usize = core::mem::size_of::<u64>() * 8;
    const SLOT_WORDS: usize = (1_usize << u16::BITS) / SLOT_WORD_BITS;
    let mut input_slots = [0u64; SLOT_WORDS];
    for (idx, node) in graph.nodes().iter().enumerate() {
        let Ok(raw_id) = u32::try_from(idx) else {
            return Err(NpuIneligibleReason::AbiOverflow);
        };
        let id = ComputeNodeId(raw_id);
        if graph.is_dead(id) {
            continue;
        }
        if !node.ty.is_ane_supported() {
            return Err(NpuIneligibleReason::UnsupportedScalarTy { node: id, ty: node.ty });
        }
        match node.op {
            ComputeOp::Input { slot, .. } => {
                let slot_index = usize::from(slot);
                let word = input_slots
                    .get_mut(slot_index / SLOT_WORD_BITS)
                    .ok_or(NpuIneligibleReason::AbiOverflow)?;
                let bit = 1u64 << (slot_index % SLOT_WORD_BITS);
                if *word & bit != 0 {
                    return Err(NpuIneligibleReason::DuplicateInputSlot { slot });
                }
                *word |= bit;
            }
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
            // MIL tensors stay FP16 throughout. An FP16 identity cast cannot
            // implement integer truncation, saturation or boolean conversion.
            ComputeOp::Map { kind: ElemOp::Cast, .. }
            | ComputeOp::FusedMapReduce { map_op: ElemOp::Cast, .. }
                if !node.ty.is_float() =>
            {
                return Err(NpuIneligibleReason::UnsupportedScalarTy { node: id, ty: node.ty });
            }
            ComputeOp::Map { space: IndexSpace::Dense { .. }, kind: ElemOp::Scale(bits), .. }
            | ComputeOp::FusedMapReduce { map_op: ElemOp::Scale(bits), .. }
            | ComputeOp::FusedFlashAttention { scale_bits: bits, .. } => {
                let scale = f32::from_bits(bits);
                // At or below half the smallest FP16 subnormal, ties-to-even gives zero.
                if !scale.is_finite()
                    || scale.abs() > 65504.0
                    || (scale != 0.0 && scale.abs() <= 1.0 / 33_554_432.0)
                {
                    return Err(NpuIneligibleReason::UnsupportedOp { node: id, op: "FP16 scale" });
                }
            }
            ComputeOp::Map { space: IndexSpace::Dense { .. }, .. }
            | ComputeOp::MatMul { .. }
            | ComputeOp::Softmax { .. }
            | ComputeOp::Reduce { .. }
            | ComputeOp::FusedMapReduce { .. } => {}
        }

        // Count each materialized tensor once, including intermediates hidden
        // by graph fusion. Reserve FP16 storage even for the boolean predicate.
        // Mask temporaries are fill, band_part, equal and log.
        let mask_temps = 4_u64;
        let extra = match node.op {
            ComputeOp::Map { kind: ElemOp::NegInfMask, .. } => Some((node.shape, mask_temps)),
            ComputeOp::FusedMapReduce { input, map_op, .. } => {
                let shape = graph.node(input).ok_or(NpuIneligibleReason::UnverifiedGraph)?.shape;
                let masked = matches!(map_op, ElemOp::NegInfMask);
                if masked && shape.rank != 2 {
                    return Err(NpuIneligibleReason::UnsupportedOp { node: id, op: "2D causal mask" });
                }
                Some((shape, if masked { 1 + mask_temps } else { 1 }))
            }
            ComputeOp::FusedFlashAttention { seq_len, head_dim, causal, scale_bits, .. } => {
                if !causal && is_native_scale(f32::from_bits(scale_bits), head_dim) {
                    None
                } else {
                    // QK, scaled scores and probabilities, plus optional masked scores.
                    Some((Shape::d2(seq_len, seq_len), if causal { 4 + mask_temps } else { 3 }))
                }
            }
            ComputeOp::Input { .. }
            | ComputeOp::Map { .. }
            | ComputeOp::MatMul { .. }
            | ComputeOp::Softmax { .. }
            | ComputeOp::Reduce { .. }
            | ComputeOp::Worklist { .. }
            | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. }
            | ComputeOp::FusedMapStencil { .. } => None,
        };
        if let Some((shape, count)) = extra {
            let scratch = ane_tensor_abi_for(shape);
            if scratch.row_stride_bytes == u32::MAX || usize::try_from(shape.elem_count()).is_err() {
                return Err(NpuIneligibleReason::AbiOverflow);
            }
            required_sram = scratch.total_bytes
                .checked_mul(count)
                .and_then(|total| required_sram.checked_add(total))
                .ok_or(NpuIneligibleReason::AbiOverflow)?;
        }
        let abi = ane_tensor_abi_for(node.shape);
        let dims = abi.dims();
        if let ComputeOp::Reduce { input, axis, .. }
        | ComputeOp::FusedMapReduce { input, axis, .. } = node.op
        {
            let shape = graph.node(input).ok_or(NpuIneligibleReason::UnverifiedGraph)?.shape;
            let reduced = mil_reduction_abi(shape, axis)?;
            // A keep_dims reduction can occupy many more padded rows than its
            // reshaped result. Charge the intermediate only when MIL emits both.
            if reduced.dims() != dims {
                required_sram = required_sram
                    .checked_add(reduced.total_bytes)
                    .ok_or(NpuIneligibleReason::AbiOverflow)?;
            }
        }
        if dims.contains(&0) {
            return Err(NpuIneligibleReason::EmptyTensor { node: id });
        }
        let packed_elems = abi.packed_fp16_bytes / u64::from(ANE_FP16_BYTES);
        if dims.into_iter().any(|dim| i32::try_from(dim).is_err())
            || abi.packed_fp16_bytes == u64::MAX
            || u64::try_from(abi.elem_count) != Ok(packed_elems)
            || abi.row_stride_bytes == u32::MAX
            || abi.total_bytes == u64::MAX
        {
            return Err(NpuIneligibleReason::AbiOverflow);
        }
        required_sram =
            required_sram.checked_add(abi.total_bytes).ok_or(NpuIneligibleReason::AbiOverflow)?;
    }

    if required_sram > sram_bytes {
        return Err(NpuIneligibleReason::ExceedsSramBudget {
            required: required_sram,
            available: sram_bytes,
        });
    }

    Ok(NpuProof { graph_id: verified.digest(), required_sram_bytes: required_sram })
}

// ============================================================================
// CoreML MIL 1.3 Emitter (Live-Executable Apple Neural Engine <ios18>)
// ============================================================================

/// Zero-alloc SSA variable name formatter (`in<slot>` for inputs, `v<id>` for computed nodes).
struct MilVar<'g> {
    graph: &'g ComputeGraph,
    id: ComputeNodeId,
}

impl fmt::Display for MilVar<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(node) = self.graph.node(self.id) {
            if let ComputeOp::Input { slot, .. } = node.op {
                return write!(f, "in{slot}");
            }
        }
        write!(f, "v{}", self.id.0)
    }
}

/// Formats an `f32` as a strict MIL 1.3 `fp16`-compatible decimal float literal.
struct MilF32(f32);

impl fmt::Display for MilF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Eligibility bounds scales. Keep enough fractional places to round-trip
        // f32 values even near the first FP16 subnormal midpoint (2^-25).
        write!(f, "{:.17}", self.0)
    }
}

/// The native op hardcodes 1/sqrt(head_dim). Test whether it falls inside
/// the requested scale's f32 rounding interval without a libm dependency.
fn is_native_scale(scale: f32, head_dim: u32) -> bool {
    if !(scale > 0.0 && scale <= 1.0) {
        return false;
    }
    let bits = scale.to_bits();
    let lo = (f64::from(scale) + f64::from(f32::from_bits(bits - 1))) * 0.5;
    let hi = (f64::from(scale) + f64::from(f32::from_bits(bits + 1))) * 0.5;
    let n = f64::from(head_dim);
    lo * lo * n < 1.0 && hi * hi * n > 1.0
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

/// Maps a logical tensor axis to its right-aligned MIL axis.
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
/// `const()` SSA values, and uses row-major FP16 tensors. Matrix arguments use
/// `[1, 1, rows, cols]` in both the MIL signature and the IOSurface binding.
///
/// The proof must come from eligibility checking the same graph.
pub fn emit_ane_mil<W: Write>(
    graph: &ComputeGraph,
    proof: &NpuProof,
    out: &mut W,
) -> Result<(), AneEmitError> {
    require_matching_graph(graph, proof)?;

    writeln!(out, "program(1.3)")?;
    writeln!(
        out,
        "[buildInfo = dict<string, string>({{{{\"coremlc-component-MIL\", \"3510.10.1\"}}, {{\"coremlc-version\", \"3505.4.1\"}}, {{\"coremltools-component-milinternal\", \"\"}}, {{\"coremltools-version\", \"9.0\"}}}})]"
    )?;
    writeln!(out, "{{")?;

    // Function signature: `func main<ios18>(tensor<fp16, [d0, d1, d2, d3]> in0, ...) {`
    write!(out, "    func main<ios18>(")?;
    for (index, (slot, shape)) in live_inputs(graph).enumerate() {
        if index != 0 {
            write!(out, ", ")?;
        }
        let [d0, d1, d2, d3] = ane_tensor_abi_for(shape).dims();
        write!(out, "tensor<fp16, [{d0}, {d1}, {d2}, {d3}]> in{slot}")?;
    }
    writeln!(out, ") {{")?;

    // Emit every live compute node in topological order.
    for (idx, node) in graph.nodes().iter().enumerate() {
        let Ok(raw_id) = u32::try_from(idx) else {
            return Err(AneEmitError::Ineligible(NpuIneligibleReason::AbiOverflow));
        };
        let id = ComputeNodeId(raw_id);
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

    Ok(())
}

fn require_matching_graph(graph: &ComputeGraph, proof: &NpuProof) -> Result<(), AneEmitError> {
    if proof.matches_graph(graph) { Ok(()) } else { Err(AneEmitError::ProofGraphMismatch) }
}

/// Returns the IOSurface ABI for a live graph input. The returned `slot` is the input's
/// position in the emitted MIL signature, which the ANE runtime uses for binding.
pub fn ane_input_abi(
    graph: &ComputeGraph,
    proof: &NpuProof,
    graph_slot: u16,
) -> Result<AneTensorAbi, AneEmitError> {
    require_matching_graph(graph, proof)?;
    for (index, (input, shape)) in live_inputs(graph).enumerate() {
        if input == graph_slot {
            let Ok(slot) = u16::try_from(index) else {
                return Err(AneEmitError::Ineligible(NpuIneligibleReason::AbiOverflow));
            };
            return Ok(ane_tensor_abi_for(shape).with_slot(slot));
        }
    }
    Err(AneEmitError::UnknownSlot { slot: graph_slot })
}

fn live_inputs<'g>(graph: &'g ComputeGraph) -> impl Iterator<Item = (u16, Shape)> + 'g {
    graph.nodes().iter().zip(graph.dead_flags()).filter_map(|(node, &dead)| {
        let ComputeOp::Input { slot, .. } = node.op else {
            return None;
        };
        (!dead).then_some((slot, node.shape))
    })
}

/// Returns the IOSurface ABI for a result by its position in the MIL return tuple.
pub fn ane_output_abi(
    graph: &ComputeGraph,
    proof: &NpuProof,
    slot: u16,
) -> Result<AneTensorAbi, AneEmitError> {
    require_matching_graph(graph, proof)?;
    let node = graph
        .outputs()
        .get(usize::from(slot))
        .and_then(|&id| graph.node(id))
        .ok_or(AneEmitError::UnknownSlot { slot })?;
    Ok(ane_tensor_abi_for(node.shape).with_slot(slot))
}

fn emit_mil_node<W: Write>(
    graph: &ComputeGraph,
    id: ComputeNodeId,
    node: &ComputeNode,
    out: &mut W,
) -> Result<(), AneEmitError> {
    let ty = "fp16";
    let out_dims @ [o0, o1, o2, o3] = ane_tensor_abi_for(node.shape).dims();
    let v = id.0;

    match node.op {
        ComputeOp::Input { .. } => Ok(()),

        ComputeOp::MatMul { lhs, rhs, transpose_rhs, .. } => {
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
                "        tensor<{ty}, [{o0}, {o1}, {o2}, {o3}]> v{v} = matmul(transpose_x=v{v}_tx, transpose_y=v{v}_ty, x={lhs_v}, y={rhs_v})[name=string(\"v{v}\")];"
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
            if !causal && is_native_scale(scale_f32, head_dim) {
                writeln!(
                    out,
                    "        tensor<{ty}, [{o0}, {o1}, {o2}, {o3}]> v{v} = scaled_dot_product_attention(query={q_v}, key={k_v}, value={v_v})[name=string(\"v{v}\")];"
                )?;
                return Ok(());
            }

            let logits_dims @ [l0, l1, l2, l3] =
                ane_tensor_abi_for(Shape::d2(seq_len, seq_len)).dims();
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
                "        tensor<{ty}, [{l0}, {l1}, {l2}, {l3}]> v{v}_qk = matmul(transpose_x=v{v}_qk_tx, transpose_y=v{v}_qk_ty, x={q_v}, y={k_v})[name=string(\"v{v}_qk\")];"
            )?;
            writeln!(
                out,
                "        {ty} v{v}_scale = const()[name=string(\"v{v}_scale\"), val={ty}({scale})];"
            )?;
            writeln!(
                out,
                "        tensor<{ty}, [{l0}, {l1}, {l2}, {l3}]> v{v}_scaled = mul(x=v{v}_qk, y=v{v}_scale)[name=string(\"v{v}_scaled\")];"
            )?;

            let logits_suffix = if causal {
                let scaled_var = SuffixedVar(v, "_scaled");
                emit_mil_causal_mask(ty, logits_dims, v, &scaled_var, "_logits", out)?;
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
                "        tensor<{ty}, [{l0}, {l1}, {l2}, {l3}]> v{v}_probs = softmax(axis=v{v}_smax, x=v{v}{logits_suffix})[name=string(\"v{v}_probs\")];"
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
                "        tensor<{ty}, [{o0}, {o1}, {o2}, {o3}]> v{v} = matmul(transpose_x=v{v}_pv_tx, transpose_y=v{v}_pv_ty, x=v{v}_probs, y={v_v})[name=string(\"v{v}\")];"
            )?;
            Ok(())
        }

        ComputeOp::Softmax { input, axis, .. } => {
            let in_v = MilVar { graph, id: input };
            let in_shape = graph.node(input)
                .ok_or(AneEmitError::Ineligible(NpuIneligibleReason::UnverifiedGraph))?.shape;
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
            let in_shape = graph.node(input)
                .ok_or(AneEmitError::Ineligible(NpuIneligibleReason::UnverifiedGraph))?.shape;
            emit_mil_reduce(ty, in_shape, out_dims, axis, op, &in_v, v, out)
        }

        ComputeOp::Map { inputs: [lhs, rhs], arity, kind, .. } => {
            let lhs_v = MilVar { graph, id: lhs };
            let rhs_v = MilVar { graph, id: if arity >= 2 { rhs } else { lhs } };
            emit_mil_elem_op(kind, ty, out_dims, &lhs_v, &rhs_v, v, "", out)
        }

        ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
            let in_v = MilVar { graph, id: input };
            let in_shape = graph.node(input)
                .ok_or(AneEmitError::Ineligible(NpuIneligibleReason::UnverifiedGraph))?.shape;
            let in_dims = ane_tensor_abi_for(in_shape).dims();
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

fn mil_reduction_abi(mut shape: Shape, axis: u8) -> Result<AneTensorAbi, NpuIneligibleReason> {
    if axis >= shape.rank {
        return Err(NpuIneligibleReason::UnverifiedGraph);
    }
    *shape.dims.get_mut(usize::from(axis)).ok_or(NpuIneligibleReason::UnverifiedGraph)? = 1;
    Ok(ane_tensor_abi_for(shape))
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
    let mil_axis = mil_axis_4d(in_shape, axis);
    let red_dims = mil_reduction_abi(in_shape, axis).map_err(AneEmitError::Ineligible)?.dims();
    let reduce_fn = mil_reduce_op(op);

    writeln!(
        out,
        "        tensor<int32, [1]> v{v}_ax = const()[name=string(\"v{v}_ax\"), val=tensor<int32, [1]>([{mil_axis}])];"
    )?;
    writeln!(out, "        bool v{v}_kd = const()[name=string(\"v{v}_kd\"), val=bool(true)];")?;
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

/// Select the source inside the lower triangle and log(0) elsewhere.
/// An additive penalty leaks large scores and propagates masked NaNs.
fn emit_mil_causal_mask<W: Write, X: fmt::Display>(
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
        "        {ty} v{v}{dst_suffix}_mval = const()[name=string(\"v{v}{dst_suffix}_mval\"), val={ty}(1.0)];"
    )?;
    writeln!(
        out,
        "        {ty} v{v}{dst_suffix}_zero = const()[name=string(\"v{v}{dst_suffix}_zero\"), val={ty}(0.0)];"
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
        "        tensor<bool, [{d0}, {d1}, {d2}, {d3}]> v{v}{dst_suffix}_keep = equal(x=v{v}{dst_suffix}_mtril, y=v{v}{dst_suffix}_mfill)[name=string(\"v{v}{dst_suffix}_keep\")];"
    )?;
    writeln!(
        out,
        "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{dst_suffix}_mask = log(epsilon=v{v}{dst_suffix}_zero, x=v{v}{dst_suffix}_mtril)[name=string(\"v{v}{dst_suffix}_mask\")];"
    )?;
    writeln!(
        out,
        "        tensor<{ty}, [{d0}, {d1}, {d2}, {d3}]> v{v}{dst_suffix} = select(cond=v{v}{dst_suffix}_keep, a={src_var}, b=v{v}{dst_suffix}_mask)[name=string(\"v{v}{dst_suffix}\")];"
    )?;
    Ok(())
}

fn emit_mil_elem_op<W: Write>(
    kind: ElemOp,
    ty: &'static str,
    dims: [u32; 4],
    lhs_v: &MilVar<'_>,
    rhs_v: &MilVar<'_>,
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
            emit_mil_causal_mask(ty, dims, v, lhs_v, suffix, out)?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{NumericPolicy, optimize_graph, tests::Sink};
    use blaze_own::{
        DropWith, Erased, LinearGuard, cap::String,
        testing::{Counting, TestHeap},
    };

    #[test]
    fn causal_mask_replaces_upper_triangle_instead_of_penalizing_scores() -> Result<(), AneEmitError> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
            let policy = NumericPolicy::STRICT;
            let x = graph.input(0, Shape::d2(2, 3), ScalarTy::F16, policy);
            let y = graph.causal_mask(x, policy);
            graph.set_output(y);
            // The input and output alone fit, the four mask temporaries do not.
            assert!(matches!(
                check_npu_eligible(&graph, 256),
                Err(NpuIneligibleReason::ExceedsSramBudget { required: 768, available: 256 })
            ));
            let proof = check_npu_eligible(&graph, u64::MAX).map_err(AneEmitError::Ineligible)?;
            let mut source = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
            emit_ane_mil(&graph, &proof, &mut Sink(&mut source, alloc))?;
            let mil = source.as_str();
            assert!(mil.contains("v1_keep = equal(x=v1_mtril, y=v1_mfill)"));
            assert!(mil.contains("v1_mask = log(epsilon=v1_zero, x=v1_mtril)"));
            assert!(mil.contains("v1 = select(cond=v1_keep, a=in0, b=v1_mask)"));
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn fused_mask_requires_matrix_input() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = ComputeGraph::new();
            let policy = NumericPolicy::STRICT;
            let input = graph.input(0, Shape::d1(3), ScalarTy::F16, policy);
            let node = graph.push_node(ComputeNode {
                op: ComputeOp::FusedMapReduce {
                    input,
                    map_op: ElemOp::NegInfMask,
                    reduce_op: MonoidOp::Max,
                    axis: 0,
                },
                shape: Shape::scalar(),
                ty: ScalarTy::F16,
                policy,
            });
            graph.set_output(node);
            assert_eq!(
                check_npu_eligible(&graph, u64::MAX),
                Err(NpuIneligibleReason::UnsupportedOp { node, op: "2D causal mask" })
            );
            graph.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn eligibility_refuses_nonfloat_casts_even_when_fused() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            for ty in [ScalarTy::Bool, ScalarTy::I32, ScalarTy::U32] {
                for fused in [false, true] {
                    let mut graph = ComputeGraph::new();
                    let policy = NumericPolicy::FLASH_F32;
                    let input = graph.input(0, Shape::d2(2, 3), ScalarTy::F16, policy);
                    let node = if fused {
                        graph.push_node(ComputeNode {
                            op: ComputeOp::FusedMapReduce {
                                input,
                                map_op: ElemOp::Cast,
                                reduce_op: MonoidOp::Add,
                                axis: 1,
                            },
                            shape: Shape::d1(2),
                            ty,
                            policy,
                        })
                    } else {
                        graph.cast(input, ty, policy)
                    };
                    graph.set_output(node);
                    assert_eq!(
                        check_npu_eligible(&graph, u64::MAX),
                        Err(NpuIneligibleReason::UnsupportedScalarTy { node, ty })
                    );
                    graph.free();
                }
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn eligibility_refuses_unrepresentable_scale_before_emission() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            for factor in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY, 65536.0, 1.0e-9] {
                let mut graph = ComputeGraph::new();
                let policy = NumericPolicy::STRICT;
                let x = graph.input(0, Shape::d1(8), ScalarTy::F16, policy);
                let y = graph.scale(x, factor, policy);
                graph.set_output(y);
                assert_eq!(
                    check_npu_eligible(&graph, u64::MAX),
                    Err(NpuIneligibleReason::UnsupportedOp { node: y, op: "FP16 scale" })
                );
                graph.free();
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn native_attention_requires_the_default_scale() -> Result<(), AneEmitError> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            // Adjacent FP16 values, closer than the former absolute tolerance.
            for scale in [0.125_f32, 0.12493896484375_f32] {
                let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
                let policy = NumericPolicy::FLASH_F32;
                let shape = Shape::d2(128, 64);
                let q = graph.input(0, shape, ScalarTy::F32, policy);
                let k = graph.input(1, shape, ScalarTy::F32, policy);
                let v = graph.input(2, shape, ScalarTy::F32, policy);
                let logits = graph.matmul(q, k, true, policy);
                let scaled = graph.scale(logits, scale, policy);
                let probs = graph.softmax(scaled, 1, policy);
                let output = graph.matmul(probs, v, false, policy);
                graph.set_output(output);
                assert_eq!(optimize_graph(&mut graph).flash_attention_fused, 1);
                // Four [128, 64] tensors fit in 64 KiB. Explicit [128, 128]
                // score tensors must be included for non-native attention.
                assert_eq!(check_npu_eligible(&graph, 65_536).is_ok(), scale == 0.125);
                let proof = check_npu_eligible(&graph, u64::MAX).map_err(AneEmitError::Ineligible)?;
                let mut source = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
                emit_ane_mil(&graph, &proof, &mut Sink(&mut source, alloc))?;
                assert_eq!(source.as_str().contains("scaled_dot_product_attention("), scale == 0.125);
                if scale != 0.125 {
                    assert!(source.as_str().contains("val=fp16(0.12493896484375000)"));
                }
            }
        }
        counting.assert_empty();
        Ok(())
    }
}
