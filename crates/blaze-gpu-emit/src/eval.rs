//! Deterministic `#![no_std]` reference evaluator (`eval_f32`) for [`ComputeGraph`].
//!
//! Uses explicit caller-supplied [`Alloc`] buffers and a pure IEEE-754 deterministic `exp_f32`
//! implementation (zero `libm` / `std` dependency) so pre-fusion and post-fusion compute graphs can
//! be differentially verified bit-for-bit (`Map -> Reduce`) and within `1e-5` (online-softmax
//! `FusedFlashAttention`).

use core::fmt;

use crate::gpu::{
    BoundaryMode, ComputeGraph, ComputeGraphError, ComputeNodeId, ComputeOp, ElemOp, MonoidOp,
    ScalarTy, Shape, VerifiedGraph,
};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::Vec;

use crate::numeric::{
    f32_trunc_integer, f64_to_f32, f64_trunc_integer, roundtrip_float16, u32_to_usize,
    u64_to_f32, u64_to_f64, usize_to_u64,
};

/// Typed error returned by [`eval_f32`] and [`eval_f32_verified`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalError {
    /// Graph failed compute verification prior to evaluation.
    InvalidGraph(ComputeGraphError),
    /// Proof belongs to different graph contents.
    ProofGraphMismatch,
    /// A graph `Input` slot was not supplied in the `inputs` slice.
    MissingInput { slot: u16, provided: usize },
    /// An input slice length did not match the declared tensor element count.
    InputLenMismatch { slot: u16, expected: usize, actual: usize },
    /// Tensor buffer exceeds the addressable allocation size.
    SizeOverflow { node: ComputeNodeId },
    /// Auxiliary matrix exceeds the addressable allocation size.
    AuxSizeOverflow { shape: Shape },
    /// The evaluator could not reserve a tensor or scratch buffer.
    Allocation(blaze_own::AllocFailure),
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidGraph(err) => write!(f, "invalid compute graph: {err}"),
            Self::ProofGraphMismatch => {
                f.write_str("compute graph does not match its evaluation proof")
            }
            Self::MissingInput { slot, provided } => {
                write!(f, "missing compute input slot {slot} (only {provided} inputs provided)")
            }
            Self::InputLenMismatch { slot, expected, actual } => write!(
                f,
                "compute input slot {slot} length mismatch: expected {expected}, got {actual}"
            ),
            Self::Allocation(err) => write!(f, "compute evaluation allocation: {err}"),
            Self::AuxSizeOverflow { shape } => write!(f, "auxiliary matrix too large: {shape:?}"),
            Self::SizeOverflow { node } => {
                write!(f, "compute node {node:?} buffer exceeds the allocation limit")
            }
        }
    }
}

/// Output tensor buffers returned by [`eval_f32`], ordered identically to
/// [`ComputeGraph::outputs`].
#[cfg_attr(not(blaze), derive(Debug))]
#[blaze::linear]
pub struct EvalOutputs {
    pub buffers: Vec<Vec<f32>>,
}

impl<'a> DropWith<Alloc<'a>> for EvalOutputs {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.buffers.drop_with_alloc_elems(alloc);
    }
}

impl EvalOutputs {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }

    /// Returns output buffer `idx` as a flat `f32` slice.
    #[inline]
    pub fn output(&self, idx: usize) -> Option<&[f32]> {
        self.buffers.get(idx).map(Vec::as_slice)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.buffers.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.buffers.is_empty()
    }
}

/// Verifies `graph` and evaluates all live nodes deterministically in `f32`, allocating
/// intermediate and output buffers from `alloc`.
pub fn eval_f32(
    graph: &ComputeGraph,
    inputs: &[&[f32]],
) -> Result<EvalOutputs, EvalError> using alloc: Alloc<'_> {
    graph.verify().map_err(EvalError::InvalidGraph)?;
    eval_graph(graph, inputs)
}

/// Evaluates an already-verified [`ComputeGraph`] deterministically in `f32` (`verify-once`,
/// Rule 74).
pub fn eval_f32_verified(
    graph: &ComputeGraph,
    proof: &VerifiedGraph,
    inputs: &[&[f32]],
) -> Result<EvalOutputs, EvalError> using alloc: Alloc<'_> {
    if proof.digest() != graph.content_id() {
        return Err(EvalError::ProofGraphMismatch);
    }
    eval_graph(graph, inputs)
}

/// Check the full allocation, even for generated tensors with empty inputs.
/// A zero dimension makes the product zero regardless of the other extents.
pub(crate) fn tensor_len(shape: Shape) -> Option<usize> {
    let dims = shape.dims.get(..usize::from(shape.rank))?;
    if dims.contains(&0) {
        return Some(0);
    }
    let len = dims.iter().try_fold(1usize, |n, &d| n.checked_mul(u32_to_usize(d)))?;
    if core::alloc::Layout::array::<f32>(len).is_err() {
        return None;
    }
    Some(len)
}

fn eval_graph(
    graph: &ComputeGraph,
    inputs: &[&[f32]],
) -> Result<EvalOutputs, EvalError> using alloc: Alloc<'_> {
    let nodes = graph.nodes();
    let mut values = LinearGuard::new(
        Vec::try_with_capacity(nodes.len()).map_err(EvalError::Allocation)?,
        move |v: Vec<Vec<f32>>| v.drop_with_alloc_elems(alloc),
    );

    for (idx, node) in nodes.iter().enumerate() {
        let Ok(raw) = u32::try_from(idx) else { return Err(EvalError::ProofGraphMismatch) };
        let id = ComputeNodeId(raw);
        if graph.is_dead(id) {
            values.push(Vec::new());
            continue;
        }

        // Verification establishes all operand shapes and requires each operand to
        // precede this node. Each dense kernel receives exactly those checked lengths.
        let expected = tensor_len(node.shape).ok_or(EvalError::SizeOverflow { node: id })?;
        let operand = |dep: ComputeNodeId| {
            values.get(dep.index()).map(Vec::as_slice).ok_or(EvalError::ProofGraphMismatch)
        };
        let buf = match node.op {
            ComputeOp::Input { slot, .. } => {
                let slice = inputs
                    .get(usize::from(slot))
                    .ok_or(EvalError::MissingInput { slot, provided: inputs.len() })?;
                if slice.len() != expected {
                    return Err(EvalError::InputLenMismatch {
                        slot,
                        expected,
                        actual: slice.len(),
                    });
                }
                Vec::try_from_slice(slice).map_err(EvalError::Allocation)?
            }
            ComputeOp::Map { inputs: [a_id, b_id], arity, kind, .. } => {
                let a = operand(a_id)?;
                let b = if arity == 2 { operand(b_id)? } else { a };
                let [_, cols, ..] = node.shape.dims;
                eval_map(a, b, kind, u32_to_usize(cols), node.ty)?
            }
            ComputeOp::MatMul { lhs, rhs, n, k, transpose_rhs, .. } => eval_matmul(
                operand(lhs)?,
                operand(rhs)?,
                expected,
                u32_to_usize(n),
                u32_to_usize(k),
                transpose_rhs,
            )?,
            ComputeOp::Softmax { input, axis, cols, .. } => eval_softmax(
                operand(input)?,
                node.shape.rank,
                axis,
                u32_to_usize(cols),
            )?,
            ComputeOp::Reduce { input, op, axis } => {
                let in_shape = graph.node(input).ok_or(EvalError::ProofGraphMismatch)?.shape;
                eval_reduce(operand(input)?, in_shape, op, axis, None)?
            }
            ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
                let in_shape = graph.node(input).ok_or(EvalError::ProofGraphMismatch)?.shape;
                eval_reduce(
                    operand(input)?,
                    in_shape,
                    reduce_op,
                    axis,
                    Some((map_op, node.ty)),
                )?
            }
            ComputeOp::FusedFlashAttention {
                q,
                k,
                v,
                seq_len,
                head_dim,
                causal,
                tile_k,
                scale_bits,
            } => eval_flash_attention(
                FlashEval {
                    q: operand(q)?,
                    k: operand(k)?,
                    v: operand(v)?,
                    seq_len: u32_to_usize(seq_len),
                    head_dim: u32_to_usize(head_dim),
                    causal,
                    tile_k: u32_to_usize(tile_k.min(seq_len)),
                    scale: f32::from_bits(scale_bits),
                },
            )?,
            ComputeOp::Worklist { initial, .. } => {
                Vec::try_from_slice(operand(initial)?).map_err(EvalError::Allocation)?
            }
            ComputeOp::Fft2d { input, width, height, inverse } => eval_fft2d(
                operand(input)?,
                node.shape,
                u32_to_usize(width),
                u32_to_usize(height),
                inverse,
            )?,
            ComputeOp::Stencil2d { input, width, height, radius, boundary } => eval_stencil2d(
                operand(input)?,
                width,
                height,
                radius,
                boundary,
                None,
            )?,
            ComputeOp::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
                eval_stencil2d(
                    operand(input)?,
                    width,
                    height,
                    radius,
                    boundary,
                    Some((map_op, node.ty)),
                )?
            }
        };

        values.push(buf);
    }

    let mut buffers = LinearGuard::new(
        Vec::try_with_capacity(graph.outputs().len()).map_err(EvalError::Allocation)?,
        move |v: Vec<Vec<f32>>| v.drop_with_alloc_elems(alloc),
    );
    for &out_id in graph.outputs() {
        let value = values.get(out_id.index()).ok_or(EvalError::ProofGraphMismatch)?;
        buffers.push(Vec::try_from_slice(value.as_slice()).map_err(EvalError::Allocation)?);
    }

    Ok(EvalOutputs { buffers: LinearGuard::dismiss(buffers) })
}

fn eval_map(
    a: &[f32],
    b: &[f32],
    kind: ElemOp,
    cols_2d: usize,
    target_ty: ScalarTy,
) -> Result<Vec<f32>, EvalError> using alloc: Alloc<'_> {
    let mut out = Vec::try_with_capacity(a.len()).map_err(EvalError::Allocation)?;
    match kind {
        ElemOp::Add => {
            for (&x, &y) in a.iter().zip(b.iter()) {
                out.push(x + y);
            }
        }
        ElemOp::Sub => {
            for (&x, &y) in a.iter().zip(b.iter()) {
                out.push(x - y);
            }
        }
        ElemOp::Mul => {
            for (&x, &y) in a.iter().zip(b.iter()) {
                out.push(x * y);
            }
        }
        ElemOp::Scale(bits) => {
            let s = f32::from_bits(bits);
            for &x in a {
                out.push(x * s);
            }
        }
        ElemOp::Exp => {
            for &x in a {
                out.push(exp_f32(x));
            }
        }
        ElemOp::NegInfMask => {
            let cols = cols_2d.max(1);
            for (idx, &x) in a.iter().enumerate() {
                let row = idx.strict_div(cols);
                let col = idx.strict_rem(cols);
                out.push(if col > row { f32::NEG_INFINITY } else { x });
            }
        }
        ElemOp::Cast => {
            for &x in a {
                out.push(cast_f32(x, target_ty));
            }
        }
    }
    Ok(out)
}

fn eval_matmul(
    lhs: &[f32],
    rhs: &[f32],
    output_len: usize,
    n: usize,
    k: usize,
    transpose_rhs: bool,
) -> Result<Vec<f32>, EvalError> using alloc: Alloc<'_> {
    let mut out = Vec::try_from_elem(0.0_f32, output_len).map_err(EvalError::Allocation)?;
    if out.is_empty() || k == 0 {
        return Ok(out);
    }
    for (lhs_row, dst) in lhs.chunks_exact(k).zip(out.chunks_exact_mut(n)) {
        if transpose_rhs {
            for (slot, rhs_row) in dst.iter_mut().zip(rhs.chunks_exact(k)) {
                for (&lv, &rv) in lhs_row.iter().zip(rhs_row.iter()) {
                    *slot += lv * rv;
                }
            }
        } else {
            for (&lv, rhs_row) in lhs_row.iter().zip(rhs.chunks_exact(n)) {
                for (slot, &rv) in dst.iter_mut().zip(rhs_row.iter()) {
                    *slot += lv * rv;
                }
            }
        }
    }
    Ok(out)
}

fn eval_softmax(
    input: &[f32],
    rank: u8,
    axis: u8,
    cols: usize,
) -> Result<Vec<f32>, EvalError> using alloc: Alloc<'_> {
    let mut out = Vec::try_from_elem(0.0_f32, input.len()).map_err(EvalError::Allocation)?;
    if input.is_empty() {
        return Ok(out);
    }
    if rank == 1 || axis == 1 {
        for (row_in, row_out) in input.chunks_exact(cols).zip(out.chunks_exact_mut(cols)) {
            let mut max_val = f32::NEG_INFINITY;
            for &x in row_in {
                if x.is_nan() || x > max_val {
                    max_val = x;
                }
            }
            if max_val == f32::NEG_INFINITY {
                continue;
            }
            let mut sum = 0.0_f32;
            for (dst, &x) in row_out.iter_mut().zip(row_in.iter()) {
                let e = exp_f32(x - max_val);
                *dst = e;
                sum += e;
            }
            // A NaN denominator invalidates every probability in this slice.
            if sum != 0.0 {
                let inv = 1.0 / sum;
                for dst in row_out.iter_mut() {
                    *dst *= inv;
                }
            }
        }
    } else {
        // Column-wise 2D softmax along axis 0.
        for c in 0..cols {
            let mut max_val = f32::NEG_INFINITY;
            for &x in input.iter().skip(c).step_by(cols) {
                if x.is_nan() || x > max_val {
                    max_val = x;
                }
            }
            if max_val == f32::NEG_INFINITY {
                continue;
            }
            let mut sum = 0.0_f32;
            for (&x, dst) in input.iter().zip(out.iter_mut()).skip(c).step_by(cols) {
                let e = exp_f32(x - max_val);
                *dst = e;
                sum += e;
            }
            // A NaN denominator invalidates every probability in this slice.
            if sum != 0.0 {
                let inv = 1.0 / sum;
                for dst in out.iter_mut().skip(c).step_by(cols) {
                    *dst *= inv;
                }
            }
        }
    }
    Ok(out)
}

fn reduce_strides(shape: Shape, axis: u8) -> Result<(usize, usize, usize), EvalError> {
    let ax = usize::from(axis);
    let dims = shape.dims.get(..usize::from(shape.rank)).ok_or(EvalError::ProofGraphMismatch)?;
    let axis_len = u32_to_usize(*dims.get(ax).ok_or(EvalError::ProofGraphMismatch)?);
    // The reduced shape was checked separately. Skip partial products on empty outputs.
    if dims.iter().enumerate().any(|(i, &d)| i != ax && d == 0) {
        return Ok((0, axis_len, 0));
    }
    let mut outer = 1usize;
    let mut inner = 1usize;
    for (i, &d) in dims.iter().enumerate() {
        if i < ax {
            outer = outer.checked_mul(u32_to_usize(d)).ok_or(EvalError::ProofGraphMismatch)?;
        } else if i > ax {
            inner = inner.checked_mul(u32_to_usize(d)).ok_or(EvalError::ProofGraphMismatch)?;
        }
    }
    Ok((outer, axis_len, inner))
}

fn eval_reduce(
    input: &[f32],
    in_shape: Shape,
    op: MonoidOp,
    axis: u8,
    fused_map: Option<(ElemOp, ScalarTy)>,
) -> Result<Vec<f32>, EvalError> using alloc: Alloc<'_> {
    let (outer, axis_len, inner) = reduce_strides(in_shape, axis)?;
    let count = outer.checked_mul(inner).ok_or(EvalError::ProofGraphMismatch)?;
    if count.checked_mul(axis_len) != Some(input.len()) {
        return Err(EvalError::ProofGraphMismatch);
    }
    let mut out = Vec::try_from_elem(op.identity_f32(), count).map_err(EvalError::Allocation)?;
    if input.is_empty() {
        return Ok(out);
    }

    // Non-empty verified input proves both chunk lengths are positive.
    let [_, cols, ..] = in_shape.dims;
    let cols = u32_to_usize(cols).max(1);
    let mut idx = 0usize;
    for (block, dst) in input.chunks_exact(axis_len.strict_mul(inner)).zip(out.chunks_exact_mut(inner)) {
        for row in block.chunks_exact(inner) {
            for (acc, &x) in dst.iter_mut().zip(row) {
                let value = match fused_map {
                    Some((kind, ty)) => apply_unary_elem_f32(x, kind, idx.strict_div(cols), idx.strict_rem(cols), ty),
                    None => x,
                };
                *acc = op.combine_f32(*acc, value);
                idx = idx.strict_add(1);
            }
        }
    }
    Ok(out)
}

struct FlashEval<'b> {
    q: &'b [f32],
    k: &'b [f32],
    v: &'b [f32],
    seq_len: usize,
    head_dim: usize,
    causal: bool,
    tile_k: usize,
    scale: f32,
}

/// Tiled FlashAttention-2 online-softmax evaluator using only `O(tile_k)` scratch memory (never
/// materializing the `O(seq_len^2)` attention matrix).
fn eval_flash_attention(p: FlashEval<'_>) -> Result<Vec<f32>, EvalError> using alloc: Alloc<'_> {
    let FlashEval { q, k, v, seq_len, head_dim, causal, tile_k, scale } = p;
    let mut out = Vec::try_from_elem(0.0_f32, q.len()).map_err(EvalError::Allocation)?;
    if out.is_empty() {
        return Ok(out);
    }
    let mut scores = match Vec::try_from_elem(0.0_f32, tile_k) {
        Ok(scores) => scores,
        Err(err) => {
            out.free();
            return Err(EvalError::Allocation(err));
        }
    };

    for (i, (q_row, out_row)) in q.chunks_exact(head_dim)
        .zip(out.chunks_exact_mut(head_dim))
        .enumerate()
    {
        let mut m_i = f32::NEG_INFINITY;
        let mut l_i = 0.0_f32;

        let mut j0 = 0usize;
        while j0 < seq_len {
            if causal && j0 > i {
                break;
            }
            let tile_len = tile_k.min(seq_len - j0);
            let j_end = j0.strict_add(tile_len);

            let mut m_tile = f32::NEG_INFINITY;
            let key_rows = k.chunks_exact(head_dim).skip(j0);
            for (local_j, (score_slot, k_row)) in scores.iter_mut()
                .take(tile_len)
                .zip(key_rows)
                .enumerate()
            {
                let j = j0.strict_add(local_j);
                if causal && j > i {
                    *score_slot = f32::NEG_INFINITY;
                } else {
                    let mut dot = 0.0_f32;
                    for (&qv, &kv) in q_row.iter().zip(k_row.iter()) {
                        dot += qv * kv;
                    }
                    let s = dot * scale;
                    *score_slot = s;
                    if s.is_nan() || s > m_tile {
                        m_tile = s;
                    }
                }
            }

            let m_new = if m_i.is_nan() || m_i > m_tile { m_i } else { m_tile };
            if m_new != f32::NEG_INFINITY {
                let alpha = if m_i == f32::NEG_INFINITY { 0.0 } else { exp_f32(m_i - m_new) };
                for slot in out_row.iter_mut() {
                    *slot *= alpha;
                }

                let mut l_tile = 0.0_f32;
                let value_rows = v.chunks_exact(head_dim).skip(j0);
                for (&s, v_row) in scores.iter().take(tile_len).zip(value_rows) {
                    if s == f32::NEG_INFINITY {
                        continue;
                    }
                    let w = exp_f32(s - m_new);
                    l_tile += w;
                    for (dst, &vv) in out_row.iter_mut().zip(v_row.iter()) {
                        *dst += w * vv;
                    }
                }

                l_i = l_i * alpha + l_tile;
                m_i = m_new;
            }

            j0 = j_end;
        }

        if l_i > 0.0 {
            let inv_l = 1.0 / l_i;
            for slot in out_row.iter_mut() {
                *slot *= inv_l;
            }
        }
    }

    scores.free();
    Ok(out)
}

#[inline]
fn cast_f32(x: f32, target: ScalarTy) -> f32 {
    match target {
        ScalarTy::F16 | ScalarTy::Bf16 => roundtrip_float16(x, target),
        ScalarTy::Fp8 | ScalarTy::F32 | ScalarTy::F64 => x,
        ScalarTy::I8 => roundtrip_int(x, i128::from(i8::MIN), i128::from(i8::MAX)),
        ScalarTy::I16 => roundtrip_int(x, i128::from(i16::MIN), i128::from(i16::MAX)),
        ScalarTy::I32 => roundtrip_int(x, i128::from(i32::MIN), i128::from(i32::MAX)),
        ScalarTy::I64 => roundtrip_int(x, i128::from(i64::MIN), i128::from(i64::MAX)),
        ScalarTy::U8 => roundtrip_int(x, i128::from(u8::MIN), i128::from(u8::MAX)),
        ScalarTy::U16 => roundtrip_int(x, i128::from(u16::MIN), i128::from(u16::MAX)),
        ScalarTy::U32 => roundtrip_int(x, i128::from(u32::MIN), i128::from(u32::MAX)),
        ScalarTy::U64 => roundtrip_int(x, i128::from(u64::MIN), i128::from(u64::MAX)),
        ScalarTy::Bool => {
            if x != 0.0 {
                1.0
            } else {
                0.0
            }
        }
    }
}

fn roundtrip_int(value: f32, min: i128, max: i128) -> f32 {
    let integer = f32_trunc_integer(value).clamp(min, max);
    // The target range never exceeds u64, including the magnitude of i64::MIN.
    let magnitude = u64::try_from(integer.unsigned_abs()).unwrap_or(u64::MAX);
    let rounded = u64_to_f32(magnitude);
    if integer < 0 { -rounded } else { rounded }
}

fn f64_to_i32(value: f64) -> i32 {
    let integer = f64_trunc_integer(value);
    match i32::try_from(integer) {
        Ok(n) => n,
        Err(_) if integer < 0 => i32::MIN,
        Err(_) => i32::MAX,
    }
}

fn f64_to_i64(value: f64) -> i64 {
    let integer = f64_trunc_integer(value);
    match i64::try_from(integer) {
        Ok(n) => n,
        Err(_) if integer < 0 => i64::MIN,
        Err(_) => i64::MAX,
    }
}

fn i64_to_f64(value: i64) -> f64 {
    let rounded = u64_to_f64(value.unsigned_abs());
    if value < 0 { -rounded } else { rounded }
}

/// Pure `#![no_std]` deterministic `exp(x)` for `f32` via `f64` Cody-Waite range reduction and
/// degree-9 Taylor polynomial (`< 1 ULP` across the entire finite `f32` domain, zero `libm`).
#[inline]
pub fn exp_f32(x: f32) -> f32 {
    if x.is_nan() {
        return f32::NAN;
    }
    // Outside this interval the rounded f32 result is already zero or infinity.
    // Inside it the final cast also handles the subnormal range.
    if x <= -104.0 {
        return 0.0;
    }
    if x >= 89.0 {
        return f32::INFINITY;
    }

    const INV_LN2: f64 = 1.442_695_040_888_963_4;
    const LN2_HI: f64 = 0.693_147_180_559_945_3;
    const LN2_LO: f64 = 2.319_046_813_846_299_6e-17;

    let xd = f64::from(x);
    let t = xd * INV_LN2;
    let k = f64_to_i32(if t >= 0.0 { t + 0.5 } else { t - 0.5 });
    let kf = f64::from(k);
    let r = (xd - kf * LN2_HI) - kf * LN2_LO;

    let p = 1.0 / 40_320.0 + r * (1.0 / 362_880.0);
    let p = 1.0 / 5_040.0 + r * p;
    let p = 1.0 / 720.0 + r * p;
    let p = 1.0 / 120.0 + r * p;
    let p = 1.0 / 24.0 + r * p;
    let p = 1.0 / 6.0 + r * p;
    let p = 0.5 + r * p;
    let p = 1.0 + r * p;
    let p = 1.0 + r * p;

    // The reduced exponent is always in the normal f64 range.
    let exponent = u64::from_ne_bytes((i64::from(k).strict_add(1023)).to_ne_bytes());
    let pow2 = f64::from_bits(exponent << 52);
    f64_to_f32(p * pow2)
}

/// Pure `#![no_std]` deterministic `(sin(theta), cos(theta))` in `f64` via quadrant reduction
/// and degree-13/14 Taylor polynomials (`< 1e-12` error across all angles, zero `libm`).
#[inline]
fn sin_cos_f64(theta: f64) -> (f64, f64) {
    const HALF_PI: f64 = 1.570_796_326_794_896_619_231_321_691_639_8;
    const INV_HALF_PI: f64 = 0.636_619_772_367_581_343_075_535_053_490_06;

    let q_float = theta * INV_HALF_PI;
    let q_i64 = f64_to_i64(if q_float >= 0.0 { q_float + 0.5 } else { q_float - 0.5 });
    let r = theta - i64_to_f64(q_i64) * HALF_PI;

    let r2 = r * r;
    let s = -1.0 / 39_916_800.0 + r2 * (1.0 / 6_227_020_800.0);
    let s = 1.0 / 362_880.0 + r2 * s;
    let s = -1.0 / 5_040.0 + r2 * s;
    let s = 1.0 / 120.0 + r2 * s;
    let s = -1.0 / 6.0 + r2 * s;
    let s = r * (1.0 + r2 * s);
    let c = -1.0 / 3_628_800.0 + r2 * (1.0 / 479_001_600.0);
    let c = 1.0 / 40_320.0 + r2 * c;
    let c = -1.0 / 720.0 + r2 * c;
    let c = 1.0 / 24.0 + r2 * c;
    let c = -0.5 + r2 * c;
    let c = 1.0 + r2 * c;

    match q_i64.rem_euclid(4) {
        0 => (s, c),
        1 => (c, -s),
        2 => (-s, -c),
        _ => (-c, s),
    }
}

/// In-place Radix-2 Cooley-Tukey 1D FFT in `f64` (power-of-two `re.len() == im.len()`).
fn fft_1d_inplace(re: &mut [f64], im: &mut [f64], inverse: bool) -> Result<(), EvalError> {
    let n = re.len();
    if !n.is_power_of_two() || im.len() != n {
        return Err(EvalError::ProofGraphMismatch);
    }
    if n == 1 {
        return Ok(());
    }
    let log2_n = n.trailing_zeros();
    for i in 0..n {
        // Only the low log2_n bits can be set. Rotate them back down after reversal.
        let j = i.reverse_bits().rotate_left(log2_n);
        if i < j {
            for plane in [&mut *re, &mut *im] {
                let (left, right) = plane.split_at_mut_checked(j).ok_or(EvalError::ProofGraphMismatch)?;
                let a = left.get_mut(i).ok_or(EvalError::ProofGraphMismatch)?;
                let b = right.first_mut().ok_or(EvalError::ProofGraphMismatch)?;
                core::mem::swap(a, b);
            }
        }
    }

    let sign = if inverse { 1.0_f64 } else { -1.0_f64 };
    let mut len = 2usize;
    while len <= n {
        let half = len >> 1;
        let angle_step = sign * core::f64::consts::TAU / u64_to_f64(usize_to_u64(len));
        for (real, imag) in re.chunks_exact_mut(len).zip(im.chunks_exact_mut(len)) {
            let (r0, r1) = real.split_at_mut_checked(half).ok_or(EvalError::ProofGraphMismatch)?;
            let (i0, i1) = imag.split_at_mut_checked(half).ok_or(EvalError::ProofGraphMismatch)?;
            let low = r0.iter_mut().zip(i0);
            let high = r1.iter_mut().zip(i1);
            for (k, ((ar, ai), (br, bi))) in low.zip(high).enumerate() {
                let (ws, wc) = sin_cos_f64(angle_step * u64_to_f64(usize_to_u64(k)));
                let v_re = *br * wc - *bi * ws;
                let v_im = *br * ws + *bi * wc;
                *br = *ar - v_re;
                *bi = *ai - v_im;
                *ar += v_re;
                *ai += v_im;
            }
        }
        len <<= 1;
    }

    if inverse {
        let inv_n = 1.0_f64 / u64_to_f64(usize_to_u64(n));
        for (r, i) in re.iter_mut().zip(im.iter_mut()) {
            *r *= inv_n;
            *i *= inv_n;
        }
    }
    Ok(())
}

/// Deterministic `#![no_std]` 2D Radix-2 FFT reference oracle over `[height, width]` (real) or
/// `[height, width, 2]` (interleaved complex `(re, im)`).
fn eval_fft2d(
    input: &[f32],
    shape: Shape,
    width: usize,
    height: usize,
    inverse: bool,
) -> Result<Vec<f32>, EvalError> using alloc: Alloc<'_> {
    let is_complex = shape.rank == 3 && shape.dim(2) == Some(2);
    let total = width.checked_mul(height).ok_or(EvalError::AuxSizeOverflow { shape })?;
    if !width.is_power_of_two() || !height.is_power_of_two()
        || total.checked_mul(if is_complex { 2 } else { 1 }) != Some(input.len())
    {
        return Err(EvalError::ProofGraphMismatch);
    }
    let mut re = LinearGuard::new(
        Vec::try_from_elem(0.0_f64, total).map_err(EvalError::Allocation)?,
        move |v: Vec<f64>| v.drop_with(alloc),
    );
    let mut im = LinearGuard::new(
        Vec::try_from_elem(0.0_f64, total).map_err(EvalError::Allocation)?,
        move |v: Vec<f64>| v.drop_with(alloc),
    );

    if is_complex {
        for ((r, i), pair) in re.iter_mut().zip(im.iter_mut()).zip(input.chunks_exact(2)) {
            let &[real, imag] = pair else { return Err(EvalError::ProofGraphMismatch) };
            *r = f64::from(real);
            *i = f64::from(imag);
        }
    } else {
        for (r, &sample) in re.iter_mut().zip(input) {
            *r = f64::from(sample);
        }
    }

    // Row pass.
    for (real, imag) in re.chunks_exact_mut(width).zip(im.chunks_exact_mut(width)) {
        fft_1d_inplace(real, imag, inverse)?;
    }

    // Column pass.
    let mut col_re = LinearGuard::new(
        Vec::try_from_elem(0.0_f64, height).map_err(EvalError::Allocation)?,
        move |v: Vec<f64>| v.drop_with(alloc),
    );
    let mut col_im = LinearGuard::new(
        Vec::try_from_elem(0.0_f64, height).map_err(EvalError::Allocation)?,
        move |v: Vec<f64>| v.drop_with(alloc),
    );
    for x in 0..width {
        let column = re.iter().zip(im.iter()).skip(x).step_by(width);
        for ((r, i), (&real, &imag)) in col_re.iter_mut().zip(col_im.iter_mut()).zip(column) {
            *r = real;
            *i = imag;
        }
        fft_1d_inplace(col_re.as_mut_slice(), col_im.as_mut_slice(), inverse)?;
        let column = re.iter_mut().zip(im.iter_mut()).skip(x).step_by(width);
        for ((r, i), (&real, &imag)) in column.zip(col_re.iter().zip(col_im.iter())) {
            *r = real;
            *i = imag;
        }
    }

    let mut out = Vec::try_with_capacity(input.len()).map_err(EvalError::Allocation)?;
    for (&r, &i) in re.iter().zip(im.iter()) {
        out.push(f64_to_f32(r));
        if is_complex {
            out.push(f64_to_f32(i));
        }
    }
    Ok(out)
}

#[inline]
fn apply_unary_elem_f32(
    x: f32,
    map_op: ElemOp,
    row: usize,
    col: usize,
    target_ty: ScalarTy,
) -> f32 {
    match map_op {
        ElemOp::Add => x + x,
        ElemOp::Sub => x - x,
        ElemOp::Mul => x * x,
        ElemOp::Scale(bits) => x * f32::from_bits(bits),
        ElemOp::Exp => exp_f32(x),
        ElemOp::NegInfMask => {
            if col > row {
                f32::NEG_INFINITY
            } else {
                x
            }
        }
        ElemOp::Cast => cast_f32(x, target_ty),
    }
}

/// Deterministic `#![no_std]` 2D `(2*radius + 1) x (2*radius + 1)` symmetric stencil reference
/// oracle (optionally fused with an inline single-source [`ElemOp`]).
fn eval_stencil2d(
    input: &[f32],
    width: u32,
    height: u32,
    radius: u8,
    boundary: BoundaryMode,
    fused_map: Option<(ElemOp, ScalarTy)>,
) -> Result<Vec<f32>, EvalError> using alloc: Alloc<'_> {
    let stride = u32_to_usize(width);
    if stride.checked_mul(u32_to_usize(height)) != Some(input.len()) {
        return Err(EvalError::ProofGraphMismatch);
    }
    let mut out = LinearGuard::new(
        Vec::try_with_capacity(input.len()).map_err(EvalError::Allocation)?,
        move |v: Vec<f32>| v.drop_with(alloc),
    );
    let r = i64::from(radius);
    let diam = u64::from(crate::numeric::stencil_diameter(radius));
    let inv_area = 1.0_f32 / u64_to_f32(diam.pow(2));

    for y in 0..height {
        let row = i64::from(y);
        for x in 0..width {
            let col = i64::from(x);
            let mut acc = 0.0_f32;
            for dy in r.strict_neg()..=r {
                let sy = boundary.resolve_index_wide(row.strict_add(dy), height);
                for dx in r.strict_neg()..=r {
                    let sx = boundary.resolve_index_wide(col.strict_add(dx), width);
                    let raw = *input.get(sy.checked_mul(stride).and_then(|offset| offset.checked_add(sx)).ok_or(EvalError::ProofGraphMismatch)?).ok_or(EvalError::ProofGraphMismatch)?;
                    let v = match fused_map {
                        Some((op, ty)) => apply_unary_elem_f32(raw, op, sy, sx, ty),
                        None => raw,
                    };
                    acc += v;
                }
            }
            out.push(acc * inv_area);
        }
    }
    Ok(LinearGuard::dismiss(out))
}
