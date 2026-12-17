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
    u64_to_f32, u64_to_f64,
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
    /// Tensor element count exceeded `usize::MAX`.
    SizeOverflow { node: ComputeNodeId },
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
            Self::SizeOverflow { node } => {
                write!(f, "compute node {node:?} element count overflows usize")
            }
        }
    }
}

/// Output tensor buffers returned by [`eval_f32`], ordered identically to
/// [`ComputeGraph::outputs`].
#[derive(Debug)]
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

fn eval_graph(
    graph: &ComputeGraph,
    inputs: &[&[f32]],
) -> Result<EvalOutputs, EvalError> using alloc: Alloc<'_> {
    let nodes = graph.nodes();
    let mut values = LinearGuard::new(
        Vec::with_capacity(nodes.len()),
        move |v: Vec<Vec<f32>>| v.drop_with_alloc_elems(alloc),
    );

    for (idx, node) in nodes.iter().enumerate() {
        let id = ComputeNodeId(crate::numeric::usize_low_u32(idx));
        if graph.is_dead(id) {
            values.push(Vec::new());
            continue;
        }

        // A zero-length contraction can have empty inputs but an oversized output.
        // Check the exact product and allocation byte limit before computing any dense strides or offsets.
        let dims = &node.shape.dims[..usize::from(node.shape.rank)];
        let expected = if dims.contains(&0) {
            0
        } else {
            dims.iter()
                .try_fold(1usize, |n, &d| n.checked_mul(u32_to_usize(d)))
                .ok_or(EvalError::SizeOverflow { node: id })?
        };
        if expected > (isize::MAX as usize) / core::mem::size_of::<f32>() {
            return Err(EvalError::SizeOverflow { node: id });
        }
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
                Vec::from_slice(slice)
            }
            ComputeOp::Map { inputs: [a_id, b_id], arity, kind, .. } => {
                let a = values[a_id.index()].as_slice();
                let b = if arity == 2 { values[b_id.index()].as_slice() } else { a };
                eval_map(a, b, kind, u32_to_usize(node.shape.dims[1]), node.ty)
            }
            ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => eval_matmul(
                values[lhs.index()].as_slice(),
                values[rhs.index()].as_slice(),
                u32_to_usize(m),
                u32_to_usize(n),
                u32_to_usize(k),
                transpose_rhs,
            ),
            ComputeOp::Softmax { input, axis, rows, cols } => eval_softmax(
                values[input.index()].as_slice(),
                node.shape.rank,
                axis,
                u32_to_usize(rows),
                u32_to_usize(cols),
            ),
            ComputeOp::Reduce { input, op, axis } => {
                let in_shape = nodes[input.index()].shape;
                eval_reduce(values[input.index()].as_slice(), in_shape, op, axis)
            }
            ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
                let in_shape = nodes[input.index()].shape;
                eval_fused_map_reduce(
                    values[input.index()].as_slice(),
                    in_shape,
                    map_op,
                    reduce_op,
                    axis,
                    node.ty,
                )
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
                    q: values[q.index()].as_slice(),
                    k: values[k.index()].as_slice(),
                    v: values[v.index()].as_slice(),
                    seq_len: u32_to_usize(seq_len),
                    head_dim: u32_to_usize(head_dim),
                    causal,
                    tile_k: u32_to_usize(tile_k).max(1),
                    scale: f32::from_bits(scale_bits),
                },
            ),
            ComputeOp::Worklist { initial, .. } => {
                Vec::from_slice(values[initial.index()].as_slice())
            }
            ComputeOp::Fft2d { input, width, height, inverse } => eval_fft2d(
                values[input.index()].as_slice(),
                node.shape,
                u32_to_usize(width),
                u32_to_usize(height),
                inverse,
            ),
            ComputeOp::Stencil2d { input, width, height, radius, boundary } => eval_stencil2d(
                values[input.index()].as_slice(),
                u32_to_usize(width),
                u32_to_usize(height),
                radius,
                boundary,
                None,
            ),
            ComputeOp::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
                eval_stencil2d(
                    values[input.index()].as_slice(),
                    u32_to_usize(width),
                    u32_to_usize(height),
                    radius,
                    boundary,
                    Some((map_op, node.ty)),
                )
            }
        };

        values.push(buf);
    }

    let mut buffers = Vec::with_capacity(graph.outputs().len());
    for &out_id in graph.outputs() {
        buffers.push(Vec::from_slice(values[out_id.index()].as_slice()));
    }

    Ok(EvalOutputs { buffers })
}

fn eval_map(
    a: &[f32],
    b: &[f32],
    kind: ElemOp,
    cols_2d: usize,
    target_ty: ScalarTy,
) -> Vec<f32> using alloc: Alloc<'_> {
    let mut out = Vec::with_capacity(a.len());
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
                let row = idx / cols;
                let col = idx % cols;
                out.push(if col > row { f32::NEG_INFINITY } else { x });
            }
        }
        ElemOp::Cast => {
            for &x in a {
                out.push(cast_f32(x, target_ty));
            }
        }
    }
    out
}

fn eval_matmul(
    lhs: &[f32],
    rhs: &[f32],
    m: usize,
    n: usize,
    k: usize,
    transpose_rhs: bool,
) -> Vec<f32> using alloc: Alloc<'_> {
    let mut out = Vec::from_elem(0.0_f32, m * n);
    for i in 0..m {
        let lhs_row = &lhs[i * k..(i + 1) * k];
        for j in 0..n {
            let mut acc = 0.0_f32;
            if transpose_rhs {
                let rhs_row = &rhs[j * k..(j + 1) * k];
                for (&lv, &rv) in lhs_row.iter().zip(rhs_row.iter()) {
                    acc += lv * rv;
                }
            } else {
                for (p, &lv) in lhs_row.iter().enumerate() {
                    acc += lv * rhs[p * n + j];
                }
            }
            out[i * n + j] = acc;
        }
    }
    out
}

fn eval_softmax(
    input: &[f32],
    rank: u8,
    axis: u8,
    rows: usize,
    cols: usize,
) -> Vec<f32> using alloc: Alloc<'_> {
    let mut out = Vec::from_elem(0.0_f32, input.len());
    if rank == 1 || axis == 1 {
        for r in 0..rows {
            let base = r * cols;
            let row_in = &input[base..base + cols];
            let row_out = &mut out[base..base + cols];

            let mut max_val = f32::NEG_INFINITY;
            for &x in row_in {
                if x > max_val {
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
            if sum > 0.0 {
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
            for r in 0..rows {
                let x = input[r * cols + c];
                if x > max_val {
                    max_val = x;
                }
            }
            if max_val == f32::NEG_INFINITY {
                continue;
            }
            let mut sum = 0.0_f32;
            for r in 0..rows {
                let e = exp_f32(input[r * cols + c] - max_val);
                out[r * cols + c] = e;
                sum += e;
            }
            if sum > 0.0 {
                let inv = 1.0 / sum;
                for r in 0..rows {
                    out[r * cols + c] *= inv;
                }
            }
        }
    }
    out
}

fn reduce_strides(shape: Shape, axis: u8) -> (usize, usize, usize) {
    let rank = usize::from(shape.rank).min(4);
    let ax = usize::from(axis);
    // Empty outputs need no strides. Partial products can overflow before
    // reaching the zero dimension, even though the full product is zero.
    if shape.dims[..ax].contains(&0) || shape.dims[(ax + 1)..rank].contains(&0) {
        return (0, u32_to_usize(shape.dims[ax]), 0);
    }
    let mut outer = 1usize;
    for &d in &shape.dims[..ax] {
        outer *= u32_to_usize(d);
    }
    let axis_len = u32_to_usize(shape.dims[ax]);
    let mut inner = 1usize;
    for &d in &shape.dims[(ax + 1)..rank] {
        inner *= u32_to_usize(d);
    }
    (outer, axis_len, inner)
}

fn eval_reduce(
    input: &[f32],
    in_shape: Shape,
    op: MonoidOp,
    axis: u8,
) -> Vec<f32> using alloc: Alloc<'_> {
    let (outer, axis_len, inner) = reduce_strides(in_shape, axis);
    let mut out = Vec::from_elem(0.0_f32, outer * inner);

    for o in 0..outer {
        for inn in 0..inner {
            let mut acc = op.identity_f32();
            for a in 0..axis_len {
                let idx = (o * axis_len + a) * inner + inn;
                acc = op.combine_f32(acc, input[idx]);
            }
            out[o * inner + inn] = acc;
        }
    }
    out
}

fn eval_fused_map_reduce(
    input: &[f32],
    in_shape: Shape,
    map_op: ElemOp,
    reduce_op: MonoidOp,
    axis: u8,
    target_ty: ScalarTy,
) -> Vec<f32> using alloc: Alloc<'_> {
    let (outer, axis_len, inner) = reduce_strides(in_shape, axis);
    let cols_2d = u32_to_usize(in_shape.dims[1]).max(1);
    let mut out = Vec::from_elem(0.0_f32, outer * inner);

    for o in 0..outer {
        for inn in 0..inner {
            let mut acc = reduce_op.identity_f32();
            for a in 0..axis_len {
                let idx = (o * axis_len + a) * inner + inn;
                let x = input[idx];
                let mapped = match map_op {
                    ElemOp::Add => x + x,
                    ElemOp::Sub => x - x,
                    ElemOp::Mul => x * x,
                    ElemOp::Scale(bits) => x * f32::from_bits(bits),
                    ElemOp::Exp => exp_f32(x),
                    ElemOp::NegInfMask => {
                        let row = idx / cols_2d;
                        let col = idx % cols_2d;
                        if col > row { f32::NEG_INFINITY } else { x }
                    }
                    ElemOp::Cast => cast_f32(x, target_ty),
                };
                acc = reduce_op.combine_f32(acc, mapped);
            }
            out[o * inner + inn] = acc;
        }
    }
    out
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
fn eval_flash_attention(p: FlashEval<'_>) -> Vec<f32> using alloc: Alloc<'_> {
    let FlashEval { q, k, v, seq_len, head_dim, causal, tile_k, scale } = p;
    let mut out = Vec::from_elem(0.0_f32, seq_len * head_dim);
    let mut scores = Vec::from_elem(0.0_f32, tile_k);

    for i in 0..seq_len {
        let q_row = &q[i * head_dim..(i + 1) * head_dim];
        let out_row = &mut out[i * head_dim..(i + 1) * head_dim];

        let mut m_i = f32::NEG_INFINITY;
        let mut l_i = 0.0_f32;

        let mut j0 = 0usize;
        while j0 < seq_len {
            if causal && j0 > i {
                break;
            }
            let tile_len = tile_k.min(seq_len - j0);
            let j_end = j0 + tile_len;

            let mut m_tile = f32::NEG_INFINITY;
            for (local_j, score_slot) in scores[..tile_len].iter_mut().enumerate() {
                let j = j0 + local_j;
                if causal && j > i {
                    *score_slot = f32::NEG_INFINITY;
                } else {
                    let k_row = &k[j * head_dim..(j + 1) * head_dim];
                    let mut dot = 0.0_f32;
                    for (&qv, &kv) in q_row.iter().zip(k_row.iter()) {
                        dot += qv * kv;
                    }
                    let s = dot * scale;
                    *score_slot = s;
                    if s > m_tile {
                        m_tile = s;
                    }
                }
            }

            let m_new = if m_i > m_tile { m_i } else { m_tile };
            if m_new != f32::NEG_INFINITY {
                let alpha = if m_i == f32::NEG_INFINITY { 0.0 } else { exp_f32(m_i - m_new) };
                for slot in out_row.iter_mut() {
                    *slot *= alpha;
                }

                let mut l_tile = 0.0_f32;
                for (local_j, &s) in scores[..tile_len].iter().enumerate() {
                    if s == f32::NEG_INFINITY {
                        continue;
                    }
                    let w = exp_f32(s - m_new);
                    l_tile += w;
                    let j = j0 + local_j;
                    let v_row = &v[j * head_dim..(j + 1) * head_dim];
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
    out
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
    let magnitude = u64::try_from(integer.unsigned_abs()).expect("magnitude fits in u64");
    let rounded = u64_to_f32(magnitude);
    if integer < 0 { -rounded } else { rounded }
}

fn f64_to_i32(value: f64) -> i32 {
    let clamped = f64_trunc_integer(value).clamp(i128::from(i32::MIN), i128::from(i32::MAX));
    i32::try_from(clamped).expect("clamped value fits in i32")
}

fn f64_to_i64(value: f64) -> i64 {
    let clamped = f64_trunc_integer(value).clamp(i128::from(i64::MIN), i128::from(i64::MAX));
    i64::try_from(clamped).expect("clamped value fits in i64")
}

fn i64_to_f64(value: i64) -> f64 {
    let rounded = u64_to_f64(value.unsigned_abs());
    if value < 0 { -rounded } else { rounded }
}

fn usize_to_u64(value: usize) -> u64 {
    u64::try_from(value).expect("usize fits in u64")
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
    let pow2 = f64::from_bits((i64::from(k) + 1023).cast_unsigned() << 52);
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
fn fft_1d_inplace(re: &mut [f64], im: &mut [f64], inverse: bool) {
    let n = re.len();
    if n <= 1 {
        return;
    }
    let log2_n = n.trailing_zeros();
    for i in 0..n {
        let j = i.reverse_bits() >> (usize::BITS - log2_n);
        if i < j {
            re.swap(i, j);
            im.swap(i, j);
        }
    }

    let sign = if inverse { 1.0_f64 } else { -1.0_f64 };
    let mut len = 2usize;
    while len <= n {
        let half = len >> 1;
        let angle_step = sign * core::f64::consts::TAU / u64_to_f64(usize_to_u64(len));
        let mut base = 0usize;
        while base < n {
            for k in 0..half {
                let (ws, wc) = sin_cos_f64(angle_step * u64_to_f64(usize_to_u64(k)));
                let idx0 = base + k;
                let idx1 = idx0 + half;
                let u_re = re[idx0];
                let u_im = im[idx0];
                let v_re = re[idx1] * wc - im[idx1] * ws;
                let v_im = re[idx1] * ws + im[idx1] * wc;
                re[idx0] = u_re + v_re;
                im[idx0] = u_im + v_im;
                re[idx1] = u_re - v_re;
                im[idx1] = u_im - v_im;
            }
            base += len;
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
}

/// Deterministic `#![no_std]` 2D Radix-2 FFT reference oracle over `[height, width]` (real) or
/// `[height, width, 2]` (interleaved complex `(re, im)`).
fn eval_fft2d(
    input: &[f32],
    shape: Shape,
    width: usize,
    height: usize,
    inverse: bool,
) -> Vec<f32> using alloc: Alloc<'_> {
    let is_complex = shape.rank == 3 && shape.dims[2] == 2;
    let total = width * height;
    let mut re = Vec::from_elem(0.0_f64, total);
    let mut im = Vec::from_elem(0.0_f64, total);

    if is_complex {
        for i in 0..total {
            re[i] = f64::from(input[i * 2]);
            im[i] = f64::from(input[i * 2 + 1]);
        }
    } else {
        for i in 0..total {
            re[i] = f64::from(input[i]);
        }
    }

    // Row pass.
    for y in 0..height {
        let start = y * width;
        fft_1d_inplace(&mut re[start..start + width], &mut im[start..start + width], inverse);
    }

    // Column pass.
    let mut col_re = Vec::from_elem(0.0_f64, height);
    let mut col_im = Vec::from_elem(0.0_f64, height);
    for x in 0..width {
        for y in 0..height {
            col_re[y] = re[y * width + x];
            col_im[y] = im[y * width + x];
        }
        fft_1d_inplace(col_re.as_mut_slice(), col_im.as_mut_slice(), inverse);
        for y in 0..height {
            re[y * width + x] = col_re[y];
            im[y * width + x] = col_im[y];
        }
    }

    col_re.free();
    col_im.free();
    let output = if is_complex {
        let mut out = Vec::with_capacity(total * 2);
        for i in 0..total {
            out.push(f64_to_f32(re[i]));
            out.push(f64_to_f32(im[i]));
        }
        out
    } else {
        let mut out = Vec::with_capacity(total);
        for i in 0..total {
            out.push(f64_to_f32(re[i]));
        }
        out
    };
    re.free();
    im.free();
    output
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
    width: usize,
    height: usize,
    radius: u8,
    boundary: BoundaryMode,
    fused_map: Option<(ElemOp, ScalarTy)>,
) -> Vec<f32> using alloc: Alloc<'_> {
    let mut out = Vec::from_elem(0.0_f32, width * height);
    let r = i64::from(radius);
    let diam = 2 * usize::from(radius) + 1;
    let inv_area = 1.0_f32 / u64_to_f32(usize_to_u64(diam * diam));
    let width_u32 = u32::try_from(width).expect("width fits in u32");
    let height_u32 = u32::try_from(height).expect("height fits in u32");

    for y in 0..height {
        let row = i64::from(u32::try_from(y).expect("row within height"));
        for x in 0..width {
            let col = i64::from(u32::try_from(x).expect("column within width"));
            let mut acc = 0.0_f32;
            let mut dy = -r;
            while dy <= r {
                let sy = boundary.resolve_index_wide(row + dy, height_u32);
                let mut dx = -r;
                while dx <= r {
                    let sx = boundary.resolve_index_wide(col + dx, width_u32);
                    let raw = input[sy * width + sx];
                    let v = match fused_map {
                        Some((op, ty)) => apply_unary_elem_f32(raw, op, sy, sx, ty),
                        None => raw,
                    };
                    acc += v;
                    dx += 1;
                }
                dy += 1;
            }
            out[y * width + x] = acc * inv_area;
        }
    }
    out
}
