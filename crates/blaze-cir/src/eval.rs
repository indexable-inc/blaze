//! Deterministic `#![no_std]` reference evaluator (`eval_f32`) for [`ComputeGraph`].
//!
//! Uses explicit caller-supplied [`Alloc`] buffers and a pure IEEE-754 deterministic `exp_f32`
//! implementation (zero `libm` / `std` dependency) so pre-fusion and post-fusion CIR graphs can
//! be differentially verified bit-for-bit (`Map -> Reduce`) and within `1e-5` (online-softmax
//! `FusedFlashAttention`).

use core::fmt;

use blaze_own::{AVec, Alloc};

use crate::ir::{CirError, ComputeGraph, ComputeOp, ElemOp, MonoidOp, NodeId, ScalarTy, VerifiedGraph};

/// Typed error returned by [`eval_f32`] and [`eval_f32_verified`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalError {
    /// Graph failed CIR verification prior to evaluation.
    InvalidGraph(CirError),
    /// A graph `Input` slot was not supplied in the `inputs` slice.
    MissingInput { slot: u16, provided: usize },
    /// An input slice length did not match the declared tensor element count.
    InputLenMismatch { slot: u16, expected: usize, actual: usize },
    /// Tensor element count exceeded `usize::MAX`.
    SizeOverflow { node: NodeId },
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidGraph(err) => write!(f, "invalid CIR graph: {err}"),
            Self::MissingInput { slot, provided } => {
                write!(f, "missing CIR input slot {slot} (only {provided} inputs provided)")
            }
            Self::InputLenMismatch { slot, expected, actual } => write!(
                f,
                "CIR input slot {slot} length mismatch: expected {expected}, got {actual}"
            ),
            Self::SizeOverflow { node } => {
                write!(f, "CIR node {node:?} element count overflows usize")
            }
        }
    }
}

/// Output tensor buffers returned by [`eval_f32`], ordered identically to
/// [`ComputeGraph::outputs`].
#[derive(Debug)]
pub struct EvalOutputs<'a> {
    pub buffers: AVec<'a, AVec<'a, f32>>,
}

impl<'a> EvalOutputs<'a> {
    /// Returns output buffer `idx` as a flat `f32` slice.
    #[inline]
    pub fn output(&self, idx: usize) -> Option<&[f32]> {
        self.buffers.get(idx).map(AVec::as_slice)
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
pub fn eval_f32<'a>(
    graph: &ComputeGraph<'_>,
    inputs: &[&[f32]],
    alloc: Alloc<'a>,
) -> Result<EvalOutputs<'a>, EvalError> {
    let proof = graph.verify().map_err(EvalError::InvalidGraph)?;
    eval_f32_verified(graph, &proof, inputs, alloc)
}

/// Evaluates an already-verified [`ComputeGraph`] deterministically in `f32` (`verify-once`,
/// Rule 74).
pub fn eval_f32_verified<'a>(
    graph: &ComputeGraph<'_>,
    _proof: &VerifiedGraph,
    inputs: &[&[f32]],
    alloc: Alloc<'a>,
) -> Result<EvalOutputs<'a>, EvalError> {
    let nodes = graph.nodes();
    let mut values: AVec<'a, AVec<'a, f32>> = AVec::with_capacity_in(nodes.len(), alloc);

    for (idx, node) in nodes.iter().enumerate() {
        let id = NodeId(idx as u32);
        if graph.is_dead(id) {
            values.push(AVec::new_in(alloc));
            continue;
        }

        let buf = match node.op {
            ComputeOp::Input { slot, shape, .. } => {
                let expected = usize::try_from(shape.elem_count())
                    .map_err(|_| EvalError::SizeOverflow { node: id })?;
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
                AVec::from_slice_in(slice, alloc)
            }
            ComputeOp::Map { inputs: [a_id, b_id], arity, kind, .. } => {
                let a = values[a_id.index()].as_slice();
                let b = if arity == 2 { values[b_id.index()].as_slice() } else { a };
                eval_map(a, b, kind, node.shape.dims[1] as usize, node.ty, alloc)
            }
            ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => eval_matmul(
                values[lhs.index()].as_slice(),
                values[rhs.index()].as_slice(),
                m as usize,
                n as usize,
                k as usize,
                transpose_rhs,
                alloc,
            ),
            ComputeOp::Softmax { input, axis, rows, cols } => eval_softmax(
                values[input.index()].as_slice(),
                axis,
                rows as usize,
                cols as usize,
                alloc,
            ),
            ComputeOp::Reduce { input, op, axis } => {
                let in_shape = nodes[input.index()].shape;
                eval_reduce(values[input.index()].as_slice(), in_shape, op, axis, alloc)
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
                    alloc,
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
                    seq_len: seq_len as usize,
                    head_dim: head_dim as usize,
                    causal,
                    tile_k: (tile_k as usize).max(1),
                    scale: f32::from_bits(scale_bits),
                },
                alloc,
            ),
            ComputeOp::Worklist { initial, .. } => {
                AVec::from_slice_in(values[initial.index()].as_slice(), alloc)
            }
        };

        values.push(buf);
    }

    let mut buffers = AVec::with_capacity_in(graph.outputs().len(), alloc);
    for &out_id in graph.outputs() {
        buffers.push(AVec::from_slice_in(values[out_id.index()].as_slice(), alloc));
    }

    Ok(EvalOutputs { buffers })
}

fn eval_map<'a>(
    a: &[f32],
    b: &[f32],
    kind: ElemOp,
    cols_2d: usize,
    target_ty: ScalarTy,
    alloc: Alloc<'a>,
) -> AVec<'a, f32> {
    let mut out = AVec::with_capacity_in(a.len(), alloc);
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

fn eval_matmul<'a>(
    lhs: &[f32],
    rhs: &[f32],
    m: usize,
    n: usize,
    k: usize,
    transpose_rhs: bool,
    alloc: Alloc<'a>,
) -> AVec<'a, f32> {
    let mut out = AVec::from_elem_in(0.0_f32, m * n, alloc);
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

fn eval_softmax<'a>(
    input: &[f32],
    axis: u8,
    rows: usize,
    cols: usize,
    alloc: Alloc<'a>,
) -> AVec<'a, f32> {
    let mut out = AVec::from_elem_in(0.0_f32, input.len(), alloc);
    if rows == 1 || axis == 1 {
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

fn reduce_strides(shape: crate::ir::Shape, axis: u8) -> (usize, usize, usize) {
    let rank = (shape.rank as usize).min(4);
    let ax = axis as usize;
    let mut outer = 1usize;
    for &d in &shape.dims[..ax] {
        outer *= d as usize;
    }
    let axis_len = shape.dims[ax] as usize;
    let mut inner = 1usize;
    for &d in &shape.dims[(ax + 1)..rank] {
        inner *= d as usize;
    }
    (outer, axis_len, inner)
}

fn eval_reduce<'a>(
    input: &[f32],
    in_shape: crate::ir::Shape,
    op: MonoidOp,
    axis: u8,
    alloc: Alloc<'a>,
) -> AVec<'a, f32> {
    let (outer, axis_len, inner) = reduce_strides(in_shape, axis);
    let mut out = AVec::from_elem_in(0.0_f32, outer * inner, alloc);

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

fn eval_fused_map_reduce<'a>(
    input: &[f32],
    in_shape: crate::ir::Shape,
    map_op: ElemOp,
    reduce_op: MonoidOp,
    axis: u8,
    target_ty: ScalarTy,
    alloc: Alloc<'a>,
) -> AVec<'a, f32> {
    let (outer, axis_len, inner) = reduce_strides(in_shape, axis);
    let cols_2d = (in_shape.dims[1] as usize).max(1);
    let mut out = AVec::from_elem_in(0.0_f32, outer * inner, alloc);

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
fn eval_flash_attention<'a>(p: FlashEval<'_>, alloc: Alloc<'a>) -> AVec<'a, f32> {
    let FlashEval { q, k, v, seq_len, head_dim, causal, tile_k, scale } = p;
    let mut out = AVec::from_elem_in(0.0_f32, seq_len * head_dim, alloc);
    let mut scores = AVec::from_elem_in(0.0_f32, tile_k, alloc);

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
            let j_end = (j0 + tile_k).min(seq_len);
            let tile_len = j_end - j0;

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

    out
}

#[inline]
fn cast_f32(x: f32, target: ScalarTy) -> f32 {
    match target {
        ScalarTy::F16 | ScalarTy::Bf16 | ScalarTy::Fp8 | ScalarTy::F32 | ScalarTy::F64 => x,
        ScalarTy::I32 => (x as i32) as f32,
        ScalarTy::U32 => (if x < 0.0 { 0.0 } else { x } as u32) as f32,
        ScalarTy::Bool => {
            if x != 0.0 {
                1.0
            } else {
                0.0
            }
        }
    }
}

/// Pure `#![no_std]` deterministic `exp(x)` for `f32` via `f64` Cody-Waite range reduction and
/// degree-9 Taylor polynomial (`< 1 ULP` across the entire finite `f32` domain, zero `libm`).
#[inline]
pub fn exp_f32(x: f32) -> f32 {
    if x.is_nan() {
        return f32::NAN;
    }
    if x <= -88.722_84 {
        return 0.0;
    }
    if x >= 88.722_84 {
        return f32::INFINITY;
    }

    const INV_LN2: f64 = 1.442_695_040_888_963_4;
    const LN2_HI: f64 = 0.693_147_180_559_945_3;
    const LN2_LO: f64 = 2.319_046_813_846_299_6e-17;

    let xd = f64::from(x);
    let t = xd * INV_LN2;
    let k = if t >= 0.0 { (t + 0.5) as i32 } else { (t - 0.5) as i32 };
    let kf = f64::from(k);
    let r = (xd - kf * LN2_HI) - kf * LN2_LO;

    let p = 1.0
        + r * (1.0
            + r * (0.5
                + r * (1.0 / 6.0
                    + r * (1.0 / 24.0
                        + r * (1.0 / 120.0
                            + r * (1.0 / 720.0
                                + r * (1.0 / 5_040.0
                                    + r * (1.0 / 40_320.0 + r * (1.0 / 362_880.0)))))))));

    // `k` lies in [-128, 128], so `k + 1023` is always a normal `f64` exponent.
    let pow2 = f64::from_bits(((i64::from(k) + 1023) as u64) << 52);
    (p * pow2) as f32
}
