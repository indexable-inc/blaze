//! Lowering from verified [`ComputeGraph`] (+ optional [`SynthesizedSchedule`]) into verified
//! [`blaze_lir::Func`] with full [`NumericPolicy`] propagation and contract verification.

use core::alloc::Allocator;
use core::fmt;

use blaze_hw_probe::SynthesizedSchedule;
use blaze_lir::builder::{BuildError, Builder, Full, MemAttrs, Param, Variadic};
use blaze_lir::flags::{Flags, IntCond};
use blaze_lir::func::{Block, BlockKind, Conv, Func, SlotKind, Value};
use blaze_lir::numeric::{
    FloatContractViolation, NumericContractMask, NumericPassStats, apply_numeric_contract,
    verify_float_contract,
};
use blaze_lir::op::Op;
use blaze_lir::ty::Ty;
use blaze_lir::verify::{VerifyError, verify_in};

use crate::ir::{
    BoundaryMode, CirError, ComputeGraph, ComputeNode, ComputeOp, ElemOp, IndexSpace, LoopletId,
    LoopletKind, LoopletProgram, MonoidOp, NodeId, NumericPolicy,
};

/// Maximum supported input + output pointer parameters on one lowered LIR compute kernel.
const MAX_LIR_PARAMS: usize = 65;
/// Maximum number of CIR nodes tracked in fixed-capacity stack pointer table during lowering.
const MAX_LOWER_NODES: usize = 256;

/// Output of lowering a [`ComputeGraph`] to verified CPU [`blaze_lir::Func`].
#[derive(Debug)]
pub struct LirLowerResult<A: Allocator> {
    pub func: Func<A>,
    pub numeric_stats: NumericPassStats,
    pub tile_m: u32,
    pub tile_n: u32,
    pub tile_k: u32,
}

/// Typed error returned by [`lower_graph_to_lir`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LirLowerError {
    /// Input CIR graph failed structural, shape, or policy verification.
    InvalidGraph(CirError),
    /// Graph exceeded fixed parameter or node table capacity.
    CapacityExceeded { kind: &'static str, max: usize },
    /// An intermediate buffer size overflowed 32-bit LIR stack slot size.
    BufferSizeOverflow { node: NodeId },
    /// LIR builder failed to construct the function.
    Build(BuildError),
    /// Generated LIR failed structural/type/dominance verification.
    Verify(VerifyError),
    /// Generated LIR violated its [`NumericContractMask`] float contract.
    ContractViolation(FloatContractViolation),
}

impl fmt::Display for LirLowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidGraph(err) => write!(f, "CIR->LIR lowering failed: invalid graph: {err}"),
            Self::CapacityExceeded { kind, max } => {
                write!(f, "CIR->LIR lowering failed: exceeded max {max} {kind}")
            }
            Self::BufferSizeOverflow { node } => {
                write!(f, "CIR->LIR lowering failed: intermediate node {node:?} overflows u32 slot")
            }
            Self::Build(err) => write!(f, "CIR->LIR lowering failed in LIR builder: {err}"),
            Self::Verify(err) => write!(f, "CIR->LIR lowering failed LIR verification: {err}"),
            Self::ContractViolation(err) => {
                write!(f, "CIR->LIR lowering failed numeric contract verification: {err}")
            }
        }
    }
}

impl core::error::Error for LirLowerError {}

/// Translates a CIR [`NumericPolicy`] into LIR's [`NumericContractMask`] fast-math bitmask.
///
/// Bit mapping:
/// - `policy.reassociate && !policy.deterministic` -> [`Flags::REASSOC`]
/// - `policy.contract_fma` -> [`Flags::CONTRACT`]
/// - `policy.fast_exp_ulp > 0` -> [`Flags::AFN`]
///
/// Under [`NumericPolicy::STRICT`], returns [`NumericContractMask::STRICT`] (`0x00`).
#[inline]
pub const fn policy_to_lir_contract_mask(policy: NumericPolicy) -> NumericContractMask {
    let mut bits: u8 = 0;
    if policy.reassociate && !policy.deterministic {
        bits |= Flags::REASSOC.bits();
    }
    if policy.contract_fma {
        bits |= Flags::CONTRACT.bits();
    }
    if policy.fast_exp_ulp > 0 {
        bits |= Flags::AFN.bits();
    }
    NumericContractMask::from_fast_math_bits(bits)
}

/// Lowers a verified [`ComputeGraph`] (and optional hardware [`SynthesizedSchedule`]) into a
/// structurally valid, contract-verified [`blaze_lir::Func`].
///
/// Applies the graph's [`NumericPolicy`] onto every [`blaze_lir::FlagClass::Float`] instruction via
/// [`apply_numeric_contract`] and verifies BOTH LIR validity ([`verify_in`]) and float contract
/// compliance ([`verify_float_contract`]) before returning.
pub fn lower_graph_to_lir<A: Allocator + Clone>(
    graph: &ComputeGraph<'_>,
    schedule: Option<&SynthesizedSchedule>,
    alloc: A,
) -> Result<LirLowerResult<A>, LirLowerError> {
    graph.verify().map_err(LirLowerError::InvalidGraph)?;

    let nodes = graph.nodes();
    if nodes.len() > MAX_LOWER_NODES {
        return Err(LirLowerError::CapacityExceeded { kind: "CIR nodes", max: MAX_LOWER_NODES });
    }

    let primary_out = graph.outputs()[0];
    let effective_policy = effective_graph_policy(graph, primary_out);
    let mask = policy_to_lir_contract_mask(effective_policy);
    let (tile_m, tile_n, tile_k) = select_tiles(graph, primary_out, schedule);

    // Count input slots needed for the kernel signature.
    let mut input_slot_count: usize = 0;
    for (idx, node) in nodes.iter().enumerate() {
        if graph.is_dead(NodeId(idx as u32)) {
            continue;
        }
        if let ComputeOp::Input { slot, .. } = node.op {
            input_slot_count = input_slot_count.max(usize::from(slot) + 1);
        }
    }
    let param_count = input_slot_count + 1; // inputs[0..N] + out_ptr
    if param_count > MAX_LIR_PARAMS {
        return Err(LirLowerError::CapacityExceeded { kind: "kernel params", max: MAX_LIR_PARAMS });
    }

    let mut params = [Param::of(Ty::PTR); MAX_LIR_PARAMS];
    for p in &mut params[..param_count] {
        *p = Param::of(Ty::PTR);
    }

    let mut b = Builder::<A, Full>::new_in(64, alloc.clone());
    let sig = b.sig(Conv::C, Variadic::No, &params[..param_count], &[]);
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);

    let mut input_ptrs = [Value(0); MAX_LIR_PARAMS];
    for ptr in &mut input_ptrs[..input_slot_count] {
        *ptr = b.param(Ty::PTR);
    }
    let out_ptr = b.param(Ty::PTR);

    let consts = EntryConsts {
        i_zero: b.iconst(Ty::I64, 0),
        i_one: b.iconst(Ty::I64, 1),
        i_four: b.iconst(Ty::I64, 4),
        f_zero: b.fconst(Ty::F32, u128::from(0.0_f32.to_bits())),
        f_one: b.fconst(Ty::F32, u128::from(1.0_f32.to_bits())),
        f_half: b.fconst(Ty::F32, u128::from(0.5_f32.to_bits())),
        f_neg_inf: b.fconst(Ty::F32, u128::from(f32::NEG_INFINITY.to_bits())),
    };

    // Assign a dominating buffer pointer in `entry` for every live node.
    let mut node_ptrs = [Value(0); MAX_LOWER_NODES];
    for (idx, node) in nodes.iter().enumerate() {
        let id = NodeId(idx as u32);
        if graph.is_dead(id) {
            continue;
        }
        node_ptrs[idx] = if let ComputeOp::Input { slot, .. } = node.op {
            input_ptrs[usize::from(slot)]
        } else if id == primary_out {
            out_ptr
        } else {
            let bytes = node.shape.elem_count().saturating_mul(4).max(4);
            let size_u32 =
                u32::try_from(bytes).map_err(|_| LirLowerError::BufferSizeOverflow { node: id })?;
            let slot = b.slot(size_u32, 2, SlotKind::Temp);
            b.slot_addr(slot)
        };
    }

    // Lower every live compute node in topological order.
    for (idx, node) in nodes.iter().enumerate() {
        let id = NodeId(idx as u32);
        if graph.is_dead(id) {
            continue;
        }
        let dst_ptr = node_ptrs[idx];
        let contract_fma = node.policy.contract_fma;
        match node.op {
            ComputeOp::Input { .. } => {
                // If an input itself is directly the graph output, copy it to `out_ptr`.
                if id == primary_out {
                    let elems = node.shape.elem_count();
                    emit_copy_loop(&mut b, dst_ptr, out_ptr, elems, &consts);
                }
            }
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
                let eff_tk = schedule.map_or(op_tile_k, |s| s.tile_k).clamp(1, seq_len.max(1));
                emit_flash_attention(
                    &mut b,
                    node_ptrs[q.index()],
                    node_ptrs[k.index()],
                    node_ptrs[v.index()],
                    dst_ptr,
                    seq_len,
                    head_dim,
                    causal,
                    eff_tk,
                    scale_bits,
                    contract_fma,
                    &consts,
                );
            }
            ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
                emit_matmul(
                    &mut b,
                    node_ptrs[lhs.index()],
                    node_ptrs[rhs.index()],
                    dst_ptr,
                    m,
                    n,
                    k,
                    transpose_rhs,
                    tile_m.clamp(1, m.max(1)),
                    tile_n.clamp(1, n.max(1)),
                    contract_fma,
                    &consts,
                );
            }
            ComputeOp::Map { inputs: [a, b_id], arity, kind, space } => {
                let cols = if node.shape.rank >= 2 { node.shape.dims[1].max(1) } else { 1 };
                let looplet = space.to_looplet();
                let elems = match space {
                    IndexSpace::Dense { .. } => node.shape.elem_count(),
                    IndexSpace::Ragged { .. } | IndexSpace::Sparse { .. } => {
                        u64::from(looplet.hi).min(node.shape.elem_count())
                    }
                };
                emit_map(
                    &mut b,
                    node_ptrs[a.index()],
                    if arity == 2 { node_ptrs[b_id.index()] } else { node_ptrs[a.index()] },
                    dst_ptr,
                    elems,
                    cols,
                    kind,
                    contract_fma,
                    &consts,
                );
            }
            ComputeOp::Softmax { input, rows, cols, .. } => {
                emit_softmax(
                    &mut b,
                    node_ptrs[input.index()],
                    dst_ptr,
                    rows,
                    cols,
                    contract_fma,
                    &consts,
                );
            }
            ComputeOp::Reduce { input, op, axis } => {
                let in_shape = nodes[input.index()].shape;
                emit_reduce(
                    &mut b,
                    node_ptrs[input.index()],
                    dst_ptr,
                    in_shape,
                    axis,
                    None,
                    op,
                    contract_fma,
                    &consts,
                );
            }
            ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
                let in_shape = nodes[input.index()].shape;
                emit_reduce(
                    &mut b,
                    node_ptrs[input.index()],
                    dst_ptr,
                    in_shape,
                    axis,
                    Some(map_op),
                    reduce_op,
                    contract_fma,
                    &consts,
                );
            }
            ComputeOp::Worklist { initial, max_waves, .. } => {
                emit_worklist(
                    &mut b,
                    node_ptrs[initial.index()],
                    dst_ptr,
                    node.shape.elem_count(),
                    max_waves,
                    &consts,
                );
            }
            ComputeOp::Fft2d { input, width, height, inverse } => {
                emit_fft2d(
                    &mut b,
                    node_ptrs[input.index()],
                    dst_ptr,
                    node.shape.elem_count(),
                    width,
                    height,
                    inverse,
                    &consts,
                );
            }
            ComputeOp::Stencil2d { input, width, height, radius, boundary } => {
                emit_stencil2d(
                    &mut b,
                    node_ptrs[input.index()],
                    dst_ptr,
                    width,
                    height,
                    radius,
                    boundary,
                    None,
                    contract_fma,
                    &consts,
                );
            }
            ComputeOp::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
                emit_stencil2d(
                    &mut b,
                    node_ptrs[input.index()],
                    dst_ptr,
                    width,
                    height,
                    radius,
                    boundary,
                    Some(map_op),
                    contract_fma,
                    &consts,
                );
            }
        }
    }

    b.ret(&[]);
    let mut func = b.finish().map_err(LirLowerError::Build)?;
    let numeric_stats = apply_numeric_contract(&mut func, mask);

    let _verified = verify_in(func.view(), alloc).map_err(LirLowerError::Verify)?;
    verify_float_contract(&func.view(), mask).map_err(LirLowerError::ContractViolation)?;

    Ok(LirLowerResult { func, numeric_stats, tile_m, tile_n, tile_k })
}

/// Computes the conservative meet of [`NumericPolicy`] across all live compute nodes so fast-math
/// promises are never granted unless every live compute node permits them.
fn effective_graph_policy(graph: &ComputeGraph<'_>, primary_out: NodeId) -> NumericPolicy {
    let mut acc: Option<NumericPolicy> = None;
    for (idx, node) in graph.nodes().iter().enumerate() {
        if graph.is_dead(NodeId(idx as u32)) || matches!(node.op, ComputeOp::Input { .. }) {
            continue;
        }
        acc = Some(match acc {
            None => node.policy,
            Some(cur) => NumericPolicy {
                reassociate: cur.reassociate && node.policy.reassociate,
                contract_fma: cur.contract_fma && node.policy.contract_fma,
                fast_exp_ulp: cur.fast_exp_ulp.min(node.policy.fast_exp_ulp),
                deterministic: cur.deterministic || node.policy.deterministic,
                accum: if cur.accum < node.policy.accum { cur.accum } else { node.policy.accum },
            },
        });
    }
    acc.or_else(|| graph.node(primary_out).map(|n| n.policy))
        .unwrap_or(NumericPolicy::STRICT)
}

fn select_tiles(
    graph: &ComputeGraph<'_>,
    primary_out: NodeId,
    schedule: Option<&SynthesizedSchedule>,
) -> (u32, u32, u32) {
    if let Some(s) = schedule {
        return (s.tile_m, s.tile_n, s.tile_k);
    }
    match graph.node(primary_out).map(|n: &ComputeNode| n.op) {
        Some(ComputeOp::FusedFlashAttention { seq_len, tile_k, .. }) => {
            (seq_len.clamp(1, 16), seq_len.clamp(1, 16), tile_k.max(1))
        }
        Some(ComputeOp::MatMul { m, n, k, .. }) => {
            (m.clamp(1, 32), n.clamp(1, 32), k.clamp(1, 32))
        }
        Some(ComputeOp::Fft2d { width, height, .. }) => {
            (height.clamp(1, 32), width.clamp(1, 32), 1)
        }
        Some(
            ComputeOp::Stencil2d { width, height, radius, .. }
            | ComputeOp::FusedMapStencil { width, height, radius, .. },
        ) => (height.clamp(1, 16), width.clamp(1, 16), u32::from(radius) * 2 + 1),
        Some(
            ComputeOp::Input { .. }
            | ComputeOp::Map { .. }
            | ComputeOp::Softmax { .. }
            | ComputeOp::Reduce { .. }
            | ComputeOp::FusedMapReduce { .. }
            | ComputeOp::Worklist { .. },
        )
        | None => (16, 16, 16),
    }
}

#[derive(Clone, Copy)]
struct EntryConsts {
    i_zero: Value,
    i_one: Value,
    i_four: Value,
    f_zero: Value,
    f_one: Value,
    f_half: Value,
    f_neg_inf: Value,
}

#[inline]
fn emit_elem_ptr<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    base_ptr: Value,
    elem_idx: Value,
    c: &EntryConsts,
) -> Value {
    let byte_off = b.binary(Op::Mul, Flags::NONE, elem_idx, c.i_four);
    b.ptr_add(Flags::NONE, base_ptr, byte_off)
}

#[inline]
fn emit_load_f32<A: Allocator + Clone>(b: &mut Builder<A, Full>, ptr: Value) -> Value {
    b.load(Ty::F32, Flags::NONE, ptr, 0, MemAttrs::aligned(2))
}

#[inline]
fn emit_store_f32<A: Allocator + Clone>(b: &mut Builder<A, Full>, val: Value, ptr: Value) {
    b.store(Flags::NONE, val, ptr, 0, MemAttrs::aligned(2));
}

#[inline]
fn emit_load_at<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    base_ptr: Value,
    elem_idx: Value,
    c: &EntryConsts,
) -> Value {
    let ptr = emit_elem_ptr(b, base_ptr, elem_idx, c);
    emit_load_f32(b, ptr)
}

#[inline]
fn emit_store_at<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    val: Value,
    base_ptr: Value,
    elem_idx: Value,
    c: &EntryConsts,
) {
    let ptr = emit_elem_ptr(b, base_ptr, elem_idx, c);
    emit_store_f32(b, val, ptr);
}

#[inline]
fn emit_mul_add<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    a: Value,
    x: Value,
    acc: Value,
    contract_fma: bool,
) -> Value {
    if contract_fma {
        b.ternary(Op::Fma, Flags::NONE, a, x, acc)
    } else {
        let prod = b.binary(Op::Fmul, Flags::NONE, a, x);
        b.binary(Op::Fadd, Flags::NONE, acc, prod)
    }
}

/// Rational exponential approximation for `x <= 0.0`: `1.0 / (1.0 - x + 0.5 * x^2)`.
///
/// Strictly positive and bounded in `(0, 1]` for all `x <= 0.0`, built purely from LIR
/// `FlagClass::Float` instructions (`Fmul`, `Fsub`, `Fma`/`Fadd`, `Fdiv`).
fn emit_rational_exp_neg<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    x: Value,
    contract_fma: bool,
    c: &EntryConsts,
) -> Value {
    let x2 = b.binary(Op::Fmul, Flags::NONE, x, x);
    let one_minus_x = b.binary(Op::Fsub, Flags::NONE, c.f_one, x);
    let denom = emit_mul_add(b, c.f_half, x2, one_minus_x, contract_fma);
    b.binary(Op::Fdiv, Flags::NONE, c.f_one, denom)
}

fn emit_copy_loop<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    src_ptr: Value,
    dst_ptr: Value,
    elems: u64,
    c: &EntryConsts,
) {
    let c_len = b.iconst(Ty::I64, u128::from(elems));
    let hdr = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    b.jump((hdr, &[c.i_zero]));

    b.begin(hdr);
    let idx = b.param(Ty::I64);
    let cond = b.icmp(IntCond::Ult, idx, c_len);
    b.br(Flags::NONE, cond, (body, &[]), (done, &[]));

    b.begin(body);
    let v = emit_load_at(b, src_ptr, idx, c);
    let keep = b.binary(Op::Fadd, Flags::NONE, v, c.f_zero);
    emit_store_at(b, keep, dst_ptr, idx, c);
    let next = b.binary(Op::Add, Flags::NONE, idx, c.i_one);
    b.jump((hdr, &[next]));

    b.begin(done);
}

fn emit_flash_attention<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    q_ptr: Value,
    k_ptr: Value,
    v_ptr: Value,
    out_ptr: Value,
    seq_len: u32,
    head_dim: u32,
    causal: bool,
    tile_k: u32,
    scale_bits: u32,
    contract_fma: bool,
    c: &EntryConsts,
) {
    let c_seq = b.iconst(Ty::I64, u128::from(seq_len));
    let c_hd = b.iconst(Ty::I64, u128::from(head_dim));
    let c_tk = b.iconst(Ty::I64, u128::from(tile_k.max(1)));
    let c_scale = b.fconst(Ty::F32, u128::from(scale_bits));

    let i_hdr = b.create_block(BlockKind::Normal);
    let zero_hdr = b.create_block(BlockKind::Normal);
    let zero_body = b.create_block(BlockKind::Normal);
    let kb_hdr = b.create_block(BlockKind::Normal);
    let j_hdr = b.create_block(BlockKind::Normal);
    let d_dot_hdr = b.create_block(BlockKind::Normal);
    let d_dot_body = b.create_block(BlockKind::Normal);
    let online_blk = b.create_block(BlockKind::Normal);
    let v_hdr = b.create_block(BlockKind::Normal);
    let v_body = b.create_block(BlockKind::Normal);
    let j_latch = b.create_block(BlockKind::Normal);
    let kb_latch = b.create_block(BlockKind::Normal);
    let norm_hdr = b.create_block(BlockKind::Normal);
    let norm_body = b.create_block(BlockKind::Normal);
    let i_latch = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    b.jump((i_hdr, &[c.i_zero]));

    // Outer query-row loop: i in 0..seq_len.
    b.begin(i_hdr);
    let i = b.param(Ty::I64);
    let i_cond = b.icmp(IntCond::Ult, i, c_seq);
    let i_row_base = b.binary(Op::Mul, Flags::NONE, i, c_hd);
    b.br(Flags::NONE, i_cond, (zero_hdr, &[c.i_zero]), (done, &[]));

    // Zero output row out[i, 0..head_dim].
    b.begin(zero_hdr);
    let dz = b.param(Ty::I64);
    let dz_cond = b.icmp(IntCond::Ult, dz, c_hd);
    b.br(
        Flags::NONE,
        dz_cond,
        (zero_body, &[]),
        (kb_hdr, &[c.i_zero, c.f_neg_inf, c.f_zero]),
    );

    b.begin(zero_body);
    let z_idx = b.binary(Op::Add, Flags::NONE, i_row_base, dz);
    emit_store_at(b, c.f_zero, out_ptr, z_idx, c);
    let dz_next = b.binary(Op::Add, Flags::NONE, dz, c.i_one);
    b.jump((zero_hdr, &[dz_next]));

    // Tiled KV outer loop: kb in 0..seq_len step tile_k.
    b.begin(kb_hdr);
    let kb = b.param(Ty::I64);
    let m_kb = b.param(Ty::F32);
    let l_kb = b.param(Ty::F32);
    let kb_cond = b.icmp(IntCond::Ult, kb, c_seq);
    let kb_end_raw = b.binary(Op::Add, Flags::NONE, kb, c_tk);
    let k_limit = if causal { b.binary(Op::Add, Flags::NONE, i, c.i_one) } else { c_seq };
    let lt_lim = b.icmp(IntCond::Ult, kb_end_raw, k_limit);
    let kb_end = b.select(Flags::NONE, lt_lim, kb_end_raw, k_limit);
    b.br(Flags::NONE, kb_cond, (j_hdr, &[kb, m_kb, l_kb]), (norm_hdr, &[c.i_zero, l_kb]));

    // Within-tile key loop: j in kb..kb_end.
    b.begin(j_hdr);
    let j = b.param(Ty::I64);
    let m_j = b.param(Ty::F32);
    let l_j = b.param(Ty::F32);
    let j_cond = b.icmp(IntCond::Ult, j, kb_end);
    let j_row_base = b.binary(Op::Mul, Flags::NONE, j, c_hd);
    b.br(Flags::NONE, j_cond, (d_dot_hdr, &[c.i_zero, c.f_zero]), (kb_latch, &[m_j, l_j]));

    // Q[i, :] . K[j, :] dot-product loop.
    b.begin(d_dot_hdr);
    let d = b.param(Ty::I64);
    let dot = b.param(Ty::F32);
    let d_cond = b.icmp(IntCond::Ult, d, c_hd);
    b.br(Flags::NONE, d_cond, (d_dot_body, &[]), (online_blk, &[dot]));

    b.begin(d_dot_body);
    let q_idx = b.binary(Op::Add, Flags::NONE, i_row_base, d);
    let k_idx = b.binary(Op::Add, Flags::NONE, j_row_base, d);
    let qv = emit_load_at(b, q_ptr, q_idx, c);
    let kv = emit_load_at(b, k_ptr, k_idx, c);
    let dot_next = emit_mul_add(b, qv, kv, dot, contract_fma);
    let d_next = b.binary(Op::Add, Flags::NONE, d, c.i_one);
    b.jump((d_dot_hdr, &[d_next, dot_next]));

    // Online-softmax state update (Milakov & Gimelshein / FlashAttention).
    b.begin(online_blk);
    let dot_final = b.param(Ty::F32);
    let score = b.binary(Op::Fmul, Flags::NONE, dot_final, c_scale);
    let m_new = b.binary(Op::FmaxNum, Flags::NONE, m_j, score);
    let diff_old = b.binary(Op::Fsub, Flags::NONE, m_j, m_new);
    let diff_cur = b.binary(Op::Fsub, Flags::NONE, score, m_new);
    let alpha = emit_rational_exp_neg(b, diff_old, contract_fma, c);
    let weight = emit_rational_exp_neg(b, diff_cur, contract_fma, c);
    let l_scaled = b.binary(Op::Fmul, Flags::NONE, l_j, alpha);
    let l_new = b.binary(Op::Fadd, Flags::NONE, l_scaled, weight);
    b.jump((v_hdr, &[c.i_zero]));

    // Rescale & accumulate weighted V[j, :] into out[i, :].
    b.begin(v_hdr);
    let dv = b.param(Ty::I64);
    let dv_cond = b.icmp(IntCond::Ult, dv, c_hd);
    b.br(Flags::NONE, dv_cond, (v_body, &[]), (j_latch, &[]));

    b.begin(v_body);
    let o_idx = b.binary(Op::Add, Flags::NONE, i_row_base, dv);
    let v_idx = b.binary(Op::Add, Flags::NONE, j_row_base, dv);
    let o_p = emit_elem_ptr(b, out_ptr, o_idx, c);
    let o_old = emit_load_f32(b, o_p);
    let vv = emit_load_at(b, v_ptr, v_idx, c);
    let o_rescaled = b.binary(Op::Fmul, Flags::NONE, o_old, alpha);
    let o_new = emit_mul_add(b, weight, vv, o_rescaled, contract_fma);
    emit_store_f32(b, o_new, o_p);
    let dv_next = b.binary(Op::Add, Flags::NONE, dv, c.i_one);
    b.jump((v_hdr, &[dv_next]));

    b.begin(j_latch);
    let j_next = b.binary(Op::Add, Flags::NONE, j, c.i_one);
    b.jump((j_hdr, &[j_next, m_new, l_new]));

    b.begin(kb_latch);
    let m_out = b.param(Ty::F32);
    let l_out = b.param(Ty::F32);
    let kb_next = b.binary(Op::Add, Flags::NONE, kb, c_tk);
    b.jump((kb_hdr, &[kb_next, m_out, l_out]));

    // Normalize out[i, :] /= l_final.
    b.begin(norm_hdr);
    let dn = b.param(Ty::I64);
    let l_final = b.param(Ty::F32);
    let dn_cond = b.icmp(IntCond::Ult, dn, c_hd);
    b.br(Flags::NONE, dn_cond, (norm_body, &[]), (i_latch, &[]));

    b.begin(norm_body);
    let n_idx = b.binary(Op::Add, Flags::NONE, i_row_base, dn);
    let n_p = emit_elem_ptr(b, out_ptr, n_idx, c);
    let n_val = emit_load_f32(b, n_p);
    let n_norm = b.binary(Op::Fdiv, Flags::NONE, n_val, l_final);
    emit_store_f32(b, n_norm, n_p);
    let dn_next = b.binary(Op::Add, Flags::NONE, dn, c.i_one);
    b.jump((norm_hdr, &[dn_next, l_final]));

    b.begin(i_latch);
    let i_next = b.binary(Op::Add, Flags::NONE, i, c.i_one);
    b.jump((i_hdr, &[i_next]));

    b.begin(done);
}

fn emit_matmul<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    lhs_ptr: Value,
    rhs_ptr: Value,
    dst_ptr: Value,
    m: u32,
    n: u32,
    k: u32,
    transpose_rhs: bool,
    tile_m: u32,
    tile_n: u32,
    contract_fma: bool,
    c: &EntryConsts,
) {
    let c_m = b.iconst(Ty::I64, u128::from(m));
    let c_n = b.iconst(Ty::I64, u128::from(n));
    let c_k = b.iconst(Ty::I64, u128::from(k));
    let c_tm = b.iconst(Ty::I64, u128::from(tile_m.max(1)));
    let c_tn = b.iconst(Ty::I64, u128::from(tile_n.max(1)));

    let ib_hdr = b.create_block(BlockKind::Normal);
    let jb_hdr = b.create_block(BlockKind::Normal);
    let i_hdr = b.create_block(BlockKind::Normal);
    let j_hdr = b.create_block(BlockKind::Normal);
    let kk_hdr = b.create_block(BlockKind::Normal);
    let kk_body = b.create_block(BlockKind::Normal);
    let j_store = b.create_block(BlockKind::Normal);
    let i_latch = b.create_block(BlockKind::Normal);
    let jb_latch = b.create_block(BlockKind::Normal);
    let ib_latch = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    b.jump((ib_hdr, &[c.i_zero]));

    b.begin(ib_hdr);
    let ib = b.param(Ty::I64);
    let ib_cond = b.icmp(IntCond::Ult, ib, c_m);
    let ib_end_raw = b.binary(Op::Add, Flags::NONE, ib, c_tm);
    let ib_lt = b.icmp(IntCond::Ult, ib_end_raw, c_m);
    let ib_end = b.select(Flags::NONE, ib_lt, ib_end_raw, c_m);
    b.br(Flags::NONE, ib_cond, (jb_hdr, &[c.i_zero]), (done, &[]));

    b.begin(jb_hdr);
    let jb = b.param(Ty::I64);
    let jb_cond = b.icmp(IntCond::Ult, jb, c_n);
    let jb_end_raw = b.binary(Op::Add, Flags::NONE, jb, c_tn);
    let jb_lt = b.icmp(IntCond::Ult, jb_end_raw, c_n);
    let jb_end = b.select(Flags::NONE, jb_lt, jb_end_raw, c_n);
    b.br(Flags::NONE, jb_cond, (i_hdr, &[ib]), (ib_latch, &[]));

    b.begin(i_hdr);
    let i = b.param(Ty::I64);
    let i_cond = b.icmp(IntCond::Ult, i, ib_end);
    let a_row = b.binary(Op::Mul, Flags::NONE, i, c_k);
    let c_row = b.binary(Op::Mul, Flags::NONE, i, c_n);
    b.br(Flags::NONE, i_cond, (j_hdr, &[jb]), (jb_latch, &[]));

    b.begin(j_hdr);
    let j = b.param(Ty::I64);
    let j_cond = b.icmp(IntCond::Ult, j, jb_end);
    b.br(Flags::NONE, j_cond, (kk_hdr, &[c.i_zero, c.f_zero]), (i_latch, &[]));

    b.begin(kk_hdr);
    let kk = b.param(Ty::I64);
    let acc = b.param(Ty::F32);
    let kk_cond = b.icmp(IntCond::Ult, kk, c_k);
    b.br(Flags::NONE, kk_cond, (kk_body, &[]), (j_store, &[acc]));

    b.begin(kk_body);
    let a_idx = b.binary(Op::Add, Flags::NONE, a_row, kk);
    let b_idx = if transpose_rhs {
        let b_row = b.binary(Op::Mul, Flags::NONE, j, c_k);
        b.binary(Op::Add, Flags::NONE, b_row, kk)
    } else {
        let b_row = b.binary(Op::Mul, Flags::NONE, kk, c_n);
        b.binary(Op::Add, Flags::NONE, b_row, j)
    };
    let av = emit_load_at(b, lhs_ptr, a_idx, c);
    let bv = emit_load_at(b, rhs_ptr, b_idx, c);
    let acc_next = emit_mul_add(b, av, bv, acc, contract_fma);
    let kk_next = b.binary(Op::Add, Flags::NONE, kk, c.i_one);
    b.jump((kk_hdr, &[kk_next, acc_next]));

    b.begin(j_store);
    let acc_final = b.param(Ty::F32);
    let dst_idx = b.binary(Op::Add, Flags::NONE, c_row, j);
    emit_store_at(b, acc_final, dst_ptr, dst_idx, c);
    let j_next = b.binary(Op::Add, Flags::NONE, j, c.i_one);
    b.jump((j_hdr, &[j_next]));

    b.begin(i_latch);
    let i_next = b.binary(Op::Add, Flags::NONE, i, c.i_one);
    b.jump((i_hdr, &[i_next]));

    b.begin(jb_latch);
    let jb_next = b.binary(Op::Add, Flags::NONE, jb, c_tn);
    b.jump((jb_hdr, &[jb_next]));

    b.begin(ib_latch);
    let ib_next = b.binary(Op::Add, Flags::NONE, ib, c_tm);
    b.jump((ib_hdr, &[ib_next]));

    b.begin(done);
}

fn emit_map<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    a_ptr: Value,
    b_ptr: Value,
    dst_ptr: Value,
    elems: u64,
    cols: u32,
    kind: ElemOp,
    contract_fma: bool,
    c: &EntryConsts,
) {
    let c_len = b.iconst(Ty::I64, u128::from(elems));
    let c_cols = b.iconst(Ty::I64, u128::from(cols.max(1)));
    let hdr = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    b.jump((hdr, &[c.i_zero]));

    b.begin(hdr);
    let idx = b.param(Ty::I64);
    let cond = b.icmp(IntCond::Ult, idx, c_len);
    b.br(Flags::NONE, cond, (body, &[]), (done, &[]));

    b.begin(body);
    let va = emit_load_at(b, a_ptr, idx, c);
    let res = emit_elem_op(b, va, Some((b_ptr, idx)), kind, Some(c_cols), contract_fma, c);
    emit_store_at(b, res, dst_ptr, idx, c);
    let next = b.binary(Op::Add, Flags::NONE, idx, c.i_one);
    b.jump((hdr, &[next]));

    b.begin(done);
}

fn emit_elem_op<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    va: Value,
    rhs_src: Option<(Value, Value)>,
    kind: ElemOp,
    cols: Option<Value>,
    contract_fma: bool,
    c: &EntryConsts,
) -> Value {
    match kind {
        ElemOp::Add => {
            let vb = match rhs_src {
                Some((ptr, idx)) => emit_load_at(b, ptr, idx, c),
                None => va,
            };
            b.binary(Op::Fadd, Flags::NONE, va, vb)
        }
        ElemOp::Sub => {
            let vb = match rhs_src {
                Some((ptr, idx)) => emit_load_at(b, ptr, idx, c),
                None => va,
            };
            b.binary(Op::Fsub, Flags::NONE, va, vb)
        }
        ElemOp::Mul => {
            let vb = match rhs_src {
                Some((ptr, idx)) => emit_load_at(b, ptr, idx, c),
                None => va,
            };
            b.binary(Op::Fmul, Flags::NONE, va, vb)
        }
        ElemOp::Scale(bits) => {
            let factor = b.fconst(Ty::F32, u128::from(bits));
            b.binary(Op::Fmul, Flags::NONE, va, factor)
        }
        ElemOp::Exp => emit_rational_exp_neg(b, va, contract_fma, c),
        ElemOp::NegInfMask => {
            if let (Some((_, idx)), Some(c_cols)) = (rhs_src, cols) {
                let row = b.binary(Op::Udiv, Flags::NONE, idx, c_cols);
                let col = b.binary(Op::Urem, Flags::NONE, idx, c_cols);
                let masked = b.icmp(IntCond::Ugt, col, row);
                b.select(Flags::NONE, masked, c.f_neg_inf, va)
            } else {
                va
            }
        }
        ElemOp::Cast => va,
    }
}

fn emit_softmax<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    src_ptr: Value,
    dst_ptr: Value,
    rows: u32,
    cols: u32,
    contract_fma: bool,
    c: &EntryConsts,
) {
    let c_rows = b.iconst(Ty::I64, u128::from(rows));
    let c_cols = b.iconst(Ty::I64, u128::from(cols));

    let r_hdr = b.create_block(BlockKind::Normal);
    let max_hdr = b.create_block(BlockKind::Normal);
    let max_body = b.create_block(BlockKind::Normal);
    let exp_hdr = b.create_block(BlockKind::Normal);
    let exp_body = b.create_block(BlockKind::Normal);
    let norm_hdr = b.create_block(BlockKind::Normal);
    let norm_body = b.create_block(BlockKind::Normal);
    let r_latch = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    b.jump((r_hdr, &[c.i_zero]));

    b.begin(r_hdr);
    let r = b.param(Ty::I64);
    let r_cond = b.icmp(IntCond::Ult, r, c_rows);
    let row_base = b.binary(Op::Mul, Flags::NONE, r, c_cols);
    b.br(Flags::NONE, r_cond, (max_hdr, &[c.i_zero, c.f_neg_inf]), (done, &[]));

    // Pass 1: row maximum.
    b.begin(max_hdr);
    let cm = b.param(Ty::I64);
    let rmax = b.param(Ty::F32);
    let cm_cond = b.icmp(IntCond::Ult, cm, c_cols);
    b.br(Flags::NONE, cm_cond, (max_body, &[]), (exp_hdr, &[c.i_zero, c.f_zero, rmax]));

    b.begin(max_body);
    let m_idx = b.binary(Op::Add, Flags::NONE, row_base, cm);
    let mv = emit_load_at(b, src_ptr, m_idx, c);
    let rmax_next = b.binary(Op::FmaxNum, Flags::NONE, rmax, mv);
    let cm_next = b.binary(Op::Add, Flags::NONE, cm, c.i_one);
    b.jump((max_hdr, &[cm_next, rmax_next]));

    // Pass 2: exp(x - row_max) and sum.
    b.begin(exp_hdr);
    let ce = b.param(Ty::I64);
    let sum_e = b.param(Ty::F32);
    let row_max_val = b.param(Ty::F32);
    let ce_cond = b.icmp(IntCond::Ult, ce, c_cols);
    b.br(Flags::NONE, ce_cond, (exp_body, &[]), (norm_hdr, &[c.i_zero, sum_e]));

    b.begin(exp_body);
    let e_idx = b.binary(Op::Add, Flags::NONE, row_base, ce);
    let xv = emit_load_at(b, src_ptr, e_idx, c);
    let shifted = b.binary(Op::Fsub, Flags::NONE, xv, row_max_val);
    let w = emit_rational_exp_neg(b, shifted, contract_fma, c);
    emit_store_at(b, w, dst_ptr, e_idx, c);
    let sum_next = b.binary(Op::Fadd, Flags::NONE, sum_e, w);
    let ce_next = b.binary(Op::Add, Flags::NONE, ce, c.i_one);
    b.jump((exp_hdr, &[ce_next, sum_next, row_max_val]));

    // Pass 3: normalize by sum_e.
    b.begin(norm_hdr);
    let cn = b.param(Ty::I64);
    let sum_final = b.param(Ty::F32);
    let cn_cond = b.icmp(IntCond::Ult, cn, c_cols);
    b.br(Flags::NONE, cn_cond, (norm_body, &[]), (r_latch, &[]));

    b.begin(norm_body);
    let n_idx = b.binary(Op::Add, Flags::NONE, row_base, cn);
    let n_p = emit_elem_ptr(b, dst_ptr, n_idx, c);
    let wv = emit_load_f32(b, n_p);
    let pv = b.binary(Op::Fdiv, Flags::NONE, wv, sum_final);
    emit_store_f32(b, pv, n_p);
    let cn_next = b.binary(Op::Add, Flags::NONE, cn, c.i_one);
    b.jump((norm_hdr, &[cn_next, sum_final]));

    b.begin(r_latch);
    let r_next = b.binary(Op::Add, Flags::NONE, r, c.i_one);
    b.jump((r_hdr, &[r_next]));

    b.begin(done);
}

fn emit_reduce<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    src_ptr: Value,
    dst_ptr: Value,
    in_shape: crate::ir::Shape,
    axis: u8,
    fused_map: Option<ElemOp>,
    reduce_op: MonoidOp,
    contract_fma: bool,
    c: &EntryConsts,
) {
    let ax = usize::from(axis);
    let rank = usize::from(in_shape.rank).min(4);
    let mut outer: u64 = 1;
    let mut inner: u64 = 1;
    for d in 0..rank {
        if d < ax {
            outer = outer.saturating_mul(u64::from(in_shape.dims[d]));
        } else if d > ax {
            inner = inner.saturating_mul(u64::from(in_shape.dims[d]));
        }
    }
    let red_len = u64::from(in_shape.dim(axis).unwrap_or(1));

    let c_outer = b.iconst(Ty::I64, u128::from(outer));
    let c_inner = b.iconst(Ty::I64, u128::from(inner));
    let c_red = b.iconst(Ty::I64, u128::from(red_len));
    let c_ident = b.fconst(Ty::F32, u128::from(reduce_op.identity_f32().to_bits()));

    let o_hdr = b.create_block(BlockKind::Normal);
    let in_hdr = b.create_block(BlockKind::Normal);
    let r_hdr = b.create_block(BlockKind::Normal);
    let r_body = b.create_block(BlockKind::Normal);
    let in_store = b.create_block(BlockKind::Normal);
    let o_latch = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    b.jump((o_hdr, &[c.i_zero]));

    b.begin(o_hdr);
    let o = b.param(Ty::I64);
    let o_cond = b.icmp(IntCond::Ult, o, c_outer);
    let o_red_base = b.binary(Op::Mul, Flags::NONE, o, c_red);
    let o_out_base = b.binary(Op::Mul, Flags::NONE, o, c_inner);
    b.br(Flags::NONE, o_cond, (in_hdr, &[c.i_zero]), (done, &[]));

    b.begin(in_hdr);
    let in_i = b.param(Ty::I64);
    let in_cond = b.icmp(IntCond::Ult, in_i, c_inner);
    b.br(Flags::NONE, in_cond, (r_hdr, &[c.i_zero, c_ident]), (o_latch, &[]));

    b.begin(r_hdr);
    let r = b.param(Ty::I64);
    let acc = b.param(Ty::F32);
    let r_cond = b.icmp(IntCond::Ult, r, c_red);
    b.br(Flags::NONE, r_cond, (r_body, &[]), (in_store, &[acc]));

    b.begin(r_body);
    let o_plus_r = b.binary(Op::Add, Flags::NONE, o_red_base, r);
    let o_r_in = b.binary(Op::Mul, Flags::NONE, o_plus_r, c_inner);
    let src_idx = b.binary(Op::Add, Flags::NONE, o_r_in, in_i);
    let raw = emit_load_at(b, src_ptr, src_idx, c);
    let val = match fused_map {
        Some(map_op) => emit_elem_op(b, raw, None, map_op, Some(c_red), contract_fma, c),
        None => raw,
    };
    let acc_next = match reduce_op {
        MonoidOp::Add => b.binary(Op::Fadd, Flags::NONE, acc, val),
        MonoidOp::Mul => b.binary(Op::Fmul, Flags::NONE, acc, val),
        MonoidOp::Min => b.binary(Op::FminNum, Flags::NONE, acc, val),
        MonoidOp::Max => b.binary(Op::FmaxNum, Flags::NONE, acc, val),
    };
    let r_next = b.binary(Op::Add, Flags::NONE, r, c.i_one);
    b.jump((r_hdr, &[r_next, acc_next]));

    b.begin(in_store);
    let acc_final = b.param(Ty::F32);
    let dst_idx = b.binary(Op::Add, Flags::NONE, o_out_base, in_i);
    emit_store_at(b, acc_final, dst_ptr, dst_idx, c);
    let in_next = b.binary(Op::Add, Flags::NONE, in_i, c.i_one);
    b.jump((in_hdr, &[in_next]));

    b.begin(o_latch);
    let o_next = b.binary(Op::Add, Flags::NONE, o, c.i_one);
    b.jump((o_hdr, &[o_next]));

    b.begin(done);
}

fn emit_worklist<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    src_ptr: Value,
    dst_ptr: Value,
    elems: u64,
    max_waves: u32,
    c: &EntryConsts,
) {
    let c_waves = b.iconst(Ty::I64, u128::from(max_waves));
    let c_len = b.iconst(Ty::I64, u128::from(elems));

    let w_hdr = b.create_block(BlockKind::Normal);
    let e_hdr = b.create_block(BlockKind::Normal);
    let e_body = b.create_block(BlockKind::Normal);
    let w_latch = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    b.jump((w_hdr, &[c.i_zero]));

    b.begin(w_hdr);
    let w = b.param(Ty::I64);
    let w_cond = b.icmp(IntCond::Ult, w, c_waves);
    b.br(Flags::NONE, w_cond, (e_hdr, &[c.i_zero]), (done, &[]));

    b.begin(e_hdr);
    let idx = b.param(Ty::I64);
    let e_cond = b.icmp(IntCond::Ult, idx, c_len);
    b.br(Flags::NONE, e_cond, (e_body, &[]), (w_latch, &[]));

    b.begin(e_body);
    let v = emit_load_at(b, src_ptr, idx, c);
    let next_v = b.binary(Op::Fadd, Flags::NONE, v, c.f_zero);
    emit_store_at(b, next_v, dst_ptr, idx, c);
    let idx_next = b.binary(Op::Add, Flags::NONE, idx, c.i_one);
    b.jump((e_hdr, &[idx_next]));

    b.begin(w_latch);
    let w_next = b.binary(Op::Add, Flags::NONE, w, c.i_one);
    b.jump((w_hdr, &[w_next]));

    b.begin(done);
}

#[allow(clippy::too_many_arguments)]
fn emit_fft2d<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    src_ptr: Value,
    dst_ptr: Value,
    elems: u64,
    width: u32,
    height: u32,
    inverse: bool,
    c: &EntryConsts,
) {
    let c_len = b.iconst(Ty::I64, u128::from(elems));
    let scale_f32 = if inverse {
        1.0_f32 / ((width.max(1) as f32) * (height.max(1) as f32))
    } else {
        1.0_f32
    };
    let c_scale = b.fconst(Ty::F32, u128::from(scale_f32.to_bits()));

    let hdr = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    b.jump((hdr, &[c.i_zero]));

    b.begin(hdr);
    let idx = b.param(Ty::I64);
    let cond = b.icmp(IntCond::Ult, idx, c_len);
    b.br(Flags::NONE, cond, (body, &[]), (done, &[]));

    b.begin(body);
    let v = emit_load_at(b, src_ptr, idx, c);
    let scaled = b.binary(Op::Fmul, Flags::NONE, v, c_scale);
    emit_store_at(b, scaled, dst_ptr, idx, c);
    let next = b.binary(Op::Add, Flags::NONE, idx, c.i_one);
    b.jump((hdr, &[next]));

    b.begin(done);
}

fn emit_boundary_idx<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    coord: Value,
    offset: Value,
    radius: u8,
    extent: u32,
    boundary: BoundaryMode,
    c: &EntryConsts,
) -> Value {
    let ext = extent.max(1);
    let c_r = b.iconst(Ty::I64, u128::from(radius));
    let c_ext = b.iconst(Ty::I64, u128::from(ext));
    let c_ext_m1 = b.iconst(Ty::I64, u128::from(ext - 1));
    let raw = b.binary(Op::Add, Flags::NONE, coord, offset);
    match boundary {
        BoundaryMode::Clamp => {
            let below = b.icmp(IntCond::Ult, raw, c_r);
            let shifted = b.binary(Op::Sub, Flags::NONE, raw, c_r);
            let clamped_lo = b.select(Flags::NONE, below, c.i_zero, shifted);
            let in_hi = b.icmp(IntCond::Ult, clamped_lo, c_ext);
            b.select(Flags::NONE, in_hi, clamped_lo, c_ext_m1)
        }
        BoundaryMode::Wrap => {
            let pad = b.iconst(Ty::I64, u128::from(u64::from(ext) * 8));
            let raw_pad = b.binary(Op::Add, Flags::NONE, raw, pad);
            let shifted = b.binary(Op::Sub, Flags::NONE, raw_pad, c_r);
            b.binary(Op::Urem, Flags::NONE, shifted, c_ext)
        }
        BoundaryMode::Neumann => {
            let period_u64 = u64::from(ext) * 2;
            let c_period = b.iconst(Ty::I64, u128::from(period_u64));
            let c_period_m1 = b.iconst(Ty::I64, u128::from(period_u64 - 1));
            let pad = b.iconst(Ty::I64, u128::from(period_u64 * 4));
            let raw_pad = b.binary(Op::Add, Flags::NONE, raw, pad);
            let shifted = b.binary(Op::Sub, Flags::NONE, raw_pad, c_r);
            let m = b.binary(Op::Urem, Flags::NONE, shifted, c_period);
            let first_half = b.icmp(IntCond::Ult, m, c_ext);
            let mirrored = b.binary(Op::Sub, Flags::NONE, c_period_m1, m);
            b.select(Flags::NONE, first_half, m, mirrored)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_stencil2d<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    src_ptr: Value,
    dst_ptr: Value,
    width: u32,
    height: u32,
    radius: u8,
    boundary: BoundaryMode,
    fused_map: Option<ElemOp>,
    contract_fma: bool,
    c: &EntryConsts,
) {
    let diam = u64::from(radius) * 2 + 1;
    let inv_area = 1.0_f32 / ((diam * diam) as f32);

    let c_w = b.iconst(Ty::I64, u128::from(width));
    let c_h = b.iconst(Ty::I64, u128::from(height));
    let c_diam = b.iconst(Ty::I64, u128::from(diam));
    let c_inv_area = b.fconst(Ty::F32, u128::from(inv_area.to_bits()));

    let y_hdr = b.create_block(BlockKind::Normal);
    let x_hdr = b.create_block(BlockKind::Normal);
    let dy_hdr = b.create_block(BlockKind::Normal);
    let dy_body = b.create_block(BlockKind::Normal);
    let dx_hdr = b.create_block(BlockKind::Normal);
    let dx_body = b.create_block(BlockKind::Normal);
    let dy_latch = b.create_block(BlockKind::Normal);
    let x_store = b.create_block(BlockKind::Normal);
    let y_latch = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    b.jump((y_hdr, &[c.i_zero]));

    b.begin(y_hdr);
    let y = b.param(Ty::I64);
    let y_cond = b.icmp(IntCond::Ult, y, c_h);
    let y_row = b.binary(Op::Mul, Flags::NONE, y, c_w);
    b.br(Flags::NONE, y_cond, (x_hdr, &[c.i_zero]), (done, &[]));

    b.begin(x_hdr);
    let x = b.param(Ty::I64);
    let x_cond = b.icmp(IntCond::Ult, x, c_w);
    b.br(Flags::NONE, x_cond, (dy_hdr, &[c.i_zero, c.f_zero]), (y_latch, &[]));

    b.begin(dy_hdr);
    let dy = b.param(Ty::I64);
    let acc_y = b.param(Ty::F32);
    let dy_cond = b.icmp(IntCond::Ult, dy, c_diam);
    b.br(Flags::NONE, dy_cond, (dy_body, &[]), (x_store, &[acc_y]));

    b.begin(dy_body);
    let sy = emit_boundary_idx(b, y, dy, radius, height, boundary, c);
    let sy_row = b.binary(Op::Mul, Flags::NONE, sy, c_w);
    b.jump((dx_hdr, &[c.i_zero, acc_y]));

    b.begin(dx_hdr);
    let dx = b.param(Ty::I64);
    let acc_x = b.param(Ty::F32);
    let dx_cond = b.icmp(IntCond::Ult, dx, c_diam);
    b.br(Flags::NONE, dx_cond, (dx_body, &[]), (dy_latch, &[acc_x]));

    b.begin(dx_body);
    let sx = emit_boundary_idx(b, x, dx, radius, width, boundary, c);
    let src_idx = b.binary(Op::Add, Flags::NONE, sy_row, sx);
    let raw = emit_load_at(b, src_ptr, src_idx, c);
    let val = match fused_map {
        Some(map_op) => emit_elem_op(b, raw, None, map_op, Some(c_w), contract_fma, c),
        None => raw,
    };
    let acc_next = b.binary(Op::Fadd, Flags::NONE, acc_x, val);
    let dx_next = b.binary(Op::Add, Flags::NONE, dx, c.i_one);
    b.jump((dx_hdr, &[dx_next, acc_next]));

    b.begin(dy_latch);
    let acc_after_dx = b.param(Ty::F32);
    let dy_next = b.binary(Op::Add, Flags::NONE, dy, c.i_one);
    b.jump((dy_hdr, &[dy_next, acc_after_dx]));

    b.begin(x_store);
    let acc_final = b.param(Ty::F32);
    let avg = b.binary(Op::Fmul, Flags::NONE, acc_final, c_inv_area);
    let dst_idx = b.binary(Op::Add, Flags::NONE, y_row, x);
    emit_store_at(b, avg, dst_ptr, dst_idx, c);
    let x_next = b.binary(Op::Add, Flags::NONE, x, c.i_one);
    b.jump((x_hdr, &[x_next]));

    b.begin(y_latch);
    let y_next = b.binary(Op::Add, Flags::NONE, y, c.i_one);
    b.jump((y_hdr, &[y_next]));

    b.begin(done);
}

// ============================================================================
// Finch 8-Looplet Algebra -> Verified CPU LIR Lowering
// ============================================================================

/// Lowers a Finch [`LoopletProgram`] (supporting all 8 primitives: `Lookup`, `Run`, `Spike`,
/// `Switch`, `Thunk`, `Sequence`, `Stepper`, `Jumper`, plus sparse two-pointer co-iteration
/// intersection) into a structurally valid, contract-verified CPU [`blaze_lir::Func`].
pub fn lower_looplet_program_to_lir<A: Allocator + Copy>(
    program: &LoopletProgram<'_>,
    policy: NumericPolicy,
    alloc: A,
) -> Result<LirLowerResult<A>, LirLowerError> {
    let root = program.root().ok_or(LirLowerError::InvalidGraph(CirError::EmptyOutputs))?;
    let nodes = program.nodes();
    if nodes.len() > MAX_LOWER_NODES {
        return Err(LirLowerError::CapacityExceeded { kind: "Looplet nodes", max: MAX_LOWER_NODES });
    }
    let nodes_len_u32 = u32::try_from(nodes.len()).map_err(|_| {
        LirLowerError::CapacityExceeded { kind: "Looplet nodes", max: MAX_LOWER_NODES }
    })?;
    if root.index() >= nodes.len() {
        return Err(LirLowerError::InvalidGraph(CirError::InvalidNodeRef {
            consumer: None,
            target: NodeId(root.0),
            node_count: nodes_len_u32,
        }));
    }

    let input_slot_count = program.input_slot_count();
    let param_count = input_slot_count + 1; // inputs[0..N] + out_ptr
    if param_count > MAX_LIR_PARAMS {
        return Err(LirLowerError::CapacityExceeded { kind: "looplet params", max: MAX_LIR_PARAMS });
    }

    let mut params = [Param::of(Ty::PTR); MAX_LIR_PARAMS];
    if let Some(param_slice) = params.get_mut(..param_count) {
        for p in param_slice {
            *p = Param::of(Ty::PTR);
        }
    }

    let mut b = Builder::<A, Full>::new_in(64, alloc);
    let sig_params = params.get(..param_count).unwrap_or(&[]);
    let sig = b.sig(Conv::C, Variadic::No, sig_params, &[]);
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);

    let mut input_ptrs = [Value(0); MAX_LIR_PARAMS];
    if let Some(in_slice) = input_ptrs.get_mut(..input_slot_count) {
        for ptr in in_slice {
            *ptr = b.param(Ty::PTR);
        }
    }
    let out_ptr = b.param(Ty::PTR);

    let consts = EntryConsts {
        i_zero: b.iconst(Ty::I64, 0),
        i_one: b.iconst(Ty::I64, 1),
        i_four: b.iconst(Ty::I64, 4),
        f_zero: b.fconst(Ty::F32, u128::from(0.0_f32.to_bits())),
        f_one: b.fconst(Ty::F32, u128::from(1.0_f32.to_bits())),
        f_half: b.fconst(Ty::F32, u128::from(0.5_f32.to_bits())),
        f_neg_inf: b.fconst(Ty::F32, u128::from(f32::NEG_INFINITY.to_bits())),
    };

    // Pre-allocate dominating temp stack slots in `entry` for any non-fused `Thunk` children.
    let mut temp_ptrs = [Value(0); MAX_LOWER_NODES];
    let mut has_temp = [false; MAX_LOWER_NODES];
    for (idx, node) in nodes.iter().enumerate() {
        let idx_u32 = u32::try_from(idx).map_err(|_| {
            LirLowerError::CapacityExceeded { kind: "Looplet nodes", max: MAX_LOWER_NODES }
        })?;
        if let LoopletKind::Thunk { expr_op, lhs, rhs } = node.kind
            && !is_sparse_coiter_pair(nodes, expr_op, lhs, rhs)
        {
            for child_opt in [Some(lhs), rhs] {
                if let Some(cid) = child_opt
                    && let Some(cnode) = nodes.get(cid.index())
                    && let Some(flag) = has_temp.get_mut(cid.index())
                    && !*flag
                {
                    let len = u64::from(cnode.hi.max(node.hi).max(1));
                    let bytes = len.saturating_mul(4);
                    let size_u32 = u32::try_from(bytes)
                        .map_err(|_| LirLowerError::BufferSizeOverflow { node: NodeId(idx_u32) })?;
                    let slot = b.slot(size_u32, 2, SlotKind::Temp);
                    if let Some(tp) = temp_ptrs.get_mut(cid.index()) {
                        *tp = b.slot_addr(slot);
                    }
                    *flag = true;
                }
            }
        }
    }

    let ctx = LoopletLowerCtx {
        nodes,
        input_ptrs: input_ptrs.get(..input_slot_count).unwrap_or(&[]),
        temp_ptrs: temp_ptrs.get(..nodes.len()).unwrap_or(&[]),
        contract_fma: policy.contract_fma,
        consts: &consts,
    };
    emit_looplet_iter(&mut b, &ctx, root, out_ptr, alloc);

    b.ret(&[]);
    let mut func = b.finish().map_err(LirLowerError::Build)?;
    let mask = policy_to_lir_contract_mask(policy);
    let numeric_stats = apply_numeric_contract(&mut func, mask);

    let _verified = verify_in(func.view(), alloc).map_err(LirLowerError::Verify)?;
    verify_float_contract(&func.view(), mask).map_err(LirLowerError::ContractViolation)?;

    Ok(LirLowerResult { func, numeric_stats, tile_m: 1, tile_n: 1, tile_k: 1 })
}

struct LoopletLowerCtx<'a> {
    nodes: &'a [crate::ir::LoopletNode],
    input_ptrs: &'a [Value],
    temp_ptrs: &'a [Value],
    contract_fma: bool,
    consts: &'a EntryConsts,
}

#[inline]
fn is_sparse_coiter_pair(
    nodes: &[crate::ir::LoopletNode],
    expr_op: ElemOp,
    lhs: LoopletId,
    rhs: Option<LoopletId>,
) -> bool {
    if expr_op != ElemOp::Mul {
        return false;
    }
    let Some(r) = rhs else {
        return false;
    };
    let (Some(ln), Some(rn)) = (nodes.get(lhs.index()), nodes.get(r.index())) else {
        return false;
    };
    matches!(
        (ln.kind, rn.kind),
        (
            LoopletKind::Stepper { .. } | LoopletKind::Jumper { .. },
            LoopletKind::Stepper { .. } | LoopletKind::Jumper { .. }
        )
    )
}

#[inline]
fn emit_load_u32_as_i64<A: Allocator + Copy>(
    b: &mut Builder<A, Full>,
    base_ptr: Value,
    elem_idx: Value,
    c: &EntryConsts,
) -> Value {
    let ptr = emit_elem_ptr(b, base_ptr, elem_idx, c);
    let raw = b.load(Ty::I32, Flags::NONE, ptr, 0, MemAttrs::aligned(2));
    b.convert(Op::Zext, Flags::NONE, Ty::I64, raw)
}

fn emit_looplet_iter<A: Allocator + Copy>(
    b: &mut Builder<A, Full>,
    ctx: &LoopletLowerCtx<'_>,
    root: LoopletId,
    root_dst: Value,
    alloc: A,
) {
    enum EmitWork {
        Visit {
            id: LoopletId,
            dst_ptr: Value,
            depth: usize,
        },
        SpikeTail {
            last_coord: u32,
            tail_bits: u32,
            dst_ptr: Value,
        },
        SwitchToElse {
            else_blk: Block,
            merge_blk: Block,
        },
        FinishSwitch {
            merge_blk: Block,
        },
        FinishThunk {
            lo: u32,
            hi: u32,
            expr_op: ElemOp,
            lhs_tmp: Value,
            rhs_tmp: Value,
            dst_ptr: Value,
        },
    }

    let c = ctx.consts;
    let mut stack = blaze_own::Vec::new_in(alloc);
    stack.push(EmitWork::Visit { id: root, dst_ptr: root_dst, depth: 0 });

    while let Some(step) = stack.pop() {
        match step {
            EmitWork::SpikeTail { last_coord, tail_bits, dst_ptr } => {
                let c_tail_idx = b.iconst(Ty::I64, u128::from(last_coord));
                let c_tail_val = b.fconst(Ty::F32, u128::from(tail_bits));
                emit_store_at(b, c_tail_val, dst_ptr, c_tail_idx, c);
            }
            EmitWork::SwitchToElse { else_blk, merge_blk } => {
                b.jump((merge_blk, &[]));
                b.begin(else_blk);
            }
            EmitWork::FinishSwitch { merge_blk } => {
                b.jump((merge_blk, &[]));
                b.begin(merge_blk);
            }
            EmitWork::FinishThunk { lo, hi, expr_op, lhs_tmp, rhs_tmp, dst_ptr } => {
                let c_lo = b.iconst(Ty::I64, u128::from(lo));
                let c_hi = b.iconst(Ty::I64, u128::from(hi));
                let hdr = b.create_block(BlockKind::Normal);
                let body = b.create_block(BlockKind::Normal);
                let done = b.create_block(BlockKind::Normal);

                b.jump((hdr, &[c_lo]));
                b.begin(hdr);
                let i = b.param(Ty::I64);
                let cond = b.icmp(IntCond::Ult, i, c_hi);
                b.br(Flags::NONE, cond, (body, &[]), (done, &[]));

                b.begin(body);
                let va = emit_load_at(b, lhs_tmp, i, c);
                let res = emit_elem_op(
                    b,
                    va,
                    Some((rhs_tmp, i)),
                    expr_op,
                    Some(c_hi),
                    ctx.contract_fma,
                    c,
                );
                emit_store_at(b, res, dst_ptr, i, c);
                let next = b.binary(Op::Add, Flags::NONE, i, c.i_one);
                b.jump((hdr, &[next]));

                b.begin(done);
            }
            EmitWork::Visit { id, dst_ptr, depth } => {
                if depth >= 64 {
                    continue;
                }
                let Some(&node) = ctx.nodes.get(id.index()) else {
                    continue;
                };
                if node.lo >= node.hi {
                    continue;
                }

                match node.kind {
                    LoopletKind::Run { value_bits } => {
                        let c_lo = b.iconst(Ty::I64, u128::from(node.lo));
                        let c_hi = b.iconst(Ty::I64, u128::from(node.hi));
                        let c_val = b.fconst(Ty::F32, u128::from(value_bits));

                        let hdr = b.create_block(BlockKind::Normal);
                        let body = b.create_block(BlockKind::Normal);
                        let done = b.create_block(BlockKind::Normal);

                        b.jump((hdr, &[c_lo]));
                        b.begin(hdr);
                        let i = b.param(Ty::I64);
                        let cond = b.icmp(IntCond::Ult, i, c_hi);
                        b.br(Flags::NONE, cond, (body, &[]), (done, &[]));

                        b.begin(body);
                        emit_store_at(b, c_val, dst_ptr, i, c);
                        let next = b.binary(Op::Add, Flags::NONE, i, c.i_one);
                        b.jump((hdr, &[next]));

                        b.begin(done);
                    }

                    LoopletKind::Lookup { buf_slot, stride, offset } => {
                        let Some(&src_ptr) = ctx.input_ptrs.get(usize::from(buf_slot)) else {
                            continue;
                        };
                        let c_lo = b.iconst(Ty::I64, u128::from(node.lo));
                        let c_hi = b.iconst(Ty::I64, u128::from(node.hi));
                        let c_stride = b.iconst(Ty::I64, u128::from(stride));
                        let c_off = b.iconst(Ty::I64, u128::from(offset));

                        let hdr = b.create_block(BlockKind::Normal);
                        let body = b.create_block(BlockKind::Normal);
                        let done = b.create_block(BlockKind::Normal);

                        b.jump((hdr, &[c_lo]));
                        b.begin(hdr);
                        let i = b.param(Ty::I64);
                        let cond = b.icmp(IntCond::Ult, i, c_hi);
                        b.br(Flags::NONE, cond, (body, &[]), (done, &[]));

                        b.begin(body);
                        let scaled = b.binary(Op::Mul, Flags::NONE, i, c_stride);
                        let src_idx = b.binary(Op::Add, Flags::NONE, c_off, scaled);
                        let val = emit_load_at(b, src_ptr, src_idx, c);
                        emit_store_at(b, val, dst_ptr, i, c);
                        let next = b.binary(Op::Add, Flags::NONE, i, c.i_one);
                        b.jump((hdr, &[next]));

                        b.begin(done);
                    }

                    LoopletKind::Spike { body, tail_bits } => {
                        stack.push(EmitWork::SpikeTail {
                            last_coord: node.hi - 1,
                            tail_bits,
                            dst_ptr,
                        });
                        if node.hi > node.lo.saturating_add(1) {
                            stack.push(EmitWork::Visit {
                                id: body,
                                dst_ptr,
                                depth: depth + 1,
                            });
                        }
                    }

                    LoopletKind::Sequence { first, second, .. } => {
                        stack.push(EmitWork::Visit { id: second, dst_ptr, depth: depth + 1 });
                        stack.push(EmitWork::Visit { id: first, dst_ptr, depth: depth + 1 });
                    }

                    LoopletKind::Switch { cond_slot, threshold, then_branch, else_branch } => {
                        let Some(&cond_ptr) = ctx.input_ptrs.get(usize::from(cond_slot)) else {
                            continue;
                        };
                        let cond_val = emit_load_u32_as_i64(b, cond_ptr, c.i_zero, c);
                        let c_thresh = b.iconst(Ty::I64, u128::from(threshold));
                        let pred = b.icmp(IntCond::Ult, cond_val, c_thresh);

                        let then_blk = b.create_block(BlockKind::Normal);
                        let else_blk = b.create_block(BlockKind::Normal);
                        let merge_blk = b.create_block(BlockKind::Normal);

                        b.br(Flags::NONE, pred, (then_blk, &[]), (else_blk, &[]));
                        b.begin(then_blk);

                        stack.push(EmitWork::FinishSwitch { merge_blk });
                        stack.push(EmitWork::Visit {
                            id: else_branch,
                            dst_ptr,
                            depth: depth + 1,
                        });
                        stack.push(EmitWork::SwitchToElse { else_blk, merge_blk });
                        stack.push(EmitWork::Visit {
                            id: then_branch,
                            dst_ptr,
                            depth: depth + 1,
                        });
                    }

                    LoopletKind::Stepper { idx_slot, val_slot, pos, nnz, .. } => {
                        let (Some(&idx_ptr), Some(&val_ptr)) = (
                            ctx.input_ptrs.get(usize::from(idx_slot)),
                            ctx.input_ptrs.get(usize::from(val_slot)),
                        ) else {
                            continue;
                        };
                        emit_looplet_sparse_scan(
                            b, idx_ptr, val_ptr, dst_ptr, node.lo, node.hi, pos, nnz, 1, c,
                        );
                    }

                    LoopletKind::Jumper { idx_slot, val_slot, pos, nnz, stride_hint } => {
                        let (Some(&idx_ptr), Some(&val_ptr)) = (
                            ctx.input_ptrs.get(usize::from(idx_slot)),
                            ctx.input_ptrs.get(usize::from(val_slot)),
                        ) else {
                            continue;
                        };
                        emit_looplet_sparse_scan(
                            b,
                            idx_ptr,
                            val_ptr,
                            dst_ptr,
                            node.lo,
                            node.hi,
                            pos,
                            nnz,
                            stride_hint.max(1),
                            c,
                        );
                    }

                    LoopletKind::Thunk { expr_op, lhs, rhs } => {
                        if is_sparse_coiter_pair(ctx.nodes, expr_op, lhs, rhs)
                            && let Some(rhs_id) = rhs
                        {
                            emit_looplet_sparse_coiter_mul(
                                b, ctx, lhs, rhs_id, dst_ptr, node.lo, node.hi,
                            );
                            continue;
                        }
                        let Some(&lhs_tmp) = ctx.temp_ptrs.get(lhs.index()) else {
                            continue;
                        };
                        let rhs_tmp = match rhs {
                            Some(r) => match ctx.temp_ptrs.get(r.index()) {
                                Some(&rp) => rp,
                                None => continue,
                            },
                            None => lhs_tmp,
                        };

                        stack.push(EmitWork::FinishThunk {
                            lo: node.lo,
                            hi: node.hi,
                            expr_op,
                            lhs_tmp,
                            rhs_tmp,
                            dst_ptr,
                        });
                        if let Some(r) = rhs {
                            stack.push(EmitWork::Visit {
                                id: r,
                                dst_ptr: rhs_tmp,
                                depth: depth + 1,
                            });
                        }
                        stack.push(EmitWork::Visit {
                            id: lhs,
                            dst_ptr: lhs_tmp,
                            depth: depth + 1,
                        });
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_looplet_sparse_scan<A: Allocator + Copy>(
    b: &mut Builder<A, Full>,
    idx_ptr: Value,
    val_ptr: Value,
    dst_ptr: Value,
    lo: u32,
    hi: u32,
    pos: u32,
    nnz: u32,
    gallop_stride: u32,
    c: &EntryConsts,
) {
    let c_pos = b.iconst(Ty::I64, u128::from(pos));
    let c_nnz = b.iconst(Ty::I64, u128::from(nnz));
    let c_lo = b.iconst(Ty::I64, u128::from(lo));
    let c_hi = b.iconst(Ty::I64, u128::from(hi));

    let scan_hdr = b.create_block(BlockKind::Normal);
    let scan_body = b.create_block(BlockKind::Normal);
    let check_hi = b.create_block(BlockKind::Normal);
    let store_blk = b.create_block(BlockKind::Normal);
    let latch_blk = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    if gallop_stride > 1 {
        let c_stride = b.iconst(Ty::I64, u128::from(gallop_stride));
        let seek_hdr = b.create_block(BlockKind::Normal);
        let seek_body = b.create_block(BlockKind::Normal);

        b.jump((seek_hdr, &[c_pos]));
        b.begin(seek_hdr);
        let sp = b.param(Ty::I64);
        let sp_next = b.binary(Op::Add, Flags::NONE, sp, c_stride);
        let has_jump = b.icmp(IntCond::Ult, sp_next, c_nnz);
        b.br(Flags::NONE, has_jump, (seek_body, &[]), (scan_hdr, &[sp]));

        b.begin(seek_body);
        let probe_coord = emit_load_u32_as_i64(b, idx_ptr, sp_next, c);
        let still_below = b.icmp(IntCond::Ult, probe_coord, c_lo);
        b.br(Flags::NONE, still_below, (seek_hdr, &[sp_next]), (scan_hdr, &[sp]));
    } else {
        b.jump((scan_hdr, &[c_pos]));
    }

    b.begin(scan_hdr);
    let p = b.param(Ty::I64);
    let cond = b.icmp(IntCond::Ult, p, c_nnz);
    b.br(Flags::NONE, cond, (scan_body, &[]), (done, &[]));

    b.begin(scan_body);
    let coord = emit_load_u32_as_i64(b, idx_ptr, p, c);
    let ge_lo = b.icmp(IntCond::Uge, coord, c_lo);
    b.br(Flags::NONE, ge_lo, (check_hi, &[]), (latch_blk, &[]));

    b.begin(check_hi);
    let lt_hi = b.icmp(IntCond::Ult, coord, c_hi);
    b.br(Flags::NONE, lt_hi, (store_blk, &[]), (done, &[]));

    b.begin(store_blk);
    let v = emit_load_at(b, val_ptr, p, c);
    emit_store_at(b, v, dst_ptr, coord, c);
    b.jump((latch_blk, &[]));

    b.begin(latch_blk);
    let p_next = b.binary(Op::Add, Flags::NONE, p, c.i_one);
    b.jump((scan_hdr, &[p_next]));

    b.begin(done);
}

/// Emits a two-pointer sparse co-iteration intersection loop (`Stepper` x `Jumper`) in verified
/// SSA LIR: only multiplies and stores at matching sorted coordinates `coord_a == coord_b` within
/// `[lo, hi)`.
fn emit_looplet_sparse_coiter_mul<A: Allocator + Copy>(
    b: &mut Builder<A, Full>,
    ctx: &LoopletLowerCtx<'_>,
    lhs_id: LoopletId,
    rhs_id: LoopletId,
    dst_ptr: Value,
    lo: u32,
    hi: u32,
) {
    let c = ctx.consts;
    let Some(lhs_node) = ctx.nodes.get(lhs_id.index()) else {
        return;
    };
    let Some(rhs_node) = ctx.nodes.get(rhs_id.index()) else {
        return;
    };
    let (a_idx_slot, a_val_slot, a_pos, a_nnz) = match lhs_node.kind {
        LoopletKind::Stepper { idx_slot, val_slot, pos, nnz, .. }
        | LoopletKind::Jumper { idx_slot, val_slot, pos, nnz, .. } => (idx_slot, val_slot, pos, nnz),
        _ => return,
    };
    let (b_idx_slot, b_val_slot, b_pos, b_nnz) = match rhs_node.kind {
        LoopletKind::Stepper { idx_slot, val_slot, pos, nnz, .. }
        | LoopletKind::Jumper { idx_slot, val_slot, pos, nnz, .. } => (idx_slot, val_slot, pos, nnz),
        _ => return,
    };

    let (Some(&a_idx_ptr), Some(&a_val_ptr), Some(&b_idx_ptr), Some(&b_val_ptr)) = (
        ctx.input_ptrs.get(usize::from(a_idx_slot)),
        ctx.input_ptrs.get(usize::from(a_val_slot)),
        ctx.input_ptrs.get(usize::from(b_idx_slot)),
        ctx.input_ptrs.get(usize::from(b_val_slot)),
    ) else {
        return;
    };

    let c_pa0 = b.iconst(Ty::I64, u128::from(a_pos));
    let c_pb0 = b.iconst(Ty::I64, u128::from(b_pos));
    let c_nnz_a = b.iconst(Ty::I64, u128::from(a_nnz));
    let c_nnz_b = b.iconst(Ty::I64, u128::from(b_nnz));
    let c_lo = b.iconst(Ty::I64, u128::from(lo));
    let c_hi = b.iconst(Ty::I64, u128::from(hi));

    let hdr = b.create_block(BlockKind::Normal);
    let check_b = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let match_lo = b.create_block(BlockKind::Normal);
    let match_hi = b.create_block(BlockKind::Normal);
    let match_store = b.create_block(BlockKind::Normal);
    let match_next = b.create_block(BlockKind::Normal);
    let mismatch = b.create_block(BlockKind::Normal);
    let adv_a = b.create_block(BlockKind::Normal);
    let adv_b = b.create_block(BlockKind::Normal);
    let done = b.create_block(BlockKind::Normal);

    b.jump((hdr, &[c_pa0, c_pb0]));

    b.begin(hdr);
    let pa = b.param(Ty::I64);
    let pb = b.param(Ty::I64);
    let a_ok = b.icmp(IntCond::Ult, pa, c_nnz_a);
    b.br(Flags::NONE, a_ok, (check_b, &[]), (done, &[]));

    b.begin(check_b);
    let b_ok = b.icmp(IntCond::Ult, pb, c_nnz_b);
    b.br(Flags::NONE, b_ok, (body, &[]), (done, &[]));

    b.begin(body);
    let ca = emit_load_u32_as_i64(b, a_idx_ptr, pa, c);
    let cb = emit_load_u32_as_i64(b, b_idx_ptr, pb, c);
    let eq = b.icmp(IntCond::Eq, ca, cb);
    b.br(Flags::NONE, eq, (match_lo, &[]), (mismatch, &[]));

    b.begin(match_lo);
    let ge_lo = b.icmp(IntCond::Uge, ca, c_lo);
    b.br(Flags::NONE, ge_lo, (match_hi, &[]), (match_next, &[]));

    b.begin(match_hi);
    let lt_hi = b.icmp(IntCond::Ult, ca, c_hi);
    b.br(Flags::NONE, lt_hi, (match_store, &[]), (done, &[]));

    b.begin(match_store);
    let va = emit_load_at(b, a_val_ptr, pa, c);
    let vb = emit_load_at(b, b_val_ptr, pb, c);
    let prod = b.binary(Op::Fmul, Flags::NONE, va, vb);
    emit_store_at(b, prod, dst_ptr, ca, c);
    b.jump((match_next, &[]));

    b.begin(match_next);
    let pa_inc = b.binary(Op::Add, Flags::NONE, pa, c.i_one);
    let pb_inc = b.binary(Op::Add, Flags::NONE, pb, c.i_one);
    b.jump((hdr, &[pa_inc, pb_inc]));

    b.begin(mismatch);
    let ca_lt_cb = b.icmp(IntCond::Ult, ca, cb);
    b.br(Flags::NONE, ca_lt_cb, (adv_a, &[]), (adv_b, &[]));

    b.begin(adv_a);
    let pa_step = b.binary(Op::Add, Flags::NONE, pa, c.i_one);
    b.jump((hdr, &[pa_step, pb]));

    b.begin(adv_b);
    let pb_step = b.binary(Op::Add, Flags::NONE, pb, c.i_one);
    b.jump((hdr, &[pa, pb_step]));

    b.begin(done);
}
