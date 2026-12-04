//! Zero-allocation `#![no_std]` GPU backend emitters for [`ComputeGraph`]:
//! - **MSL 2.4** ([`emit_cir_msl`]): Aaltonen-style single `const device <Name>Root* root [[buffer(0)]]`
//!   argument struct, synthesized tile/XOR-swizzle constants, and `threadgroup float` shared-memory
//!   staging for fused FlashAttention, fused Map-Reduce, and tiled MatMul.
//! - **WGSL** ([`emit_cir_wgsl`]): `@group(0) @binding(0)` uniform/storage bindings, workgroup
//!   XOR-swizzled shared memory, and `@compute` entry points.

use core::fmt::{self, Write};

use blaze_hw_probe::SynthesizedSchedule;

use crate::ir::{ComputeGraph, ComputeNode, ComputeOp, ElemOp, MonoidOp, NodeId, NumericPolicy};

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
                let ch = if cap_next { b.to_ascii_uppercase() } else { b };
                f.write_char(ch as char)?;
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

/// Formats an `f32` as a valid MSL float literal.
struct MslF32(f32);

impl fmt::Display for MslF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_nan() {
            f.write_str("0.0f")
        } else if self.0 == f32::INFINITY {
            f.write_str("INFINITY")
        } else if self.0 == f32::NEG_INFINITY {
            f.write_str("-INFINITY")
        } else {
            write!(f, "{:.8e}f", self.0)
        }
    }
}

/// Formats an `f32` as a valid WGSL `f32` literal.
struct WgslF32(f32);

impl fmt::Display for WgslF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_nan() {
            f.write_str("0.0")
        } else if self.0 == f32::INFINITY {
            f.write_str("3.40282347e+38")
        } else if self.0 == f32::NEG_INFINITY {
            f.write_str("-3.40282347e+38")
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
    fn from_graph_and_schedule(
        op: ComputeOp,
        schedule: Option<&SynthesizedSchedule>,
    ) -> Self {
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
            ComputeOp::MatMul { m, n, k, .. } => {
                (m.clamp(1, 16), n.clamp(1, 16), k.clamp(1, 16))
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

fn count_live_inputs(graph: &ComputeGraph<'_>) -> usize {
    let mut max_slot_plus_one = 0usize;
    for (idx, node) in graph.nodes().iter().enumerate() {
        if graph.is_dead(NodeId(idx as u32)) {
            continue;
        }
        if let ComputeOp::Input { slot, .. } = node.op {
            max_slot_plus_one = max_slot_plus_one.max(usize::from(slot) + 1);
        }
    }
    max_slot_plus_one
}

fn input_slot_of(graph: &ComputeGraph<'_>, id: NodeId) -> usize {
    if let Some(node) = graph.node(id)
        && let ComputeOp::Input { slot, .. } = node.op
    {
        return usize::from(slot);
    }
    0
}

fn primary_output_node<'a>(graph: &'a ComputeGraph<'_>) -> Option<&'a ComputeNode> {
    let out_id = *graph.outputs().first()?;
    graph.node(out_id)
}

fn policy_comment(policy: NumericPolicy) -> &'static str {
    if policy.allows_online_fusion() {
        "reassociate+online_fusion"
    } else if policy.deterministic {
        "strict_ieee_deterministic"
    } else {
        "non_reassociative"
    }
}

// ============================================================================
// MSL 2.4 Emitter (Aaltonen Single-Root-Pointer + Apple Silicon SIMD-Group Kernels)
// ============================================================================

/// Returns `true` when a `MatMul` shape `(m, n, k)` qualifies for the Apple Silicon
/// `simdgroup_float8x8` (`simdgroup_multiply_accumulate`) 32x32-tile kernel.
#[inline]
pub const fn use_simdgroup_matmul(m: u32, n: u32, k: u32) -> bool {
    m >= 32 && n >= 32 && k >= 8 && m % 32 == 0 && n % 32 == 0 && k % 8 == 0
}

/// Returns `true` when `FusedFlashAttention`'s `head_dim` qualifies for the register-resident Q +
/// `simd_sum` 4-simdgroup cooperative kernel (1 simdgroup / 32 lanes per Q row).
#[inline]
pub const fn use_simd_flash_attention(head_dim: u32) -> bool {
    head_dim > 0 && head_dim <= 128 && head_dim % 32 == 0
}

/// Returns `(threadgroups, threads_per_threadgroup)` matching the exact Metal kernel emitted by
/// [`emit_cir_msl`] for `graph` and `schedule`.
pub fn msl_dispatch_grid(
    graph: &ComputeGraph<'_>,
    schedule: Option<&SynthesizedSchedule>,
) -> ([usize; 3], [usize; 3]) {
    let Some(out_node) = primary_output_node(graph) else {
        return ([0, 0, 0], [1, 1, 1]);
    };
    let tile = GpuTileConfig::from_graph_and_schedule(out_node.op, schedule);
    match out_node.op {
        ComputeOp::MatMul { m, n, k, .. } => {
            if use_simdgroup_matmul(m, n, k) {
                ([(n as usize) / 32, (m as usize) / 32, 1], [128, 1, 1])
            } else {
                let tm = tile.tile_m.min(16) as usize;
                let tn = tile.tile_n.min(16) as usize;
                ([(n as usize).div_ceil(tn), (m as usize).div_ceil(tm), 1], [tn, tm, 1])
            }
        }
        ComputeOp::FusedFlashAttention { seq_len, head_dim, .. } => {
            if use_simd_flash_attention(head_dim) {
                ([(seq_len as usize).div_ceil(4), 1, 1], [128, 1, 1])
            } else {
                let tg = tile.tile_m.min(64) as usize;
                ([(seq_len as usize).div_ceil(tg), 1, 1], [tg, 1, 1])
            }
        }
        ComputeOp::FusedMapReduce { input, axis, .. } | ComputeOp::Reduce { input, axis, .. } => {
            let in_shape = graph.node(input).map_or(out_node.shape, |n| n.shape);
            let rows = if axis == 1 && in_shape.rank >= 2 { in_shape.dims[0] as usize } else { 1 };
            ([rows.div_ceil(64), 1, 1], [64, 1, 1])
        }
        ComputeOp::Softmax { rows, .. } => {
            ([(rows as usize).div_ceil(64), 1, 1], [64, 1, 1])
        }
        ComputeOp::Map { .. } | ComputeOp::Input { .. } | ComputeOp::Worklist { .. } => {
            let elems = usize::try_from(out_node.shape.elem_count()).unwrap_or(usize::MAX);
            ([elems.div_ceil(64), 1, 1], [64, 1, 1])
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
pub fn emit_cir_msl<W: Write>(
    graph: &ComputeGraph<'_>,
    schedule: Option<&SynthesizedSchedule>,
    name: &str,
    out: &mut W,
) -> fmt::Result {
    let Some(out_node) = primary_output_node(graph) else {
        return writeln!(out, "// empty CIR graph: {name}");
    };
    let tile = GpuTileConfig::from_graph_and_schedule(out_node.op, schedule);
    let num_inputs = count_live_inputs(graph);
    let root_ty = PascalIdent(name);

    writeln!(out, "// Generated by blaze-cir (MSL 2.4, policy: {})", policy_comment(out_node.policy))?;
    writeln!(out, "#include <metal_stdlib>")?;
    writeln!(out, "#include <metal_simdgroup_matrix>")?;
    writeln!(out, "using namespace metal;")?;
    writeln!(out)?;

    if tile.has_schedule || matches!(out_node.op, ComputeOp::FusedFlashAttention { .. } | ComputeOp::MatMul { .. }) {
        writeln!(out, "constant uint TILE_M = {}u;", tile.tile_m)?;
        writeln!(out, "constant uint TILE_N = {}u;", tile.tile_n)?;
        writeln!(out, "constant uint TILE_K = {}u;", tile.tile_k)?;
        writeln!(out, "constant uint SWIZZLE_BITS = {}u;", tile.swizzle_bits)?;
        writeln!(out, "constant uint SWIZZLE_SHIFT = {}u;", tile.swizzle_shift)?;
        writeln!(out)?;
        writeln!(out, "inline uint swizzle_sram_idx(uint row, uint col, uint row_elems) {{")?;
        writeln!(out, "    if (SWIZZLE_BITS == 0u || row_elems < 8u || (row_elems & (row_elems - 1u)) != 0u) {{")?;
        writeln!(out, "        return row * row_elems + col;")?;
        writeln!(out, "    }}")?;
        writeln!(out, "    uint shift_elems = 2u;")?;
        writeln!(out, "    uint max_mask = (row_elems >> shift_elems) - 1u;")?;
        writeln!(out, "    uint clamped_bits = min(SWIZZLE_BITS, 30u);")?;
        writeln!(out, "    uint req_mask = (1u << clamped_bits) - 1u;")?;
        writeln!(out, "    uint mask = min(req_mask, max_mask);")?;
        writeln!(out, "    uint swizzled_col = (col ^ ((row & mask) << shift_elems)) & (row_elems - 1u);")?;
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
                    input_slot_of(graph, q),
                    input_slot_of(graph, k),
                    input_slot_of(graph, v),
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
                let max_tk_for_sram = (24_576u32 / head_dim.max(1).saturating_mul(8)).max(1);
                let raw_tk = if tile.has_schedule { tile.tile_k } else { op_tile_k };
                let eff_tk = raw_tk.clamp(1, seq_len.max(1)).min(max_tk_for_sram);
                emit_msl_flash_attention(
                    out,
                    input_slot_of(graph, q),
                    input_slot_of(graph, k),
                    input_slot_of(graph, v),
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
            let in_shape = graph.node(input).map_or(out_node.shape, |n| n.shape);
            let rows = if axis == 1 && in_shape.rank >= 2 { in_shape.dims[0] } else { 1 };
            let cols = in_shape.dim(axis).unwrap_or(1);
            emit_msl_fused_map_reduce(
                out,
                input_slot_of(graph, input),
                rows,
                cols,
                map_op,
                reduce_op,
            )?;
        }
        ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
            if use_simdgroup_matmul(m, n, k) {
                emit_msl_matmul_simdgroup(
                    out,
                    input_slot_of(graph, lhs),
                    input_slot_of(graph, rhs),
                    m,
                    n,
                    k,
                    transpose_rhs,
                )?;
            } else {
                emit_msl_matmul(
                    out,
                    input_slot_of(graph, lhs),
                    input_slot_of(graph, rhs),
                    m,
                    n,
                    k,
                    transpose_rhs,
                    tile,
                    out_node.policy.contract_fma,
                )?;
            }
        }
        ComputeOp::Map { inputs: [a, b], arity, kind, .. } => {
            let elems = out_node.shape.elem_count();
            let cols = if out_node.shape.rank >= 2 { out_node.shape.dims[1].max(1) } else { 1 };
            emit_msl_map(
                out,
                input_slot_of(graph, a),
                if arity == 2 { Some(input_slot_of(graph, b)) } else { None },
                elems,
                cols,
                kind,
            )?;
        }
        ComputeOp::Softmax { input, rows, cols, .. } => {
            emit_msl_softmax(out, input_slot_of(graph, input), rows, cols)?;
        }
        ComputeOp::Reduce { input, op, axis } => {
            let in_shape = graph.node(input).map_or(out_node.shape, |n| n.shape);
            let rows = if axis == 1 && in_shape.rank >= 2 { in_shape.dims[0] } else { 1 };
            let cols = in_shape.dim(axis).unwrap_or(1);
            emit_msl_fused_map_reduce(
                out,
                input_slot_of(graph, input),
                rows,
                cols,
                ElemOp::Cast,
                op,
            )?;
        }
        ComputeOp::Input { slot, .. } => {
            emit_msl_copy(out, usize::from(slot), out_node.shape.elem_count())?;
        }
        ComputeOp::Worklist { initial, .. } => {
            emit_msl_copy(out, input_slot_of(graph, initial), out_node.shape.elem_count())?;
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
    writeln!(out, "        q_reg[e] = (row < SEQ_LEN) ? root->in{q_slot}[ulong(row) * ulong(HEAD_DIM) + ulong(d)] : 0.0f;")?;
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
    writeln!(out, "            smem_k[sidx] = root->in{k_slot}[ulong(k_row) * ulong(HEAD_DIM) + ulong(d)];")?;
    writeln!(out, "            smem_v[sidx] = root->in{v_slot}[ulong(k_row) * ulong(HEAD_DIM) + ulong(d)];")?;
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
        writeln!(out, "                    acc_reg[e] = fma(p, smem_v[sidx], acc_reg[e] * alpha);")?;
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
    writeln!(out, "            root->out0[ulong(row) * ulong(HEAD_DIM) + ulong(d)] = acc_reg[e] * inv_l;")?;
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
    writeln!(out, "    // Online-softmax FlashAttention (seq_len={seq_len}, head_dim={head_dim}, causal={causal})")?;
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
        writeln!(out, "        for (uint d = 0u; d < HEAD_DIM; ++d) {{ root->out0[row * HEAD_DIM + d] = 0.0f; }}")?;
        writeln!(out, "    }}")?;
    }
    writeln!(out, "    for (uint kb = 0u; kb < SEQ_LEN; kb += KV_TILE) {{")?;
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
            writeln!(out, "                    root->out0[row * HEAD_DIM + d] = fma(p, smem_v[sidx], prev * alpha);")?;
        } else {
            writeln!(out, "                    root->out0[row * HEAD_DIM + d] = prev * alpha + p * smem_v[sidx];")?;
        }
    }
    writeln!(out, "                }}")?;
    writeln!(out, "                m_i = m_new;")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    if (row < SEQ_LEN) {{")?;
    writeln!(out, "        float inv_l = (l_i > 0.0f) ? (1.0f / l_i) : 0.0f;")?;
    writeln!(out, "        for (uint d = 0u; d < HEAD_DIM; ++d) {{")?;
    if use_reg_acc {
        writeln!(out, "            root->out0[row * HEAD_DIM + d] = acc[d] * inv_l;")?;
    } else {
        writeln!(out, "            root->out0[row * HEAD_DIM + d] = root->out0[row * HEAD_DIM + d] * inv_l;")?;
    }
    writeln!(out, "        }}")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    (void)tg_id; (void)sg_id; (void)lane_id;")
}

fn emit_msl_fused_map_reduce<W: Write>(
    out: &mut W,
    in_slot: usize,
    rows: u32,
    cols: u32,
    map_op: ElemOp,
    reduce_op: MonoidOp,
) -> fmt::Result {
    writeln!(out, "    // Fused Map-Reduce (rows={rows}, cols={cols}, zero intermediate global buffer)")?;
    writeln!(out, "    uint row = gid.x;")?;
    writeln!(out, "    if (row >= {rows}u) {{ return; }}")?;
    writeln!(out, "    float acc = {};", MslF32(reduce_op.identity_f32()))?;
    writeln!(out, "    for (uint col = 0u; col < {cols}u; ++col) {{")?;
    writeln!(out, "        float x = root->in{in_slot}[row * {cols}u + col];")?;
    write!(out, "        float mapped = ")?;
    emit_msl_elem_expr(out, map_op, "x", "x", "row", "col")?;
    writeln!(out, ";")?;
    emit_msl_monoid_update(out, reduce_op, "acc", "mapped")?;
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
    writeln!(out, "    simdgroup_float8x8 acc00 = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);")?;
    writeln!(out, "    simdgroup_float8x8 acc01 = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);")?;
    writeln!(out, "    simdgroup_float8x8 acc10 = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);")?;
    writeln!(out, "    simdgroup_float8x8 acc11 = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);")?;
    writeln!(out, "    for (uint kk = 0u; kk < K; kk += BK) {{")?;
    writeln!(out, "        for (uint idx = tid.x; idx < 32u * BK; idx += 128u) {{")?;
    writeln!(out, "            uint r = idx / BK;")?;
    writeln!(out, "            uint c = idx % BK;")?;
    writeln!(out, "            smem_a[r * SA + c] = root->in{lhs_slot}[ulong(block_row + r) * ulong(K) + ulong(kk + c)];")?;
    writeln!(out, "        }}")?;
    if transpose_rhs {
        writeln!(out, "        for (uint idx = tid.x; idx < 32u * BK; idx += 128u) {{")?;
        writeln!(out, "            uint c = idx / BK;")?;
        writeln!(out, "            uint r = idx % BK;")?;
        writeln!(out, "            smem_b[r * SB + c] = root->in{rhs_slot}[ulong(block_col + c) * ulong(K) + ulong(kk + r)];")?;
        writeln!(out, "        }}")?;
    } else {
        writeln!(out, "        for (uint idx = tid.x; idx < BK * 32u; idx += 128u) {{")?;
        writeln!(out, "            uint r = idx / 32u;")?;
        writeln!(out, "            uint c = idx % 32u;")?;
        writeln!(out, "            smem_b[r * SB + c] = root->in{rhs_slot}[ulong(kk + r) * ulong(N) + ulong(block_col + c)];")?;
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
    writeln!(out, "    simdgroup_store(acc00, root->out0 + ulong(block_row + sg_row + 0u) * ulong(N) + ulong(block_col + sg_col + 0u), ulong(N));")?;
    writeln!(out, "    simdgroup_store(acc01, root->out0 + ulong(block_row + sg_row + 0u) * ulong(N) + ulong(block_col + sg_col + 8u), ulong(N));")?;
    writeln!(out, "    simdgroup_store(acc10, root->out0 + ulong(block_row + sg_row + 8u) * ulong(N) + ulong(block_col + sg_col + 0u), ulong(N));")?;
    writeln!(out, "    simdgroup_store(acc11, root->out0 + ulong(block_row + sg_row + 8u) * ulong(N) + ulong(block_col + sg_col + 8u), ulong(N));")?;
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
    writeln!(out, "    for (uint kb = 0u; kb < {k}u; kb += MM_TILE_K) {{")?;
    writeln!(out, "        if (tid.y < MM_TILE_M) {{")?;
    writeln!(out, "            for (uint tk = tid.x; tk < MM_TILE_K; tk += tpg_x) {{")?;
    writeln!(out, "                uint a_idx = swizzle_sram_idx(tid.y, tk, MM_TILE_K);")?;
    writeln!(out, "                smem_a[a_idx] = (row < {m}u && (kb + tk) < {k}u) ? root->in{lhs_slot}[row * {k}u + kb + tk] : 0.0f;")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        if (tid.x < MM_TILE_N) {{")?;
    writeln!(out, "            for (uint tk = tid.y; tk < MM_TILE_K; tk += tpg_y) {{")?;
    writeln!(out, "                uint b_idx = swizzle_sram_idx(tk, tid.x, MM_TILE_N);")?;
    if transpose_rhs {
        writeln!(out, "                smem_b[b_idx] = (col < {n}u && (kb + tk) < {k}u) ? root->in{rhs_slot}[col * {k}u + kb + tk] : 0.0f;")?;
    } else {
        writeln!(out, "                smem_b[b_idx] = ((kb + tk) < {k}u && col < {n}u) ? root->in{rhs_slot}[(kb + tk) * {n}u + col] : 0.0f;")?;
    }
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        threadgroup_barrier(mem_flags::mem_threadgroup);")?;
    writeln!(out, "        uint k_len = min(MM_TILE_K, {k}u - kb);")?;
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
) -> fmt::Result {
    writeln!(out, "    uint row = gid.x;")?;
    writeln!(out, "    if (row >= {rows}u) {{ return; }}")?;
    writeln!(out, "    float row_max = -3.40282347e+38f;")?;
    writeln!(out, "    for (uint c = 0u; c < {cols}u; ++c) {{ row_max = fmax(row_max, root->in{in_slot}[row * {cols}u + c]); }}")?;
    writeln!(out, "    float sum_exp = 0.0f;")?;
    writeln!(out, "    for (uint c = 0u; c < {cols}u; ++c) {{")?;
    writeln!(out, "        float w = exp(root->in{in_slot}[row * {cols}u + c] - row_max);")?;
    writeln!(out, "        root->out0[row * {cols}u + c] = w;")?;
    writeln!(out, "        sum_exp += w;")?;
    writeln!(out, "    }}")?;
    writeln!(out, "    float inv_sum = (sum_exp > 0.0f) ? (1.0f / sum_exp) : 0.0f;")?;
    writeln!(out, "    for (uint c = 0u; c < {cols}u; ++c) {{ root->out0[row * {cols}u + c] *= inv_sum; }}")?;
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

fn emit_msl_monoid_update<W: Write>(
    out: &mut W,
    op: MonoidOp,
    acc: &str,
    val: &str,
) -> fmt::Result {
    match op {
        MonoidOp::Add => writeln!(out, "        {acc} = {acc} + {val};"),
        MonoidOp::Mul => writeln!(out, "        {acc} = {acc} * {val};"),
        MonoidOp::Min => writeln!(out, "        {acc} = fmin({acc}, {val});"),
        MonoidOp::Max => writeln!(out, "        {acc} = fmax({acc}, {val});"),
    }
}

// ============================================================================
// WGSL Emitter (`@group(0) @binding(0)` + Workgroup Swizzled Shared Memory)
// ============================================================================

/// Emits a zero-alloc WebGPU Shading Language (WGSL) compute shader for `graph` into `out`.
///
/// Emits clean `@group(0) @binding(0)` parameter/storage structs, synthesized tile and XOR-swizzle
/// constants with `var<workgroup>` shared-memory staging, and specialized `@compute` kernels for
/// [`ComputeOp::FusedFlashAttention`], [`ComputeOp::FusedMapReduce`], and [`ComputeOp::MatMul`].
pub fn emit_cir_wgsl<W: Write>(
    graph: &ComputeGraph<'_>,
    schedule: Option<&SynthesizedSchedule>,
    name: &str,
    out: &mut W,
) -> fmt::Result {
    let Some(out_node) = primary_output_node(graph) else {
        return writeln!(out, "// empty CIR graph: {name}");
    };
    let tile = GpuTileConfig::from_graph_and_schedule(out_node.op, schedule);
    let num_inputs = count_live_inputs(graph);
    let params_ty = PascalIdent(name);

    writeln!(out, "// Generated by blaze-cir (WGSL, policy: {})", policy_comment(out_node.policy))?;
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
        let binding = slot + 1;
        writeln!(out, "@group(0) @binding({binding}) var<storage, read> in{slot}: array<f32>;")?;
    }
    let out_binding = num_inputs + 1;
    writeln!(out, "@group(0) @binding({out_binding}) var<storage, read_write> out0: array<f32>;")?;
    writeln!(out)?;

    if tile.has_schedule || matches!(out_node.op, ComputeOp::FusedFlashAttention { .. } | ComputeOp::MatMul { .. }) {
        writeln!(out, "fn swizzle_sram_idx(row: u32, col: u32, row_elems: u32) -> u32 {{")?;
        writeln!(out, "    if (SWIZZLE_BITS == 0u || row_elems < 8u || (row_elems & (row_elems - 1u)) != 0u) {{")?;
        writeln!(out, "        return row * row_elems + col;")?;
        writeln!(out, "    }}")?;
        writeln!(out, "    let shift_elems: u32 = 2u;")?;
        writeln!(out, "    let max_mask: u32 = (row_elems >> shift_elems) - 1u;")?;
        writeln!(out, "    let clamped_bits: u32 = min(SWIZZLE_BITS, 30u);")?;
        writeln!(out, "    let req_mask: u32 = (1u << clamped_bits) - 1u;")?;
        writeln!(out, "    let mask: u32 = min(req_mask, max_mask);")?;
        writeln!(out, "    let swizzled_col: u32 = (col ^ ((row & mask) << shift_elems)) & (row_elems - 1u);")?;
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
            let max_tk_for_sram = (24_576u32 / head_dim.max(1).saturating_mul(8)).max(1);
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
                input_slot_of(graph, q),
                input_slot_of(graph, k),
                input_slot_of(graph, v),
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
            let in_shape = graph.node(input).map_or(out_node.shape, |n| n.shape);
            let rows = if axis == 1 && in_shape.rank >= 2 { in_shape.dims[0] } else { 1 };
            let cols = in_shape.dim(axis).unwrap_or(1);
            writeln!(out, "@compute @workgroup_size(64, 1, 1)")?;
            writeln!(out, "fn {name}(@builtin(global_invocation_id) gid: vec3<u32>) {{")?;
            emit_wgsl_fused_map_reduce(
                out,
                input_slot_of(graph, input),
                rows,
                cols,
                map_op,
                reduce_op,
            )?;
            writeln!(out, "}}")
        }
        ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
            let smem_a = tile.tile_m.saturating_mul(tile.tile_k).max(1);
            let smem_b = tile.tile_k.saturating_mul(tile.tile_n).max(1);
            let wg_x = tile.tile_n.clamp(1, 16);
            let wg_y = tile.tile_m.clamp(1, 16);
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
                input_slot_of(graph, lhs),
                input_slot_of(graph, rhs),
                m,
                n,
                k,
                transpose_rhs,
                out_node.policy.contract_fma,
            )?;
            writeln!(out, "}}")
        }
        ComputeOp::Map { inputs: [a, b], arity, kind, .. } => {
            let elems = out_node.shape.elem_count();
            let cols = if out_node.shape.rank >= 2 { out_node.shape.dims[1].max(1) } else { 1 };
            writeln!(out, "@compute @workgroup_size(64, 1, 1)")?;
            writeln!(out, "fn {name}(@builtin(global_invocation_id) gid: vec3<u32>) {{")?;
            writeln!(out, "    let idx: u32 = gid.x;")?;
            writeln!(out, "    if (idx >= {elems}u) {{ return; }}")?;
            writeln!(out, "    let row: u32 = idx / {cols}u;")?;
            writeln!(out, "    let col: u32 = idx % {cols}u;")?;
            writeln!(out, "    let a: f32 = in{}[idx];", input_slot_of(graph, a))?;
            if arity == 2 {
                writeln!(out, "    let b: f32 = in{}[idx];", input_slot_of(graph, b))?;
                write!(out, "    out0[idx] = ")?;
                emit_wgsl_elem_expr(out, kind, "a", "b", "row", "col")?;
            } else {
                write!(out, "    out0[idx] = ")?;
                emit_wgsl_elem_expr(out, kind, "a", "a", "row", "col")?;
            }
            writeln!(out, ";")?;
            writeln!(out, "}}")
        }
        ComputeOp::Softmax { input, rows, cols, .. } => {
            let in_slot = input_slot_of(graph, input);
            writeln!(out, "@compute @workgroup_size(64, 1, 1)")?;
            writeln!(out, "fn {name}(@builtin(global_invocation_id) gid: vec3<u32>) {{")?;
            writeln!(out, "    let row: u32 = gid.x;")?;
            writeln!(out, "    if (row >= {rows}u) {{ return; }}")?;
            writeln!(out, "    var row_max: f32 = -3.40282347e+38;")?;
            writeln!(out, "    for (var c: u32 = 0u; c < {cols}u; c = c + 1u) {{ row_max = max(row_max, in{in_slot}[row * {cols}u + c]); }}")?;
            writeln!(out, "    var sum_exp: f32 = 0.0;")?;
            writeln!(out, "    for (var c: u32 = 0u; c < {cols}u; c = c + 1u) {{")?;
            writeln!(out, "        let w: f32 = exp(in{in_slot}[row * {cols}u + c] - row_max);")?;
            writeln!(out, "        out0[row * {cols}u + c] = w;")?;
            writeln!(out, "        sum_exp = sum_exp + w;")?;
            writeln!(out, "    }}")?;
            writeln!(out, "    for (var c: u32 = 0u; c < {cols}u; c = c + 1u) {{ out0[row * {cols}u + c] = out0[row * {cols}u + c] / sum_exp; }}")?;
            writeln!(out, "}}")
        }
        ComputeOp::Reduce { input, op, axis } => {
            let in_shape = graph.node(input).map_or(out_node.shape, |n| n.shape);
            let rows = if axis == 1 && in_shape.rank >= 2 { in_shape.dims[0] } else { 1 };
            let cols = in_shape.dim(axis).unwrap_or(1);
            writeln!(out, "@compute @workgroup_size(64, 1, 1)")?;
            writeln!(out, "fn {name}(@builtin(global_invocation_id) gid: vec3<u32>) {{")?;
            emit_wgsl_fused_map_reduce(
                out,
                input_slot_of(graph, input),
                rows,
                cols,
                ElemOp::Cast,
                op,
            )?;
            writeln!(out, "}}")
        }
        ComputeOp::Input { slot, .. } => {
            emit_wgsl_copy(out, name, usize::from(slot), out_node.shape.elem_count())
        }
        ComputeOp::Worklist { initial, .. } => {
            emit_wgsl_copy(out, name, input_slot_of(graph, initial), out_node.shape.elem_count())
        }
    }
}

fn emit_wgsl_copy<W: Write>(out: &mut W, name: &str, slot: usize, elems: u64) -> fmt::Result {
    writeln!(out, "@compute @workgroup_size(64, 1, 1)")?;
    writeln!(out, "fn {name}(@builtin(global_invocation_id) gid: vec3<u32>) {{")?;
    writeln!(out, "    let idx: u32 = gid.x;")?;
    writeln!(out, "    if (idx < {elems}u) {{ out0[idx] = in{slot}[idx]; }}")?;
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
    writeln!(out, "    const SCALE: f32 = {};", WgslF32(scale))?;
    writeln!(out, "    var m_i: f32 = -3.40282347e+38;")?;
    writeln!(out, "    var l_i: f32 = 0.0;")?;
    writeln!(out, "    var acc: array<f32, {head_dim}>;")?;
    writeln!(out, "    for (var d: u32 = 0u; d < HEAD_DIM; d = d + 1u) {{ acc[d] = 0.0; }}")?;
    writeln!(out, "    for (var kb: u32 = 0u; kb < SEQ_LEN; kb = kb + KV_TILE) {{")?;
    writeln!(out, "        for (var tj: u32 = lid.x; tj < KV_TILE; tj = tj + {wg_x}u) {{")?;
    writeln!(out, "            let k_row: u32 = kb + tj;")?;
    writeln!(out, "            if (k_row < SEQ_LEN) {{")?;
    writeln!(out, "                for (var d: u32 = 0u; d < HEAD_DIM; d = d + 1u) {{")?;
    writeln!(out, "                    let sidx: u32 = swizzle_sram_idx(tj, d, HEAD_DIM);")?;
    writeln!(out, "                    smem_k[sidx] = in{k_slot}[k_row * HEAD_DIM + d];")?;
    writeln!(out, "                    smem_v[sidx] = in{v_slot}[k_row * HEAD_DIM + d];")?;
    writeln!(out, "                }}")?;
    writeln!(out, "            }}")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        workgroupBarrier();")?;
    writeln!(out, "        if (row < SEQ_LEN) {{")?;
    writeln!(out, "            let tile_len: u32 = min(KV_TILE, SEQ_LEN - kb);")?;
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
    rows: u32,
    cols: u32,
    map_op: ElemOp,
    reduce_op: MonoidOp,
) -> fmt::Result {
    writeln!(out, "    let row: u32 = gid.x;")?;
    writeln!(out, "    if (row >= {rows}u) {{ return; }}")?;
    writeln!(out, "    var acc: f32 = {};", WgslF32(reduce_op.identity_f32()))?;
    writeln!(out, "    for (var col: u32 = 0u; col < {cols}u; col = col + 1u) {{")?;
    writeln!(out, "        let x: f32 = in{in_slot}[row * {cols}u + col];")?;
    write!(out, "        let mapped: f32 = ")?;
    emit_wgsl_elem_expr(out, map_op, "x", "x", "row", "col")?;
    writeln!(out, ";")?;
    match reduce_op {
        MonoidOp::Add => writeln!(out, "        acc = acc + mapped;")?,
        MonoidOp::Mul => writeln!(out, "        acc = acc * mapped;")?,
        MonoidOp::Min => writeln!(out, "        acc = min(acc, mapped);")?,
        MonoidOp::Max => writeln!(out, "        acc = max(acc, mapped);")?,
    }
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
    writeln!(out, "    for (var kb: u32 = 0u; kb < {k}u; kb = kb + TILE_K) {{")?;
    writeln!(out, "        for (var tk: u32 = lid.x; tk < TILE_K; tk = tk + TILE_N) {{")?;
    writeln!(out, "            let a_idx: u32 = swizzle_sram_idx(lid.y, tk, TILE_K);")?;
    writeln!(out, "            smem_a[a_idx] = select(0.0, in{lhs_slot}[row * {k}u + kb + tk], row < {m}u && (kb + tk) < {k}u);")?;
    writeln!(out, "        }}")?;
    writeln!(out, "        for (var tk: u32 = lid.y; tk < TILE_K; tk = tk + TILE_M) {{")?;
    writeln!(out, "            let b_idx: u32 = swizzle_sram_idx(tk, lid.x, TILE_N);")?;
    if transpose_rhs {
        writeln!(out, "            smem_b[b_idx] = select(0.0, in{rhs_slot}[col * {k}u + kb + tk], col < {n}u && (kb + tk) < {k}u);")?;
    } else {
        writeln!(out, "            smem_b[b_idx] = select(0.0, in{rhs_slot}[(kb + tk) * {n}u + col], (kb + tk) < {k}u && col < {n}u);")?;
    }
    writeln!(out, "        }}")?;
    writeln!(out, "        workgroupBarrier();")?;
    writeln!(out, "        for (var tk: u32 = 0u; tk < TILE_K; tk = tk + 1u) {{")?;
    writeln!(out, "            let av: f32 = smem_a[swizzle_sram_idx(lid.y, tk, TILE_K)];")?;
    writeln!(out, "            let bv: f32 = smem_b[swizzle_sram_idx(tk, lid.x, TILE_N)];")?;
    if contract_fma {
        writeln!(out, "            acc = fma(av, bv, acc);")?;
    } else {
        writeln!(out, "            acc = acc + (av * bv);")?;
    }
    writeln!(out, "        }}")?;
    writeln!(out, "        workgroupBarrier();")?;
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
        ElemOp::NegInfMask => write!(out, "select({a}, -3.40282347e+38, {col} > {row})"),
        ElemOp::Cast => write!(out, "{a}"),
    }
}
