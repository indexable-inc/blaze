//! Zero-allocation `#![no_std]` direct NVIDIA PTX 8.7 backend emitter for [`ComputeGraph`].
//!
//! Lowers AIR compute graphs directly to NVIDIA PTX
//! loadable straight via `cuModuleLoadData`:
//! - **Aaltonen single-root-pointer ABI**: `.param .u64 root_ptr` pointing to the exact same
//!   `#[repr(C)]` struct layout as `emit_compute_msl` (`in0`, `in1`, ..., `out0`, `dim0`, `dim1`,
//!   `dim2`).
//! - **Hopper (`sm_90a`) & Blackwell (`sm_100a`)**: PTX 8.7 header, async shared-memory staging
//!   (`cp.async.ca.shared.global`), tensor-core MMA annotations (`mma.sync` / `wgmma` /
//!   `tcgen05`), warp butterfly reductions (`shfl.sync.bfly.b32`), and exact `NumericPolicy`
//!   rounding (`fma.rn.f32` when `contract_fma` vs separate `mul.rn.f32` + `add.rn.f32` when
//!   strict IEEE-754).
//! - **Deterministic `#![no_std]` float literals**: emits PTX native IEEE-754 hex floats
//!   (`0fXXXXXXXX`) with zero decimal rounding loss.

use core::fmt::{self, Write};

use crate::gpu::{BoundaryMode, ComputeGraph, ComputeOp, ElemOp, MonoidOp, NumericPolicy};
use blaze_hw_probe::SynthesizedSchedule;

use crate::compute_gpu::{
    count_live_inputs, input_slot_of, policy_comment, reduction_stride, verify_direct_output,
};
use crate::lower_ptx::{MAX_STATIC_SMEM_BYTES, PtxTarget};

/// IEEE-754 `f32` bits of `log2(e) = 1.44269504...` for `exp(x) = ex2(x * log2(e))`.
const LOG2_E_F32_BITS: u32 = 0x3FB8_AA3B;

/// IEEE-754 `f32` bits of `0.0f`.
const ZERO_F32_BITS: u32 = 0x0000_0000;

/// IEEE-754 `f32` bits of `1.0f`.
const ONE_F32_BITS: u32 = 0x3F80_0000;

/// IEEE-754 `f32` bits of `-INFINITY`.
const NEG_INF_F32_BITS: u32 = 0xFF80_0000;

/// IEEE-754 `f32` bits of `-3.40282347e+38f` (`-FLT_MAX`).
const NEG_FLT_MAX_F32_BITS: u32 = 0xFF7F_FFFF;

/// Code-generation options for [`emit_compute_ptx`].
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub struct ComputePtxOpts {
    /// Target NVIDIA SM architecture and PTX ISA version.
    pub target: PtxTarget,
    /// Emit tensor-core MMA scheduling annotations (`mma.sync` / `wgmma` / `tcgen05`).
    pub use_tensor_cores: bool,
}

impl ComputePtxOpts {
    /// Preset targeting NVIDIA Hopper (`sm_90a`, PTX 8.7) with tensor-core annotations enabled.
    pub const HOPPER: Self = Self { target: PtxTarget::Sm90a, use_tensor_cores: true };

    /// Preset targeting NVIDIA Blackwell (`sm_100a`, PTX 8.7) with tensor-core annotations enabled.
    pub const BLACKWELL: Self = Self { target: PtxTarget::Sm100a, use_tensor_cores: true };
}

/// Deterministic `#![no_std]` formatter emitting exact PTX IEEE-754 single-precision hex floats
/// (`0fXXXXXXXX`) with zero decimal rounding loss.
#[derive(Clone, Copy)]
struct PtxF32(u32);

impl PtxF32 {
    #[inline]
    const fn from_f32(v: f32) -> Self {
        Self(v.to_bits())
    }

    #[inline]
    const fn from_bits(bits: u32) -> Self {
        Self(bits)
    }
}

impl fmt::Display for PtxF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "0f{:08X}", self.0)
    }
}

#[derive(Clone, Copy)]
struct PtxTileConfig {
    tile_m: u32,
    tile_n: u32,
    tile_k: u32,
    has_schedule: bool,
}

impl PtxTileConfig {
    fn from_op_and_schedule(op: ComputeOp, schedule: Option<&SynthesizedSchedule>) -> Self {
        if let Some(s) = schedule {
            return Self {
                tile_m: s.tile_m.max(1),
                tile_n: s.tile_n.max(1),
                tile_k: s.tile_k.max(1),
                has_schedule: true,
            };
        }
        let (tm, tn, tk) = match op {
            ComputeOp::FusedFlashAttention { seq_len, tile_k, .. } => {
                (seq_len.clamp(1, 32), seq_len.clamp(1, 32), tile_k.max(1))
            }
            ComputeOp::MatMul { m, n, k, .. } => (m.clamp(1, 32), n.clamp(1, 32), k.clamp(1, 16)),
            ComputeOp::Input { .. }
            | ComputeOp::Map { .. }
            | ComputeOp::Softmax { .. }
            | ComputeOp::Reduce { .. }
            | ComputeOp::FusedMapReduce { .. }
            | ComputeOp::Worklist { .. }
            | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. }
            | ComputeOp::FusedMapStencil { .. } => (16, 16, 16),
        };
        Self { tile_m: tm, tile_n: tn, tile_k: tk, has_schedule: false }
    }
}

/// Emits the PTX tensor-core capability comment matching `opts`.
fn emit_tensor_core_comment<W: Write>(out: &mut W, opts: ComputePtxOpts) -> fmt::Result {
    if !opts.use_tensor_cores {
        return Ok(());
    }
    if opts.target.supports_tcgen05() {
        writeln!(
            out,
            "    // Tensor Core target ({}): tcgen05.mma + TMEM 5th-gen MMA (compatible with wgmma/mma.sync)",
            opts.target.sm_arch()
        )
    } else if opts.target.supports_wgmma() {
        writeln!(
            out,
            "    // Tensor Core target ({}): wgmma.mma_async.sync.aligned warp-group MMA",
            opts.target.sm_arch()
        )
    } else {
        writeln!(
            out,
            "    // Tensor Core target ({}): mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32",
            opts.target.sm_arch()
        )
    }
}

/// Emits Aaltonen single-root-pointer register declarations and loads matching `emit_compute_msl`'s
/// exact `#[repr(C)]` `<Name>Root` layout (`in0..in{N-1}`, `out0`, `dim0`, `dim1`, `dim2`).
fn emit_root_pointer_preamble<W: Write>(out: &mut W, num_inputs: usize) -> fmt::Result {
    let out_off = num_inputs.checked_mul(8).ok_or(fmt::Error)?;
    let dim0_off = out_off.checked_add(8).ok_or(fmt::Error)?;
    let dim1_off = out_off.checked_add(12).ok_or(fmt::Error)?;
    let dim2_off = out_off.checked_add(16).ok_or(fmt::Error)?;
    writeln!(out, "    .reg .u64 %rd_root;")?;
    for slot in 0..num_inputs {
        writeln!(out, "    .reg .u64 %rd_in{slot};")?;
    }
    writeln!(out, "    .reg .u64 %rd_out0;")?;
    writeln!(out, "    .reg .u32 %r_dim0, %r_dim1, %r_dim2;")?;
    writeln!(out)?;
    writeln!(
        out,
        "    // Aaltonen single-root-pointer struct load (matches emit_compute_msl #[repr(C)] Root)"
    )?;
    writeln!(out, "    ld.param.u64    %rd_root, [root_ptr];")?;
    for slot in 0..num_inputs {
        let offset = slot.checked_mul(8).ok_or(fmt::Error)?;
        writeln!(out, "    ld.global.u64   %rd_in{slot}, [%rd_root + {offset}];")?;
    }
    writeln!(out, "    ld.global.u64   %rd_out0, [%rd_root + {out_off}];")?;
    writeln!(out, "    ld.global.u32   %r_dim0, [%rd_root + {dim0_off}];")?;
    writeln!(out, "    ld.global.u32   %r_dim1, [%rd_root + {dim1_off}];")?;
    writeln!(out, "    ld.global.u32   %r_dim2, [%rd_root + {dim2_off}];")?;
    writeln!(out)
}

/// Emits a zero-alloc NVIDIA PTX compute module for `graph` directly into `out`.
///
/// Produces PTX 8.4 (`sm_80`/`sm_89`) or PTX 8.7 (`sm_90a`/`sm_100a`) with 64-bit addressing,
/// an Aaltonen single-root-pointer entry signature (`.param .u64 root_ptr`), `cp.async` shared
/// memory staging, warp butterfly shuffle reductions (`shfl.sync.bfly.b32`), and strict
/// [`NumericPolicy`] rounding semantics. An operation requiring correctly
/// rounded exp is rejected before emission since PTX only offers ex2.approx.
///
/// Launch FlashAttention with one-dimensional blocks of whole 32-thread warps,
/// one warp per query row. MatMul and stencil use two-dimensional grids with
/// columns on x and rows on y. Reductions use one x thread per output element.
pub fn emit_compute_ptx<W: Write>(
    graph: &ComputeGraph,
    schedule: Option<&SynthesizedSchedule>,
    name: &str,
    opts: ComputePtxOpts,
    out: &mut W,
) -> fmt::Result {
    if !crate::valid_gpu_identifier(name) {
        return Err(fmt::Error);
    }
    let ver = opts.target.ptx_version();
    let arch = opts.target.sm_arch();

    let out_node = verify_direct_output(graph, None)?;
    if out_node.policy.fast_exp_ulp == 0 && matches!(
        out_node.op,
        ComputeOp::Map { kind: ElemOp::Exp, .. }
            | ComputeOp::FusedMapReduce { map_op: ElemOp::Exp, .. }
            | ComputeOp::FusedMapStencil { map_op: ElemOp::Exp, .. }
            | ComputeOp::Softmax { .. }
            | ComputeOp::FusedFlashAttention { .. }
    ) {
        return Err(fmt::Error);
    }
    if matches!(out_node.op, ComputeOp::Fft2d { .. }) {
        return Err(fmt::Error);
    }
    if let ComputeOp::FusedFlashAttention { head_dim, .. } = out_node.op {
        // At least one row each of K and V must fit in shared memory.
        if head_dim > MAX_STATIC_SMEM_BYTES / 8 {
            return Err(fmt::Error);
        }
    }

    let tile = PtxTileConfig::from_op_and_schedule(out_node.op, schedule);
    // Graph verification rejects dead operands. The live input span covers every slot.
    let num_inputs = count_live_inputs(graph);

    writeln!(
        out,
        "// Generated by blaze-gpu-emit (NVIDIA PTX {ver}, target={arch}, policy={})",
        policy_comment(out_node.policy)
    )?;
    writeln!(out, ".version {ver}")?;
    writeln!(out, ".target {arch}")?;
    writeln!(out, ".address_size 64")?;
    writeln!(out)?;
    writeln!(out, ".visible .entry {name}(")?;
    writeln!(out, "    .param .u64 root_ptr")?;
    writeln!(out, ")")?;
    writeln!(out, "{{")?;

    match out_node.op {
        ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
            let lhs_slot = input_slot_of(graph, lhs)?;
            let rhs_slot = input_slot_of(graph, rhs)?;
            emit_ptx_matmul(
                out,
                num_inputs,
                lhs_slot,
                rhs_slot,
                m,
                n,
                k,
                transpose_rhs,
                tile,
                out_node.policy,
                opts,
            )?;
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
            let q_slot = input_slot_of(graph, q)?;
            let k_slot = input_slot_of(graph, k)?;
            let v_slot = input_slot_of(graph, v)?;
            // Cap KV tile so `2 * eff_tk * head_dim * 4 <= 48 KiB` static shared memory.
            let max_tk_for_sram = (MAX_STATIC_SMEM_BYTES / 8).strict_div(head_dim.max(1));
            let raw_tk = if tile.has_schedule { tile.tile_k } else { op_tile_k };
            let eff_tk = raw_tk.clamp(1, seq_len.max(1)).min(max_tk_for_sram);
            emit_ptx_flash_attention(
                out,
                num_inputs,
                q_slot,
                k_slot,
                v_slot,
                seq_len,
                head_dim,
                causal,
                eff_tk,
                scale_bits,
                out_node.policy,
                opts,
            )?;
        }
        ComputeOp::FusedMapReduce { input, reduce_op, axis, .. }
        | ComputeOp::Reduce { input, op: reduce_op, axis } => {
            let map_op = if let ComputeOp::FusedMapReduce { map_op, .. } = out_node.op {
                map_op
            } else {
                ElemOp::Cast
            };
            let in_slot = input_slot_of(graph, input)?;
            let shape = graph.node(input).ok_or(fmt::Error)?.shape;
            emit_ptx_fused_map_reduce(
                out,
                num_inputs,
                in_slot,
                out_node.shape.elem_count(),
                shape.dim(axis).ok_or(fmt::Error)?,
                reduction_stride(shape, axis)?,
                shape.dim(1).unwrap_or(1).max(1),
                map_op,
                reduce_op,
            )?;
        }
        ComputeOp::Softmax { input, axis, rows, cols } => {
            let in_slot = input_slot_of(graph, input)?;
            let columnwise = out_node.shape.rank == 2 && axis == 0;
            emit_ptx_softmax(out, num_inputs, in_slot, rows, cols, columnwise)?;
        }
        ComputeOp::Map { inputs: [a, b], arity, kind, .. } => {
            let a_slot = input_slot_of(graph, a)?;
            let b_slot = if arity == 2 { Some(input_slot_of(graph, b)?) } else { None };
            let elems = out_node.shape.elem_count();
            let cols = out_node.shape.dim(1).unwrap_or(1).max(1);
            emit_ptx_map(out, num_inputs, a_slot, b_slot, elems, cols, kind)?;
        }
        ComputeOp::Input { slot, .. } => {
            let s = usize::from(slot);
            emit_ptx_copy(out, num_inputs, s, out_node.shape.elem_count())?;
        }
        ComputeOp::Worklist { initial, .. } => {
            let s = input_slot_of(graph, initial)?;
            emit_ptx_copy(out, num_inputs, s, out_node.shape.elem_count())?;
        }
        ComputeOp::Fft2d { .. } => return Err(fmt::Error),
        ComputeOp::Stencil2d { input, width, height, radius, boundary } => {
            let s = input_slot_of(graph, input)?;
            emit_ptx_stencil2d(
                out,
                num_inputs,
                s,
                width,
                height,
                radius,
                boundary,
                None,
            )?;
        }
        ComputeOp::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
            let s = input_slot_of(graph, input)?;
            emit_ptx_stencil2d(
                out,
                num_inputs,
                s,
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

/// Computes `(mm_tm, mm_tn, mm_tk)` capped so `(mm_tm * mm_tk + mm_tk * mm_tn) * 4 <= 48 KiB`.
fn cap_matmul_tiles(tile: PtxTileConfig) -> (u32, u32, u32) {
    let mut tm = tile.tile_m.clamp(1, 64);
    let mut tn = tile.tile_n.clamp(1, 64);
    let mut tk = tile.tile_k.clamp(1, 32);
    while tm.saturating_mul(tk).saturating_add(tk.saturating_mul(tn)).saturating_mul(4)
        > MAX_STATIC_SMEM_BYTES
    {
        if tk > 1 && tk >= tm && tk >= tn {
            tk /= 2;
        } else if tm >= tn && tm > 1 {
            tm /= 2;
        } else if tn > 1 {
            tn /= 2;
        } else {
            break;
        }
    }
    (tm.max(1), tn.max(1), tk.max(1))
}

// The last CTA may contain lanes above u32::MAX. Convert those lanes
// to the out-of-bounds sentinel accepted by all direct kernel guards.
fn emit_grid_coord<W: Write>(out: &mut W, axis: &str, dst: &str) -> fmt::Result {
    writeln!(out, "    cvt.u64.u32     %rd_off, %r_tid_{axis};")?;
    writeln!(out, "    mad.wide.u32    %rd_off, %r_ctaid_{axis}, %r_ntid_{axis}, %rd_off;")?;
    writeln!(out, "    cvt.sat.u32.u64 {dst}, %rd_off;")
}

fn emit_ptx_matmul<W: Write>(
    out: &mut W,
    num_inputs: usize,
    lhs_slot: usize,
    rhs_slot: usize,
    m: u32,
    n: u32,
    k: u32,
    transpose_rhs: bool,
    tile: PtxTileConfig,
    policy: NumericPolicy,
    opts: ComputePtxOpts,
) -> fmt::Result {
    let (mm_tm, mm_tn, mm_tk) = cap_matmul_tiles(tile);
    let smem_a_bytes = mm_tm.saturating_mul(mm_tk).saturating_mul(4).max(16);
    let smem_b_bytes = mm_tk.saturating_mul(mm_tn).saturating_mul(4).max(16);

    writeln!(
        out,
        "    // Tiled MatMul (M={m}, N={n}, K={k}, transpose_rhs={transpose_rhs}, tile={mm_tm}x{mm_tn}x{mm_tk})"
    )?;
    emit_tensor_core_comment(out, opts)?;
    writeln!(out, "    .shared .align 16 .b8 smem_a[{smem_a_bytes}];")?;
    writeln!(out, "    .shared .align 16 .b8 smem_b[{smem_b_bytes}];")?;
    writeln!(out)?;

    emit_root_pointer_preamble(out, num_inputs)?;

    writeln!(out, "    .reg .u32 %r_ctaid_x, %r_ctaid_y, %r_ntid_x, %r_ntid_y;")?;
    writeln!(out, "    .reg .u32 %r_tid_x, %r_tid_y, %r_row, %r_col;")?;
    writeln!(out, "    .reg .u32 %r_kb, %r_tk, %r_k_idx, %r_k_rem, %r_k_len;")?;
    writeln!(out, "    .reg .u32 %r_g_idx, %r_s_idx;")?;
    writeln!(
        out,
        "    .reg .u64 %rd_smem_a, %rd_smem_b, %rd_sa, %rd_sb, %rd_ga, %rd_gb, %rd_off, %rd_dst;"
    )?;
    writeln!(out, "    .reg .f32 %f_acc, %f_av, %f_bv, %f_prod;")?;
    writeln!(out, "    .reg .pred %p_kdone, %p_in_m, %p_in_n;")?;
    writeln!(out, "    .reg .pred %p_tm_ok, %p_tn_ok, %p_tk_done, %p_inner_done, %p_out_ok;")?;
    writeln!(out)?;

    writeln!(out, "    mov.u32         %r_ctaid_x, %ctaid.x;")?;
    writeln!(out, "    mov.u32         %r_ctaid_y, %ctaid.y;")?;
    writeln!(out, "    mov.u32         %r_ntid_x, %ntid.x;")?;
    writeln!(out, "    mov.u32         %r_ntid_y, %ntid.y;")?;
    writeln!(out, "    mov.u32         %r_tid_x, %tid.x;")?;
    writeln!(out, "    mov.u32         %r_tid_y, %tid.y;")?;
    emit_grid_coord(out, "x", "%r_col")?;
    emit_grid_coord(out, "y", "%r_row")?;
    writeln!(out, "    mov.u64         %rd_smem_a, smem_a;")?;
    writeln!(out, "    mov.u64         %rd_smem_b, smem_b;")?;
    writeln!(out, "    mov.f32         %f_acc, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(out, "    mov.u32         %r_kb, 0;")?;
    writeln!(out, "    setp.lt.u32     %p_in_m, %r_row, {m};")?;
    writeln!(out, "    setp.lt.u32     %p_in_n, %r_col, {n};")?;
    writeln!(out, "    setp.lt.u32     %p_tm_ok, %r_tid_y, {mm_tm};")?;
    writeln!(out, "    setp.lt.u32     %p_tn_ok, %r_tid_x, {mm_tn};")?;
    writeln!(out)?;

    writeln!(out, "MM_K_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_kdone, %r_kb, {k};")?;
    writeln!(out, "    @%p_kdone bra   MM_K_DONE;")?;
    // Bound staging before adding the tile offset so even the final partial
    // tile of a u32::MAX-wide matrix cannot wrap to the first columns.
    writeln!(out, "    sub.u32         %r_k_rem, {k}, %r_kb;")?;
    writeln!(out, "    min.u32         %r_k_len, %r_k_rem, {mm_tk};")?;
    writeln!(out)?;

    // Stage A tile into smem_a with cp.async.ca.shared.global.
    writeln!(out, "    @!%p_tm_ok bra  MM_STAGE_A_DONE;")?;
    writeln!(out, "    @!%p_in_m bra   MM_STAGE_A_DONE;")?;
    writeln!(out, "    mov.u32         %r_tk, %r_tid_x;")?;
    writeln!(out, "MM_STAGE_A_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_tk_done, %r_tk, %r_k_len;")?;
    writeln!(out, "    @%p_tk_done bra MM_STAGE_A_DONE;")?;
    writeln!(out, "    mad.lo.u32      %r_s_idx, %r_tid_y, {mm_tk}, %r_tk;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_s_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_sa, %rd_smem_a, %rd_off;")?;
    writeln!(out, "    add.u32         %r_k_idx, %r_kb, %r_tk;")?;
    writeln!(out, "    mad.lo.u32      %r_g_idx, %r_row, {k}, %r_k_idx;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_ga, %rd_in{lhs_slot}, %rd_off;")?;
    writeln!(out, "    cp.async.ca.shared.global [%rd_sa], [%rd_ga], 4;")?;
    writeln!(out, "    add.u32         %r_tk, %r_tk, %r_ntid_x;")?;
    writeln!(out, "    bra             MM_STAGE_A_LOOP;")?;
    writeln!(out, "MM_STAGE_A_DONE:")?;
    writeln!(out)?;

    // Stage B tile into smem_b with cp.async.ca.shared.global.
    writeln!(out, "    @!%p_tn_ok bra  MM_STAGE_B_DONE;")?;
    writeln!(out, "    @!%p_in_n bra   MM_STAGE_B_DONE;")?;
    writeln!(out, "    mov.u32         %r_tk, %r_tid_y;")?;
    writeln!(out, "MM_STAGE_B_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_tk_done, %r_tk, %r_k_len;")?;
    writeln!(out, "    @%p_tk_done bra MM_STAGE_B_DONE;")?;
    writeln!(out, "    mad.lo.u32      %r_s_idx, %r_tk, {mm_tn}, %r_tid_x;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_s_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_sb, %rd_smem_b, %rd_off;")?;
    writeln!(out, "    add.u32         %r_k_idx, %r_kb, %r_tk;")?;
    if transpose_rhs {
        writeln!(out, "    mad.lo.u32      %r_g_idx, %r_col, {k}, %r_k_idx;")?;
    } else {
        writeln!(out, "    mad.lo.u32      %r_g_idx, %r_k_idx, {n}, %r_col;")?;
    }
    writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_gb, %rd_in{rhs_slot}, %rd_off;")?;
    writeln!(out, "    cp.async.ca.shared.global [%rd_sb], [%rd_gb], 4;")?;
    writeln!(out, "    add.u32         %r_tk, %r_tk, %r_ntid_y;")?;
    writeln!(out, "    bra             MM_STAGE_B_LOOP;")?;
    writeln!(out, "MM_STAGE_B_DONE:")?;
    writeln!(out)?;

    writeln!(out, "    cp.async.commit_group;")?;
    writeln!(out, "    cp.async.wait_group 0;")?;
    writeln!(out, "    bar.sync 0;")?;
    writeln!(out)?;

    // Inner K-tile accumulation respecting NumericPolicy::contract_fma.
    writeln!(out, "    and.pred        %p_out_ok, %p_in_m, %p_in_n;")?;
    writeln!(out, "    @!%p_out_ok bra MM_INNER_DONE;")?;
    // A launch can use a wider or taller CTA than the static shared tile.
    // Those lanes still own outputs. Fetch their operands directly, keeping
    // every lane in both CTA barriers and using the same accumulation order.
    writeln!(out, "    and.pred        %p_out_ok, %p_tm_ok, %p_tn_ok;")?;
    writeln!(out, "    mov.u32         %r_tk, 0;")?;
    writeln!(out, "MM_INNER_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_inner_done, %r_tk, %r_k_len;")?;
    writeln!(out, "    @%p_inner_done bra MM_INNER_DONE;")?;
    writeln!(out, "    @%p_out_ok bra  MM_SHARED;")?;
    writeln!(out, "    add.u32         %r_k_idx, %r_kb, %r_tk;")?;
    writeln!(out, "    mad.lo.u32      %r_g_idx, %r_row, {k}, %r_k_idx;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_ga, %rd_in{lhs_slot}, %rd_off;")?;
    writeln!(out, "    ld.global.f32   %f_av, [%rd_ga];")?;
    if transpose_rhs {
        writeln!(out, "    mad.lo.u32      %r_g_idx, %r_col, {k}, %r_k_idx;")?;
    } else {
        writeln!(out, "    mad.lo.u32      %r_g_idx, %r_k_idx, {n}, %r_col;")?;
    }
    writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_gb, %rd_in{rhs_slot}, %rd_off;")?;
    writeln!(out, "    ld.global.f32   %f_bv, [%rd_gb];")?;
    writeln!(out, "    bra             MM_ACCUMULATE;")?;
    writeln!(out, "MM_SHARED:")?;
    writeln!(out, "    mad.lo.u32      %r_s_idx, %r_tid_y, {mm_tk}, %r_tk;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_s_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_sa, %rd_smem_a, %rd_off;")?;
    writeln!(out, "    ld.shared.f32   %f_av, [%rd_sa];")?;
    writeln!(out, "    mad.lo.u32      %r_s_idx, %r_tk, {mm_tn}, %r_tid_x;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_s_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_sb, %rd_smem_b, %rd_off;")?;
    writeln!(out, "    ld.shared.f32   %f_bv, [%rd_sb];")?;
    writeln!(out, "MM_ACCUMULATE:")?;
    if policy.contract_fma {
        writeln!(out, "    fma.rn.f32      %f_acc, %f_av, %f_bv, %f_acc;")?;
    } else {
        writeln!(out, "    mul.rn.f32      %f_prod, %f_av, %f_bv;")?;
        writeln!(out, "    add.rn.f32      %f_acc, %f_acc, %f_prod;")?;
    }
    writeln!(out, "    add.u32         %r_tk, %r_tk, 1;")?;
    writeln!(out, "    bra             MM_INNER_LOOP;")?;
    writeln!(out, "MM_INNER_DONE:")?;
    writeln!(out, "    bar.sync 0;")?;
    writeln!(out, "    add.u32         %r_kb, %r_kb, %r_k_len;")?;
    writeln!(out, "    bra             MM_K_LOOP;")?;
    writeln!(out)?;

    writeln!(out, "MM_K_DONE:")?;
    writeln!(out, "    and.pred        %p_out_ok, %p_in_m, %p_in_n;")?;
    writeln!(out, "    @!%p_out_ok bra MM_EXIT;")?;
    writeln!(out, "    mad.lo.u32      %r_g_idx, %r_row, {n}, %r_col;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_dst, %rd_out0, %rd_off;")?;
    writeln!(out, "    st.global.f32   [%rd_dst], %f_acc;")?;
    writeln!(out, "MM_EXIT:")?;
    writeln!(out, "    ret;")
}

fn emit_ptx_flash_attention<W: Write>(
    out: &mut W,
    num_inputs: usize,
    q_slot: usize,
    k_slot: usize,
    v_slot: usize,
    seq_len: u32,
    head_dim: u32,
    causal: bool,
    tile_k: u32,
    scale_bits: u32,
    policy: NumericPolicy,
    opts: ComputePtxOpts,
) -> fmt::Result {
    let smem_elems = tile_k.saturating_mul(head_dim).max(1);
    let smem_bytes = smem_elems.saturating_mul(4).max(16);
    let use_reg_q = head_dim <= 32;

    writeln!(
        out,
        "    // Online-softmax FlashAttention (seq_len={seq_len}, head_dim={head_dim}, causal={causal}, tile_k={tile_k}, zero O(S^2) global buffer)"
    )?;
    emit_tensor_core_comment(out, opts)?;
    writeln!(out, "    .shared .align 16 .b8 smem_k[{smem_bytes}];")?;
    writeln!(out, "    .shared .align 16 .b8 smem_v[{smem_bytes}];")?;
    writeln!(out)?;

    emit_root_pointer_preamble(out, num_inputs)?;

    writeln!(
        out,
        "    .reg .u32 %r_ctaid_x, %r_ntid_x, %r_tid_x, %r_warp_id, %r_lane_id, %r_warps_per_cta;"
    )?;
    writeln!(
        out,
        "    .reg .u32 %r_row, %r_kb, %r_k_rem, %r_tile_len, %r_tj, %r_k_row, %r_d, %r_col;"
    )?;
    writeln!(out, "    .reg .u32 %r_s_idx, %r_g_idx;")?;
    writeln!(
        out,
        "    .reg .u64 %rd_smem_k, %rd_smem_v, %rd_sk, %rd_sv, %rd_gk, %rd_gv, %rd_gq, %rd_out_elem, %rd_off;"
    )?;
    writeln!(out, "    .reg .f32 %f_q, %f_k, %f_v, %f_acc, %f_m, %f_m_new, %f_l, %f_inv_l;")?;
    writeln!(
        out,
        "    .reg .f32 %f_dot, %f_shfl, %f_score, %f_dm, %f_dm_log2, %f_ds, %f_ds_log2, %f_alpha, %f_p, %f_tmp;"
    )?;
    writeln!(
        out,
        "    .reg .pred %p_row_ok, %p_lane_ok, %p_q_ok, %p_kdone, %p_st_done, %p_d_done, %p_tj_done, %p_causal, %p_has_l;"
    )?;
    writeln!(out)?;

    // One warp (32 lanes) cooperatively computes one query row.
    writeln!(out, "    mov.u32         %r_ctaid_x, %ctaid.x;")?;
    writeln!(out, "    mov.u32         %r_ntid_x, %ntid.x;")?;
    writeln!(out, "    mov.u32         %r_tid_x, %tid.x;")?;
    writeln!(out, "    shr.u32         %r_warp_id, %r_tid_x, 5;")?;
    writeln!(out, "    and.b32         %r_lane_id, %r_tid_x, 31;")?;
    writeln!(out, "    shr.u32         %r_warps_per_cta, %r_ntid_x, 5;")?;
    writeln!(out, "    max.u32         %r_warps_per_cta, %r_warps_per_cta, 1;")?;
    writeln!(out, "    cvt.u64.u32     %rd_off, %r_warp_id;")?;
    writeln!(out, "    mad.wide.u32    %rd_off, %r_ctaid_x, %r_warps_per_cta, %rd_off;")?;
    writeln!(out, "    cvt.sat.u32.u64 %r_row, %rd_off;")?;
    writeln!(out, "    mov.u64         %rd_smem_k, smem_k;")?;
    writeln!(out, "    mov.u64         %rd_smem_v, smem_v;")?;
    writeln!(out, "    setp.lt.u32     %p_row_ok, %r_row, {seq_len};")?;
    writeln!(out, "    setp.lt.u32     %p_lane_ok, %r_lane_id, {head_dim};")?;
    writeln!(out, "    and.pred        %p_q_ok, %p_row_ok, %p_lane_ok;")?;
    writeln!(out, "    mov.f32         %f_m, {};", PtxF32::from_bits(NEG_FLT_MAX_F32_BITS))?;
    writeln!(out, "    mov.f32         %f_l, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(out, "    mov.f32         %f_q, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(out, "    mov.f32         %f_acc, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(out)?;

    if use_reg_q {
        // Load Q[row, lane_id] once into register %f_q before the KV tile loop.
        writeln!(out, "    @!%p_q_ok bra   FA_Q_LOAD_DONE;")?;
        writeln!(out, "    mad.lo.u32      %r_g_idx, %r_row, {head_dim}, %r_lane_id;")?;
        writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
        writeln!(out, "    add.u64         %rd_gq, %rd_in{q_slot}, %rd_off;")?;
        writeln!(out, "    ld.global.f32   %f_q, [%rd_gq];")?;
        writeln!(out, "FA_Q_LOAD_DONE:")?;
    } else {
        // Zero out0[row, d] for streaming accumulator updates when head_dim > 32.
        writeln!(out, "    @!%p_row_ok bra FA_INIT_OUT_DONE;")?;
        writeln!(out, "    mov.u32         %r_d, %r_lane_id;")?;
        writeln!(out, "FA_INIT_OUT_LOOP:")?;
        writeln!(out, "    setp.ge.u32     %p_d_done, %r_d, {head_dim};")?;
        writeln!(out, "    @%p_d_done bra  FA_INIT_OUT_DONE;")?;
        writeln!(out, "    mad.lo.u32      %r_g_idx, %r_row, {head_dim}, %r_d;")?;
        writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
        writeln!(out, "    add.u64         %rd_out_elem, %rd_out0, %rd_off;")?;
        writeln!(out, "    st.global.f32   [%rd_out_elem], {};", PtxF32::from_bits(ZERO_F32_BITS))?;
        writeln!(out, "    add.u32         %r_d, %r_d, 32;")?;
        writeln!(out, "    bra             FA_INIT_OUT_LOOP;")?;
        writeln!(out, "FA_INIT_OUT_DONE:")?;
    }
    writeln!(out)?;

    // Outer KV tile loop.
    writeln!(out, "    mov.u32         %r_kb, 0;")?;
    writeln!(out, "FA_KV_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_kdone, %r_kb, {seq_len};")?;
    writeln!(out, "    @%p_kdone bra   FA_KV_DONE;")?;
    writeln!(out, "    sub.u32         %r_k_rem, {seq_len}, %r_kb;")?;
    writeln!(out, "    min.u32         %r_tile_len, %r_k_rem, {tile_k};")?;
    writeln!(out)?;

    // Cooperatively stage K and V tiles into shared memory using cp.async.
    writeln!(out, "    mov.u32         %r_tj, %r_tid_x;")?;
    writeln!(out, "FA_STAGE_KV_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_st_done, %r_tj, %r_tile_len;")?;
    writeln!(out, "    @%p_st_done bra FA_STAGE_KV_DONE;")?;
    writeln!(out, "    add.u32         %r_k_row, %r_kb, %r_tj;")?;
    writeln!(out, "    mov.u32         %r_d, 0;")?;
    writeln!(out, "FA_STAGE_D_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_d_done, %r_d, {head_dim};")?;
    writeln!(out, "    @%p_d_done bra  FA_STAGE_D_DONE;")?;
    writeln!(out, "    mad.lo.u32      %r_s_idx, %r_tj, {head_dim}, %r_d;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_s_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_sk, %rd_smem_k, %rd_off;")?;
    writeln!(out, "    add.u64         %rd_sv, %rd_smem_v, %rd_off;")?;
    writeln!(out, "    mad.lo.u32      %r_g_idx, %r_k_row, {head_dim}, %r_d;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_gk, %rd_in{k_slot}, %rd_off;")?;
    writeln!(out, "    add.u64         %rd_gv, %rd_in{v_slot}, %rd_off;")?;
    writeln!(out, "    cp.async.ca.shared.global [%rd_sk], [%rd_gk], 4;")?;
    writeln!(out, "    cp.async.ca.shared.global [%rd_sv], [%rd_gv], 4;")?;
    writeln!(out, "    add.u32         %r_d, %r_d, 1;")?;
    writeln!(out, "    bra             FA_STAGE_D_LOOP;")?;
    writeln!(out, "FA_STAGE_D_DONE:")?;
    writeln!(out, "    add.u32         %r_tj, %r_tj, %r_ntid_x;")?;
    writeln!(out, "    bra             FA_STAGE_KV_LOOP;")?;
    writeln!(out, "FA_STAGE_KV_DONE:")?;
    writeln!(out, "    cp.async.commit_group;")?;
    writeln!(out, "    cp.async.wait_group 0;")?;
    writeln!(out, "    bar.sync 0;")?;
    writeln!(out)?;

    // Warp-cooperative QK^T dot product, butterfly shfl.sync reduction, online softmax, and PV.
    writeln!(out, "    @!%p_row_ok bra FA_TILE_COMPUTE_DONE;")?;
    writeln!(out, "    mov.u32         %r_tj, 0;")?;
    writeln!(out, "FA_TJ_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_tj_done, %r_tj, %r_tile_len;")?;
    writeln!(out, "    @%p_tj_done bra FA_TILE_COMPUTE_DONE;")?;
    if causal {
        writeln!(out, "    add.u32         %r_col, %r_kb, %r_tj;")?;
        writeln!(out, "    setp.gt.u32     %p_causal, %r_col, %r_row;")?;
        writeln!(out, "    @%p_causal bra  FA_TJ_NEXT;")?;
    }

    writeln!(out, "    mov.f32         %f_dot, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    if use_reg_q {
        writeln!(out, "    @!%p_lane_ok bra FA_DOT_REDUCE;")?;
        writeln!(out, "    mad.lo.u32      %r_s_idx, %r_tj, {head_dim}, %r_lane_id;")?;
        writeln!(out, "    mul.wide.u32    %rd_off, %r_s_idx, 4;")?;
        writeln!(out, "    add.u64         %rd_sk, %rd_smem_k, %rd_off;")?;
        writeln!(out, "    ld.shared.f32   %f_k, [%rd_sk];")?;
        writeln!(out, "    mul.rn.f32      %f_dot, %f_q, %f_k;")?;
        writeln!(out, "FA_DOT_REDUCE:")?;
    } else {
        writeln!(out, "    mov.u32         %r_d, %r_lane_id;")?;
        writeln!(out, "FA_DOT_D_LOOP:")?;
        writeln!(out, "    setp.ge.u32     %p_d_done, %r_d, {head_dim};")?;
        writeln!(out, "    @%p_d_done bra  FA_DOT_REDUCE;")?;
        writeln!(out, "    mad.lo.u32      %r_g_idx, %r_row, {head_dim}, %r_d;")?;
        writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
        writeln!(out, "    add.u64         %rd_gq, %rd_in{q_slot}, %rd_off;")?;
        writeln!(out, "    ld.global.f32   %f_q, [%rd_gq];")?;
        writeln!(out, "    mad.lo.u32      %r_s_idx, %r_tj, {head_dim}, %r_d;")?;
        writeln!(out, "    mul.wide.u32    %rd_off, %r_s_idx, 4;")?;
        writeln!(out, "    add.u64         %rd_sk, %rd_smem_k, %rd_off;")?;
        writeln!(out, "    ld.shared.f32   %f_k, [%rd_sk];")?;
        if policy.contract_fma {
            writeln!(out, "    fma.rn.f32      %f_dot, %f_q, %f_k, %f_dot;")?;
        } else {
            writeln!(out, "    mul.rn.f32      %f_tmp, %f_q, %f_k;")?;
            writeln!(out, "    add.rn.f32      %f_dot, %f_dot, %f_tmp;")?;
        }
        writeln!(out, "    add.u32         %r_d, %r_d, 32;")?;
        writeln!(out, "    bra             FA_DOT_D_LOOP;")?;
        writeln!(out, "FA_DOT_REDUCE:")?;
    }

    // 5-stage warp butterfly reduction across all 32 lanes.
    for offset in [16u32, 8, 4, 2, 1] {
        writeln!(out, "    shfl.sync.bfly.b32 %f_shfl, %f_dot, {offset}, 31, 0xffffffff;")?;
        writeln!(out, "    add.rn.f32      %f_dot, %f_dot, %f_shfl;")?;
    }

    // Scale + online softmax update: exp(x) = ex2(x * log2(e)).
    writeln!(out, "    mul.rn.f32      %f_score, %f_dot, {};", PtxF32::from_bits(scale_bits))?;
    writeln!(out, "    max.f32         %f_m_new, %f_m, %f_score;")?;
    writeln!(out, "    sub.rn.f32      %f_dm, %f_m, %f_m_new;")?;
    writeln!(
        out,
        "    mul.rn.f32      %f_dm_log2, %f_dm, {};",
        PtxF32::from_bits(LOG2_E_F32_BITS)
    )?;
    writeln!(out, "    ex2.approx.f32 %f_alpha, %f_dm_log2;")?;
    writeln!(out, "    setp.gt.f32     %p_has_l, %f_l, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(
        out,
        "    selp.f32        %f_alpha, %f_alpha, {}, %p_has_l;",
        PtxF32::from_bits(ZERO_F32_BITS)
    )?;
    writeln!(out, "    sub.rn.f32      %f_ds, %f_score, %f_m_new;")?;
    writeln!(
        out,
        "    mul.rn.f32      %f_ds_log2, %f_ds, {};",
        PtxF32::from_bits(LOG2_E_F32_BITS)
    )?;
    writeln!(out, "    ex2.approx.f32 %f_p, %f_ds_log2;")?;
    if policy.contract_fma {
        writeln!(out, "    fma.rn.f32      %f_l, %f_l, %f_alpha, %f_p;")?;
    } else {
        writeln!(out, "    mul.rn.f32      %f_tmp, %f_l, %f_alpha;")?;
        writeln!(out, "    add.rn.f32      %f_l, %f_tmp, %f_p;")?;
    }

    // Accumulate PV contribution.
    if use_reg_q {
        writeln!(out, "    @!%p_lane_ok bra FA_ACC_DONE;")?;
        writeln!(out, "    mad.lo.u32      %r_s_idx, %r_tj, {head_dim}, %r_lane_id;")?;
        writeln!(out, "    mul.wide.u32    %rd_off, %r_s_idx, 4;")?;
        writeln!(out, "    add.u64         %rd_sv, %rd_smem_v, %rd_off;")?;
        writeln!(out, "    ld.shared.f32   %f_v, [%rd_sv];")?;
        writeln!(out, "    mul.rn.f32      %f_acc, %f_acc, %f_alpha;")?;
        if policy.contract_fma {
            writeln!(out, "    fma.rn.f32      %f_acc, %f_p, %f_v, %f_acc;")?;
        } else {
            writeln!(out, "    mul.rn.f32      %f_tmp, %f_p, %f_v;")?;
            writeln!(out, "    add.rn.f32      %f_acc, %f_acc, %f_tmp;")?;
        }
        writeln!(out, "FA_ACC_DONE:")?;
    } else {
        writeln!(out, "    mov.u32         %r_d, %r_lane_id;")?;
        writeln!(out, "FA_PV_D_LOOP:")?;
        writeln!(out, "    setp.ge.u32     %p_d_done, %r_d, {head_dim};")?;
        writeln!(out, "    @%p_d_done bra  FA_ACC_DONE;")?;
        writeln!(out, "    mad.lo.u32      %r_s_idx, %r_tj, {head_dim}, %r_d;")?;
        writeln!(out, "    mul.wide.u32    %rd_off, %r_s_idx, 4;")?;
        writeln!(out, "    add.u64         %rd_sv, %rd_smem_v, %rd_off;")?;
        writeln!(out, "    ld.shared.f32   %f_v, [%rd_sv];")?;
        writeln!(out, "    mad.lo.u32      %r_g_idx, %r_row, {head_dim}, %r_d;")?;
        writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
        writeln!(out, "    add.u64         %rd_out_elem, %rd_out0, %rd_off;")?;
        writeln!(out, "    ld.global.f32   %f_acc, [%rd_out_elem];")?;
        writeln!(out, "    mul.rn.f32      %f_acc, %f_acc, %f_alpha;")?;
        if policy.contract_fma {
            writeln!(out, "    fma.rn.f32      %f_acc, %f_p, %f_v, %f_acc;")?;
        } else {
            writeln!(out, "    mul.rn.f32      %f_tmp, %f_p, %f_v;")?;
            writeln!(out, "    add.rn.f32      %f_acc, %f_acc, %f_tmp;")?;
        }
        writeln!(out, "    st.global.f32   [%rd_out_elem], %f_acc;")?;
        writeln!(out, "    add.u32         %r_d, %r_d, 32;")?;
        writeln!(out, "    bra             FA_PV_D_LOOP;")?;
        writeln!(out, "FA_ACC_DONE:")?;
    }

    writeln!(out, "    mov.f32         %f_m, %f_m_new;")?;
    if causal {
        writeln!(out, "FA_TJ_NEXT:")?;
    }
    writeln!(out, "    add.u32         %r_tj, %r_tj, 1;")?;
    writeln!(out, "    bra             FA_TJ_LOOP;")?;
    writeln!(out, "FA_TILE_COMPUTE_DONE:")?;
    writeln!(out, "    bar.sync 0;")?;
    writeln!(out, "    add.u32         %r_kb, %r_kb, %r_tile_len;")?;
    writeln!(out, "    bra             FA_KV_LOOP;")?;
    writeln!(out)?;

    // Final normalization: out0[row, d] = acc * (l_i > 0 ? 1 / l_i : 0).
    writeln!(out, "FA_KV_DONE:")?;
    writeln!(out, "    @!%p_row_ok bra FA_EXIT;")?;
    writeln!(out, "    setp.gt.f32     %p_has_l, %f_l, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(out, "    mov.f32         %f_inv_l, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(out, "    @%p_has_l div.rn.f32 %f_inv_l, {}, %f_l;", PtxF32::from_bits(ONE_F32_BITS))?;
    if use_reg_q {
        writeln!(out, "    @!%p_lane_ok bra FA_EXIT;")?;
        writeln!(out, "    mul.rn.f32      %f_acc, %f_acc, %f_inv_l;")?;
        writeln!(out, "    mad.lo.u32      %r_g_idx, %r_row, {head_dim}, %r_lane_id;")?;
        writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
        writeln!(out, "    add.u64         %rd_out_elem, %rd_out0, %rd_off;")?;
        writeln!(out, "    st.global.f32   [%rd_out_elem], %f_acc;")?;
    } else {
        writeln!(out, "    mov.u32         %r_d, %r_lane_id;")?;
        writeln!(out, "FA_NORM_LOOP:")?;
        writeln!(out, "    setp.ge.u32     %p_d_done, %r_d, {head_dim};")?;
        writeln!(out, "    @%p_d_done bra  FA_EXIT;")?;
        writeln!(out, "    mad.lo.u32      %r_g_idx, %r_row, {head_dim}, %r_d;")?;
        writeln!(out, "    mul.wide.u32    %rd_off, %r_g_idx, 4;")?;
        writeln!(out, "    add.u64         %rd_out_elem, %rd_out0, %rd_off;")?;
        writeln!(out, "    ld.global.f32   %f_acc, [%rd_out_elem];")?;
        writeln!(out, "    mul.rn.f32      %f_acc, %f_acc, %f_inv_l;")?;
        writeln!(out, "    st.global.f32   [%rd_out_elem], %f_acc;")?;
        writeln!(out, "    add.u32         %r_d, %r_d, 32;")?;
        writeln!(out, "    bra             FA_NORM_LOOP;")?;
    }
    writeln!(out, "FA_EXIT:")?;
    writeln!(out, "    ret;")
}

fn emit_ptx_elem_op<W: Write>(
    out: &mut W,
    op: ElemOp,
    dst: &str,
    a: &str,
    b: &str,
    row_reg: &str,
    col_reg: &str,
    tmp_f: &str,
    mask_pred: &str,
) -> fmt::Result {
    match op {
        ElemOp::Add => writeln!(out, "    add.rn.f32      {dst}, {a}, {b};"),
        ElemOp::Sub => writeln!(out, "    sub.rn.f32      {dst}, {a}, {b};"),
        ElemOp::Mul => writeln!(out, "    mul.rn.f32      {dst}, {a}, {b};"),
        ElemOp::Scale(bits) => {
            writeln!(out, "    mul.rn.f32      {dst}, {a}, {};", PtxF32::from_bits(bits))
        }
        ElemOp::Exp => {
            writeln!(
                out,
                "    mul.rn.f32      {tmp_f}, {a}, {};",
                PtxF32::from_bits(LOG2_E_F32_BITS)
            )?;
            writeln!(out, "    ex2.approx.f32 {dst}, {tmp_f};")
        }
        ElemOp::NegInfMask => {
            writeln!(out, "    setp.gt.u32     {mask_pred}, {col_reg}, {row_reg};")?;
            writeln!(
                out,
                "    selp.f32        {dst}, {}, {a}, {mask_pred};",
                PtxF32::from_bits(NEG_INF_F32_BITS)
            )
        }
        ElemOp::Cast => writeln!(out, "    mov.f32         {dst}, {a};"),
    }
}

fn emit_ptx_monoid_update<W: Write>(
    out: &mut W,
    op: MonoidOp,
    acc: &str,
    val: &str,
) -> fmt::Result {
    match op {
        MonoidOp::Add => writeln!(out, "    add.rn.f32      {acc}, {acc}, {val};"),
        MonoidOp::Mul => writeln!(out, "    mul.rn.f32      {acc}, {acc}, {val};"),
        MonoidOp::Min | MonoidOp::Max => {
            // Match combine_f32 even for opposite signed zeros and either NaN.
            // Both predicates are dead after the loop guard and map operation.
            let cmp = if op == MonoidOp::Min { "lt" } else { "gt" };
            writeln!(out, "    setp.nan.f32    %p_done, {acc}, {val};")?;
            writeln!(out, "    setp.{cmp}.f32     %p_mask, {acc}, {val};")?;
            writeln!(out, "    selp.f32        {acc}, {acc}, {val}, %p_mask;")?;
            writeln!(out, "    @%p_done mov.f32 {acc}, {};", PtxF32::from_f32(f32::NAN))
        }
    }
}

fn emit_ptx_fused_map_reduce<W: Write>(
    out: &mut W,
    num_inputs: usize,
    in_slot: usize,
    rows: u64,
    cols: u32,
    stride: u32,
    mask_cols: u32,
    map_op: ElemOp,
    reduce_op: MonoidOp,
) -> fmt::Result {
    writeln!(
        out,
        "    // Fused Map-Reduce (rows={rows}, cols={cols}, zero intermediate global buffer)"
    )?;
    emit_root_pointer_preamble(out, num_inputs)?;

    writeln!(out, "    .reg .u32 %r_ctaid_x, %r_ntid_x, %r_tid_x, %r_row, %r_col, %r_idx;")?;
    writeln!(out, "    .reg .u64 %rd_off, %rd_src, %rd_dst;")?;
    writeln!(out, "    .reg .f32 %f_acc, %f_x, %f_mapped, %f_tmp;")?;
    writeln!(out, "    .reg .pred %p_oob, %p_done, %p_mask;")?;
    writeln!(out, "    .reg .u32 %r_outer, %r_inner, %r_mask_row, %r_mask_col;")?;
    writeln!(out)?;

    writeln!(out, "    mov.u32         %r_ctaid_x, %ctaid.x;")?;
    writeln!(out, "    mov.u32         %r_ntid_x, %ntid.x;")?;
    writeln!(out, "    mov.u32         %r_tid_x, %tid.x;")?;
    emit_grid_coord(out, "x", "%r_row")?;
    writeln!(out, "    setp.ge.u32     %p_oob, %r_row, {rows};")?;
    writeln!(out, "    @%p_oob bra     MR_EXIT;")?;
    if stride != 1 {
        writeln!(out, "    div.u32         %r_outer, %r_row, {stride};")?;
        writeln!(out, "    rem.u32         %r_inner, %r_row, {stride};")?;
    }
    writeln!(out, "    mov.f32         %f_acc, {};", PtxF32::from_f32(reduce_op.identity_f32()))?;
    writeln!(out, "    mov.u32         %r_col, 0;")?;
    writeln!(out, "MR_COL_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_done, %r_col, {cols};")?;
    writeln!(out, "    @%p_done bra    MR_COL_DONE;")?;
    if stride == 1 {
        writeln!(out, "    mad.lo.u32      %r_idx, %r_row, {cols}, %r_col;")?;
    } else {
        writeln!(out, "    mad.lo.u32      %r_idx, %r_outer, {cols}, %r_col;")?;
        writeln!(out, "    mad.lo.u32      %r_idx, %r_idx, {stride}, %r_inner;")?;
    }
    if map_op == ElemOp::NegInfMask {
        writeln!(out, "    div.u32         %r_mask_row, %r_idx, {mask_cols};")?;
        writeln!(out, "    rem.u32         %r_mask_col, %r_idx, {mask_cols};")?;
    }
    writeln!(out, "    mul.wide.u32    %rd_off, %r_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_src, %rd_in{in_slot}, %rd_off;")?;
    writeln!(out, "    ld.global.f32   %f_x, [%rd_src];")?;
    emit_ptx_elem_op(
        out,
        map_op,
        "%f_mapped",
        "%f_x",
        "%f_x",
        "%r_mask_row",
        "%r_mask_col",
        "%f_tmp",
        "%p_mask",
    )?;
    emit_ptx_monoid_update(out, reduce_op, "%f_acc", "%f_mapped")?;
    writeln!(out, "    add.u32         %r_col, %r_col, 1;")?;
    writeln!(out, "    bra             MR_COL_LOOP;")?;
    writeln!(out, "MR_COL_DONE:")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_row, 4;")?;
    writeln!(out, "    add.u64         %rd_dst, %rd_out0, %rd_off;")?;
    writeln!(out, "    st.global.f32   [%rd_dst], %f_acc;")?;
    writeln!(out, "MR_EXIT:")?;
    writeln!(out, "    ret;")
}

fn emit_ptx_softmax<W: Write>(
    out: &mut W,
    num_inputs: usize,
    in_slot: usize,
    rows: u32,
    cols: u32,
    columnwise: bool,
) -> fmt::Result {
    let (slice_count, slice_len, outer, inner) = if columnwise {
        (cols, rows, "%r_col", "%r_row")
    } else {
        (rows, cols, "%r_row", "%r_col")
    };
    writeln!(out, "    // Numerically stable Softmax (rows={rows}, cols={cols})")?;
    emit_root_pointer_preamble(out, num_inputs)?;

    writeln!(out, "    .reg .u32 %r_ctaid_x, %r_ntid_x, %r_tid_x, %r_row, %r_col, %r_idx;")?;
    writeln!(out, "    .reg .u64 %rd_off, %rd_src, %rd_dst;")?;
    writeln!(out, "    .reg .f32 %f_max, %f_sum, %f_inv_sum, %f_x, %f_diff, %f_log2, %f_e;")?;
    writeln!(out, "    .reg .pred %p_oob, %p_done, %p_has_sum;")?;
    writeln!(out)?;

    writeln!(out, "    mov.u32         %r_ctaid_x, %ctaid.x;")?;
    writeln!(out, "    mov.u32         %r_ntid_x, %ntid.x;")?;
    writeln!(out, "    mov.u32         %r_tid_x, %tid.x;")?;
    emit_grid_coord(out, "x", "%r_row")?;
    writeln!(out, "    setp.ge.u32     %p_oob, %r_row, {slice_count};")?;
    writeln!(out, "    @%p_oob bra     SM_EXIT;")?;

    // Pass 1: row max.
    writeln!(out, "    mov.f32         %f_max, {};", PtxF32::from_bits(NEG_FLT_MAX_F32_BITS))?;
    writeln!(out, "    mov.u32         %r_col, 0;")?;
    writeln!(out, "SM_MAX_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_done, %r_col, {slice_len};")?;
    writeln!(out, "    @%p_done bra    SM_MAX_DONE;")?;
    writeln!(out, "    mad.lo.u32      %r_idx, {outer}, {cols}, {inner};")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_src, %rd_in{in_slot}, %rd_off;")?;
    writeln!(out, "    ld.global.f32   %f_x, [%rd_src];")?;
    writeln!(out, "    max.f32         %f_max, %f_max, %f_x;")?;
    writeln!(out, "    add.u32         %r_col, %r_col, 1;")?;
    writeln!(out, "    bra             SM_MAX_LOOP;")?;
    writeln!(out, "SM_MAX_DONE:")?;

    // Pass 2: exp(x - row_max) and accumulate sum.
    writeln!(out, "    mov.f32         %f_sum, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(out, "    mov.u32         %r_col, 0;")?;
    writeln!(out, "SM_EXP_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_done, %r_col, {slice_len};")?;
    writeln!(out, "    @%p_done bra    SM_EXP_DONE;")?;
    writeln!(out, "    mad.lo.u32      %r_idx, {outer}, {cols}, {inner};")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_src, %rd_in{in_slot}, %rd_off;")?;
    writeln!(out, "    add.u64         %rd_dst, %rd_out0, %rd_off;")?;
    writeln!(out, "    ld.global.f32   %f_x, [%rd_src];")?;
    writeln!(out, "    sub.rn.f32      %f_diff, %f_x, %f_max;")?;
    writeln!(out, "    mul.rn.f32      %f_log2, %f_diff, {};", PtxF32::from_bits(LOG2_E_F32_BITS))?;
    writeln!(out, "    ex2.approx.f32 %f_e, %f_log2;")?;
    writeln!(out, "    st.global.f32   [%rd_dst], %f_e;")?;
    writeln!(out, "    add.rn.f32      %f_sum, %f_sum, %f_e;")?;
    writeln!(out, "    add.u32         %r_col, %r_col, 1;")?;
    writeln!(out, "    bra             SM_EXP_LOOP;")?;
    writeln!(out, "SM_EXP_DONE:")?;

    // Unordered not-equal propagates a NaN denominator to the entire slice.
    writeln!(out, "    setp.neu.f32    %p_has_sum, %f_sum, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(out, "    mov.f32         %f_inv_sum, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(out, "    @%p_has_sum div.rn.f32 %f_inv_sum, {}, %f_sum;", PtxF32::from_bits(ONE_F32_BITS))?;
    writeln!(out, "    mov.u32         %r_col, 0;")?;
    writeln!(out, "SM_NORM_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_done, %r_col, {slice_len};")?;
    writeln!(out, "    @%p_done bra    SM_EXIT;")?;
    writeln!(out, "    mad.lo.u32      %r_idx, {outer}, {cols}, {inner};")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_dst, %rd_out0, %rd_off;")?;
    writeln!(out, "    ld.global.f32   %f_e, [%rd_dst];")?;
    writeln!(out, "    mul.rn.f32      %f_e, %f_e, %f_inv_sum;")?;
    writeln!(out, "    st.global.f32   [%rd_dst], %f_e;")?;
    writeln!(out, "    add.u32         %r_col, %r_col, 1;")?;
    writeln!(out, "    bra             SM_NORM_LOOP;")?;
    writeln!(out, "SM_EXIT:")?;
    writeln!(out, "    ret;")
}

fn emit_ptx_map<W: Write>(
    out: &mut W,
    num_inputs: usize,
    a_slot: usize,
    b_slot: Option<usize>,
    elems: u64,
    cols: u32,
    kind: ElemOp,
) -> fmt::Result {
    writeln!(out, "    // Elementwise Map (elems={elems}, cols={cols})")?;
    emit_root_pointer_preamble(out, num_inputs)?;

    writeln!(out, "    .reg .u32 %r_ctaid_x, %r_ntid_x, %r_tid_x, %r_idx, %r_row, %r_col;")?;
    writeln!(out, "    .reg .u64 %rd_idx, %rd_off, %rd_src_a, %rd_src_b, %rd_dst;")?;
    writeln!(out, "    .reg .f32 %f_a, %f_b, %f_res, %f_tmp;")?;
    writeln!(out, "    .reg .pred %p_oob, %p_mask;")?;
    writeln!(out)?;

    writeln!(out, "    mov.u32         %r_ctaid_x, %ctaid.x;")?;
    writeln!(out, "    mov.u32         %r_ntid_x, %ntid.x;")?;
    writeln!(out, "    mov.u32         %r_tid_x, %tid.x;")?;
    emit_grid_coord(out, "x", "%r_idx")?;
    writeln!(out, "    cvt.u64.u32     %rd_idx, %r_idx;")?;
    writeln!(out, "    setp.ge.u64     %p_oob, %rd_idx, {elems};")?;
    writeln!(out, "    @%p_oob bra     MAP_EXIT;")?;
    writeln!(out, "    div.u32         %r_row, %r_idx, {cols};")?;
    writeln!(out, "    rem.u32         %r_col, %r_idx, {cols};")?;
    writeln!(out, "    shl.b64         %rd_off, %rd_idx, 2;")?;
    writeln!(out, "    add.u64         %rd_src_a, %rd_in{a_slot}, %rd_off;")?;
    writeln!(out, "    ld.global.f32   %f_a, [%rd_src_a];")?;
    if let Some(bs) = b_slot {
        writeln!(out, "    add.u64         %rd_src_b, %rd_in{bs}, %rd_off;")?;
        writeln!(out, "    ld.global.f32   %f_b, [%rd_src_b];")?;
        emit_ptx_elem_op(
            out, kind, "%f_res", "%f_a", "%f_b", "%r_row", "%r_col", "%f_tmp", "%p_mask",
        )?;
    } else {
        emit_ptx_elem_op(
            out, kind, "%f_res", "%f_a", "%f_a", "%r_row", "%r_col", "%f_tmp", "%p_mask",
        )?;
    }
    writeln!(out, "    add.u64         %rd_dst, %rd_out0, %rd_off;")?;
    writeln!(out, "    st.global.f32   [%rd_dst], %f_res;")?;
    writeln!(out, "MAP_EXIT:")?;
    writeln!(out, "    ret;")
}

fn emit_ptx_copy<W: Write>(out: &mut W, num_inputs: usize, slot: usize, elems: u64) -> fmt::Result {
    writeln!(out, "    // Direct buffer copy (elems={elems})")?;
    emit_root_pointer_preamble(out, num_inputs)?;

    writeln!(out, "    .reg .u32 %r_ctaid_x, %r_ntid_x, %r_tid_x, %r_idx;")?;
    writeln!(out, "    .reg .u64 %rd_idx, %rd_off, %rd_src, %rd_dst;")?;
    writeln!(out, "    .reg .f32 %f_val;")?;
    writeln!(out, "    .reg .pred %p_oob;")?;
    writeln!(out)?;

    writeln!(out, "    mov.u32         %r_ctaid_x, %ctaid.x;")?;
    writeln!(out, "    mov.u32         %r_ntid_x, %ntid.x;")?;
    writeln!(out, "    mov.u32         %r_tid_x, %tid.x;")?;
    emit_grid_coord(out, "x", "%r_idx")?;
    writeln!(out, "    cvt.u64.u32     %rd_idx, %r_idx;")?;
    writeln!(out, "    setp.ge.u64     %p_oob, %rd_idx, {elems};")?;
    writeln!(out, "    @%p_oob bra     COPY_EXIT;")?;
    writeln!(out, "    shl.b64         %rd_off, %rd_idx, 2;")?;
    writeln!(out, "    add.u64         %rd_src, %rd_in{slot}, %rd_off;")?;
    writeln!(out, "    add.u64         %rd_dst, %rd_out0, %rd_off;")?;
    writeln!(out, "    ld.global.f32   %f_val, [%rd_src];")?;
    writeln!(out, "    st.global.f32   [%rd_dst], %f_val;")?;
    writeln!(out, "COPY_EXIT:")?;
    writeln!(out, "    ret;")
}

fn emit_ptx_stencil2d<W: Write>(
    out: &mut W,
    num_inputs: usize,
    slot: usize,
    width: u32,
    height: u32,
    radius: u8,
    boundary: BoundaryMode,
    fused_map: Option<ElemOp>,
) -> fmt::Result {
    let r = u32::from(radius);
    let diam = crate::numeric::stencil_diameter(radius);
    let inv_area = 1.0_f32 / crate::numeric::u32_to_f32(diam.pow(2));

    writeln!(
        out,
        "    // 2D Stencil (width={width}, height={height}, radius={radius}, boundary={boundary:?}, fused={})",
        fused_map.is_some()
    )?;
    writeln!(out)?;
    emit_root_pointer_preamble(out, num_inputs)?;

    writeln!(
        out,
        "    .reg .u32 %r_ctaid_x, %r_ctaid_y, %r_ntid_x, %r_ntid_y, %r_tid_x, %r_tid_y;"
    )?;
    writeln!(out, "    .reg .u32 %r_x, %r_y, %r_dy, %r_dx, %r_sy, %r_sx, %r_idx;")?;
    writeln!(out, "    .reg .s64 %s_coord, %s_mod;")?;
    writeln!(out, "    .reg .u64 %rd_off, %rd_src, %rd_dst;")?;
    writeln!(out, "    .reg .f32 %f_acc, %f_raw, %f_val, %f_tmp;")?;
    writeln!(
        out,
        "    .reg .pred %p_in_x, %p_in_y, %p_ok, %p_dy_done, %p_dx_done, %p_mask, %p_neg;"
    )?;
    writeln!(out)?;

    writeln!(out, "    mov.u32         %r_ctaid_x, %ctaid.x;")?;
    writeln!(out, "    mov.u32         %r_ctaid_y, %ctaid.y;")?;
    writeln!(out, "    mov.u32         %r_ntid_x, %ntid.x;")?;
    writeln!(out, "    mov.u32         %r_ntid_y, %ntid.y;")?;
    writeln!(out, "    mov.u32         %r_tid_x, %tid.x;")?;
    writeln!(out, "    mov.u32         %r_tid_y, %tid.y;")?;
    emit_grid_coord(out, "x", "%r_x")?;
    emit_grid_coord(out, "y", "%r_y")?;
    writeln!(out, "    setp.lt.u32     %p_in_x, %r_x, {width};")?;
    writeln!(out, "    setp.lt.u32     %p_in_y, %r_y, {height};")?;
    writeln!(out, "    and.pred        %p_ok, %p_in_x, %p_in_y;")?;
    writeln!(out, "    @!%p_ok bra     ST_EXIT;")?;
    writeln!(out, "    mov.f32         %f_acc, {};", PtxF32::from_bits(ZERO_F32_BITS))?;
    writeln!(out, "    mov.u32         %r_dy, 0;")?;
    writeln!(out, "ST_DY_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_dy_done, %r_dy, {diam};")?;
    writeln!(out, "    @%p_dy_done bra ST_DONE;")?;
    emit_ptx_boundary_coord(out, "%r_y", "%r_dy", r, height, boundary, "%r_sy")?;
    writeln!(out, "    mov.u32         %r_dx, 0;")?;
    writeln!(out, "ST_DX_LOOP:")?;
    writeln!(out, "    setp.ge.u32     %p_dx_done, %r_dx, {diam};")?;
    writeln!(out, "    @%p_dx_done bra ST_DY_NEXT;")?;
    emit_ptx_boundary_coord(out, "%r_x", "%r_dx", r, width, boundary, "%r_sx")?;
    writeln!(out, "    mad.lo.u32      %r_idx, %r_sy, {width}, %r_sx;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_src, %rd_in{slot}, %rd_off;")?;
    writeln!(out, "    ld.global.f32   %f_raw, [%rd_src];")?;
    if let Some(op) = fused_map {
        emit_ptx_elem_op(
            out, op, "%f_val", "%f_raw", "%f_raw", "%r_sy", "%r_sx", "%f_tmp", "%p_mask",
        )?;
    } else {
        writeln!(out, "    mov.f32         %f_val, %f_raw;")?;
    }
    writeln!(out, "    add.rn.f32      %f_acc, %f_acc, %f_val;")?;
    writeln!(out, "    add.u32         %r_dx, %r_dx, 1;")?;
    writeln!(out, "    bra             ST_DX_LOOP;")?;
    writeln!(out, "ST_DY_NEXT:")?;
    writeln!(out, "    add.u32         %r_dy, %r_dy, 1;")?;
    writeln!(out, "    bra             ST_DY_LOOP;")?;
    writeln!(out, "ST_DONE:")?;
    writeln!(out, "    mul.rn.f32      %f_acc, %f_acc, {};", PtxF32::from_f32(inv_area))?;
    writeln!(out, "    mad.lo.u32      %r_idx, %r_y, {width}, %r_x;")?;
    writeln!(out, "    mul.wide.u32    %rd_off, %r_idx, 4;")?;
    writeln!(out, "    add.u64         %rd_dst, %rd_out0, %rd_off;")?;
    writeln!(out, "    st.global.f32   [%rd_dst], %f_acc;")?;
    writeln!(out, "ST_EXIT:")?;
    writeln!(out, "    ret;")
}

fn emit_ptx_boundary_coord<W: Write>(
    out: &mut W,
    base_reg: &str,
    off_reg: &str,
    radius: u32,
    extent: u32,
    boundary: BoundaryMode,
    dst_reg: &str,
) -> fmt::Result {
    let ext = u64::from(extent.max(1));
    writeln!(out, "    cvt.s64.u32     %s_coord, {base_reg};")?;
    writeln!(out, "    cvt.s64.u32     %s_mod, {off_reg};")?;
    writeln!(out, "    add.s64         %s_coord, %s_coord, %s_mod;")?;
    writeln!(out, "    sub.s64         %s_coord, %s_coord, {radius};")?;
    match boundary {
        BoundaryMode::Clamp => {
            writeln!(out, "    max.s64         %s_coord, %s_coord, 0;")?;
            writeln!(out, "    min.s64         %s_coord, %s_coord, {};", ext.strict_sub(1))?;
            writeln!(out, "    cvt.u32.s64     {dst_reg}, %s_coord;")
        }
        BoundaryMode::Wrap => {
            writeln!(out, "    rem.s64         %s_mod, %s_coord, {ext};")?;
            writeln!(out, "    setp.lt.s64     %p_neg, %s_mod, 0;")?;
            writeln!(out, "    add.s64         %s_coord, %s_mod, {ext};")?;
            writeln!(out, "    selp.s64        %s_mod, %s_coord, %s_mod, %p_neg;")?;
            writeln!(out, "    cvt.u32.s64     {dst_reg}, %s_mod;")
        }
        BoundaryMode::Neumann => {
            let period = ext << 1;
            writeln!(out, "    rem.s64         %s_mod, %s_coord, {period};")?;
            writeln!(out, "    setp.lt.s64     %p_neg, %s_mod, 0;")?;
            writeln!(out, "    add.s64         %s_coord, %s_mod, {period};")?;
            writeln!(out, "    selp.s64        %s_mod, %s_coord, %s_mod, %p_neg;")?;
            writeln!(out, "    setp.ge.s64     %p_neg, %s_mod, {ext};")?;
            writeln!(out, "    sub.s64         %s_coord, {}, %s_mod;", period.strict_sub(1))?;
            writeln!(out, "    selp.s64        %s_mod, %s_coord, %s_mod, %p_neg;")?;
            writeln!(out, "    cvt.u32.s64     {dst_reg}, %s_mod;")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gpu::{ComputeNode, ScalarTy, Shape};
    use crate::tests::Sink;
    use blaze_own::{Erased, cap::String, testing::{Counting, TestHeap}};

    #[test]
    fn ptx_reduces_strided_slices_and_masks_input_coordinates() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = ComputeGraph::new();
            let policy = NumericPolicy::STRICT;
            let input = graph.input(0, Shape::d2(3, 5), ScalarTy::F32, policy);
            let out = graph.push_node(ComputeNode {
                op: ComputeOp::FusedMapReduce {
                    input, map_op: ElemOp::NegInfMask, reduce_op: MonoidOp::Max, axis: 0,
                },
                shape: Shape::d1(5),
                ty: ScalarTy::F32,
                policy,
            });
            graph.set_output(out);
            let mut src = String::new();
            assert!(emit_compute_ptx(
                &graph, None, "bad\n.entry", ComputePtxOpts::HOPPER, &mut Sink(&mut src, alloc),
            ).is_err());
            assert!(src.as_str().is_empty());
            assert_eq!(emit_compute_ptx(&graph, None, "masked", ComputePtxOpts::HOPPER, &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("%p_oob, %r_row, 5;"));
            assert!(src.as_str().contains("cvt.sat.u32.u64 %r_row, %rd_off;"));
            assert!(src.as_str().contains("%r_idx, %r_outer, 3, %r_col;"));
            assert!(src.as_str().contains("%r_idx, %r_idx, 5, %r_inner;"));
            assert!(src.as_str().contains("%p_mask, %r_mask_col, %r_mask_row;"));
            assert!(src.as_str().contains("setp.gt.f32     %p_mask, %f_acc, %f_mapped;"));
            assert!(src.as_str().contains("selp.f32        %f_acc, %f_acc, %f_mapped, %p_mask;"));
            src.clear();
            let tensor = graph.input(1, Shape::d3(2, 3, 4), ScalarTy::F32, policy);
            let reduced = graph.reduce(tensor, MonoidOp::Min, 1, policy);
            graph.set_output(reduced);
            assert_eq!(emit_compute_ptx(&graph, None, "minimum", ComputePtxOpts::HOPPER, &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("%p_oob, %r_row, 8;"));
            assert!(src.as_str().contains("%r_idx, %r_idx, 4, %r_inner;"));
            assert!(src.as_str().contains("setp.lt.f32     %p_mask, %f_acc, %f_mapped;"));
            assert!(src.as_str().contains("setp.nan.f32    %p_done, %f_acc, %f_mapped;"));
            assert!(src.as_str().contains("@%p_done mov.f32 %f_acc, 0f7FC00000;"));
            src.free();
            graph.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn ptx_softmax_requires_approximation_permission_and_preserves_subnormals() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = ComputeGraph::new();
            let input = graph.input(0, Shape::d2(2, 3), ScalarTy::F32, NumericPolicy::STRICT);
            let mut src = String::new();
            for policy in [NumericPolicy::STRICT, NumericPolicy::RELAXED] {
                let softmax = graph.softmax(input, 1, policy);
                graph.set_output(softmax);
                let result = emit_compute_ptx(
                    &graph, None, "softmax", ComputePtxOpts::HOPPER, &mut Sink(&mut src, alloc),
                );
                if policy.fast_exp_ulp == 0 {
                    assert!(result.is_err());
                    assert!(src.as_str().is_empty());
                } else {
                    assert_eq!(result, Ok(()));
                    assert!(src.as_str().contains("ex2.approx.f32 %f_e"));
                    assert!(src.as_str().contains("setp.neu.f32    %p_has_sum, %f_sum,"));
                    assert!(src.as_str().contains("@%p_has_sum div.rn.f32 %f_inv_sum,"));
                    assert!(!src.as_str().contains(".ftz."));
                }
            }
            src.free();
            graph.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn ptx_grid_and_reflection_arithmetic_widen_before_overflow() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = ComputeGraph::new();
            let policy = NumericPolicy::STRICT;
            let input = graph.input(0, Shape::d2(1, u32::MAX), ScalarTy::F32, policy);
            let mapped = graph.map_unary(input, ElemOp::NegInfMask, policy);
            let softmax = graph.softmax(input, 0, NumericPolicy::RELAXED);
            let wide = graph.input(1, Shape::d2(1, 1 << 30), ScalarTy::F32, policy);
            let stencil = graph.stencil2d(wide, 4, BoundaryMode::Neumann, policy);
            let mut src = String::new();
            for (node, conversion) in [
                (input, "cvt.sat.u32.u64 %r_idx"),
                (mapped, "cvt.sat.u32.u64 %r_idx"),
                (softmax, "cvt.sat.u32.u64 %r_row"),
                (stencil, "cvt.sat.u32.u64 %r_x"),
            ] {
                graph.set_output(node);
                src.clear();
                assert_eq!(emit_compute_ptx(
                    &graph, None, "wide", ComputePtxOpts::HOPPER, &mut Sink(&mut src, alloc),
                ), Ok(()));
                assert!(src.as_str().contains("mad.wide.u32    %rd_off, %r_ctaid_x, %r_ntid_x"));
                assert!(src.as_str().contains(conversion));
            }
            assert!(src.as_str().contains("rem.s64         %s_mod, %s_coord, 2147483648;"));
            assert!(src.as_str().contains("cvt.u32.s64     %r_sx, %s_mod;"));
            src.free();
            graph.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn ptx_matmul_accumulates_outside_shared_tile_and_rejects_unrepresentable_graphs() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = ComputeGraph::new();
            let policy = NumericPolicy::STRICT;
            let a = graph.input(0, Shape::d2(2, 17), ScalarTy::F32, policy);
            let b = graph.input(1, Shape::d2(65, 17), ScalarTy::F32, policy);
            let product = graph.matmul(a, b, true, policy);
            graph.set_output(product);
            let mut src = String::new();
            assert_eq!(emit_compute_ptx(&graph, None, "mm", ComputePtxOpts::HOPPER, &mut Sink(&mut src, alloc)), Ok(()));
            assert!(src.as_str().contains("@%p_out_ok bra  MM_SHARED;"));
            assert!(src.as_str().contains("cvt.sat.u32.u64 %r_row, %rd_off;"));
            assert_eq!(src.as_str().matches("%p_tk_done, %r_tk, %r_k_len;").count(), 2);
            assert!(src.as_str().contains("ld.global.f32   %f_bv, [%rd_gb];"));
            assert!(src.as_str().contains("%r_kb, %r_kb, %r_k_len;"));
            src.clear();
            let cast = graph.cast(a, ScalarTy::I32, policy);
            let huge = graph.input(2, Shape::d2(65536, 65536), ScalarTy::F32, policy);
            let shape = Shape::d2(1, 6145);
            let q = graph.input(3, shape, ScalarTy::F32, NumericPolicy::FLASH_F32);
            let attention = graph.push_node(ComputeNode {
                op: ComputeOp::FusedFlashAttention {
                    q, k: q, v: q, seq_len: 1, head_dim: 6145, causal: false,
                    tile_k: 1, scale_bits: ONE_F32_BITS,
                },
                shape,
                ty: ScalarTy::F32,
                policy: NumericPolicy::FLASH_F32,
            });
            let exp = graph.map_unary(a, ElemOp::Exp, policy);
            let packed = graph.input(4, Shape::d1(3), ScalarTy::F16, policy);
            let widen = graph.cast(packed, ScalarTy::F32, policy);
            for output in [cast, huge, attention, exp, packed, widen] {
                graph.set_output(output);
                assert!(graph.verify().is_ok());
                assert!(emit_compute_ptx(
                    &graph, None, "bad", ComputePtxOpts::HOPPER, &mut Sink(&mut src, alloc),
                ).is_err());
                assert!(src.as_str().is_empty());
            }
            src.free();
            graph.free();
        }
        counting.assert_empty();
    }
}
