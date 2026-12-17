//! Multi-vendor accelerator capability models ([`TargetModel`]), declarative `#![no_std]` kernel
//! schedules ([`Schedule`]), static verification ([`verify_schedule`] → [`VerifiedSchedule`]),
//! Exo 2-style semantics-preserving loop rewrites ([`LoopNest`], [`LoopCursor`]), Helion-style
//! late config binding ([`LateConfig`], [`ConfigSpace`], [`bind_config`] → [`BoundKernel`]), and
//! Futhark-style incremental flattening ([`FlattenedKernelSet`], [`FlattenVersion`]).
//!
//! Strictly `#![no_std]`, zero heap allocations, and zero `unsafe`.

#![forbid(unsafe_code)]

use crate::{u32_from_u8, u64_from_u32, u64_from_usize};
use crate::layout::{
    BankConfig, BankConflict, CuteLayout, LayoutAlgebraError, LayoutConstraintKind, LayoutEdgeKind,
    LayoutGraph, LayoutInferError, LayoutNode, LayoutSolution, SpaceKind, Swizzle, TvLayout,
    const_get, infer_tile_layouts,
};

/// Hardware vendor family for a compute target.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Vendor {
    Nvidia,
    Amd,
    Apple,
    Cpu,
}

/// Formal hardware capability model for a GPU or SIMD/matrix accelerator target.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct TargetModel {
    pub name: &'static str,
    pub vendor: Vendor,
    pub warp_size: u32,
    pub max_threads_per_group: u32,
    pub shared_mem_bytes: u32,
    pub tensor_mem_bytes: u32,
    pub regs_per_thread_max: u32,
    pub banks: u32,
    pub has_async_copy: bool,
    pub has_warp_specialization: bool,
    pub matrix_tile_m: u32,
    pub matrix_tile_n: u32,
    pub matrix_tile_k: u32,
}

impl TargetModel {
    /// NVIDIA Hopper (SM90 / H100): 228 KiB shared memory, TMA async copy, WGMMA warp
    /// specialization, 32-lane warp, 32 SRAM banks.
    pub const NVIDIA_SM90: Self = Self {
        name: "nvidia-sm90",
        vendor: Vendor::Nvidia,
        warp_size: 32,
        max_threads_per_group: 1024,
        shared_mem_bytes: 228 * 1024,
        tensor_mem_bytes: 0,
        regs_per_thread_max: 255,
        banks: 32,
        has_async_copy: true,
        has_warp_specialization: true,
        matrix_tile_m: 64,
        matrix_tile_n: 64,
        matrix_tile_k: 16,
    };

    /// NVIDIA Blackwell (SM100 / B200): 228 KiB shared memory + 256 KiB TMEM, TMA async copy,
    /// warpgroup specialization, tcgen05 128×128×16 matrix tiles.
    pub const NVIDIA_SM100: Self = Self {
        name: "nvidia-sm100",
        vendor: Vendor::Nvidia,
        warp_size: 32,
        max_threads_per_group: 1024,
        shared_mem_bytes: 228 * 1024,
        tensor_mem_bytes: 256 * 1024,
        regs_per_thread_max: 255,
        banks: 32,
        has_async_copy: true,
        has_warp_specialization: true,
        matrix_tile_m: 128,
        matrix_tile_n: 128,
        matrix_tile_k: 16,
    };

    /// AMD Instinct CDNA3 (MI300X): Wave64, 64 KiB LDS (32 banks), `buffer_load_lds` async copy,
    /// MFMA 32×32×8 matrix tiles.
    pub const AMD_CDNA3: Self = Self {
        name: "amd-cdna3",
        vendor: Vendor::Amd,
        warp_size: 64,
        max_threads_per_group: 1024,
        shared_mem_bytes: 64 * 1024,
        tensor_mem_bytes: 0,
        regs_per_thread_max: 256,
        banks: 32,
        has_async_copy: true,
        has_warp_specialization: false,
        matrix_tile_m: 32,
        matrix_tile_n: 32,
        matrix_tile_k: 8,
    };

    /// Apple M4 GPU: 32-lane SIMD-group, 32 KiB threadgroup memory (32 banks), `simdgroup_matrix`
    /// 8×8×8 tiles, no hardware TMA or warp specialization.
    pub const APPLE_M4: Self = Self {
        name: "apple-m4",
        vendor: Vendor::Apple,
        warp_size: 32,
        max_threads_per_group: 1024,
        shared_mem_bytes: 32 * 1024,
        tensor_mem_bytes: 0,
        regs_per_thread_max: 128,
        banks: 32,
        has_async_copy: false,
        has_warp_specialization: false,
        matrix_tile_m: 8,
        matrix_tile_n: 8,
        matrix_tile_k: 8,
    };

    /// Arm64 NEON + SME CPU target: 16-lane streaming vector width, 64 KiB L1 working set, 4 KiB
    /// SME ZA tile array, cache-coherent without GPU SRAM bank conflicts.
    pub const CPU_NEON_SME: Self = Self {
        name: "cpu-neon-sme",
        vendor: Vendor::Cpu,
        warp_size: 16,
        max_threads_per_group: 256,
        shared_mem_bytes: 64 * 1024,
        tensor_mem_bytes: 4096,
        regs_per_thread_max: 32,
        banks: 0,
        has_async_copy: false,
        has_warp_specialization: false,
        matrix_tile_m: 16,
        matrix_tile_n: 16,
        matrix_tile_k: 4,
    };

    /// Derives the shared-memory [`BankConfig`] for this target.
    ///
    /// Architectures whose wavefront exceeds the bank count (e.g. AMD Wave64 over 32-bank LDS)
    /// execute shared-memory accesses in half-wave phases bounded by `banks`.
    #[inline]
    pub const fn bank_config(&self) -> BankConfig {
        let lanes = if self.banks == 0 {
            0
        } else if self.warp_size > self.banks {
            self.banks
        } else {
            self.warp_size
        };
        BankConfig { banks: self.banks, word_bytes: 4, warp_lanes: lanes }
    }
}

/// Optimization objective for schedule selection and lowering.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum OptGoal {
    MaxThroughput,
    MinLatency,
    MinEnergy,
}

/// Declarative, fixed-size kernel tiling & pipelining schedule IR.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Schedule {
    pub tile_m: u32,
    pub tile_n: u32,
    pub tile_k: u32,
    pub elem_bytes: u32,
    pub pipeline_stages: u8,
    pub async_copy: bool,
    pub producer_warpgroups: u8,
    pub consumer_warpgroups: u8,
    pub vector_width: u8,
    pub swizzle: Swizzle,
    pub goal: OptGoal,
}

/// Typed reason a [`Schedule`] failed verification against a [`TargetModel`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ScheduleError {
    ZeroTileDim,
    SharedMemExceeded { required: u64, available: u32 },
    AsyncCopyUnsupported,
    WarpSpecializationUnsupported,
    InvalidPipelineStages,
    UnalignedToWarp,
    BankConflict(BankConflict),
    ExceedsMaxThreads { requested: u32, max: u32 },
    BufferTooSmall { required: usize, actual: usize },
}

/// Unforgeable proof token produced by [`verify_schedule`] certifying that `schedule` satisfies
/// all hardware limits, alignment rules, SRAM budgets, and bank-conflict invariants of `target`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct VerifiedSchedule {
    schedule: Schedule,
    target: &'static str,
    shared_bytes_used: u32,
    total_threads: u32,
}

impl VerifiedSchedule {
    /// The verified schedule parameters.
    #[inline]
    pub const fn schedule(&self) -> Schedule {
        self.schedule
    }

    /// Name of the target hardware model this schedule was verified against.
    #[inline]
    pub const fn target(&self) -> &'static str {
        self.target
    }

    /// Total shared-memory footprint in bytes across all pipeline stages.
    #[inline]
    pub const fn shared_bytes_used(&self) -> u32 {
        self.shared_bytes_used
    }

    /// Total workgroup thread count across producer and consumer warpgroups.
    #[inline]
    pub const fn total_threads(&self) -> u32 {
        self.total_threads
    }

    /// Verified shared-memory CuTe layout for the `M × K` operand tile `A`.
    #[inline]
    pub const fn tile_a_layout(&self) -> CuteLayout {
        CuteLayout::row_major(self.schedule.tile_m, self.schedule.tile_k)
            .with_swizzle(self.schedule.swizzle)
    }

    /// Verified shared-memory CuTe layout for the K-major `N × K` operand tile `B`.
    #[inline]
    pub const fn tile_b_layout(&self) -> CuteLayout {
        CuteLayout::row_major(self.schedule.tile_n, self.schedule.tile_k)
            .with_swizzle(self.schedule.swizzle)
    }

    /// Certifies this schedule and its independent tile axes against `target`.
    pub fn prove_polyhedral_tile(
        &self,
        target: &TargetModel,
        proof: blaze_lir::polyhedral::AffineIndependenceProof,
        tiled_axes: [u8; 2],
    ) -> Result<
        crate::polyhedral_bridge::ProvenTilePlan,
        crate::polyhedral_bridge::PolyhedralBridgeError,
    > {
        crate::polyhedral_bridge::prove_tiled_schedule(self.schedule(), target, proof, tiled_axes)
    }

    /// Computes a conflict-free 2D Thread-Value ([`TvLayout`]) partition of this schedule's
    /// `tile_m × tile_n` output tile across [`Self::total_threads`].
    pub fn tv_layout(&self) -> Result<TvLayout, LayoutAlgebraError> {
        let (thr_m, thr_n, val_m, val_n) =
            partition_2d_threads(self.schedule.tile_m, self.schedule.tile_n, self.total_threads);
        TvLayout::from_2d_partition(thr_m, thr_n, val_m, val_n)
    }

    /// Runs TileLang 3-stage layout inference ([`infer_tile_layouts`]) over the `(A, B, C)` tile
    /// graph pinned by this verified schedule against `target`.
    pub fn infer_tile_graph(&self, target: &TargetModel) -> Result<LayoutSolution, LayoutInferError> {
        let mut graph = LayoutGraph::new();
        let node_a = graph.add_node(LayoutNode {
            rows: self.schedule.tile_m,
            cols: self.schedule.tile_k,
            elem_bytes: self.schedule.elem_bytes,
            space: SpaceKind::Shared,
            constraint: LayoutConstraintKind::Strict(self.tile_a_layout()),
        })?;
        let node_b = graph.add_node(LayoutNode {
            rows: self.schedule.tile_n,
            cols: self.schedule.tile_k,
            elem_bytes: self.schedule.elem_bytes,
            space: SpaceKind::Shared,
            constraint: LayoutConstraintKind::Strict(self.tile_b_layout()),
        })?;
        let node_c = graph.add_node(LayoutNode {
            rows: self.schedule.tile_m,
            cols: self.schedule.tile_n,
            elem_bytes: self.schedule.elem_bytes,
            space: SpaceKind::Global,
            constraint: LayoutConstraintKind::Free,
        })?;
        graph.add_edge(node_a, node_c, LayoutEdgeKind::MatMulA)?;
        graph.add_edge(node_b, node_c, LayoutEdgeKind::MatMulB)?;
        infer_tile_layouts(&graph, target)
    }
}

fn partition_2d_threads(tile_m: u32, tile_n: u32, max_threads: u32) -> (u32, u32, u32, u32) {
    let cap = max_threads.max(1);
    let mut best_tm = 1u32;
    let mut best_tn = 1u32;
    let mut best_prod = 1u32;

    let tn_limit = tile_n.min(cap);
    for tn in 1..=tn_limit {
        if tile_n % tn == 0 {
            let tm_cap = tile_m.min(cap / tn);
            let mut tm = tm_cap;
            while tm > 1 && tile_m % tm != 0 {
                tm -= 1;
            }
            let tm = tm.max(1);
            let prod = tm.saturating_mul(tn);
            let better = prod > best_prod
                || (prod == best_prod && tn <= 32 && (best_tn > 32 || tn > best_tn));
            if better {
                best_tm = tm;
                best_tn = tn;
                best_prod = prod;
            }
        }
    }
    (best_tm, best_tn, tile_m / best_tm, tile_n / best_tn)
}

/// Number of warps/wavefronts composing one warpgroup (4 warps = 128 threads on 32-lane GPUs).
const WARPS_PER_WARPGROUP: u32 = 4;

/// Statically verifies `s` against `target`, returning a [`VerifiedSchedule`] proof or a typed
/// [`ScheduleError`].
///
/// Invariants checked:
/// 1. Non-zero tile dimensions and element size (`tile_m`, `tile_n`, `tile_k`, `elem_bytes`).
/// 2. At least one pipeline stage (`pipeline_stages >= 1`).
/// 3. Hardware support for `async_copy` and warp specialization (`producer_warpgroups > 0`).
/// 4. Non-zero consumer warpgroups, vector width, and warp alignment of tile/thread geometry.
/// 5. Total thread count `<= target.max_threads_per_group`.
/// 6. Both independently padded tile spans across all stages fit in shared memory.
/// 7. Bank-conflict-free shared-memory access (both row and column) whenever the target has SRAM
///    banks and shared memory is used or a swizzle is configured.
pub const fn verify_schedule(s: Schedule, target: &TargetModel) -> Result<VerifiedSchedule, ScheduleError> {
    if s.tile_m == 0 || s.tile_n == 0 || s.tile_k == 0 || s.elem_bytes == 0 {
        return Err(ScheduleError::ZeroTileDim);
    }
    if s.pipeline_stages == 0 {
        return Err(ScheduleError::InvalidPipelineStages);
    }
    if s.async_copy && !target.has_async_copy {
        return Err(ScheduleError::AsyncCopyUnsupported);
    }
    if s.producer_warpgroups > 0 && !target.has_warp_specialization {
        return Err(ScheduleError::WarpSpecializationUnsupported);
    }
    if s.consumer_warpgroups == 0 || s.vector_width == 0 || target.warp_size == 0 {
        return Err(ScheduleError::UnalignedToWarp);
    }

    let warpgroups = u32_from_u8(s.producer_warpgroups).saturating_add(u32_from_u8(s.consumer_warpgroups));
    let Some(total_threads) = target.warp_size.checked_mul(warpgroups * WARPS_PER_WARPGROUP) else {
        return Err(ScheduleError::ExceedsMaxThreads {
            requested: u32::MAX,
            max: target.max_threads_per_group,
        });
    };
    if total_threads > target.max_threads_per_group {
        return Err(ScheduleError::ExceedsMaxThreads {
            requested: total_threads,
            max: target.max_threads_per_group,
        });
    }

    let warp = u64_from_u32(target.warp_size);
    let mn = u64_from_u32(s.tile_m).saturating_mul(u64_from_u32(s.tile_n));
    let mk = u64_from_u32(s.tile_m).saturating_mul(u64_from_u32(s.tile_k));
    let kn = u64_from_u32(s.tile_k).saturating_mul(u64_from_u32(s.tile_n));
    if mn % warp != 0 || mk % warp != 0 || kn % warp != 0 {
        return Err(ScheduleError::UnalignedToWarp);
    }

    let tile_a = CuteLayout::row_major(s.tile_m, s.tile_k).with_swizzle(s.swizzle);
    let tile_b = CuteLayout::row_major(s.tile_n, s.tile_k).with_swizzle(s.swizzle);
    // Preserve exact u64 diagnostics for dense tiles larger than the u32 layout domain.
    let stage_elems = if s.swizzle.is_none() {
        mk.saturating_add(kn)
    } else {
        u64_from_usize(tile_a.span_elems()).saturating_add(u64_from_usize(tile_b.span_elems()))
    };
    let required = stage_elems
        .saturating_mul(u64_from_u32(s.elem_bytes))
        .saturating_mul(u64_from_u32(u32_from_u8(s.pipeline_stages)));
    // TryFrom is not const. Reject any nonzero upper bytes before decoding the low word.
    let [a, b, c, d, 0, 0, 0, 0] = required.to_le_bytes() else {
        return Err(ScheduleError::SharedMemExceeded { required, available: target.shared_mem_bytes });
    };
    let shared_bytes_used = u32::from_le_bytes([a, b, c, d]);
    if shared_bytes_used > target.shared_mem_bytes {
        return Err(ScheduleError::SharedMemExceeded { required, available: target.shared_mem_bytes });
    }

    if target.banks > 0 {
        let bank_cfg = target.bank_config();
        if let Err(conflict) = tile_a.check_bank_conflicts(s.elem_bytes, bank_cfg) {
            return Err(ScheduleError::BankConflict(conflict));
        }
        if let Err(conflict) = tile_b.check_bank_conflicts(s.elem_bytes, bank_cfg) {
            return Err(ScheduleError::BankConflict(conflict));
        }
    }

    Ok(VerifiedSchedule {
        schedule: s,
        target: target.name,
        shared_bytes_used,
        total_threads,
    })
}

#[cfg(test)]
#[test]
fn schedule_reserves_each_swizzled_operand_in_every_stage() -> Result<(), RewriteError> {
    // Two 32-element tiles each occupy a separate 64-element swizzle block.
    let schedule = Schedule {
        tile_m: 16,
        tile_n: 16,
        tile_k: 2,
        elem_bytes: 4,
        pipeline_stages: 2,
        async_copy: false,
        producer_warpgroups: 0,
        consumer_warpgroups: 1,
        vector_width: 1,
        swizzle: Swizzle::xor(6, 0, 6),
        goal: OptGoal::MinLatency,
    };
    let mut target = TargetModel::APPLE_M4;
    target.shared_mem_bytes = 1024;
    assert_eq!(verify_schedule(schedule, &target).map(|s| s.shared_bytes_used()), Ok(1024));
    let nest = LoopNest::matmul_canonical(16, 16, 2)?;
    let config = LateConfig::from_schedule(Schedule { consumer_warpgroups: 3, ..schedule });
    assert_eq!(bind_config(&nest, config, &target).map(|k| k.workgroup_size()), Ok([128, 3, 1]));
    target.shared_mem_bytes -= 1;
    assert_eq!(
        verify_schedule(schedule, &target),
        Err(ScheduleError::SharedMemExceeded { required: 1024, available: 1023 })
    );
    let huge = Schedule {
        tile_m: 65536,
        tile_n: 65536,
        tile_k: 65536,
        swizzle: Swizzle::NONE,
        ..schedule
    };
    assert_eq!(
        verify_schedule(huge, &target),
        Err(ScheduleError::SharedMemExceeded { required: 1u64 << 36, available: 1023 })
    );
    Ok(())
}

// ===========================================================================
// Exo 2-Style Schedule IR & Semantics-Preserving Cursors (`LoopNest`, `LoopCursor`)
// ===========================================================================

/// Fixed maximum number of nested loops in a `#![no_std]` zero-allocation [`LoopNest`].
pub const MAX_LOOPS: usize = 16;

/// Fixed maximum number of staged memory buffers in a `#![no_std]` [`LoopNest`].
pub const MAX_BUFFERS: usize = 8;

/// Hardware execution axis to which a [`LoopAxis`] is bound.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub enum AxisBinding {
    GridX,
    GridY,
    BlockX,
    BlockY,
    Warp,
    Lane,
    #[default]
    Seq,
}

/// One loop dimension inside an Exo 2-style [`LoopNest`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct LoopAxis {
    pub name: &'static str,
    pub extent: u32,
    pub step: u32,
    pub binding: AxisBinding,
    pub vector_width: u8,
    /// `true` when iterations carry a sequential data dependency (forbidding unsafe reorders,
    /// vectorization, or parallel axis bindings across this loop).
    pub carries_dep: bool,
}

impl LoopAxis {
    /// Constructs a sequential loop `0..extent` with unit step and vector width `1`.
    #[inline]
    pub const fn seq(name: &'static str, extent: u32, carries_dep: bool) -> Self {
        Self {
            name,
            extent,
            step: 1,
            binding: AxisBinding::Seq,
            vector_width: 1,
            carries_dep,
        }
    }
}

/// One explicitly staged tile buffer inside a [`LoopNest`], verified against SRAM capacity and
/// bank conflicts at staging time.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct StagedBuf {
    pub name: &'static str,
    pub space: SpaceKind,
    pub layout: CuteLayout,
    pub elem_bytes: u32,
    pub stages: u8,
}

impl StagedBuf {
    /// Total bytes across all stages, or u64::MAX for an invalid span or overflow.
    #[inline]
    pub const fn footprint_bytes(&self) -> u64 {
        let Some(span) = self.layout.checked_span_elems() else { return u64::MAX };
        if span == 0 || self.elem_bytes == 0 || self.stages == 0 {
            return u64::MAX;
        }
        u64_from_usize(span)
            .saturating_mul(u64_from_u32(self.elem_bytes))
            .saturating_mul(u64_from_u32(u32_from_u8(self.stages)))
    }

    fn end_offset(&self, start: u64) -> u64 {
        // Every power-of-two alignment compatible with the array stride
        // divides its lowest set bit. Reserve padding before this buffer.
        let stride = u64::from(self.elem_bytes);
        let align = stride & stride.wrapping_neg();
        if align == 0 {
            return u64::MAX;
        }
        let blocks = start / align + if start % align == 0 { 0 } else { 1 };
        blocks.saturating_mul(align).saturating_add(self.footprint_bytes())
    }
}

#[test]
fn staged_capacity_includes_alignment_and_preceding_buffers() -> Result<(), RewriteError> {
    let mut target = TargetModel::CPU_NEON_SME;
    target.shared_mem_bytes = 7;
    target.tensor_mem_bytes = 7;
    let layout = CuteLayout::row_major(1, 1);
    for space in [SpaceKind::Shared, SpaceKind::TensorMem] {
        let mut nest = LoopNest::new();
        nest.stage_mem("byte", space, layout, 1, 1, &target)?;
        assert_eq!(
            nest.stage_mem("word", space, layout, 4, 1, &target),
            Err(RewriteError::SharedMemExceeded { required: 8, available: 7 })
        );
        assert_eq!(nest.num_buffers, 1);
    }
    Ok(())
}

/// Dense cursor addressing one loop level inside a [`LoopNest`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct LoopCursor(pub u8);

impl LoopCursor {
    #[inline]
    pub const fn index(self) -> usize {
        crate::usize_from_u8(self.0)
    }
}

/// Typed refusal returned by Exo 2-style [`LoopNest`] schedule rewrites.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum RewriteError {
    InvalidCursor(LoopCursor),
    StepOverflow,
    ExtentOverflow,
    TooManyLoops,
    TooManyBuffers,
    ZeroFactor,
    NonDivisibleSplit { extent: u32, factor: u32 },
    LoopCarriedDependency { outer: LoopCursor, inner: LoopCursor },
    NonAdjacentFuse { first: LoopCursor, second: LoopCursor },
    IncompatibleBindings { first: AxisBinding, second: AxisBinding },
    InvalidVectorWidth { width: u8, extent: u32 },
    SharedMemExceeded { required: u64, available: u32 },
    BankConflict(BankConflict),
    DuplicateAxisBinding(AxisBinding),
}

/// Fixed-capacity `#![no_std]` Exo 2-style loop nest supporting semantics-preserving scheduling
/// rewrites (`split`, `reorder`, `fuse`, `stage_mem`, `vectorize`, `bind`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct LoopNest {
    pub loops: [Option<LoopAxis>; MAX_LOOPS],
    pub num_loops: u8,
    pub buffers: [Option<StagedBuf>; MAX_BUFFERS],
    pub num_buffers: u8,
}

impl Default for LoopNest {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl LoopNest {
    /// Creates an empty [`LoopNest`].
    #[inline]
    pub const fn new() -> Self {
        Self {
            loops: [None; MAX_LOOPS],
            num_loops: 0,
            buffers: [None; MAX_BUFFERS],
            num_buffers: 0,
        }
    }

    /// Applies independence facts for this nest's modeled domain and accesses.
    pub fn apply_independence_proof(
        &mut self,
        proof: &blaze_lir::polyhedral::AffineIndependenceProof,
    ) -> Result<(), crate::polyhedral_bridge::PolyhedralBridgeError> {
        crate::polyhedral_bridge::apply_independence_proof_to_nest(self, proof)
    }

    /// Appends a loop axis to the innermost position and returns its [`LoopCursor`].
    pub fn push_loop(&mut self, axis: LoopAxis) -> Result<LoopCursor, RewriteError> {
        if axis.extent == 0 || axis.step == 0 || axis.vector_width == 0 {
            return Err(RewriteError::ZeroFactor);
        }
        let cursor = LoopCursor(self.num_loops);
        *self.loops.get_mut(cursor.index()).ok_or(RewriteError::TooManyLoops)? = Some(axis);
        self.num_loops += 1;
        Ok(cursor)
    }

    /// Constructs the canonical 3-loop GEMM nest `(m, n, k)` where `m` and `n` are parallel
    /// output axes (`carries_dep = false`) and `k` is the reduction axis (`carries_dep = true`).
    pub fn matmul_canonical(m: u32, n: u32, k: u32) -> Result<Self, RewriteError> {
        let mut nest = Self::new();
        nest.push_loop(LoopAxis::seq("m", m, false))?;
        nest.push_loop(LoopAxis::seq("n", n, false))?;
        nest.push_loop(LoopAxis::seq("k", k, true))?;
        Ok(nest)
    }

    /// Reads the [`LoopAxis`] at `cursor`, if in bounds.
    #[inline]
    pub const fn get(&self, cursor: LoopCursor) -> Option<LoopAxis> {
        if cursor.0 >= self.num_loops {
            return None;
        }
        match const_get(&self.loops, cursor.index()) {
            Some(slot) => *slot,
            None => None,
        }
    }

    /// Finds the first loop matching `name`.
    pub fn cursor_by_name(&self, name: &str) -> Option<LoopCursor> {
        let active = self.loops.get(..usize::from(self.num_loops))?;
        (0..self.num_loops).zip(active)
            .find(|(_, slot)| slot.is_some_and(|axis| axis.name == name))
            .map(|(i, _)| LoopCursor(i))
    }

    /// Total staged workgroup-shared SRAM footprint, or `u64::MAX` for overflow or an
    /// invalid public buffer count.
    pub fn total_shared_bytes(&self) -> u64 {
        self.staged_bytes(SpaceKind::Shared)
    }

    fn staged_bytes(&self, space: SpaceKind) -> u64 {
        let mut total = 0u64;
        let Some(active) = self.buffers.get(..usize::from(self.num_buffers)) else {
            return u64::MAX;
        };
        for slot in active {
            let Some(buf) = slot else { return u64::MAX };
            if buf.space == space {
                total = buf.end_offset(total);
            }
        }
        total
    }

    /// Splits the loop at `cursor` into `(outer, inner)` where `inner.extent == factor` and
    /// `outer.extent == axis.extent / factor`. Refuses non-divisible splits loudly.
    pub fn split(
        &mut self,
        cursor: LoopCursor,
        factor: u32,
        outer_name: &'static str,
        inner_name: &'static str,
    ) -> Result<(LoopCursor, LoopCursor), RewriteError> {
        if factor == 0 {
            return Err(RewriteError::ZeroFactor);
        }
        let len = usize::from(self.num_loops);
        let Some(axis) = self.get(cursor) else {
            return Err(RewriteError::InvalidCursor(cursor));
        };
        if axis.extent % factor != 0 {
            return Err(RewriteError::NonDivisibleSplit { extent: axis.extent, factor });
        }
        let slots = self.loops.get_mut(cursor.index()..=len).ok_or(RewriteError::TooManyLoops)?;
        let Some((first, rest)) = slots.split_first_mut() else {
            return Err(RewriteError::InvalidCursor(cursor));
        };
        let next = cursor.0.checked_add(1).ok_or(RewriteError::TooManyLoops)?;
        let step = axis.step.checked_mul(factor).ok_or(RewriteError::StepOverflow)?;
        let outer = LoopAxis {
            name: outer_name,
            extent: axis.extent / factor,
            step,
            binding: axis.binding,
            vector_width: 1,
            carries_dep: axis.carries_dep,
        };
        let inner = LoopAxis {
            name: inner_name,
            extent: factor,
            step: axis.step,
            binding: AxisBinding::Seq,
            vector_width: axis.vector_width,
            carries_dep: axis.carries_dep,
        };
        *first = Some(outer);
        let mut carry = Some(inner);
        for slot in rest {
            core::mem::swap(slot, &mut carry);
        }
        self.num_loops += 1;
        Ok((cursor, LoopCursor(next)))
    }

    /// Swaps two loop levels `a` and `b`.
    ///
    /// Refuses loudly with [`RewriteError::LoopCarriedDependency`] if either loop (or any loop
    /// between them) carries a loop-carried dependency.
    pub fn reorder(&mut self, a: LoopCursor, b: LoopCursor) -> Result<(), RewriteError> {
        if self.get(a).is_none() {
            return Err(RewriteError::InvalidCursor(a));
        }
        if self.get(b).is_none() {
            return Err(RewriteError::InvalidCursor(b));
        }
        if a == b {
            return Ok(());
        }
        let (lo, hi) = if a.0 < b.0 { (a, b) } else { (b, a) };
        let span = self.loops.get_mut(lo.index()..=hi.index()).ok_or(RewriteError::InvalidCursor(hi))?;
        if span.iter().flatten().any(|mid| mid.carries_dep) {
            return Err(RewriteError::LoopCarriedDependency { outer: lo, inner: hi });
        }
        let [first, .., last] = span else { return Err(RewriteError::InvalidCursor(hi)) };
        core::mem::swap(first, last);
        Ok(())
    }

    /// Fuses two adjacent loops `first` and `second` (`first.0 + 1 == second.0`) into one loop of
    /// extent `first.extent * second.extent`.
    pub fn fuse(
        &mut self,
        first: LoopCursor,
        second: LoopCursor,
        fused_name: &'static str,
    ) -> Result<LoopCursor, RewriteError> {
        let Some(a) = self.get(first) else {
            return Err(RewriteError::InvalidCursor(first));
        };
        let Some(b) = self.get(second) else {
            return Err(RewriteError::InvalidCursor(second));
        };
        if first.0.saturating_add(1) != second.0 {
            return Err(RewriteError::NonAdjacentFuse { first, second });
        }
        if b.binding != AxisBinding::Seq && a.binding != b.binding {
            return Err(RewriteError::IncompatibleBindings { first: a.binding, second: b.binding });
        }

        let fused = LoopAxis {
            name: fused_name,
            extent: a.extent.checked_mul(b.extent).ok_or(RewriteError::ExtentOverflow)?,
            step: b.step,
            binding: a.binding,
            vector_width: b.vector_width,
            carries_dep: a.carries_dep || b.carries_dep,
        };
        let slots = self.loops.get_mut(first.index()..usize::from(self.num_loops))
            .ok_or(RewriteError::TooManyLoops)?;
        let Some((head, rest)) = slots.split_first_mut() else {
            return Err(RewriteError::InvalidCursor(first));
        };
        *head = Some(fused);
        let mut carry = None;
        for slot in rest.iter_mut().rev() {
            core::mem::swap(slot, &mut carry);
        }
        self.num_loops -= 1;
        Ok(first)
    }

    /// Stages a tile buffer into `space` with CuTe `layout`, statically verifying SRAM bank
    /// conflicts ([`CuteLayout::check_bank_conflicts`]) and hardware SRAM/TMEM capacity on
    /// `target`.
    pub fn stage_mem(
        &mut self,
        name: &'static str,
        space: SpaceKind,
        layout: CuteLayout,
        elem_bytes: u32,
        stages: u8,
        target: &TargetModel,
    ) -> Result<u8, RewriteError> {
        if elem_bytes == 0 || stages == 0 || layout.size() == 0 {
            return Err(RewriteError::ZeroFactor);
        }
        let idx = self.num_buffers;
        if usize::from(idx) >= MAX_BUFFERS {
            return Err(RewriteError::TooManyBuffers);
        }

        let buf = StagedBuf { name, space, layout, elem_bytes, stages };
        match space {
            SpaceKind::Shared => {
                if target.banks > 0 {
                    layout
                        .check_bank_conflicts(elem_bytes, target.bank_config())
                        .map_err(RewriteError::BankConflict)?;
                }
                let required = buf.end_offset(self.total_shared_bytes());
                if required > u64::from(target.shared_mem_bytes) {
                    return Err(RewriteError::SharedMemExceeded {
                        required,
                        available: target.shared_mem_bytes,
                    });
                }
            }
            SpaceKind::TensorMem => {
                let required = buf.end_offset(self.staged_bytes(SpaceKind::TensorMem));
                if required > u64::from(target.tensor_mem_bytes) {
                    return Err(RewriteError::SharedMemExceeded {
                        required,
                        available: target.tensor_mem_bytes,
                    });
                }
            }
            SpaceKind::Global | SpaceKind::Reg => {}
        }

        *self.buffers.get_mut(usize::from(idx)).ok_or(RewriteError::TooManyBuffers)? = Some(buf);
        self.num_buffers += 1;
        Ok(idx)
    }

    /// Vectorizes the loop at `cursor` to SIMD/vector width `width` (must be power of two dividing
    /// `axis.extent`, with no loop-carried dependency when `width > 1`).
    pub fn vectorize(&mut self, cursor: LoopCursor, width: u8) -> Result<(), RewriteError> {
        let Some(mut axis) = self.get(cursor) else {
            return Err(RewriteError::InvalidCursor(cursor));
        };
        if width == 0 || !width.is_power_of_two() || axis.extent % u32::from(width) != 0 {
            return Err(RewriteError::InvalidVectorWidth { width, extent: axis.extent });
        }
        if width > 1 && axis.carries_dep {
            return Err(RewriteError::LoopCarriedDependency { outer: cursor, inner: cursor });
        }
        axis.vector_width = width;
        *self.loops.get_mut(cursor.index()).ok_or(RewriteError::InvalidCursor(cursor))? = Some(axis);
        Ok(())
    }

    /// Binds the loop at `cursor` to hardware axis `binding`.
    ///
    /// Refuses duplicate non-sequential bindings and refuses parallelizing a loop that carries a
    /// loop-carried dependency.
    pub fn bind(&mut self, cursor: LoopCursor, binding: AxisBinding) -> Result<(), RewriteError> {
        let Some(mut axis) = self.get(cursor) else {
            return Err(RewriteError::InvalidCursor(cursor));
        };
        if binding != AxisBinding::Seq {
            if axis.carries_dep {
                return Err(RewriteError::LoopCarriedDependency { outer: cursor, inner: cursor });
            }
            let active = self.loops.get(..usize::from(self.num_loops)).ok_or(RewriteError::TooManyLoops)?;
            for (i, slot) in active.iter().enumerate() {
                if i != cursor.index() && slot.is_some_and(|other| other.binding == binding) {
                    return Err(RewriteError::DuplicateAxisBinding(binding));
                }
            }
        }
        axis.binding = binding;
        *self.loops.get_mut(cursor.index()).ok_or(RewriteError::InvalidCursor(cursor))? = Some(axis);
        Ok(())
    }
}

// ===========================================================================
// Helion-Style Late Config Binding (`LateConfig`, `ConfigSpace`, `BoundKernel`)
// ===========================================================================

/// Fixed capacity for enumerated valid candidates inside [`ConfigSpace`].
pub const MAX_CONFIG_CANDIDATES: usize = 32;

/// Finds a 1-way bank-conflict-free element-space [`Swizzle`] for both `A (tile_m × tile_k)` and
/// `B (tile_n × tile_k)` under `cfg`, returning `Swizzle::NONE` when unswizzled is already
/// conflict-free or the target has no SRAM banks.
fn synthesize_ab_swizzle(
    tile_m: u32,
    tile_n: u32,
    tile_k: u32,
    elem_bytes: u32,
    cfg: BankConfig,
) -> Option<Swizzle> {
    if cfg.banks <= 1 || elem_bytes == 0 {
        return Some(Swizzle::NONE);
    }
    let tile_a = CuteLayout::row_major(tile_m, tile_k);
    let tile_b = CuteLayout::row_major(tile_n, tile_k);
    let is_clean = |sw: Swizzle| -> bool {
        tile_a.with_swizzle(sw).check_bank_conflicts(elem_bytes, cfg).is_ok()
            && tile_b.with_swizzle(sw).check_bank_conflicts(elem_bytes, cfg).is_ok()
    };

    if is_clean(Swizzle::NONE) {
        return Some(Swizzle::NONE);
    }

    let elems_per_word = (cfg.word_bytes / elem_bytes.max(1)).max(1);
    let Ok(default_base) = u8::try_from(elems_per_word.trailing_zeros().min(3)) else { return None };
    let bases = [default_base, 0u8, 1u8, 2u8, 3u8];
    let Ok(max_bits) = u8::try_from(cfg.banks.trailing_zeros().min(6)) else { return None };

    for &base in &bases {
        let mut bits = max_bits;
        while bits >= 1 {
            for shift in bits..=10u8 {
                let sw = Swizzle::xor(bits, base, shift);
                if is_clean(sw) {
                    return Some(sw);
                }
            }
            bits -= 1;
        }
    }
    None
}

/// Helion-style late-bound tiling & execution configuration decoupled from the algorithm's
/// [`LoopNest`], bound and verified against a concrete [`TargetModel`] via [`bind_config`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct LateConfig {
    pub tile_m: u32,
    pub tile_n: u32,
    pub tile_k: u32,
    pub elem_bytes: u32,
    pub pipeline_stages: u8,
    pub async_copy: bool,
    pub producer_warpgroups: u8,
    pub consumer_warpgroups: u8,
    pub vector_width: u8,
    pub swizzle: Swizzle,
    pub goal: OptGoal,
}

impl LateConfig {
    /// Converts this late config into a declarative [`Schedule`].
    #[inline]
    pub const fn to_schedule(self) -> Schedule {
        Schedule {
            tile_m: self.tile_m,
            tile_n: self.tile_n,
            tile_k: self.tile_k,
            elem_bytes: self.elem_bytes,
            pipeline_stages: self.pipeline_stages,
            async_copy: self.async_copy,
            producer_warpgroups: self.producer_warpgroups,
            consumer_warpgroups: self.consumer_warpgroups,
            vector_width: self.vector_width,
            swizzle: self.swizzle,
            goal: self.goal,
        }
    }

    /// Lifts a declarative [`Schedule`] into a [`LateConfig`].
    #[inline]
    pub const fn from_schedule(s: Schedule) -> Self {
        Self {
            tile_m: s.tile_m,
            tile_n: s.tile_n,
            tile_k: s.tile_k,
            elem_bytes: s.elem_bytes,
            pipeline_stages: s.pipeline_stages,
            async_copy: s.async_copy,
            producer_warpgroups: s.producer_warpgroups,
            consumer_warpgroups: s.consumer_warpgroups,
            vector_width: s.vector_width,
            swizzle: s.swizzle,
            goal: s.goal,
        }
    }

    /// Lifts a live-probed [`blaze_hw_probe::SynthesizedSchedule`] into a Helion [`LateConfig`],
    /// translating warp counts to warpgroups and synthesizing a bank-conflict-free element-space
    /// [`Swizzle`] matching `synth.proof.bank_count()`.
    pub fn from_synthesized(
        synth: &blaze_hw_probe::SynthesizedSchedule,
        elem_bytes: u32,
        goal: OptGoal,
    ) -> Self {
        let banks = u32::from(synth.proof.bank_count());
        let bank_cfg = BankConfig {
            banks,
            word_bytes: 4,
            warp_lanes: if banks == 0 { 0 } else { banks.min(32) },
        };
        let swizzle = synthesize_ab_swizzle(synth.tile_m, synth.tile_n, synth.tile_k, elem_bytes, bank_cfg)
            .unwrap_or_else(|| {
                if synth.swizzle_bits > 0 && synth.swizzle_shift > 0 {
                    Swizzle::xor(synth.swizzle_bits, 0, synth.swizzle_shift)
                } else {
                    Swizzle::NONE
                }
            });
        let warpgroups = |warps: u8| warps / 4 + u8::from(warps % 4 != 0);
        let producer_warpgroups = warpgroups(synth.producer_warps);
        let consumer_warpgroups = warpgroups(synth.consumer_warps).max(1);
        Self {
            tile_m: synth.tile_m,
            tile_n: synth.tile_n,
            tile_k: synth.tile_k,
            elem_bytes,
            pipeline_stages: synth.pipeline_stages.max(1),
            async_copy: synth.use_async_dma,
            producer_warpgroups,
            consumer_warpgroups,
            vector_width: synth.vector_width.max(1),
            swizzle,
            goal,
        }
    }
}

/// Fixed-capacity `#![no_std]` enumerated space of verified [`LateConfig`] candidates for a
/// concrete problem geometry and [`TargetModel`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct ConfigSpace {
    pub configs: [Option<LateConfig>; MAX_CONFIG_CANDIDATES],
    pub len: u8,
}

impl ConfigSpace {
    /// Enumerates up to [`MAX_CONFIG_CANDIDATES`] statically verified [`LateConfig`] candidates
    /// that pass [`verify_schedule`] on `target` for problem `(m, n, k, elem_bytes, goal)`.
    pub fn enumerate_valid(
        m: u32,
        n: u32,
        k: u32,
        elem_bytes: u32,
        goal: OptGoal,
        target: &TargetModel,
    ) -> Self {
        let mut space = Self { configs: [None; MAX_CONFIG_CANDIDATES], len: 0 };
        if m == 0 || n == 0 || k == 0 || elem_bytes == 0 {
            return space;
        }
        let bank_cfg = target.bank_config();
        let tile_pool: [u32; 5] = [16, 32, 64, 128, 8];
        let k_pool: [u32; 4] = [16, 32, 64, 8];
        let max_stages: u8 = if target.has_async_copy { 3 } else { 2 };

        for &tm in &tile_pool {
            if tm > m && m >= 16 {
                continue;
            }
            for &tn in &tile_pool {
                if tn > n && n >= 16 {
                    continue;
                }
                for &tk in &k_pool {
                    if tk > k && k >= 16 {
                        continue;
                    }
                    let Some(swizzle) = synthesize_ab_swizzle(tm, tn, tk, elem_bytes, bank_cfg) else {
                        continue;
                    };
                    for stages in 1u8..=max_stages {
                        let async_copy = target.has_async_copy && stages >= 2;
                        let producer_wg = if target.has_warp_specialization && async_copy { 1 } else { 0 };
                        let vec_w = if (u64::from(tk) * u64::from(elem_bytes)) % 16 == 0 {
                            u8::try_from(16 / elem_bytes).unwrap_or(u8::MAX).clamp(1, 8)
                        } else {
                            1
                        };
                        let cfg = LateConfig {
                            tile_m: tm,
                            tile_n: tn,
                            tile_k: tk,
                            elem_bytes,
                            pipeline_stages: stages,
                            async_copy,
                            producer_warpgroups: producer_wg,
                            consumer_warpgroups: 1,
                            vector_width: vec_w,
                            swizzle,
                            goal,
                        };
                        if verify_schedule(cfg.to_schedule(), target).is_ok() {
                            let Some(slot) = space.configs.get_mut(usize::from(space.len)) else {
                                return space;
                            };
                            *slot = Some(cfg);
                            space.len += 1;
                        }
                    }
                }
            }
        }
        space
    }

    #[inline]
    pub const fn len(&self) -> usize {
        crate::usize_from_u8(self.len)
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub const fn get(&self, idx: usize) -> Option<LateConfig> {
        if idx >= self.len() {
            return None;
        }
        match const_get(&self.configs, idx) {
            Some(slot) => *slot,
            None => None,
        }
    }

    /// Selects the highest-scoring valid [`LateConfig`] according to its [`OptGoal`].
    pub fn best(&self) -> Option<LateConfig> {
        let mut best_cfg: Option<LateConfig> = None;
        let mut best_score = 0u64;
        for &cfg in self.configs.get(..self.len())?.iter().flatten() {
            let area = u64::from(cfg.tile_m).saturating_mul(u64::from(cfg.tile_n));
            let sram_elems = u64::from(cfg.tile_m)
                .saturating_mul(u64::from(cfg.tile_k))
                .saturating_add(u64::from(cfg.tile_k).saturating_mul(u64::from(cfg.tile_n)))
                .max(1);
            let score = match cfg.goal {
                OptGoal::MaxThroughput => area.saturating_mul(u64::from(cfg.pipeline_stages)),
                OptGoal::MinLatency => {
                    let stage_bonus = u64::from(4u8.saturating_sub(cfg.pipeline_stages.min(3)));
                    stage_bonus.saturating_mul(100_000).saturating_add(area)
                }
                OptGoal::MinEnergy => {
                    let flops = area.saturating_mul(u64::from(cfg.tile_k)).saturating_mul(2);
                    flops.saturating_mul(100) / sram_elems
                }
            };
            if best_cfg.is_none() || score > best_score {
                best_cfg = Some(cfg);
                best_score = score;
            }
        }
        best_cfg
    }
}

/// Verified, hardware-bound kernel combining an Exo [`LoopNest`], Helion [`LateConfig`],
/// [`VerifiedSchedule`] proof, concrete [`TargetModel`], and CuTe operand/TV layouts.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct BoundKernel {
    nest: LoopNest,
    config: LateConfig,
    verified: VerifiedSchedule,
    target: TargetModel,
    tile_a: CuteLayout,
    tile_b: CuteLayout,
    tv: TvLayout,
}

impl BoundKernel {
    #[inline]
    pub const fn nest(&self) -> &LoopNest {
        &self.nest
    }

    #[inline]
    pub const fn config(&self) -> LateConfig {
        self.config
    }

    #[inline]
    pub const fn verified(&self) -> VerifiedSchedule {
        self.verified
    }

    #[inline]
    pub const fn target(&self) -> TargetModel {
        self.target
    }

    #[inline]
    pub const fn tile_a(&self) -> CuteLayout {
        self.tile_a
    }

    #[inline]
    pub const fn tile_b(&self) -> CuteLayout {
        self.tile_b
    }

    #[inline]
    pub const fn tv_layout(&self) -> TvLayout {
        self.tv
    }

    /// Verified shared-memory footprint in bytes from [`VerifiedSchedule`].
    #[inline]
    pub const fn shared_bytes_used(&self) -> u32 {
        self.verified.shared_bytes_used()
    }

    /// 3D compute workgroup launch geometry `[x, y, z]` respecting 256-thread X-axis portability
    /// while preserving exact `total_threads()`.
    #[inline]
    pub const fn workgroup_size(&self) -> [u32; 3] {
        let total = self.verified.total_threads();
        if total <= 256 {
            return [total, 1, 1];
        }
        // Use the largest power-of-two divisor that fits X, including
        // schedules with odd numbers of 128-thread warpgroups.
        let mut x = 256;
        while total % x != 0 {
            x /= 2;
        }
        [x, total / x, 1]
    }
}

/// Helion-style late config binding: statically verifies `cfg` and every staged buffer in `nest`
/// against `target`, producing a proof-carrying [`BoundKernel`].
pub fn bind_config(
    nest: &LoopNest,
    cfg: LateConfig,
    target: &TargetModel,
) -> Result<BoundKernel, ScheduleError> {
    if nest.num_loops == 0 {
        return Err(ScheduleError::ZeroTileDim);
    }
    for (required, actual) in [
        (usize::from(nest.num_loops), nest.loops.len()),
        (usize::from(nest.num_buffers), nest.buffers.len()),
    ] {
        if required > actual {
            return Err(ScheduleError::BufferTooSmall { required, actual });
        }
    }
    let verified = verify_schedule(cfg.to_schedule(), target)?;

    for (space, available) in [
        (SpaceKind::Shared, target.shared_mem_bytes),
        (SpaceKind::TensorMem, target.tensor_mem_bytes),
    ] {
        let required = nest.staged_bytes(space);
        if required > u64::from(available) {
            return Err(ScheduleError::SharedMemExceeded { required, available });
        }
    }
    if target.banks > 0 {
        let bank_cfg = target.bank_config();
        for buf in nest.buffers.iter().take(usize::from(nest.num_buffers)).flatten() {
            if buf.space == SpaceKind::Shared {
                buf.layout.check_bank_conflicts(buf.elem_bytes, bank_cfg)
                    .map_err(ScheduleError::BankConflict)?;
            }
        }
    }

    let tile_a = verified.tile_a_layout();
    let tile_b = verified.tile_b_layout();
    let Ok(tv) = verified.tv_layout() else {
        return Err(ScheduleError::UnalignedToWarp);
    };

    Ok(BoundKernel {
        nest: *nest,
        config: cfg,
        verified,
        target: *target,
        tile_a,
        tile_b,
        tv,
    })
}

// ===========================================================================
// Futhark-Style Incremental Flattening (`FlattenVersion`, `FlattenedKernelSet`)
// ===========================================================================

/// Futhark-style incremental flattening execution variant for nested `(outer, inner)` parallelism.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum FlattenVersion {
    /// Map one workgroup per outer segment and reduce the inner dimension inside shared SRAM.
    IntraGroupShared,
    /// Map one thread per outer segment and loop sequentially over short inner dimensions
    /// (zero workgroup barriers, maximal outer occupancy).
    SequentialInner,
    /// Flatten `outer × inner` across the full global grid with segmented parallel reduction
    /// when `inner_len` exceeds single-workgroup / shared-memory capacity.
    FlatSegmented,
}

/// Pre-verified Futhark-style multi-version flattening table selecting the optimal
/// [`FlattenVersion`] at dispatch time without recompilation.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct FlattenedKernelSet {
    pub outer_max: u32,
    pub inner_max: u32,
    pub elem_bytes: u32,
    pub intra_group_inner_cap: u32,
    pub seq_outer_threshold: u32,
    pub target: &'static str,
}

impl FlattenedKernelSet {
    /// Builds and verifies flattening capacity thresholds for `(outer_max, inner_max, elem_bytes)`
    /// on `target`.
    pub fn build(
        outer_max: u32,
        inner_max: u32,
        elem_bytes: u32,
        target: &TargetModel,
    ) -> Result<Self, ScheduleError> {
        if outer_max == 0 || inner_max == 0 || elem_bytes == 0 {
            return Err(ScheduleError::ZeroTileDim);
        }
        if target.warp_size == 0 || target.max_threads_per_group == 0 {
            return Err(ScheduleError::UnalignedToWarp);
        }
        let sram_elem_cap = (target.shared_mem_bytes / elem_bytes).min(target.max_threads_per_group);
        if sram_elem_cap == 0 {
            return Err(ScheduleError::SharedMemExceeded {
                required: u64::from(elem_bytes),
                available: target.shared_mem_bytes,
            });
        }
        let intra_group_inner_cap = sram_elem_cap.min(inner_max).max(1);
        let seq_outer_threshold = target.max_threads_per_group.max(target.warp_size.saturating_mul(4));
        Ok(Self {
            outer_max,
            inner_max,
            elem_bytes,
            intra_group_inner_cap,
            seq_outer_threshold,
            target: target.name,
        })
    }

    /// Selects the optimal [`FlattenVersion`] for dynamic problem dimensions `(outer_len, inner_len)`
    /// on `target`.
    pub fn select_version(
        &self,
        outer_len: u32,
        inner_len: u32,
        target: &TargetModel,
    ) -> Result<FlattenVersion, ScheduleError> {
        if outer_len == 0 || inner_len == 0 {
            return Err(ScheduleError::ZeroTileDim);
        }
        if target.warp_size == 0 || target.max_threads_per_group == 0 {
            return Err(ScheduleError::UnalignedToWarp);
        }
        let live_sram_cap = (target.shared_mem_bytes / self.elem_bytes.max(1))
            .min(target.max_threads_per_group)
            .min(self.intra_group_inner_cap);
        let inner_bytes = u64::from(inner_len).saturating_mul(u64::from(self.elem_bytes));

        if outer_len >= self.seq_outer_threshold && inner_len <= target.warp_size {
            return Ok(FlattenVersion::SequentialInner);
        }
        if inner_len <= live_sram_cap && inner_bytes <= u64::from(target.shared_mem_bytes) {
            return Ok(FlattenVersion::IntraGroupShared);
        }
        Ok(FlattenVersion::FlatSegmented)
    }
}
