//! Tree-level RVSDG combinator fusion pass (`Map ∘ Filter ∘ Map ∘ Reduce`/`Scan`/`Zip`)
//! guided by a Welder `SetConnect`/`Propagate` multi-level tile-traffic cost model (OSDI '23)
//! and MPK SM-level task-graph capacity bounds (OSDI '26).
//!
//! Collapses multi-stage functional stream pipelines into a single zero-allocation
//! [`NodeKind::FusedPipeline`] loop whenever fusion strictly reduces memory traffic and fits
//! target register / TMEM / shared-memory capacity, eliminates intermediate stream nodes,
//! preserves linear RVSDG state edges and Cypress [`crate::gpu::EventArray`] edges, and
//! re-verifies the resulting module.

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::numeric::{u64_from_u32, usize_to_u32_sat};
use crate::verify::{GpuAirVerifyError, VerifiedGpuAir, verify_module};
use crate::gpu::{
    AirGpuModule, AirGpuTy, EffectMask, EventOp, FusedSink, FusedStage, NodeId, NodeKind,
    RangeU32, RegionId, ScalarTy, Uniformity, ValDef, ValId,
};

#[inline]
const fn u64_from_u8(v: u8) -> u64 {
    u64::from_le_bytes([v, 0, 0, 0, 0, 0, 0, 0])
}

#[inline]
const fn u128_from_u64(v: u64) -> u128 {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = v.to_le_bytes();
    u128::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7, 0, 0, 0, 0, 0, 0, 0, 0])
}

#[inline]
const fn u128_low_u64(v: u128) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = v.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

/// Maximum number of combinator stages fused into one [`NodeKind::FusedPipeline`].
pub const MAX_FUSED_STAGES: usize = 32;

/// Maximum producer-consumer edges tracked in one Welder [`TileTrafficPlan`].
pub const MAX_TILE_EDGES: usize = 64;

/// Memory hierarchy level connecting a producer-consumer edge in Welder's tile-graph
/// (`SetConnect(edge, MemLevel)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum MemLevel {
    /// Thread/warp-private registers (zero SRAM/HBM traffic, highest bandwidth).
    Register = 0,
    /// Blackwell SM100 Tensor Memory (dedicated 256 KiB MMA accumulator SRAM per SM).
    Tmem = 1,
    /// Shared Memory / Metal Threadgroup Memory / CPU L1-L2 tile scratchpad.
    Smem = 2,
    /// Global High-Bandwidth Memory / Unified DRAM (unfused materialization).
    Hbm = 3,
}

/// Hardware memory-hierarchy capacity and bandwidth profile for Welder tile-traffic scoring
/// and MPK SM-level task-graph fusion decisions.
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub struct TargetMemHierarchy {
    /// Human-readable hardware profile name.
    pub name: &'static str,
    /// Per-SM / per-core register file capacity in bytes.
    pub reg_bytes_per_sm: u64,
    /// Per-SM dedicated Tensor Memory capacity in bytes (`0` on non-Blackwell targets).
    pub tmem_bytes_per_sm: u64,
    /// Per-SM shared memory / Metal threadgroup memory / CPU L1d tile scratchpad capacity in bytes.
    pub smem_bytes_per_sm: u64,
    /// Aggregate register file bandwidth in GB/s.
    pub reg_bw_gbps: u64,
    /// Aggregate TMEM bandwidth in GB/s (`0` if unsupported).
    pub tmem_bw_gbps: u64,
    /// Aggregate SMEM / threadgroup / L1 bandwidth in GB/s.
    pub smem_bw_gbps: u64,
    /// Aggregate HBM / unified DRAM bandwidth in GB/s.
    pub hbm_bw_gbps: u64,
    /// Unfused kernel-launch / loop-boundary overhead expressed in equivalent HBM bytes.
    pub launch_overhead_bytes: u64,
}

impl TargetMemHierarchy {
    /// Apple M4 GPU core profile (32 KiB threadgroup memory, 64 KiB regs/core, 273 GB/s unified RAM).
    pub const fn apple_m4() -> Self {
        Self {
            name: "apple-m4",
            reg_bytes_per_sm: 64 * 1024,
            tmem_bytes_per_sm: 0,
            smem_bytes_per_sm: 32 * 1024,
            reg_bw_gbps: 32_000,
            tmem_bw_gbps: 0,
            smem_bw_gbps: 6_400,
            hbm_bw_gbps: 273,
            launch_overhead_bytes: 4_096,
        }
    }

    /// Apple M5 GPU core profile (64 KiB threadgroup memory, 128 KiB regs/core, 546 GB/s unified RAM).
    pub const fn apple_m5() -> Self {
        Self {
            name: "apple-m5",
            reg_bytes_per_sm: 128 * 1024,
            tmem_bytes_per_sm: 0,
            smem_bytes_per_sm: 64 * 1024,
            reg_bw_gbps: 64_000,
            tmem_bw_gbps: 0,
            smem_bw_gbps: 12_800,
            hbm_bw_gbps: 546,
            launch_overhead_bytes: 4_096,
        }
    }

    /// NVIDIA Hopper SM90 (H100 SXM5: 228 KiB SMEM, 256 KiB regs/SM, 3.35 TB/s HBM3, no TMEM).
    pub const fn hopper_sm90() -> Self {
        Self {
            name: "hopper-sm90",
            reg_bytes_per_sm: 256 * 1024,
            tmem_bytes_per_sm: 0,
            smem_bytes_per_sm: 228 * 1024,
            reg_bw_gbps: 120_000,
            tmem_bw_gbps: 0,
            smem_bw_gbps: 33_000,
            hbm_bw_gbps: 3_350,
            launch_overhead_bytes: 4_096,
        }
    }

    /// NVIDIA Blackwell SM100 (B200: 228 KiB SMEM, 256 KiB TMEM, 256 KiB regs/SM, 8.0 TB/s HBM3e).
    pub const fn blackwell_sm100() -> Self {
        Self {
            name: "blackwell-sm100",
            reg_bytes_per_sm: 256 * 1024,
            tmem_bytes_per_sm: 256 * 1024,
            smem_bytes_per_sm: 228 * 1024,
            reg_bw_gbps: 180_000,
            tmem_bw_gbps: 90_000,
            smem_bw_gbps: 45_000,
            hbm_bw_gbps: 8_000,
            launch_overhead_bytes: 4_096,
        }
    }

    /// Modern CPU core hierarchy (4 KiB vector regs, 64 KiB L1d/L2 scratchpad, 120 GB/s DRAM).
    pub const fn cpu_l1_l2_ram() -> Self {
        Self {
            name: "cpu-l1-l2-ram",
            reg_bytes_per_sm: 4 * 1024,
            tmem_bytes_per_sm: 0,
            smem_bytes_per_sm: 64 * 1024,
            reg_bw_gbps: 8_000,
            tmem_bw_gbps: 0,
            smem_bw_gbps: 1_600,
            hbm_bw_gbps: 120,
            launch_overhead_bytes: 256,
        }
    }

    /// Per-SM / per-core byte capacity of `level` (`u64::MAX` for unbounded global HBM/RAM).
    #[inline]
    pub const fn capacity_bytes(&self, level: MemLevel) -> u64 {
        match level {
            MemLevel::Register => self.reg_bytes_per_sm,
            MemLevel::Tmem => self.tmem_bytes_per_sm,
            MemLevel::Smem => self.smem_bytes_per_sm,
            MemLevel::Hbm => u64::MAX,
        }
    }

    /// Aggregate bandwidth of `level` in GB/s.
    #[inline]
    pub const fn bandwidth_gbps(&self, level: MemLevel) -> u64 {
        match level {
            MemLevel::Register => self.reg_bw_gbps,
            MemLevel::Tmem => self.tmem_bw_gbps,
            MemLevel::Smem => self.smem_bw_gbps,
            MemLevel::Hbm => self.hbm_bw_gbps,
        }
    }

    /// Returns `true` iff this hardware target provides non-zero capacity & bandwidth at `level`.
    #[inline]
    pub const fn supports_level(&self, level: MemLevel) -> bool {
        self.capacity_bytes(level) > 0 && self.bandwidth_gbps(level) > 0
    }
}

/// One producer-consumer edge in a Welder tile-graph.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq))]
pub struct TileEdge {
    /// Producer RVSDG node ID.
    pub producer: NodeId,
    /// Consumer RVSDG node ID.
    pub consumer: NodeId,
    /// Assigned memory hierarchy level connecting producer and consumer.
    pub level: MemLevel,
    /// Scalar element width in bytes (e.g. `4` for `f32`, `8` for `f64`).
    pub elem_bytes: u32,
    /// Total logical elements crossing this edge across the full dispatch.
    pub total_elems: u64,
    /// Propagated per-SM / per-CTA tile shape `[m, n, k]`.
    pub tile_dims: [u32; 3],
    /// Multi-buffering pipeline stage multiplier (`1` single-buffered, `2` double-buffered TMA).
    pub stages: u8,
    /// If `true`, requires cross-lane tile exchange (`Smem`/`Tmem`) and cannot live purely in registers.
    pub requires_shared_tile: bool,
}

impl TileEdge {
    const EMPTY: Self = Self {
        producer: NodeId(0),
        consumer: NodeId(0),
        level: MemLevel::Hbm,
        elem_bytes: 4,
        total_elems: 0,
        tile_dims: [1, 1, 1],
        stages: 1,
        requires_shared_tile: false,
    };

    /// Constructs a new tile-graph edge initially unconnected (`MemLevel::Hbm`).
    #[inline]
    pub const fn new(
        producer: NodeId,
        consumer: NodeId,
        elem_bytes: u32,
        total_elems: u64,
        stages: u8,
        requires_shared_tile: bool,
    ) -> Self {
        Self {
            producer,
            consumer,
            level: MemLevel::Hbm,
            elem_bytes,
            total_elems,
            tile_dims: [0, 0, 0],
            stages,
            requires_shared_tile,
        }
    }

    /// On-chip per-SM byte footprint required to stage this edge's propagated tile.
    #[inline]
    pub const fn tile_footprint_bytes(&self) -> u64 {
        let [m, n, k] = self.tile_dims;
        let m = if m == 0 { 1 } else { u64_from_u32(m) };
        let n = if n == 0 { 1 } else { u64_from_u32(n) };
        let k = if k == 0 { 1 } else { u64_from_u32(k) };
        let st = if self.stages == 0 { 1 } else { u64_from_u8(self.stages) };
        m.saturating_mul(n)
            .saturating_mul(k)
            .saturating_mul(u64_from_u32(self.elem_bytes))
            .saturating_mul(st)
    }

    /// Global HBM/DRAM traffic incurred if this edge is NOT fused (producer write + consumer read).
    #[inline]
    pub const fn unfused_hbm_bytes(&self) -> u64 {
        self.total_elems.saturating_mul(u64_from_u32(self.elem_bytes)).saturating_mul(2)
    }
}

/// Deterministic fixed-point Welder traffic & capacity evaluation result.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq))]
#[derive(Default)]
#[must_use]
pub struct TrafficScore {
    /// Baseline HBM/DRAM bytes moved if every edge were materialized unfused.
    pub unfused_hbm_bytes: u64,
    /// Remaining HBM/DRAM bytes moved under the plan's `MemLevel` assignments.
    pub fused_hbm_bytes: u64,
    /// Net HBM/DRAM bytes eliminated by fusion (`unfused_hbm_bytes - fused_hbm_bytes`).
    pub hbm_bytes_saved: u64,
    /// Concurrent per-SM register bytes required by `MemLevel::Register` edges.
    pub reg_bytes_used: u64,
    /// Concurrent per-SM TMEM bytes required by `MemLevel::Tmem` edges.
    pub tmem_bytes_used: u64,
    /// Concurrent per-SM shared-memory / threadgroup / L1 bytes required by `MemLevel::Smem` edges.
    pub smem_bytes_used: u64,
    /// Bandwidth-weighted memory time cost of the unfused baseline (femtoseconds).
    pub unfused_cost_fs: u64,
    /// Bandwidth-weighted memory time cost of the fused plan (femtoseconds).
    pub fused_cost_fs: u64,
    /// `true` iff every tier fits within `target`'s hardware capacities and legal levels.
    pub fits_capacity: bool,
    /// `true` iff `fits_capacity`, `hbm_bytes_saved > 0`, and `fused_cost_fs < unfused_cost_fs`.
    pub profitable: bool,
}

/// Welder `SetConnect` / `Propagate` tile-graph plan for a candidate fusion group.
#[derive(Clone, Copy)]
pub struct TileTrafficPlan {
    edges: [TileEdge; MAX_TILE_EDGES],
    edge_count: usize,
    /// Output tile dimensions `[m, n, k]` seeded at the sink before [`Self::propagate_tile_sizes`].
    pub root_tile: [u32; 3],
    /// `true` once [`Self::propagate_tile_sizes`] has run after the latest mutation.
    pub propagated: bool,
}

impl TileTrafficPlan {
    /// Creates an empty Welder tile-traffic plan seeded with sink tile dimensions `root_tile`.
    #[inline]
    pub const fn new(root_tile: [u32; 3]) -> Self {
        Self {
            edges: [TileEdge::EMPTY; MAX_TILE_EDGES],
            edge_count: 0,
            root_tile,
            propagated: false,
        }
    }

    /// Number of edges currently recorded in the tile-graph plan.
    #[inline]
    pub const fn edge_count(&self) -> usize {
        self.edge_count
    }

    /// Read-only slice of edges in topological (producer -> consumer) order.
    #[inline]
    pub fn edges(&self) -> &[TileEdge] {
        self.edges.get(..self.edge_count).unwrap_or(&[])
    }

    /// Appends a producer-consumer [`TileEdge`] and returns its dense edge index.
    #[inline]
    pub fn add_edge(&mut self, edge: TileEdge) -> Option<usize> {
        let idx = self.edge_count;
        let slot = self.edges.get_mut(idx)?;
        *slot = edge;
        self.edge_count = idx.strict_add(1);
        self.propagated = false;
        Some(idx)
    }

    /// Welder `SetConnect(edge, level)`: assigns `level` to edge index `edge`.
    #[inline]
    pub fn set_connect(&mut self, edge: usize, level: MemLevel) -> bool {
        if edge >= self.edge_count {
            return false;
        }
        let Some(slot) = self.edges.get_mut(edge) else {
            return false;
        };
        slot.level = level;
        self.propagated = false;
        true
    }

    /// Welder `Propagate`: propagates consumer tile footprints backward across connected edges.
    pub fn propagate_tile_sizes(&mut self) {
        let root = self.root_tile.map(|dim| dim.max(1));
        let [_, _, rk] = root;

        let mut i = self.edge_count;
        while i > 0 {
            i -= 1;
            let Some(&cur) = self.edges.get(i) else { continue };
            let consumer = cur.consumer;
            let level = cur.level;
            let requires_shared = cur.requires_shared_tile;

            let mut demanded = [1u32; 3];
            let mut has_downstream = false;
            if let Some(tail) = self.edges.get(i + 1..self.edge_count) {
                for &down in tail {
                    if down.producer == consumer && down.level != MemLevel::Hbm {
                        for (dim, need) in demanded.iter_mut().zip(down.tile_dims) {
                            *dim = (*dim).max(need);
                        }
                        has_downstream = true;
                    }
                }
            }

            let [m, n, k] = if has_downstream { demanded } else { root };

            if let Some(slot) = self.edges.get_mut(i) {
                slot.tile_dims = match level {
                    MemLevel::Register => {
                        if requires_shared {
                            [m, n, 1]
                        } else {
                            [1, 1, 1]
                        }
                    }
                    MemLevel::Tmem => [m, n, 1],
                    MemLevel::Smem => [m, n, k.max(rk)],
                    MemLevel::Hbm => [m, n, k],
                };
            }
        }
        self.propagated = true;
    }

    /// Scores inter-layer HBM/SMEM/TMEM/Register traffic reduction and hardware capacity bounds.
    pub fn score_fusion_traffic(&self, target: &TargetMemHierarchy) -> TrafficScore {
        let mut unfused_hbm_bytes = 0u64;
        let mut fused_hbm_bytes = 0u64;
        let mut reg_bytes_used = 0u64;
        let mut tmem_bytes_used = 0u64;
        let mut smem_bytes_used = 0u64;
        let mut unfused_cost_fs = 0u64;
        let mut fused_cost_fs = 0u64;
        let mut fits_capacity = true;

        for edge in self.edges() {
            let raw_bytes = edge.unfused_hbm_bytes();
            let unfused_eff = raw_bytes.saturating_add(target.launch_overhead_bytes);
            unfused_hbm_bytes = unfused_hbm_bytes.saturating_add(raw_bytes);
            unfused_cost_fs =
                unfused_cost_fs.saturating_add(bytes_to_fs(unfused_eff, target.hbm_bw_gbps));

            let footprint = edge.tile_footprint_bytes();
            match edge.level {
                MemLevel::Register => {
                    if edge.requires_shared_tile || !target.supports_level(MemLevel::Register) {
                        fits_capacity = false;
                    }
                    reg_bytes_used = reg_bytes_used.saturating_add(footprint);
                    fused_cost_fs =
                        fused_cost_fs.saturating_add(bytes_to_fs(raw_bytes, target.reg_bw_gbps));
                }
                MemLevel::Tmem => {
                    if !target.supports_level(MemLevel::Tmem) {
                        fits_capacity = false;
                    }
                    tmem_bytes_used = tmem_bytes_used.saturating_add(footprint);
                    fused_cost_fs =
                        fused_cost_fs.saturating_add(bytes_to_fs(raw_bytes, target.tmem_bw_gbps));
                }
                MemLevel::Smem => {
                    if !target.supports_level(MemLevel::Smem) {
                        fits_capacity = false;
                    }
                    smem_bytes_used = smem_bytes_used.saturating_add(footprint);
                    fused_cost_fs =
                        fused_cost_fs.saturating_add(bytes_to_fs(raw_bytes, target.smem_bw_gbps));
                }
                MemLevel::Hbm => {
                    fused_hbm_bytes = fused_hbm_bytes.saturating_add(raw_bytes);
                    fused_cost_fs =
                        fused_cost_fs.saturating_add(bytes_to_fs(unfused_eff, target.hbm_bw_gbps));
                }
            }
        }

        if reg_bytes_used > target.reg_bytes_per_sm
            || tmem_bytes_used > target.tmem_bytes_per_sm
            || smem_bytes_used > target.smem_bytes_per_sm
            || [reg_bytes_used, tmem_bytes_used, smem_bytes_used].contains(&u64::MAX)
        {
            fits_capacity = false;
        }

        let hbm_bytes_saved = unfused_hbm_bytes.saturating_sub(fused_hbm_bytes);
        let profitable = fits_capacity && hbm_bytes_saved > 0 && fused_cost_fs < unfused_cost_fs;

        TrafficScore {
            unfused_hbm_bytes,
            fused_hbm_bytes,
            hbm_bytes_saved,
            reg_bytes_used,
            tmem_bytes_used,
            smem_bytes_used,
            unfused_cost_fs,
            fused_cost_fs,
            fits_capacity,
            profitable,
        }
    }
}

/// Welder `SetConnect(edge, level)` free-function entry point.
#[inline]
pub fn set_connect(plan: &mut TileTrafficPlan, edge: usize, level: MemLevel) -> bool {
    plan.set_connect(edge, level)
}

/// Welder `Propagate` free-function entry point.
#[inline]
pub fn propagate_tile_sizes(plan: &mut TileTrafficPlan) {
    plan.propagate_tile_sizes();
}

/// Welder tile-traffic & capacity scoring free-function entry point.
#[inline]
pub fn score_fusion_traffic(plan: &TileTrafficPlan, target: &TargetMemHierarchy) -> TrafficScore {
    plan.score_fusion_traffic(target)
}

/// Selects the highest-bandwidth legal [`MemLevel`] (`Register` -> `Tmem` -> `Smem` -> `Hbm`)
/// for all edges in `plan` that fits `target` capacities and strictly reduces memory traffic.
pub fn select_best_mem_level(
    plan: &mut TileTrafficPlan,
    target: &TargetMemHierarchy,
) -> (MemLevel, TrafficScore) {
    let mut best_level = MemLevel::Hbm;
    let mut best_score = TrafficScore::default();
    let mut found = false;

    for cand in [MemLevel::Register, MemLevel::Tmem, MemLevel::Smem] {
        for idx in 0..plan.edge_count() {
            set_connect(plan, idx, cand);
        }
        propagate_tile_sizes(plan);
        let score = score_fusion_traffic(plan, target);
        if score.profitable && (!found || score.fused_cost_fs < best_score.fused_cost_fs) {
            best_level = cand;
            best_score = score;
            found = true;
        }
    }

    for idx in 0..plan.edge_count() {
        set_connect(plan, idx, best_level);
    }
    propagate_tile_sizes(plan);
    let final_score = score_fusion_traffic(plan, target);
    (best_level, final_score)
}

#[inline]
const fn bytes_to_fs(bytes: u64, bw_gbps: u64) -> u64 {
    if bytes == 0 {
        return 0;
    }
    if bw_gbps == 0 {
        return u64::MAX;
    }
    let fs = u128_from_u64(bytes).strict_mul(1_000_000).strict_div(u128_from_u64(bw_gbps));
    if fs > u128_from_u64(u64::MAX) {
        u64::MAX
    } else if fs == 0 {
        1
    } else {
        u128_low_u64(fs)
    }
}

/// Telemetry returned by [`fuse_module`] proving causal fusion occurred (Rule 23).
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq))]
#[derive(Default)]
#[must_use]
pub struct FusionStats {
    /// Total combinator stages collapsed into fused pipelines (e.g. `Map + Filter + Reduce = 3`).
    pub fused_stages: u32,
    /// Number of intermediate stream loops eliminated (`fused_stages - pipelines_created`).
    pub loops_eliminated: u32,
    /// Number of [`NodeKind::FusedPipeline`] single-loop nodes created.
    pub pipelines_created: u32,
    /// Number of dead intermediate stream nodes removed from region node lists.
    pub dead_nodes_eliminated: u32,
    /// Net HBM/DRAM traffic bytes eliminated across all fused chains per Welder's cost model.
    pub hbm_bytes_saved: u64,
    /// Number of candidate chains refused because fusion exceeded target SRAM/TMEM/Reg capacity
    /// or failed to strictly reduce traffic.
    pub fusions_rejected_by_cost: u32,
    /// Memory hierarchy level selected for the most recently fused chain.
    pub last_selected_level: Option<MemLevel>,
}

/// Typed error returned by [`fuse_module`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FuseError {
    /// Input proof mismatch or post-fusion RVSDG verification failure.
    Verify(GpuAirVerifyError),
}

impl FuseError {
    fn table_allocation(error: blaze_own::AllocFailure, overflow: &'static str) -> Self {
        let what = match error {
            blaze_own::AllocFailure::CapacityOverflow { .. } => overflow,
            blaze_own::AllocFailure::Refused { .. } => "allocator refused fused AIR table",
        };
        Self::Verify(GpuAirVerifyError::InvalidTypeOrTable { what })
    }

    /// Static human-readable description without `core::fmt`.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::Verify(ref e) => e.describe(),
        }
    }
}

/// Describes one discovered fusible combinator chain in a region.
#[derive(Clone, Copy)]
struct FusibleChain {
    sink_node: NodeId,
    source_buf: ValId,
    rhs_buf: Option<ValId>,
    len: u32,
    elem: ScalarTy,
    /// Initial linear state token consumed by the first `Source`.
    in_state: ValId,
    /// Final linear state token produced by the source(s), remapped to the fused pipeline's state output.
    out_state_old: ValId,
    stages: [FusedStage; MAX_FUSED_STAGES],
    stage_count: usize,
    sink: FusedSink,
    /// Intermediate nodes eliminated when this chain fuses (`Source`, `Zip`, `Map`, `Filter`).
    dead_nodes: [NodeId; MAX_FUSED_STAGES + 3],
    dead_count: usize,
    /// Topological producer-consumer edges `(producer, consumer, elem_bytes)` for Welder scoring.
    edges: [(NodeId, NodeId, u32); MAX_FUSED_STAGES + 3],
    edge_count: usize,
    /// Welder-selected memory hierarchy level & bytes saved once scored.
    selected_level: MemLevel,
    hbm_bytes_saved: u64,
}

/// Performs tree-level combinator fusion across every region of `module` using the default
/// [`TargetMemHierarchy::apple_m4`] cost model, returning a freshly verified fused [`AirGpuModule`]
/// alongside its [`VerifiedGpuAir`] proof token and [`FusionStats`].
pub fn fuse_module(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
) -> Result<(AirGpuModule, VerifiedGpuAir, FusionStats), FuseError> using alloc: Alloc<'_> {
    fuse_module_for_target(module, verified, &TargetMemHierarchy::apple_m4())
}

/// Performs Welder traffic-guided tree-level combinator fusion across every region of `module`
/// for a specific [`TargetMemHierarchy`].
///
/// Only fuses producer-consumer chains whose [`TileTrafficPlan`] fits `target`'s register / TMEM /
/// SMEM capacity bounds and strictly reduces memory traffic.
pub fn fuse_module_for_target(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    target: &TargetMemHierarchy,
) -> Result<(AirGpuModule, VerifiedGpuAir, FusionStats), FuseError> using alloc: Alloc<'_> {
    if !verified.matches_module(module) {
        return Err(FuseError::Verify(GpuAirVerifyError::ProofMismatch));
    }
    // Clone the existing module tables into a fresh mutable module (zero stored allocators).
    let mut out = LinearGuard::new(clone_module(module), |m| m.drop_with(alloc));
    let mut stats = FusionStats::default();

    let n_count = out.node_count();
    let v_count = out.val_count();
    let r_count = out.region_count();

    // Count value uses across the entire module so we only fuse single-consumer streams.
    let mut use_counts = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    use_counts.resize(v_count, 0);
    count_value_uses(&out, use_counts.as_mut_slice());

    // Record enclosing `NodeKind::Tile` dimensions per region for Welder tile-traffic scoring.
    let mut region_tiles = LinearGuard::new(CompactVec::<[u32; 3]>::new(), |v| v.drop_with(alloc));
    region_tiles.resize(r_count, [1, 1, 1]);
    for &kind in out.node_kinds() {
        if let NodeKind::Tile { tile_m, tile_n, tile_k, body_region, .. } = kind {
            if let Some(slot) = region_tiles.as_mut_slice().get_mut(body_region.index()) {
                *slot = [u32::from(tile_m).max(1), u32::from(tile_n).max(1), u32::from(tile_k).max(1)];
            }
        }
    }

    // Track per-value and per-node remappings created when replacing chains.
    let mut val_remap = LinearGuard::new(CompactVec::<ValId>::new(), |v| v.drop_with(alloc));
    val_remap.resize(v_count, ValId(u32::MAX));

    let mut node_remap = LinearGuard::new(CompactVec::<NodeId>::new(), |v| v.drop_with(alloc));
    node_remap.resize(n_count, NodeId(u32::MAX));

    // Track nodes eliminated from region node lists.
    let mut node_dead = LinearGuard::new(CompactVec::<bool>::new(), |v| v.drop_with(alloc));
    node_dead.resize(n_count, false);

    // Process every region in the module.
    for r_idx in 0..r_count {
        let rid = RegionId(usize_to_u32_sat(r_idx));
        let invalid_region = FuseError::Verify(GpuAirVerifyError::InvalidRegion { region: rid });
        let range = module.region_node_ranges().get(r_idx).ok_or(invalid_region)?;
        // Read the original list so appending fused nodes cannot invalidate the walk.
        let region_nodes = module.node_pool.as_slice().get(range.as_range()).ok_or(invalid_region)?;
        let region_tile = *region_tiles.get(r_idx).ok_or(invalid_region)?;
        let mut new_nodes = LinearGuard::new(CompactVec::<NodeId>::new(), |v| v.drop_with(alloc));
        let mut region_changed = false;

        // First scan: detect fusible chains terminating at `Reduce` or `Scan` inside `rid`,
        // and gate each chain with Welder's `SetConnect`/`Propagate` tile-traffic cost model.
        let mut chains =
            LinearGuard::new(CompactVec::<FusibleChain>::new(), |v| v.drop_with(alloc));
        for (pos, &nid) in region_nodes.iter().enumerate() {
            if node_dead.as_slice().get(nid.index()).copied().unwrap_or(false) {
                continue;
            }
            if let Some(mut chain) =
                try_match_chain(&out, rid, pos, nid, use_counts.as_slice(), node_dead.as_slice())
            {
                if chain_crosses_internal_event(&out, &chain) {
                    continue;
                }
                let mut plan = build_chain_traffic_plan(&chain, region_tile);
                let (selected_level, score) = select_best_mem_level(&mut plan, target);
                if selected_level == MemLevel::Hbm || !score.profitable {
                    stats.fusions_rejected_by_cost =
                        stats.fusions_rejected_by_cost.saturating_add(1);
                    continue;
                }
                chain.selected_level = selected_level;
                chain.hbm_bytes_saved = score.hbm_bytes_saved;
                if let Some(dead_slice) = chain.dead_nodes.get(..chain.dead_count) {
                    for &dead_n in dead_slice {
                        if let Some(slot) = node_dead.as_mut_slice().get_mut(dead_n.index()) {
                            *slot = true;
                        }
                    }
                }
                chains.push(chain);
                region_changed = true;
            }
        }

        if !region_changed {
            continue;
        }

        // Rebuild `rid`'s node list, replacing each matched sink with a `FusedPipeline` node and
        // dropping dead intermediate stream nodes.
        for &nid in region_nodes {
            if node_dead.as_slice().get(nid.index()).copied().unwrap_or(false) {
                stats.dead_nodes_eliminated = stats.dead_nodes_eliminated.saturating_add(1);
                continue;
            }
            let matched = chains.as_slice().iter().copied().find(|c| c.sink_node == nid);
            if let Some(chain) = matched {
                let invalid_node = FuseError::Verify(GpuAirVerifyError::InvalidNode { node: nid });
                let stage_slice = chain.stages.get(..chain.stage_count).ok_or(invalid_node)?;
                let old_sink_out = *out.node_outputs(nid).first().ok_or(invalid_node)?;
                let out_ty = out.val_ty(old_sink_out).ok_or(invalid_node)?;
                let out_unif = out.val_uniformity(old_sink_out).ok_or(invalid_node)?;
                let sink_policy = *out.node_policies().get(nid.index()).ok_or(invalid_node)?;
                // Reserve every compact table before assigning a node or value ID.
                let capacity = |err| {
                    FuseError::table_allocation(err, "fused pipeline exceeds AIR table capacity")
                };
                out.fused_stages.try_reserve(stage_slice.len()).map_err(capacity)?;
                out.nodes.try_reserve(1).map_err(capacity)?;
                out.vals.try_reserve(2).map_err(capacity)?;
                out.val_pool.try_reserve(2).map_err(capacity)?;
                let stage_range = out.push_fused_stages(stage_slice);
                let effects = match chain.sink {
                    FusedSink::Reduce { .. } => EffectMask::READ_MEM,
                    FusedSink::Scan { .. } | FusedSink::Store { .. } => {
                        EffectMask::READ_MEM | EffectMask::WRITE_MEM
                    }
                };
                let fused_nid = out.push_node(
                    NodeKind::FusedPipeline {
                        source_buf: chain.source_buf,
                        rhs_buf: chain.rhs_buf,
                        len: chain.len,
                        elem: chain.elem,
                        state: chain.in_state,
                        stages: stage_range,
                        sink: chain.sink,
                    },
                    effects,
                    out_unif,
                    sink_policy,
                    &[
                        (out_ty, out_unif, EffectMask::PURE),
                        (AirGpuTy::State, Uniformity::Uniform, effects),
                    ],
                );
                let &[new_val, new_state] = out.node_outputs(fused_nid) else {
                    return Err(FuseError::Verify(GpuAirVerifyError::ArityMismatch {
                        region: rid,
                        node: Some(fused_nid),
                        what: "fused pipeline must return a value and state",
                    }));
                };

                // Extend remap tables to cover newly created values & nodes.
                while val_remap.len() < out.val_count() {
                    val_remap.push(ValId(u32::MAX));
                }
                while node_remap.len() < out.node_count() {
                    node_remap.push(NodeId(u32::MAX));
                }
                if let Some(slot) = val_remap.as_mut_slice().get_mut(old_sink_out.index()) {
                    *slot = new_val;
                }
                if let Some(slot) = val_remap.as_mut_slice().get_mut(chain.out_state_old.index()) {
                    *slot = new_state;
                }
                if let Some(slot) = node_remap.as_mut_slice().get_mut(chain.sink_node.index()) {
                    *slot = fused_nid;
                }
                if let Some(dead_slice) = chain.dead_nodes.get(..chain.dead_count) {
                    for &dead_n in dead_slice {
                        if let Some(slot) = node_remap.as_mut_slice().get_mut(dead_n.index()) {
                            *slot = fused_nid;
                        }
                    }
                }

                // Total stages = upstream combinators (Map/Filter) + terminal sink (Reduce/Scan).
                let total_stages = usize_to_u32_sat(chain.stage_count).saturating_add(1);
                stats.fused_stages = stats.fused_stages.saturating_add(total_stages);
                stats.loops_eliminated =
                    stats.loops_eliminated.saturating_add(total_stages.saturating_sub(1));
                stats.pipelines_created = stats.pipelines_created.saturating_add(1);
                stats.hbm_bytes_saved = stats.hbm_bytes_saved.saturating_add(chain.hbm_bytes_saved);
                stats.last_selected_level = Some(chain.selected_level);

                new_nodes.push(fused_nid);
            } else {
                new_nodes.push(nid);
            }
        }

        out.node_pool.try_reserve(new_nodes.len()).map_err(|err| {
            FuseError::table_allocation(err, "fused region exceeds AIR node pool capacity")
        })?;
        let new_range = out.push_node_list(new_nodes.as_slice());
        if let Some(slot) = out.regions.column_mut::<2>().get_mut(r_idx) {
            *slot = new_range;
        }
    }

    // Apply value & event node remappings across all nodes and region results if any fusion occurred.
    if stats.pipelines_created > 0 {
        apply_val_remaps(&mut out, val_remap.as_slice());
        apply_event_node_remaps(&mut out, node_remap.as_slice());
    }

    let verified = verify_module(&out).map_err(FuseError::Verify)?;
    Ok((LinearGuard::dismiss(out), verified, stats))
}

fn build_chain_traffic_plan(chain: &FusibleChain, region_tile: [u32; 3]) -> TileTrafficPlan {
    let [m, n, k] = region_tile;
    let requires_shared = m > 1 || n > 1 || k > 1;
    let stages = if k > 1 { 2u8 } else { 1u8 };
    let mut plan = TileTrafficPlan::new(region_tile);
    let total_elems = u64::from(chain.len);
    if let Some(edge_slice) = chain.edges.get(..chain.edge_count) {
        for &(prod, cons, elem_bytes) in edge_slice {
            plan.add_edge(TileEdge::new(
                prod,
                cons,
                elem_bytes,
                total_elems,
                stages,
                requires_shared,
            ));
        }
    }
    plan
}

/// Returns `true` if any Cypress [`EventOp`] connects two nodes that both lie inside `chain`
/// (preserving explicit cross-engine async synchronization boundaries).
fn chain_crosses_internal_event(module: &AirGpuModule, chain: &FusibleChain) -> bool {
    let ops = module.events.as_slice();
    if ops.is_empty() {
        return false;
    }
    let dead_slice = chain.dead_nodes.get(..chain.dead_count).unwrap_or(&[]);
    let in_chain = |nid: NodeId| -> bool { nid == chain.sink_node || dead_slice.contains(&nid) };
    for &sig_op in ops {
        if let EventOp::Signal { event, producer_node, .. } = sig_op {
            if !in_chain(producer_node) {
                continue;
            }
            for &wait_op in ops {
                if let EventOp::Wait { event: we, consumer_node, .. } = wait_op {
                    if we == event && in_chain(consumer_node) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn try_match_chain(
    module: &AirGpuModule,
    region: RegionId,
    sink_pos: usize,
    sink_node: NodeId,
    use_counts: &[u32],
    node_dead: &[bool],
) -> Option<FusibleChain> {
    let sink_kind = module.node_kind(sink_node)?;
    let (mut cur_stream, sink) = match sink_kind {
        NodeKind::Reduce { input, op, init } => (input, FusedSink::Reduce { op, init }),
        NodeKind::Scan { input, op, init, out_buf, inclusive } => {
            (input, FusedSink::Scan { op, init, out_buf, inclusive })
        }
        NodeKind::ConstI32(_)
        | NodeKind::ConstU32(_)
        | NodeKind::ConstI64(_)
        | NodeKind::ConstF32(_)
        | NodeKind::ConstBool(_)
        | NodeKind::Unary { .. }
        | NodeKind::Binary { .. }
        | NodeKind::Select { .. }
        | NodeKind::Load { .. }
        | NodeKind::Store { .. }
        | NodeKind::AtomicAddU32 { .. }
        | NodeKind::AtomicMinU32 { .. }
        | NodeKind::AtomicAddU64 { .. }
        | NodeKind::AtomicMinU64 { .. }
        | NodeKind::AtomicCasU32 { .. }
        | NodeKind::SoaField { .. }
        | NodeKind::GpuThreadId { .. }
        | NodeKind::GpuBuiltin { .. }
        | NodeKind::Barrier { .. }
        | NodeKind::If { .. }
        | NodeKind::Switch { .. }
        | NodeKind::For { .. }
        | NodeKind::While { .. }
        | NodeKind::Source { .. }
        | NodeKind::Map { .. }
        | NodeKind::Filter { .. }
        | NodeKind::Zip { .. }
        | NodeKind::Tile { .. }
        | NodeKind::MatMulTile { .. }
        | NodeKind::AttentionTile { .. }
        | NodeKind::FusedPipeline { .. } => return None,
    };

    let mut rev_stages = [FusedStage::Map { region: RegionId(0) }; MAX_FUSED_STAGES];
    let mut rev_count = 0usize;
    let mut dead_nodes = [NodeId(0); MAX_FUSED_STAGES + 3];
    let mut dead_count = 0usize;
    let mut rev_edges = [(NodeId(0), NodeId(0), 4u32); MAX_FUSED_STAGES + 3];
    let mut rev_edge_count = 0usize;
    let mut consumer_nid = sink_node;

    let region_nodes = module.region_nodes(region);

    loop {
        let ValDef::NodeOutput { node: prod_nid, output: 0 } =
            *module.val_defs().get(cur_stream.index())?
        else {
            return None;
        };
        if node_dead.get(prod_nid.index()).copied().unwrap_or(true) {
            return None;
        }
        // Only fuse single-consumer streams defined earlier in the same region.
        if use_counts.get(cur_stream.index()).copied().unwrap_or(0) != 1 {
            return None;
        }
        let prod_pos = region_nodes.get(..sink_pos)?.iter().position(|&n| n == prod_nid)?;
        let prod_kind = module.node_kind(prod_nid)?;
        let stream_elem_bytes = match module.val_ty(cur_stream) {
            Some(AirGpuTy::Stream { elem, .. }) => elem.byte_width(),
            Some(AirGpuTy::ZippedStream { lhs, rhs, .. }) => lhs.byte_width().strict_add(rhs.byte_width()),
            Some(
                AirGpuTy::Unit
                | AirGpuTy::Scalar(_)
                | AirGpuTy::VecN { .. }
                | AirGpuTy::Tensor { .. }
                | AirGpuTy::State
                | AirGpuTy::Ptr { .. }
                | AirGpuTy::Tuple { .. }
                | AirGpuTy::Tile { .. },
            )
            | None => return None,
        };

        match prod_kind {
            NodeKind::Map { input, body_region } => {
                // Check if `input` is a `Zip` of two `Source`s!
                let is_zip = matches!(module.val_ty(input), Some(AirGpuTy::ZippedStream { .. }));
                let st_slot = rev_stages.get_mut(rev_count)?;
                *st_slot = if is_zip {
                    FusedStage::ZipMap { region: body_region }
                } else {
                    FusedStage::Map { region: body_region }
                };
                rev_count = rev_count.strict_add(1);
                *dead_nodes.get_mut(dead_count)? = prod_nid;
                dead_count = dead_count.strict_add(1);
                *rev_edges.get_mut(rev_edge_count)? = (prod_nid, consumer_nid, stream_elem_bytes);
                rev_edge_count = rev_edge_count.strict_add(1);
                consumer_nid = prod_nid;
                cur_stream = input;
            }
            NodeKind::Filter { input, pred_region } => {
                *rev_stages.get_mut(rev_count)? = FusedStage::Filter { region: pred_region };
                rev_count = rev_count.strict_add(1);
                *dead_nodes.get_mut(dead_count)? = prod_nid;
                dead_count = dead_count.strict_add(1);
                *rev_edges.get_mut(rev_edge_count)? = (prod_nid, consumer_nid, stream_elem_bytes);
                rev_edge_count = rev_edge_count.strict_add(1);
                consumer_nid = prod_nid;
                cur_stream = input;
            }
            NodeKind::Zip { lhs, rhs } => {
                // Both `lhs` and `rhs` must be single-use `Source` nodes in this region.
                if use_counts.get(lhs.index()).copied().unwrap_or(0) != 1
                    || use_counts.get(rhs.index()).copied().unwrap_or(0) != 1
                {
                    return None;
                }
                let ValDef::NodeOutput { node: lhs_n, output: 0 } =
                    *module.val_defs().get(lhs.index())?
                else {
                    return None;
                };
                let ValDef::NodeOutput { node: rhs_n, output: 0 } =
                    *module.val_defs().get(rhs.index())?
                else {
                    return None;
                };
                let prefix = region_nodes.get(..prod_pos)?;
                let lhs_pos = prefix.iter().position(|&n| n == lhs_n)?;
                let rhs_pos = prefix.iter().position(|&n| n == rhs_n)?;
                let NodeKind::Source { buf: buf_a, len: len_a, elem: elem_a, state: s_a } =
                    module.node_kind(lhs_n)?
                else {
                    return None;
                };
                let NodeKind::Source { buf: buf_b, len: len_b, elem: elem_b, state: s_b } =
                    module.node_kind(rhs_n)?
                else {
                    return None;
                };
                if len_a != len_b {
                    return None;
                }
                // Check linear state chaining between the two Sources.
                let lhs_s_out = *module.node_outputs(lhs_n).get(1)?;
                let rhs_s_out = *module.node_outputs(rhs_n).get(1)?;
                let (in_state, out_state_old, last_src_pos) = if s_b == lhs_s_out {
                    (s_a, rhs_s_out, rhs_pos)
                } else if s_a == rhs_s_out {
                    (s_b, lhs_s_out, lhs_pos)
                } else {
                    return None;
                };
                // Ensure `out_state_old` is not consumed by any intervening node before `sink_pos`.
                if state_used_between(
                    module,
                    region_nodes,
                    last_src_pos.checked_add(1)?,
                    sink_pos,
                    out_state_old,
                ) {
                    return None;
                }
                *dead_nodes.get_mut(dead_count)? = prod_nid;
                dead_count = dead_count.strict_add(1);
                *dead_nodes.get_mut(dead_count)? = lhs_n;
                dead_count = dead_count.strict_add(1);
                *dead_nodes.get_mut(dead_count)? = rhs_n;
                dead_count = dead_count.strict_add(1);

                *rev_edges.get_mut(rev_edge_count)? = (prod_nid, consumer_nid, stream_elem_bytes);
                rev_edge_count = rev_edge_count.strict_add(1);
                *rev_edges.get_mut(rev_edge_count)? = (lhs_n, prod_nid, elem_a.byte_width());
                rev_edge_count = rev_edge_count.strict_add(1);
                *rev_edges.get_mut(rev_edge_count)? = (rhs_n, prod_nid, elem_b.byte_width());
                rev_edge_count = rev_edge_count.strict_add(1);

                let mut stages = [FusedStage::Map { region: RegionId(0) }; MAX_FUSED_STAGES];
                for (slot, &src_stage) in
                    stages.iter_mut().zip(rev_stages.get(..rev_count)?.iter().rev())
                {
                    *slot = src_stage;
                }
                let mut edges = [(NodeId(0), NodeId(0), 4u32); MAX_FUSED_STAGES + 3];
                for (slot, &src_edge) in
                    edges.iter_mut().zip(rev_edges.get(..rev_edge_count)?.iter().rev())
                {
                    *slot = src_edge;
                }
                return Some(FusibleChain {
                    sink_node,
                    source_buf: buf_a,
                    rhs_buf: Some(buf_b),
                    len: len_a,
                    elem: elem_a,
                    in_state,
                    out_state_old,
                    stages,
                    stage_count: rev_count,
                    sink,
                    dead_nodes,
                    dead_count,
                    edges,
                    edge_count: rev_edge_count,
                    selected_level: MemLevel::Hbm,
                    hbm_bytes_saved: 0,
                });
            }
            NodeKind::Source { buf, len, elem, state } => {
                // Fuse whenever at least 1 combinator stage (`Map`/`Filter`) sits above `Reduce`/`Scan`,
                // OR even a direct `Source -> Reduce/Scan` (turns stream into a single concrete loop).
                let out_state_old = *module.node_outputs(prod_nid).get(1)?;
                if state_used_between(module, region_nodes, prod_pos.checked_add(1)?, sink_pos, out_state_old) {
                    return None;
                }
                *dead_nodes.get_mut(dead_count)? = prod_nid;
                dead_count = dead_count.strict_add(1);
                *rev_edges.get_mut(rev_edge_count)? = (prod_nid, consumer_nid, elem.byte_width());
                rev_edge_count = rev_edge_count.strict_add(1);

                let mut stages = [FusedStage::Map { region: RegionId(0) }; MAX_FUSED_STAGES];
                for (slot, &src_stage) in
                    stages.iter_mut().zip(rev_stages.get(..rev_count)?.iter().rev())
                {
                    *slot = src_stage;
                }
                let mut edges = [(NodeId(0), NodeId(0), 4u32); MAX_FUSED_STAGES + 3];
                for (slot, &src_edge) in
                    edges.iter_mut().zip(rev_edges.get(..rev_edge_count)?.iter().rev())
                {
                    *slot = src_edge;
                }
                return Some(FusibleChain {
                    sink_node,
                    source_buf: buf,
                    rhs_buf: None,
                    len,
                    elem,
                    in_state: state,
                    out_state_old,
                    stages,
                    stage_count: rev_count,
                    sink,
                    dead_nodes,
                    dead_count,
                    edges,
                    edge_count: rev_edge_count,
                    selected_level: MemLevel::Hbm,
                    hbm_bytes_saved: 0,
                });
            }
            NodeKind::ConstI32(_)
            | NodeKind::ConstU32(_)
            | NodeKind::ConstI64(_)
            | NodeKind::ConstF32(_)
            | NodeKind::ConstBool(_)
            | NodeKind::Unary { .. }
            | NodeKind::Binary { .. }
            | NodeKind::Select { .. }
            | NodeKind::Load { .. }
            | NodeKind::Store { .. }
            | NodeKind::AtomicAddU32 { .. }
            | NodeKind::AtomicMinU32 { .. }
            | NodeKind::AtomicAddU64 { .. }
            | NodeKind::AtomicMinU64 { .. }
            | NodeKind::AtomicCasU32 { .. }
            | NodeKind::SoaField { .. }
            | NodeKind::GpuThreadId { .. }
            | NodeKind::GpuBuiltin { .. }
            | NodeKind::Barrier { .. }
            | NodeKind::If { .. }
            | NodeKind::Switch { .. }
            | NodeKind::For { .. }
            | NodeKind::While { .. }
            | NodeKind::Reduce { .. }
            | NodeKind::Scan { .. }
            | NodeKind::Tile { .. }
            | NodeKind::MatMulTile { .. }
            | NodeKind::AttentionTile { .. }
            | NodeKind::FusedPipeline { .. } => return None,
        }
    }
}

/// Returns `true` if any node in `region_nodes[from..to]` references `state`.
fn state_used_between(
    module: &AirGpuModule,
    region_nodes: &[NodeId],
    from: usize,
    to: usize,
    state: ValId,
) -> bool {
    let Some(window) = region_nodes.get(from..to) else {
        return false;
    };
    for &nid in window {
        if let Some(kind) = module.node_kind(nid) {
            let mut found = false;
            module.for_each_node_val(kind, |v| {
                if v == state {
                    found = true;
                }
            });
            if found {
                return true;
            }
        }
    }
    false
}

fn count_value_uses(module: &AirGpuModule, counts: &mut [u32]) {
    for &kind in module.node_kinds() {
        module.for_each_node_val(kind, |v| {
            if let Some(c) = counts.get_mut(v.index()) {
                *c = c.saturating_add(1);
            }
        });
    }
    for r_idx in 0..module.region_count() {
        for &rv in module.region_results(RegionId(usize_to_u32_sat(r_idx))) {
            if let Some(c) = counts.get_mut(rv.index()) {
                *c = c.saturating_add(1);
            }
        }
    }
}

#[inline]
fn resolve_val(remap: &[ValId], mut v: ValId) -> ValId {
    for _ in 0..8 {
        let Some(&next) = remap.get(v.index()) else {
            break;
        };
        if next.0 == u32::MAX || next == v {
            break;
        }
        v = next;
    }
    v
}

fn apply_val_remaps(module: &mut AirGpuModule, remap: &[ValId]) {
    // Remap all node operands.
    for kind in module.nodes.column_mut::<0>() {
        match kind {
            NodeKind::ConstI32(_)
            | NodeKind::ConstU32(_)
            | NodeKind::ConstI64(_)
            | NodeKind::ConstF32(_)
            | NodeKind::ConstBool(_)
            | NodeKind::GpuThreadId { .. }
            | NodeKind::GpuBuiltin { .. } => {}
            NodeKind::Unary { arg, .. } => *arg = resolve_val(remap, *arg),
            NodeKind::Binary { lhs, rhs, .. } => {
                *lhs = resolve_val(remap, *lhs);
                *rhs = resolve_val(remap, *rhs);
            }
            NodeKind::Select { cond, if_true, if_false } => {
                *cond = resolve_val(remap, *cond);
                *if_true = resolve_val(remap, *if_true);
                *if_false = resolve_val(remap, *if_false);
            }
            NodeKind::Load { buf, idx, state }
            | NodeKind::SoaField { base: buf, idx, state, .. } => {
                *buf = resolve_val(remap, *buf);
                *idx = resolve_val(remap, *idx);
                *state = resolve_val(remap, *state);
            }
            NodeKind::Store { buf, idx, val, state }
            | NodeKind::AtomicAddU32 { buf, idx, val, state }
            | NodeKind::AtomicMinU32 { buf, idx, val, state }
            | NodeKind::AtomicAddU64 { buf, idx, val, state }
            | NodeKind::AtomicMinU64 { buf, idx, val, state } => {
                *buf = resolve_val(remap, *buf);
                *idx = resolve_val(remap, *idx);
                *val = resolve_val(remap, *val);
                *state = resolve_val(remap, *state);
            }
            NodeKind::AtomicCasU32 { buf, idx, expected, desired, state } => {
                *buf = resolve_val(remap, *buf);
                *idx = resolve_val(remap, *idx);
                *expected = resolve_val(remap, *expected);
                *desired = resolve_val(remap, *desired);
                *state = resolve_val(remap, *state);
            }
            NodeKind::Barrier { state, .. } => *state = resolve_val(remap, *state),
            NodeKind::MatMulTile { lhs, rhs, .. } => {
                *lhs = resolve_val(remap, *lhs);
                *rhs = resolve_val(remap, *rhs);
            }
            NodeKind::AttentionTile { q, k, v, .. } => {
                *q = resolve_val(remap, *q);
                *k = resolve_val(remap, *k);
                *v = resolve_val(remap, *v);
            }
            NodeKind::If { cond, .. } => *cond = resolve_val(remap, *cond),
            NodeKind::Switch { scrutinee, .. } => *scrutinee = resolve_val(remap, *scrutinee),
            NodeKind::For { start, end, step, .. } => {
                *start = resolve_val(remap, *start);
                *end = resolve_val(remap, *end);
                *step = resolve_val(remap, *step);
            }
            NodeKind::While { .. } => {}
            NodeKind::Source { buf, state, .. } => {
                *buf = resolve_val(remap, *buf);
                *state = resolve_val(remap, *state);
            }
            NodeKind::Map { input, .. }
            | NodeKind::Filter { input, .. }
            | NodeKind::Tile { input, .. } => {
                *input = resolve_val(remap, *input);
            }
            NodeKind::Zip { lhs, rhs } => {
                *lhs = resolve_val(remap, *lhs);
                *rhs = resolve_val(remap, *rhs);
            }
            NodeKind::Reduce { input, init, .. } => {
                *input = resolve_val(remap, *input);
                *init = resolve_val(remap, *init);
            }
            NodeKind::Scan { input, init, out_buf, .. } => {
                *input = resolve_val(remap, *input);
                *init = resolve_val(remap, *init);
                *out_buf = resolve_val(remap, *out_buf);
            }
            NodeKind::FusedPipeline { source_buf, rhs_buf, state, sink, .. } => {
                *source_buf = resolve_val(remap, *source_buf);
                if let Some(rb) = rhs_buf {
                    *rb = resolve_val(remap, *rb);
                }
                *state = resolve_val(remap, *state);
                match sink {
                    FusedSink::Reduce { init, .. } => *init = resolve_val(remap, *init),
                    FusedSink::Scan { init, out_buf, .. } => {
                        *init = resolve_val(remap, *init);
                        *out_buf = resolve_val(remap, *out_buf);
                    }
                    FusedSink::Store { out_buf } => *out_buf = resolve_val(remap, *out_buf),
                }
            }
        }
    }

    // Remap `val_pool` entries belonging to region results and `If`/`Switch`/`For`/`While` inputs
    // (never touching region params or node output definitions).
    let r_count = module.region_count();
    for r_idx in 0..r_count {
        if let Some(&res_range) = module.region_result_ranges().get(r_idx) {
            remap_val_pool_range(&mut module.val_pool, res_range, remap);
        }
    }
    let n_count = module.node_count();
    for n_idx in 0..n_count {
        let range = match module.node_kinds().get(n_idx).copied() {
            Some(NodeKind::If { inputs, .. } | NodeKind::Switch { inputs, .. }) => Some(inputs),
            Some(NodeKind::For { init_vals, .. } | NodeKind::While { init_vals, .. }) => {
                Some(init_vals)
            }
            Some(
                NodeKind::ConstI32(_)
                | NodeKind::ConstU32(_)
                | NodeKind::ConstI64(_)
                | NodeKind::ConstF32(_)
                | NodeKind::ConstBool(_)
                | NodeKind::Unary { .. }
                | NodeKind::Binary { .. }
                | NodeKind::Select { .. }
                | NodeKind::Load { .. }
                | NodeKind::Store { .. }
                | NodeKind::AtomicAddU32 { .. }
                | NodeKind::AtomicMinU32 { .. }
                | NodeKind::AtomicAddU64 { .. }
                | NodeKind::AtomicMinU64 { .. }
                | NodeKind::AtomicCasU32 { .. }
                | NodeKind::SoaField { .. }
                | NodeKind::GpuThreadId { .. }
                | NodeKind::GpuBuiltin { .. }
                | NodeKind::Barrier { .. }
                | NodeKind::Source { .. }
                | NodeKind::Map { .. }
                | NodeKind::Filter { .. }
                | NodeKind::Zip { .. }
                | NodeKind::Reduce { .. }
                | NodeKind::Scan { .. }
                | NodeKind::Tile { .. }
                | NodeKind::MatMulTile { .. }
                | NodeKind::AttentionTile { .. }
                | NodeKind::FusedPipeline { .. },
            )
            | None => None,
        };
        if let Some(r) = range {
            remap_val_pool_range(&mut module.val_pool, r, remap);
        }
    }
}

fn remap_val_pool_range(pool: &mut CompactVec<ValId>, range: RangeU32, remap: &[ValId]) {
    if let Some(slice) = pool.as_mut_slice().get_mut(range.as_range()) {
        for v in slice {
            *v = resolve_val(remap, *v);
        }
    }
}

#[inline]
fn resolve_node(remap: &[NodeId], mut n: NodeId) -> NodeId {
    for _ in 0..8 {
        let Some(&next) = remap.get(n.index()) else {
            break;
        };
        if next.0 == u32::MAX || next == n {
            break;
        }
        n = next;
    }
    n
}

fn apply_event_node_remaps(module: &mut AirGpuModule, remap: &[NodeId]) {
    for op in module.events.as_mut_slice() {
        match op {
            EventOp::Signal { producer_node, .. } => {
                *producer_node = resolve_node(remap, *producer_node);
            }
            EventOp::Wait { consumer_node, .. } => {
                *consumer_node = resolve_node(remap, *consumer_node);
            }
        }
    }
}

fn clone_module(src: &AirGpuModule) -> AirGpuModule using alloc: Alloc<'_> {
    let mut dst = LinearGuard::new(AirGpuModule::new(), |m| m.drop_with(alloc));
    for &f in src.funcs.as_slice() {
        dst.funcs.push(f);
    }
    dst.shared_tiles.extend_from_slice(src.shared_tiles.as_slice());
    dst.names.push_str(src.names.as_str());
    for (&ty, &unif, &eff, &def) in src.vals.iter() {
        dst.vals.push((ty, unif, eff, def));
    }
    for (&kind, &outs, &eff, &unif, &pol) in src.nodes.iter() {
        dst.nodes.push((kind, outs, eff, unif, pol));
    }
    for (&rk, &pr, &nr, &rr) in src.regions.iter() {
        dst.regions.push((rk, pr, nr, rr));
    }
    for &v in src.val_pool.as_slice() {
        dst.val_pool.push(v);
    }
    for &ty in src.type_pool.as_slice() {
        dst.type_pool.push(ty);
    }
    for &n in src.node_pool.as_slice() {
        dst.node_pool.push(n);
    }
    for &a in src.switch_arms.as_slice() {
        dst.switch_arms.push(a);
    }
    for &s in src.fused_stages.as_slice() {
        dst.fused_stages.push(s);
    }
    for &ev in src.events.as_slice() {
        dst.events.ops.push(ev);
    }
    dst.events.next_event = src.events.next_event;
    LinearGuard::dismiss(dst)
}
