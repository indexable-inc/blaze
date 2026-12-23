//! Automatic CPU-vs-GPU-vs-NPU (Apple Neural Engine) placement via an integer roofline +
//! launch + transfer + energy cost model.
//!
//! Models unified-memory architectures (e.g. Apple Silicon CPU/GPU/ANE sharing zero-copy
//! `IOSurface` unified memory) and discrete PCIe GPUs (explicit host↔device transfer latency
//! over `transfer_bw_gb_s`).

use crate::gpu::{ComputeGraph, ComputeOp, IndexSpace, ScalarTy};

use crate::lower_ane::{NpuIneligibleReason, check_npu_eligible};

/// Default sustained active power for CPU execution in milliwatts (12 W).
pub const DEFAULT_CPU_POWER_MW: u32 = 12_000;
/// Default sustained active power for GPU execution in milliwatts (28 W).
pub const DEFAULT_GPU_POWER_MW: u32 = 28_000;

/// Hardware cost parameters for one execution target (CPU or GPU).
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub struct DeviceCostModel {
    /// Human-readable device name for diagnostics and telemetry.
    pub name: &'static str,
    /// Fixed kernel dispatch / submission latency in nanoseconds.
    pub launch_overhead_ns: u64,
    /// Sustained peak arithmetic throughput in GFLOP/s (`== FLOPs / ns`).
    pub peak_gflops: u32,
    /// Sustained HBM / main-memory bandwidth in GB/s (`== bytes / ns`).
    pub mem_bw_gb_s: u32,
    /// Host↔device interconnect bandwidth in GB/s (ignored when `unified_memory == true`).
    pub transfer_bw_gb_s: u32,
    /// `true` for shared-memory / unified-memory devices (Apple Silicon); `false` for discrete
    /// PCIe/CXL accelerators requiring explicit buffer copies.
    pub unified_memory: bool,
}

impl DeviceCostModel {
    /// Reference Apple Silicon CPU cost model (unified memory, zero dispatch overhead).
    pub const APPLE_M_CPU: Self = Self {
        name: "apple-m-cpu",
        launch_overhead_ns: 0,
        peak_gflops: 256,
        mem_bw_gb_s: 150,
        transfer_bw_gb_s: 0,
        unified_memory: true,
    };

    /// Reference Apple Silicon GPU cost model (unified memory, ~15 us Metal dispatch).
    pub const APPLE_M_GPU: Self = Self {
        name: "apple-m-gpu",
        launch_overhead_ns: 15_000,
        peak_gflops: 14_000,
        mem_bw_gb_s: 400,
        transfer_bw_gb_s: 0,
        unified_memory: true,
    };

    /// Reference discrete PCIe Gen4 GPU cost model (explicit host↔device copy at 32 GB/s).
    pub const DISCRETE_PCIE_GPU: Self = Self {
        name: "discrete-pcie-gpu",
        launch_overhead_ns: 20_000,
        peak_gflops: 30_000,
        mem_bw_gb_s: 1_000,
        transfer_bw_gb_s: 32,
        unified_memory: false,
    };

    /// Reference multi-core server CPU cost model.
    pub const SERVER_CPU: Self = Self {
        name: "server-cpu",
        launch_overhead_ns: 0,
        peak_gflops: 1_024,
        mem_bw_gb_s: 200,
        transfer_bw_gb_s: 0,
        unified_memory: true,
    };
}

/// Selected execution device for a [`ComputeGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Placement {
    Cpu,
    Gpu,
    Npu,
}

/// Optimization objective for 3-way CPU / GPU / NPU placement ([`choose_placement_3way`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PlacementGoal {
    /// Minimize end-to-end single-dispatch wall-clock latency (`est_ns`).
    MinLatency,
    /// Maximize sustained pipelined throughput (amortized dispatch + roofline).
    MaxThroughput,
    /// Minimize total energy consumed in nanojoules (`est_ns * power_mw`).
    MinEnergy,
}

/// Hardware cost parameters for a neural processing unit (e.g. Apple Neural Engine / ANE).
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub struct NpuCostModel {
    /// Human-readable NPU name for diagnostics and telemetry.
    pub name: &'static str,
    /// Fixed NPU dispatch / CoreML submission latency in nanoseconds.
    pub launch_overhead_ns: u64,
    /// Sustained peak FP16 throughput in GFLOP/s (`38_000` == 38 TOPS).
    pub peak_fp16_gflops: u32,
    /// On-chip SRAM capacity in bytes (working set above this is refused).
    pub sram_bytes: u64,
    /// Sustained memory bandwidth in GB/s (`== bytes / ns`).
    pub mem_bw_gb_s: u32,
    /// Typical active power draw in milliwatts (`4_500` == 4.5 W).
    pub power_mw: u32,
    /// `true` for unified-memory NPUs (Apple Silicon ANE sharing `IOSurface` memory with CPU/GPU).
    pub unified_memory: bool,
}

impl NpuCostModel {
    /// Reference Apple M4 Neural Engine (ANE) cost model:
    /// 38 TOPS FP16, 32 MiB on-chip SRAM, 120 GB/s unified memory, 4.5 W active power.
    pub const APPLE_M4_ANE: Self = Self {
        name: "apple-m4-ane",
        launch_overhead_ns: 18_000,
        peak_fp16_gflops: 38_000,
        sram_bytes: 32 * 1024 * 1024,
        mem_bw_gb_s: 120,
        power_mw: 4_500,
        unified_memory: true,
    };
}

/// Top-level alias for [`NpuCostModel::APPLE_M4_ANE`].
pub const APPLE_M4_ANE: NpuCostModel = NpuCostModel::APPLE_M4_ANE;

/// Detailed 3-way placement decision across CPU, GPU, and NPU (ANE), including latency (ns),
/// energy (nJ), and any typed NPU ineligibility reason.
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub struct Placement3WayDecision {
    pub chosen: Placement,
    pub cpu_est_ns: u64,
    pub gpu_est_ns: u64,
    pub npu_est_ns: Option<u64>,
    pub cpu_energy_nj: u64,
    pub gpu_energy_nj: u64,
    pub npu_energy_nj: Option<u64>,
    pub npu_ineligible: Option<NpuIneligibleReason>,
}

/// Detailed placement result with estimated wall-clock latencies and arithmetic intensity.
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub struct PlacementDecision {
    pub chosen: Placement,
    pub cpu_est_ns: u64,
    pub gpu_est_ns: u64,
    /// Fixed-point arithmetic intensity (`(flops * 100) / hbm_bytes`).
    pub arithmetic_intensity_x100: u64,
}

/// Chooses CPU or GPU execution for `graph` using a deterministic roofline + launch + transfer
/// cost model:
///
/// `est_ns = launch_overhead_ns + transfer_ns + max(flops / peak_gflops, hbm_bytes / mem_bw_gb_s)`
pub fn choose_placement(
    graph: &ComputeGraph,
    cpu: &DeviceCostModel,
    gpu: &DeviceCostModel,
) -> PlacementDecision {
    let flops = graph.estimated_flops();
    let hbm_bytes = graph.estimated_hbm_bytes();
    let io_bytes = graph.estimated_io_bytes();

    let arithmetic_intensity_x100 = if hbm_bytes == 0 {
        0
    } else {
        let scaled = u128::from(flops).strict_mul(100).strict_div(u128::from(hbm_bytes));
        u64::try_from(scaled).unwrap_or(u64::MAX)
    };

    let cpu_est_ns = estimate_device_ns(flops, hbm_bytes, io_bytes, cpu);
    let gpu_est_ns = estimate_device_ns(flops, hbm_bytes, io_bytes, gpu);

    let chosen = if gpu_est_ns < cpu_est_ns { Placement::Gpu } else { Placement::Cpu };

    PlacementDecision { chosen, cpu_est_ns, gpu_est_ns, arithmetic_intensity_x100 }
}

/// Estimates end-to-end execution latency on `dev` in nanoseconds.
///
/// Uses exact dimensional identities:
/// - `1 GFLOP/s == 1 FLOP/ns`
/// - `1 GB/s == 1 byte/ns`
#[inline]
pub fn estimate_device_ns(flops: u64, hbm_bytes: u64, io_bytes: u64, dev: &DeviceCostModel) -> u64 {
    let compute_ns = if flops == 0 {
        0
    } else if dev.peak_gflops == 0 {
        u64::MAX / 4
    } else {
        flops.div_ceil(u64::from(dev.peak_gflops))
    };

    let mem_ns = if hbm_bytes == 0 {
        0
    } else if dev.mem_bw_gb_s == 0 {
        u64::MAX / 4
    } else {
        hbm_bytes.div_ceil(u64::from(dev.mem_bw_gb_s))
    };

    let transfer_ns = if dev.unified_memory || io_bytes == 0 {
        0
    } else if dev.transfer_bw_gb_s == 0 {
        u64::MAX / 4
    } else {
        io_bytes.div_ceil(u64::from(dev.transfer_bw_gb_s))
    };

    let roofline_ns = compute_ns.max(mem_ns);
    dev.launch_overhead_ns.saturating_add(transfer_ns).saturating_add(roofline_ns)
}

/// Estimates active energy consumption in nanojoules from execution latency (`est_ns`) and
/// active power draw (`power_mw`).
///
/// Exact dimensional identity: `1 mW * 1 ns = 1 pJ = 10^-3 nJ`, so
/// `energy_nj = ceil((est_ns * power_mw) / 1_000)`.
#[inline]
pub fn estimate_energy_nj(est_ns: u64, power_mw: u32) -> u64 {
    if est_ns == 0 || power_mw == 0 {
        return 0;
    }
    let pj = u128::from(est_ns).saturating_mul(u128::from(power_mw));
    let nj = pj.div_ceil(1_000);
    if nj >= u128::from(u64::MAX) { u64::MAX } else { low_u64_from_u128(nj) }
}

/// Estimates end-to-end execution latency on an NPU (`npu`) in nanoseconds using the same
/// roofline + launch + transfer model as [`estimate_device_ns`].
#[inline]
pub fn estimate_npu_ns(flops: u64, hbm_bytes: u64, io_bytes: u64, npu: &NpuCostModel) -> u64 {
    let compute_ns = if flops == 0 {
        0
    } else if npu.peak_fp16_gflops == 0 {
        u64::MAX / 4
    } else {
        flops.div_ceil(u64::from(npu.peak_fp16_gflops))
    };

    let mem_ns = if hbm_bytes == 0 {
        0
    } else if npu.mem_bw_gb_s == 0 {
        u64::MAX / 4
    } else {
        hbm_bytes.div_ceil(u64::from(npu.mem_bw_gb_s))
    };

    let transfer_ns = if npu.unified_memory || io_bytes == 0 { 0 } else { io_bytes.div_ceil(32) };

    let roofline_ns = compute_ns.max(mem_ns);
    npu.launch_overhead_ns.saturating_add(transfer_ns).saturating_add(roofline_ns)
}

/// Pipelined steady-state time per graph dispatch (amortizing launch latency across 8-deep
/// in-flight command queues) used by [`PlacementGoal::MaxThroughput`].
#[inline]
fn pipelined_device_ns(flops: u64, hbm_bytes: u64, io_bytes: u64, dev: &DeviceCostModel) -> u64 {
    let full = estimate_device_ns(flops, hbm_bytes, io_bytes, dev);
    let saved_launch = dev.launch_overhead_ns.saturating_sub(dev.launch_overhead_ns / 8);
    full.saturating_sub(saved_launch)
}

/// Pipelined steady-state time per graph dispatch on `npu` for [`PlacementGoal::MaxThroughput`].
#[inline]
fn pipelined_npu_ns(flops: u64, hbm_bytes: u64, io_bytes: u64, npu: &NpuCostModel) -> u64 {
    let full = estimate_npu_ns(flops, hbm_bytes, io_bytes, npu);
    let saved_launch = npu.launch_overhead_ns.saturating_sub(npu.launch_overhead_ns / 8);
    full.saturating_sub(saved_launch)
}

/// Chooses CPU, GPU, or NPU (Apple Neural Engine) execution for `graph` under `goal`.
///
/// Always checks [`check_npu_eligible`] first: if `graph` contains a dynamic [`ComputeOp::Worklist`],
/// ragged/sparse index space, or exceeds `npu.sram_bytes`, `npu_est_ns` is `None`,
/// `npu_ineligible` carries the exact typed reason, and placement selects cleanly between
/// [`Placement::Cpu`] and [`Placement::Gpu`].
pub fn choose_placement_3way(
    graph: &ComputeGraph,
    cpu: &DeviceCostModel,
    gpu: &DeviceCostModel,
    npu: &NpuCostModel,
    goal: PlacementGoal,
) -> Placement3WayDecision {
    let mut host_caps = [HwKernelCap::Sme2Gemm; 4];
    let mut cap_len = 0usize;
    if cpu.unified_memory && cpu.peak_gflops >= 256 {
        if let Some(slot) = host_caps.get_mut(cap_len) {
            *slot = HwKernelCap::Sme2Gemm;
            cap_len += 1;
        }
    }
    if gpu.unified_memory && gpu.peak_gflops >= 10_000 {
        if let Some(slot) = host_caps.get_mut(cap_len) {
            *slot = HwKernelCap::Metal4CoopMatmul;
            cap_len += 1;
        }
    } else if !gpu.unified_memory && gpu.peak_gflops >= 20_000 {
        if let Some(slot) = host_caps.get_mut(cap_len) {
            *slot = HwKernelCap::PtxTcgen05;
            cap_len += 1;
        }
    }
    if npu.peak_fp16_gflops >= 10_000 {
        if let Some(slot) = host_caps.get_mut(cap_len) {
            *slot = HwKernelCap::AneMil;
            cap_len += 1;
        }
    }

    let caps_slice = host_caps.get(..cap_len).unwrap_or(&[]);
    let (decision, _) =
        choose_placement_3way_with_caps(graph, cpu, gpu, npu, caps_slice, None, goal);
    decision
}

/// Chooses CPU, GPU, or NPU execution guided by explicit Mosaic [`HwKernelCap`] descriptors and
/// optional Galley [`SparsityEstimate`], returning both the [`Placement3WayDecision`] and the
/// best matched [`HwCapMatch`] (if any hardware kernel capability matched the graph).
pub fn choose_placement_3way_with_caps(
    graph: &ComputeGraph,
    cpu: &DeviceCostModel,
    gpu: &DeviceCostModel,
    npu: &NpuCostModel,
    available_caps: &[HwKernelCap],
    sparsity: Option<SparsityEstimate>,
    goal: PlacementGoal,
) -> (Placement3WayDecision, Option<HwCapMatch>) {
    let flops = graph.estimated_flops();
    let hbm_bytes = graph.estimated_hbm_bytes();
    let io_bytes = graph.estimated_io_bytes();

    // Query Mosaic declarative hardware capabilities to boost eligible targets' effective
    // arithmetic roofline (e.g. SME2 FMOPA on CPU, Metal 4.1 cooperative matmul on Apple GPU,
    // Blackwell tcgen05 on discrete GPU, CoreML MIL 1.3 on ANE).
    let npu_eligibility = check_npu_eligible(graph, npu.sram_bytes);
    let mut matched_cap = None;
    let mut eff_cpu = *cpu;
    let mut eff_gpu = *gpu;
    let mut eff_npu = *npu;
    for &cap in available_caps {
        if let Some(m) = evaluate_single_hw_cap(graph, sparsity, cap, npu_eligibility.is_ok()) {
            if matched_cap.map_or(true, |current| hw_cap_score(m, goal) < hw_cap_score(current, goal))
            {
                matched_cap = Some(m);
            }
            match m.placement {
                Placement::Cpu => {
                    eff_cpu.peak_gflops = eff_cpu.peak_gflops.max(m.effective_gflops);
                }
                Placement::Gpu => {
                    eff_gpu.peak_gflops = eff_gpu.peak_gflops.max(m.effective_gflops);
                }
                Placement::Npu => {
                    eff_npu.peak_fp16_gflops = eff_npu.peak_fp16_gflops.max(m.effective_gflops);
                }
            }
        }
    }

    let cpu_est_ns = estimate_device_ns(flops, hbm_bytes, io_bytes, &eff_cpu);
    let gpu_est_ns = estimate_device_ns(flops, hbm_bytes, io_bytes, &eff_gpu);

    let (npu_est_ns, npu_ineligible) = match npu_eligibility {
        Ok(_proof) => (Some(estimate_npu_ns(flops, hbm_bytes, io_bytes, &eff_npu)), None),
        Err(reason) => (None, Some(reason)),
    };

    let cpu_energy_nj = estimate_energy_nj(cpu_est_ns, DEFAULT_CPU_POWER_MW);
    let gpu_energy_nj = estimate_energy_nj(gpu_est_ns, DEFAULT_GPU_POWER_MW);
    let npu_energy_nj = npu_est_ns.map(|ns| estimate_energy_nj(ns, eff_npu.power_mw));

    let chosen = match goal {
        PlacementGoal::MinLatency => {
            let mut best = (Placement::Cpu, cpu_est_ns);
            if gpu_est_ns < best.1 {
                best = (Placement::Gpu, gpu_est_ns);
            }
            if let Some(npu_ns) = npu_est_ns {
                if npu_ns < best.1 {
                    best = (Placement::Npu, npu_ns);
                }
            }
            best.0
        }
        PlacementGoal::MaxThroughput => {
            let cpu_tp = pipelined_device_ns(flops, hbm_bytes, io_bytes, &eff_cpu);
            let gpu_tp = pipelined_device_ns(flops, hbm_bytes, io_bytes, &eff_gpu);
            let mut best = (Placement::Cpu, cpu_tp);
            if gpu_tp < best.1 {
                best = (Placement::Gpu, gpu_tp);
            }
            if npu_est_ns.is_some() {
                let npu_tp = pipelined_npu_ns(flops, hbm_bytes, io_bytes, &eff_npu);
                if npu_tp < best.1 {
                    best = (Placement::Npu, npu_tp);
                }
            }
            best.0
        }
        PlacementGoal::MinEnergy => {
            let mut best = (Placement::Cpu, cpu_energy_nj, cpu_est_ns);
            if (gpu_energy_nj, gpu_est_ns) < (best.1, best.2) {
                best = (Placement::Gpu, gpu_energy_nj, gpu_est_ns);
            }
            if let (Some(npu_nj), Some(npu_ns)) = (npu_energy_nj, npu_est_ns) {
                if (npu_nj, npu_ns) < (best.1, best.2) {
                    best = (Placement::Npu, npu_nj, npu_ns);
                }
            }
            best.0
        }
    };

    (
        Placement3WayDecision {
            chosen,
            cpu_est_ns,
            gpu_est_ns,
            npu_est_ns,
            cpu_energy_nj,
            gpu_energy_nj,
            npu_energy_nj,
            npu_ineligible,
        },
        matched_cap,
    )
}

// ============================================================================
// Galley Sparsity Cardinality Estimator (Two-Level Block + Scalar Fixed-Point)
// ============================================================================

#[inline]
const fn min_u128(a: u128, b: u128) -> u128 {
    if a < b { a } else { b }
}

#[inline]
const fn max_u128(a: u128, b: u128) -> u128 {
    if a > b { a } else { b }
}

#[inline]
const fn max_u64(a: u64, b: u64) -> u64 {
    if a > b { a } else { b }
}

#[inline]
const fn u32_to_u64(x: u32) -> u64 {
    let [b0, b1, b2, b3] = x.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
}

#[inline]
const fn u32_to_u128(x: u32) -> u128 {
    let [b0, b1, b2, b3] = x.to_le_bytes();
    u128::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
}

#[inline]
const fn u64_to_u128(x: u64) -> u128 {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = x.to_le_bytes();
    u128::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7, 0, 0, 0, 0, 0, 0, 0, 0])
}

#[inline]
const fn low_u32_from_u128(x: u128) -> u32 {
    let [b0, b1, b2, b3, ..] = x.to_le_bytes();
    u32::from_le_bytes([b0, b1, b2, b3])
}

#[inline]
const fn low_u64_from_u128(x: u128) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = x.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

#[inline]
const fn low_u32_from_u64(x: u64) -> u32 {
    let [b0, b1, b2, b3, ..] = x.to_le_bytes();
    u32::from_le_bytes([b0, b1, b2, b3])
}

/// Fixed-point unity in parts per million (`1_000_000 == 100.0%`).
pub const PPM_ONE: u32 = 1_000_000;

/// Galley two-level sparsity summary capturing scalar non-zero density, block occupancy density,
/// and whether sparsity obeys hardware-exploitable structure (block-sparse / banded / 2:4).
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
pub struct SparsityEstimate {
    /// Fraction of non-zero scalar elements in parts per million (`0..=1_000_000`).
    pub nnz_ratio_ppm: u32,
    /// Fraction of non-empty blocks (e.g. 16x16 or 2:4 tiles) in parts per million (`0..=1_000_000`).
    pub block_density_ppm: u32,
    /// `true` for structured sparsity (block-sparse, banded, or 2:4 hardware-accelerated).
    pub is_structured: bool,
}

impl SparsityEstimate {
    /// Fully dense tensor (`100%` non-zero, `100%` block occupancy).
    pub const DENSE: Self =
        Self { nnz_ratio_ppm: PPM_ONE, block_density_ppm: PPM_ONE, is_structured: true };

    /// All-zero empty tensor (`0%` non-zero, `0%` block occupancy).
    pub const EMPTY: Self = Self { nnz_ratio_ppm: 0, block_density_ppm: 0, is_structured: true };

    /// Estimates a [`SparsityEstimate`] from raw `nnz`, logical `domain`, and `block_size`.
    ///
    /// Uses Galley's occupancy law `block_density = 1 - (1 - p)^block_size` computed via exact
    /// fixed-point integer exponentiation in parts per million (zero floating point).
    pub const fn from_nnz(nnz: u64, domain: u64, block_size: u32, is_structured: bool) -> Self {
        if domain == 0 || nnz == 0 {
            return Self::EMPTY;
        }
        if nnz >= domain {
            return Self::DENSE;
        }
        let m = u32_to_u128(PPM_ONE);
        let ratio = u64_to_u128(nnz).strict_mul(m).strict_div(u64_to_u128(domain));
        let nnz_ratio_ppm = if ratio == 0 {
            1
        } else if ratio > m {
            PPM_ONE
        } else {
            low_u32_from_u128(ratio)
        };

        let block_density_ppm = if is_structured || block_size <= 1 {
            nnz_ratio_ppm
        } else {
            // Compute `1 - (1 - p)^B` in fixed-point ppm via binary exponentiation.
            let q = m.strict_sub(u32_to_u128(nnz_ratio_ppm));
            let mut acc = m;
            let mut base = q;
            let mut exp = block_size;
            while exp > 0 {
                if (exp & 1) != 0 {
                    acc = acc.strict_mul(base).strict_div(m);
                }
                base = base.strict_mul(base).strict_div(m);
                exp >>= 1;
            }
            let occ = m.saturating_sub(acc);
            if occ < u32_to_u128(nnz_ratio_ppm) {
                nnz_ratio_ppm
            } else if occ > m {
                PPM_ONE
            } else {
                low_u32_from_u128(occ)
            }
        };

        Self { nnz_ratio_ppm, block_density_ppm, is_structured }
    }

    /// Derives a [`SparsityEstimate`] directly from a compute [`IndexSpace`].
    pub const fn from_index_space(space: IndexSpace) -> Self {
        match space {
            IndexSpace::Dense { len } => {
                if len == 0 {
                    Self::EMPTY
                } else {
                    Self::DENSE
                }
            }
            IndexSpace::Ragged { rows, max_row_len } => {
                if rows == 0 || max_row_len == 0 {
                    Self::EMPTY
                } else {
                    Self { nnz_ratio_ppm: 500_000, block_density_ppm: 750_000, is_structured: true }
                }
            }
            IndexSpace::Sparse { rows, nnz } => {
                let rows_u64 = u32_to_u64(rows);
                let nnz_u64 = u32_to_u64(nnz);
                let domain = max_u64(rows_u64.saturating_mul(rows_u64), nnz_u64);
                Self::from_nnz(nnz_u64, domain, 16, false)
            }
        }
    }

    /// Estimated non-zero count over a domain of `domain_elems` coordinates.
    #[inline]
    pub const fn estimated_nnz(self, domain_elems: u64) -> u64 {
        if domain_elems == 0 || self.nnz_ratio_ppm == 0 {
            return 0;
        }
        let m = u32_to_u128(PPM_ONE);
        let p = if self.nnz_ratio_ppm > PPM_ONE { m } else { u32_to_u128(self.nnz_ratio_ppm) };
        let prod = u64_to_u128(domain_elems).saturating_mul(p);
        let est = prod.div_ceil(m);
        if est > u64_to_u128(domain_elems) { domain_elems } else { low_u64_from_u128(est) }
    }
}

/// Co-iteration algebraic combining mode for Galley cardinality estimation.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum CoiterCombineMode {
    /// Multiplicative intersection (`0 * x == 0`): non-zero iff BOTH operands are non-zero.
    Intersection,
    /// Additive union (`0 + x == x`): non-zero iff EITHER operand is non-zero.
    Union,
}

/// Output of [`estimate_coiter_nnz`]: expected non-zero count and propagated [`SparsityEstimate`].
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq))]
pub struct CoiterCardinality {
    pub est_nnz: u64,
    pub output_sparsity: SparsityEstimate,
}

/// Galley cardinality estimator for sparse/dense co-iteration (`Intersection` vs `Union`).
///
/// - **Intersection (`A * B`):** uses two-level block+scalar independence so block-aligned
///   structured tensors preserve structure while unstructured intersections shrink multiplicatively
///   (`p_out = p_a * p_b`).
/// - **Union (`A + B`):** uses inclusion-exclusion (`p_out = p_a + p_b - p_a * p_b`).
pub const fn estimate_coiter_nnz(
    domain_elems: u64,
    lhs: SparsityEstimate,
    rhs: SparsityEstimate,
    mode: CoiterCombineMode,
) -> CoiterCardinality {
    let m = u32_to_u128(PPM_ONE);
    let p_a = if lhs.nnz_ratio_ppm > PPM_ONE { m } else { u32_to_u128(lhs.nnz_ratio_ppm) };
    let p_b = if rhs.nnz_ratio_ppm > PPM_ONE { m } else { u32_to_u128(rhs.nnz_ratio_ppm) };
    let b_a = if lhs.block_density_ppm > PPM_ONE { m } else { u32_to_u128(lhs.block_density_ppm) };
    let b_b = if rhs.block_density_ppm > PPM_ONE { m } else { u32_to_u128(rhs.block_density_ppm) };

    let output_sparsity = match mode {
        CoiterCombineMode::Intersection => {
            if p_a == 0 || p_b == 0 {
                SparsityEstimate::EMPTY
            } else if lhs.is_structured && rhs.is_structured {
                let block_out = b_a.strict_mul(b_b).strict_div(m);
                let in_a = if b_a == 0 { 0 } else { min_u128(p_a.strict_mul(m).strict_div(b_a), m) };
                let in_b = if b_b == 0 { 0 } else { min_u128(p_b.strict_mul(m).strict_div(b_b), m) };
                let scalar_in_block = in_a.strict_mul(in_b).strict_div(m);
                let raw_p = block_out.strict_mul(scalar_in_block).strict_div(m);
                let min_p = min_u128(p_a, p_b);
                let p_out = min_u128(raw_p, min_p);
                let b_clamped = max_u128(block_out, p_out);
                SparsityEstimate {
                    nnz_ratio_ppm: low_u32_from_u128(p_out),
                    block_density_ppm: low_u32_from_u128(b_clamped),
                    is_structured: true,
                }
            } else {
                let p_out = p_a.strict_mul(p_b).strict_div(m);
                let block_out = max_u128(b_a.strict_mul(b_b).strict_div(m), p_out);
                SparsityEstimate {
                    nnz_ratio_ppm: low_u32_from_u128(p_out),
                    block_density_ppm: low_u32_from_u128(block_out),
                    is_structured: false,
                }
            }
        }
        CoiterCombineMode::Union => {
            let p_out = min_u128(p_a.strict_add(p_b).saturating_sub(p_a.strict_mul(p_b).strict_div(m)), m);
            let block_out =
                max_u128(min_u128(b_a.strict_add(b_b).saturating_sub(b_a.strict_mul(b_b).strict_div(m)), m), p_out);
            SparsityEstimate {
                nnz_ratio_ppm: low_u32_from_u128(p_out),
                block_density_ppm: low_u32_from_u128(block_out),
                is_structured: lhs.is_structured && rhs.is_structured,
            }
        }
    };

    let est_nnz = output_sparsity.estimated_nnz(domain_elems);
    CoiterCardinality { est_nnz, output_sparsity }
}

// ============================================================================
// Mosaic Declarative Hardware Capability Descriptors (PLDI '23 / 2040 Stack)
// ============================================================================

/// Declarative hardware accelerator kernel capabilities matched by Mosaic-style placement.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum HwKernelCap {
    /// ARMv9 / Apple Silicon CPU SME2 outer-product matrix unit (`FMOPA`/`MOPA`).
    Sme2Gemm,
    /// Apple Silicon Metal 4.1 Neural Accelerator cooperative tensor matmul (`mpp::tensor_ops`).
    Metal4CoopMatmul,
    /// Apple Neural Engine CoreML MIL 1.3 static SRAM-resident accelerator (`4.5 W`).
    AneMil,
    /// NVIDIA Blackwell `sm_100a` 5th-gen Tensor Core (`tcgen05.mma` + TMEM + 2:4 sparsity).
    PtxTcgen05,
}

/// Declarative capability contract describing one [`HwKernelCap`]'s silicon roofline and shape rules.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq))]
pub struct HwCapDescriptor {
    pub cap: HwKernelCap,
    pub name: &'static str,
    pub placement: Placement,
    pub launch_overhead_ns: u64,
    pub peak_gflops_fp16: u32,
    pub peak_gflops_fp32: u32,
    pub mem_bw_gb_s: u32,
    pub transfer_bw_gb_s: u32,
    pub unified_memory: bool,
    pub power_mw: u32,
    pub min_m: u32,
    pub min_n: u32,
    pub min_k: u32,
    pub supports_structured_2to4: bool,
}

impl HwKernelCap {
    /// Returns the static Mosaic hardware capability descriptor for `self`.
    #[inline]
    pub const fn descriptor(self) -> HwCapDescriptor {
        match self {
            Self::Sme2Gemm => HwCapDescriptor {
                cap: Self::Sme2Gemm,
                name: "arm-sme2-gemm",
                placement: Placement::Cpu,
                launch_overhead_ns: 0,
                peak_gflops_fp16: 4_096,
                peak_gflops_fp32: 2_048,
                mem_bw_gb_s: 150,
                transfer_bw_gb_s: 0,
                unified_memory: true,
                power_mw: DEFAULT_CPU_POWER_MW,
                min_m: 16,
                min_n: 16,
                min_k: 4,
                supports_structured_2to4: false,
            },
            Self::Metal4CoopMatmul => HwCapDescriptor {
                cap: Self::Metal4CoopMatmul,
                name: "apple-metal4-coop-matmul",
                placement: Placement::Gpu,
                launch_overhead_ns: 15_000,
                peak_gflops_fp16: 64_000,
                peak_gflops_fp32: 15_600,
                mem_bw_gb_s: 400,
                transfer_bw_gb_s: 0,
                unified_memory: true,
                power_mw: DEFAULT_GPU_POWER_MW,
                min_m: 32,
                min_n: 32,
                min_k: 16,
                supports_structured_2to4: false,
            },
            Self::AneMil => HwCapDescriptor {
                cap: Self::AneMil,
                name: "apple-ane-mil",
                placement: Placement::Npu,
                launch_overhead_ns: APPLE_M4_ANE.launch_overhead_ns,
                peak_gflops_fp16: APPLE_M4_ANE.peak_fp16_gflops,
                peak_gflops_fp32: APPLE_M4_ANE.peak_fp16_gflops,
                mem_bw_gb_s: APPLE_M4_ANE.mem_bw_gb_s,
                transfer_bw_gb_s: 0,
                unified_memory: true,
                power_mw: APPLE_M4_ANE.power_mw,
                min_m: 1,
                min_n: 1,
                min_k: 1,
                supports_structured_2to4: false,
            },
            Self::PtxTcgen05 => HwCapDescriptor {
                cap: Self::PtxTcgen05,
                name: "nvidia-ptx-tcgen05",
                placement: Placement::Gpu,
                launch_overhead_ns: 20_000,
                peak_gflops_fp16: 250_000,
                peak_gflops_fp32: 64_000,
                mem_bw_gb_s: 3_350,
                transfer_bw_gb_s: 64,
                unified_memory: false,
                power_mw: 300_000,
                min_m: 64,
                min_n: 64,
                min_k: 16,
                supports_structured_2to4: true,
            },
        }
    }
}

/// Matched Mosaic hardware capability with explicit estimated latency, energy, and speedup.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq))]
pub struct HwCapMatch {
    pub cap: HwKernelCap,
    pub placement: Placement,
    pub est_ns: u64,
    pub est_energy_nj: u64,
    pub effective_gflops: u32,
    /// Fixed-point sparsity speedup factor (`100 == 1.0x`, `200 == 2.0x` for 2:4 structured sparsity).
    pub sparsity_speedup_x100: u32,
}

/// Matches the optimal declarative [`HwKernelCap`] from `available_caps` for `graph` under `goal`.
pub fn match_hw_capability(
    graph: &ComputeGraph,
    available_caps: &[HwKernelCap],
    goal: PlacementGoal,
) -> Option<HwCapMatch> {
    match_hw_capability_with_sparsity(graph, None, available_caps, goal)
}

/// Matches the optimal declarative [`HwKernelCap`] from `available_caps` for `graph` under `goal`,
/// incorporating optional Galley [`SparsityEstimate`] (e.g. 2:4 structured tensor-core speedup on
/// [`HwKernelCap::PtxTcgen05`]).
pub fn match_hw_capability_with_sparsity(
    graph: &ComputeGraph,
    sparsity: Option<SparsityEstimate>,
    available_caps: &[HwKernelCap],
    goal: PlacementGoal,
) -> Option<HwCapMatch> {
    let ane_eligible = available_caps.contains(&HwKernelCap::AneMil)
        && check_npu_eligible(graph, APPLE_M4_ANE.sram_bytes).is_ok();
    available_caps
        .iter()
        .filter_map(|&cap| evaluate_single_hw_cap(graph, sparsity, cap, ane_eligible))
        .min_by_key(|&matched| hw_cap_score(matched, goal))
}

fn hw_cap_score(matched: HwCapMatch, goal: PlacementGoal) -> (u64, u64) {
    match goal {
        PlacementGoal::MinLatency => (matched.est_ns, matched.est_energy_nj),
        PlacementGoal::MaxThroughput => {
            let amortized =
                matched.est_ns.saturating_sub(matched.cap.descriptor().launch_overhead_ns.strict_mul(7) / 8);
            (amortized, matched.est_ns)
        }
        PlacementGoal::MinEnergy => (matched.est_energy_nj, matched.est_ns),
    }
}

fn evaluate_single_hw_cap(
    graph: &ComputeGraph,
    sparsity: Option<SparsityEstimate>,
    cap: HwKernelCap,
    ane_eligible: bool,
) -> Option<HwCapMatch> {
    let desc = cap.descriptor();
    let out_id = *graph.outputs().first()?;
    if graph.is_dead(out_id) {
        return None;
    }
    let out_node = graph.node(out_id)?;

    // Check structural eligibility per Mosaic capability contract.
    let mut effective_gflops = match out_node.ty {
        ScalarTy::F16 | ScalarTy::Bf16 | ScalarTy::Fp8 => desc.peak_gflops_fp16,
        ScalarTy::F32 => desc.peak_gflops_fp32,
        ScalarTy::I32 => desc.peak_gflops_fp16,
        ScalarTy::Bool
        | ScalarTy::I8
        | ScalarTy::I16
        | ScalarTy::I64
        | ScalarTy::U8
        | ScalarTy::U16
        | ScalarTy::U32
        | ScalarTy::U64
        | ScalarTy::F64 => return None,
    };

    match cap {
        HwKernelCap::Sme2Gemm => {
            if !matches!(out_node.ty, ScalarTy::F32 | ScalarTy::F16 | ScalarTy::Bf16) {
                return None;
            }
            let ComputeOp::MatMul { m, n, k, .. } = out_node.op else {
                return None;
            };
            if m < desc.min_m || n < desc.min_n || k < desc.min_k {
                return None;
            }
        }
        HwKernelCap::Metal4CoopMatmul => match out_node.op {
            ComputeOp::MatMul { m, n, k, .. } => {
                if m < desc.min_m || n < desc.min_n || k < desc.min_k {
                    return None;
                }
                if out_node.ty == ScalarTy::F32 && out_node.policy.allows_relaxed_matmul() {
                    effective_gflops = 38_000;
                }
            }
            ComputeOp::FusedFlashAttention { seq_len, head_dim, .. } => {
                if seq_len < 32 || head_dim < 32 || head_dim > 128 || head_dim % 32 != 0 {
                    return None;
                }
                if out_node.ty == ScalarTy::F32 && out_node.policy.allows_relaxed_matmul() {
                    effective_gflops = 38_000;
                }
            }
            ComputeOp::Input { .. } | ComputeOp::Map { .. } | ComputeOp::Reduce { .. }
            | ComputeOp::Softmax { .. } | ComputeOp::FusedMapReduce { .. }
            | ComputeOp::Worklist { .. } | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. } | ComputeOp::FusedMapStencil { .. } => return None,
        },
        HwKernelCap::AneMil => {
            if !ane_eligible {
                return None;
            }
        }
        HwKernelCap::PtxTcgen05 => match out_node.op {
            ComputeOp::MatMul { m, n, k, .. } => {
                if m < desc.min_m || n < desc.min_n || k < desc.min_k {
                    return None;
                }
            }
            ComputeOp::FusedFlashAttention { seq_len, head_dim, .. } => {
                if seq_len < 32 || head_dim < 32 {
                    return None;
                }
            }
            ComputeOp::Input { .. } | ComputeOp::Map { .. } | ComputeOp::Reduce { .. }
            | ComputeOp::Softmax { .. } | ComputeOp::FusedMapReduce { .. }
            | ComputeOp::Worklist { .. } | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. } | ComputeOp::FusedMapStencil { .. } => return None,
        },
    }

    // Apply Galley sparsity speedup when supported by hardware (e.g. Blackwell 2:4 structured MMA).
    let mut sparsity_speedup_x100: u32 = 100;
    let mut flops = graph.estimated_flops();
    let mut hbm_bytes = graph.estimated_hbm_bytes();
    let io_bytes = graph.estimated_io_bytes();

    if let Some(sp) = sparsity {
        if desc.supports_structured_2to4 && sp.is_structured && sp.nnz_ratio_ppm <= 500_000 {
            sparsity_speedup_x100 = 200;
            effective_gflops = effective_gflops.saturating_mul(2);
            hbm_bytes = hbm_bytes.saturating_mul(u64::from(sp.nnz_ratio_ppm.max(125_000)))
                .strict_div(u64::from(PPM_ONE));
        } else if matches!(cap, HwKernelCap::Sme2Gemm) && sp.nnz_ratio_ppm < PPM_ONE {
            // CPU SME2 / Finch looplets skip zero tiles directly in software.
            let ratio = u64::from(sp.block_density_ppm.max(sp.nnz_ratio_ppm).max(50_000));
            flops = flops.saturating_mul(ratio).strict_div(u64::from(PPM_ONE));
            hbm_bytes = hbm_bytes.saturating_mul(ratio).strict_div(u64::from(PPM_ONE));
            let speedup = (u64::from(PPM_ONE).strict_mul(100).strict_div(ratio)).min(2_000);
            sparsity_speedup_x100 = low_u32_from_u64(speedup);
        }
    }

    let dev = DeviceCostModel {
        name: desc.name,
        launch_overhead_ns: desc.launch_overhead_ns,
        peak_gflops: effective_gflops,
        mem_bw_gb_s: desc.mem_bw_gb_s,
        transfer_bw_gb_s: desc.transfer_bw_gb_s,
        unified_memory: desc.unified_memory,
    };
    let est_ns = estimate_device_ns(flops, hbm_bytes, io_bytes, &dev);
    let est_energy_nj = estimate_energy_nj(est_ns, desc.power_mw);

    Some(HwCapMatch {
        cap,
        placement: desc.placement,
        est_ns,
        est_energy_nj,
        effective_gflops,
        sparsity_speedup_x100,
    })
}
