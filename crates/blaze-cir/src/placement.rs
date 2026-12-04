//! Automatic CPU-vs-GPU-vs-NPU (Apple Neural Engine) placement via an integer roofline +
//! launch + transfer + energy cost model.
//!
//! Models unified-memory architectures (e.g. Apple Silicon CPU/GPU/ANE sharing zero-copy
//! `IOSurface` unified memory) and discrete PCIe GPUs (explicit host↔device transfer latency
//! over `transfer_bw_gb_s`).

use crate::ir::ComputeGraph;
use crate::lower_ane::{NpuIneligibleReason, check_npu_eligible};

/// Default sustained active power for CPU execution in milliwatts (12 W).
pub const DEFAULT_CPU_POWER_MW: u32 = 12_000;
/// Default sustained active power for GPU execution in milliwatts (28 W).
pub const DEFAULT_GPU_POWER_MW: u32 = 28_000;

/// Hardware cost parameters for one execution target (CPU or GPU).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
    graph: &ComputeGraph<'_>,
    cpu: &DeviceCostModel,
    gpu: &DeviceCostModel,
) -> PlacementDecision {
    let flops = graph.estimated_flops();
    let hbm_bytes = graph.estimated_hbm_bytes();
    let io_bytes = graph.estimated_io_bytes();

    let arithmetic_intensity_x100 = if hbm_bytes == 0 {
        0
    } else {
        let scaled = u128::from(flops).saturating_mul(100) / u128::from(hbm_bytes);
        scaled.min(u128::from(u64::MAX)) as u64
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
pub fn estimate_device_ns(
    flops: u64,
    hbm_bytes: u64,
    io_bytes: u64,
    dev: &DeviceCostModel,
) -> u64 {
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
    u64::try_from(nj).unwrap_or(u64::MAX)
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

    let transfer_ns = if npu.unified_memory || io_bytes == 0 {
        0
    } else {
        io_bytes.div_ceil(32)
    };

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
/// Always checks [`check_npu_eligible`] first: if `graph` contains a dynamic [`crate::ComputeOp::Worklist`],
/// ragged/sparse index space, or exceeds `npu.sram_bytes`, `npu_est_ns` is `None`,
/// `npu_ineligible` carries the exact typed reason, and placement selects cleanly between
/// [`Placement::Cpu`] and [`Placement::Gpu`].
pub fn choose_placement_3way(
    graph: &ComputeGraph<'_>,
    cpu: &DeviceCostModel,
    gpu: &DeviceCostModel,
    npu: &NpuCostModel,
    goal: PlacementGoal,
) -> Placement3WayDecision {
    let flops = graph.estimated_flops();
    let hbm_bytes = graph.estimated_hbm_bytes();
    let io_bytes = graph.estimated_io_bytes();

    let cpu_est_ns = estimate_device_ns(flops, hbm_bytes, io_bytes, cpu);
    let gpu_est_ns = estimate_device_ns(flops, hbm_bytes, io_bytes, gpu);

    let (npu_est_ns, npu_ineligible) = match check_npu_eligible(graph, npu.sram_bytes) {
        Ok(_proof) => (Some(estimate_npu_ns(flops, hbm_bytes, io_bytes, npu)), None),
        Err(reason) => (None, Some(reason)),
    };

    let cpu_energy_nj = estimate_energy_nj(cpu_est_ns, DEFAULT_CPU_POWER_MW);
    let gpu_energy_nj = estimate_energy_nj(gpu_est_ns, DEFAULT_GPU_POWER_MW);
    let npu_energy_nj = npu_est_ns.map(|ns| estimate_energy_nj(ns, npu.power_mw));

    let chosen = match goal {
        PlacementGoal::MinLatency => {
            let mut best = (Placement::Cpu, cpu_est_ns);
            if gpu_est_ns < best.1 {
                best = (Placement::Gpu, gpu_est_ns);
            }
            if let Some(npu_ns) = npu_est_ns
                && npu_ns < best.1
            {
                best = (Placement::Npu, npu_ns);
            }
            best.0
        }
        PlacementGoal::MaxThroughput => {
            let cpu_tp = pipelined_device_ns(flops, hbm_bytes, io_bytes, cpu);
            let gpu_tp = pipelined_device_ns(flops, hbm_bytes, io_bytes, gpu);
            let mut best = (Placement::Cpu, cpu_tp);
            if gpu_tp < best.1 {
                best = (Placement::Gpu, gpu_tp);
            }
            if npu_est_ns.is_some() {
                let npu_tp = pipelined_npu_ns(flops, hbm_bytes, io_bytes, npu);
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
            if let (Some(npu_nj), Some(npu_ns)) = (npu_energy_nj, npu_est_ns)
                && (npu_nj, npu_ns) < (best.1, best.2)
            {
                best = (Placement::Npu, npu_nj, npu_ns);
            }
            best.0
        }
    };

    Placement3WayDecision {
        chosen,
        cpu_est_ns,
        gpu_est_ns,
        npu_est_ns,
        cpu_energy_nj,
        gpu_energy_nj,
        npu_energy_nj,
        npu_ineligible,
    }
}
