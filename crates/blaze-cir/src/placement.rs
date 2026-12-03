//! Automatic CPU-vs-GPU placement via an integer roofline + launch + transfer cost model.
//!
//! Models both unified-memory architectures (e.g. Apple Silicon, zero host↔device copy) and
//! discrete PCIe GPUs (explicit host↔device transfer latency over `transfer_bw_gb_s`).

use crate::ir::ComputeGraph;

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
