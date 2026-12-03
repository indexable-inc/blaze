//! General N-level probed hardware profile: memory hierarchy levels, matrix execution units,
//! and roofline queries. No chip-specific enums or vendor hardcoding.

use core::fmt;

/// Maximum number of memory hierarchy levels tracked in a fixed-capacity [`HardwareProfile`].
pub const MAX_MEM_LEVELS: usize = 8;

/// Role of a level in a device's memory hierarchy (CPU, discrete GPU, or unified-memory SoC).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MemKind {
    /// Per-thread register file.
    RegisterFile,
    /// Dedicated matrix/tensor accumulator SRAM (e.g. tensor memory).
    TensorMem,
    /// Explicitly addressed workgroup / threadgroup / LDS scratchpad SRAM.
    SharedSram,
    /// Hardware-managed L1 data cache.
    L1Cache,
    /// Hardware-managed L2 / last-level on-chip cache.
    L2Cache,
    /// Unified host/device DRAM (e.g. Apple Silicon / APU).
    UnifiedDram,
    /// Dedicated high-bandwidth memory (HBM / GDDR).
    Hbm,
}

impl MemKind {
    /// Whether this level is fast on-chip SRAM usable for tiled working sets.
    #[inline]
    pub const fn is_fast_sram(self) -> bool {
        matches!(self, Self::SharedSram | Self::TensorMem | Self::L1Cache)
    }

    /// Whether this level is off-chip / backing main memory.
    #[inline]
    pub const fn is_main_mem(self) -> bool {
        matches!(self, Self::Hbm | Self::UnifiedDram)
    }
}

/// Measured characteristics of one level in a device's memory hierarchy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemLevel {
    pub kind: MemKind,
    pub capacity_bytes: u64,
    pub bandwidth_gb_s: u32,
    pub latency_ns: u32,
    pub bank_count: u16,
    pub word_bytes: u8,
    pub coalescing_bytes: u16,
}

impl MemLevel {
    /// Byte span of one full bank cycle (`bank_count * word_bytes`).
    #[inline]
    pub const fn bank_span_bytes(&self) -> u32 {
        (self.bank_count as u32).saturating_mul(self.word_bytes as u32)
    }
}

/// Native matrix-multiply-accumulate hardware tile and peak throughput.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatrixUnit {
    pub tile_m: u16,
    pub tile_n: u16,
    pub tile_k: u16,
    pub peak_tflops: u32,
}

impl MatrixUnit {
    /// Peak matrix-unit throughput expressed in GFLOP/s (`peak_tflops * 1000`).
    #[inline]
    pub const fn peak_gflops(&self) -> u64 {
        (self.peak_tflops as u64).saturating_mul(1_000)
    }
}

/// Returned when inserting more than [`MAX_MEM_LEVELS`] levels into a [`HardwareProfile`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProfileFullError {
    pub max_levels: usize,
}

impl fmt::Display for ProfileFullError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "hardware profile memory hierarchy full (max {} levels)", self.max_levels)
    }
}

/// Fixed-capacity `#![no_std]` description of an arbitrary compute device's memory hierarchy
/// and execution capabilities, populated from microbenchmark calibration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HardwareProfile {
    pub levels: [Option<MemLevel>; MAX_MEM_LEVELS],
    pub level_count: u8,
    pub warp_lanes: u16,
    pub max_threads_per_group: u16,
    pub max_regs_per_thread: u16,
    pub has_async_dma: bool,
    pub has_warp_spec: bool,
    pub unified_memory: bool,
    pub launch_overhead_ns: u64,
    pub matrix_unit: Option<MatrixUnit>,
    pub scalar_peak_gflops: u32,
}

impl HardwareProfile {
    /// Appends a [`MemLevel`] to the hierarchy, failing if [`MAX_MEM_LEVELS`] would be exceeded.
    pub fn push_level(&mut self, level: MemLevel) -> Result<(), ProfileFullError> {
        let idx = usize::from(self.level_count);
        if idx >= MAX_MEM_LEVELS {
            return Err(ProfileFullError { max_levels: MAX_MEM_LEVELS });
        }
        self.levels[idx] = Some(level);
        self.level_count += 1;
        Ok(())
    }

    /// Iterates over populated memory levels in hierarchy order.
    pub fn iter_levels(&self) -> impl Iterator<Item = &MemLevel> {
        let count = usize::from(self.level_count).min(MAX_MEM_LEVELS);
        self.levels[..count].iter().filter_map(Option::as_ref)
    }

    /// Returns the first memory level matching `kind`, if present.
    pub fn level_of_kind(&self, kind: MemKind) -> Option<&MemLevel> {
        self.iter_levels().find(|lvl| lvl.kind == kind)
    }

    /// Returns the primary fast on-chip SRAM level for tiled kernels.
    ///
    /// Prefers explicit [`MemKind::SharedSram`] when present (never falls back past an
    /// explicit scratchpad), otherwise [`MemKind::TensorMem`], otherwise [`MemKind::L1Cache`].
    pub fn fast_sram(&self) -> Option<&MemLevel> {
        if let Some(shared) = self.level_of_kind(MemKind::SharedSram) {
            return Some(shared);
        }
        if let Some(tensor) = self.level_of_kind(MemKind::TensorMem) {
            return Some(tensor);
        }
        self.level_of_kind(MemKind::L1Cache)
    }

    /// Returns the L2 / last-level cache if present.
    pub fn l2_cache(&self) -> Option<&MemLevel> {
        // When multiple L2/LLC tiers exist, pick the largest-capacity one for reuse modeling.
        self.iter_levels()
            .filter(|lvl| lvl.kind == MemKind::L2Cache)
            .max_by_key(|lvl| lvl.capacity_bytes)
    }

    /// Returns the backing main memory level ([`MemKind::Hbm`] or [`MemKind::UnifiedDram`]).
    pub fn main_mem(&self) -> Option<&MemLevel> {
        let primary = if self.unified_memory { MemKind::UnifiedDram } else { MemKind::Hbm };
        let secondary = if self.unified_memory { MemKind::Hbm } else { MemKind::UnifiedDram };
        if let Some(lvl) = self.level_of_kind(primary) {
            return Some(lvl);
        }
        self.level_of_kind(secondary)
    }

    /// Peak compute throughput in GFLOP/s (matrix unit if present and faster, else scalar).
    pub fn peak_compute_gflops(&self) -> u64 {
        let scalar = u64::from(self.scalar_peak_gflops);
        match self.matrix_unit {
            Some(mu) => mu.peak_gflops().max(scalar),
            None => scalar,
        }
    }

    /// Roofline ridge point in FLOPs/byte (`peak_compute_gflops / main_mem_bandwidth_gb_s`,
    /// rounded up). Returns `0` if main memory or bandwidth is missing.
    pub fn roofline_ridge_point(&self) -> u32 {
        let peak_gflops = self.peak_compute_gflops();
        if peak_gflops == 0 {
            return 0;
        }
        let bw_gb_s = match self.main_mem() {
            Some(lvl) if lvl.bandwidth_gb_s > 0 => u64::from(lvl.bandwidth_gb_s),
            Some(_) | None => return 0,
        };
        let ridge = peak_gflops.div_ceil(bw_gb_s);
        if ridge > u64::from(u32::MAX) { u32::MAX } else { ridge as u32 }
    }
}
