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
    /// Dedicated per-core GPU Neural Accelerator metadata slot (excluded from memory-tier iteration).
    NeuralAccelerator,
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
        let [lo, hi] = self.bank_count.to_le_bytes();
        u32::from_le_bytes([lo, hi, 0, 0]).strict_mul(u32::from_le_bytes([self.word_bytes, 0, 0, 0]))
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

// Widen before scaling so the full u32 range fits even in const evaluation.
const fn tera_to_giga(tera: u32) -> u64 {
    let [a, b, c, d] = tera.to_le_bytes();
    u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0]).strict_mul(1_000)
}

impl MatrixUnit {
    /// Peak matrix-unit throughput expressed in GFLOP/s (`peak_tflops * 1000`).
    #[inline]
    pub const fn peak_gflops(&self) -> u64 {
        tera_to_giga(self.peak_tflops)
    }
}

/// Dedicated per-core GPU Neural Accelerator (e.g. Apple M5 Max Neural Accelerators),
/// distinct from FP32 matrix units, with high FP16/BF16 and INT8 throughput and preferred
/// tile geometry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NeuralAccelerator {
    pub peak_fp16_tflops: u32,
    pub peak_int8_tops: u32,
    pub preferred_tile_m: u32,
    pub preferred_tile_n: u32,
}

impl NeuralAccelerator {
    /// Peak FP16/BF16 throughput expressed in GFLOP/s (`peak_fp16_tflops * 1000`).
    #[inline]
    pub const fn peak_fp16_gflops(&self) -> u64 {
        tera_to_giga(self.peak_fp16_tflops)
    }

    /// Peak INT8 throughput expressed in GOP/s (`peak_int8_tops * 1000`).
    #[inline]
    pub const fn peak_int8_gops(&self) -> u64 {
        tera_to_giga(self.peak_int8_tops)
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
    /// Appends a [`MemLevel`] to the hierarchy, failing if capacity would be exceeded.
    pub fn push_level(&mut self, level: MemLevel) -> Result<(), ProfileFullError> {
        let idx = usize::from(self.level_count);
        let limit = if self.neural_accelerator().is_some() {
            MAX_MEM_LEVELS - 1
        } else {
            MAX_MEM_LEVELS
        };
        let slot = self.levels.get_mut(idx).filter(|_| idx < limit)
            .ok_or(ProfileFullError { max_levels: limit })?;
        *slot = Some(level);
        self.level_count = self.level_count.strict_add(1);
        Ok(())
    }

    /// Attaches a dedicated per-core GPU [`NeuralAccelerator`] capability to this profile.
    ///
    /// Leaves a full profile unchanged. Use [`Self::try_set_neural_accelerator`]
    /// to detect a full profile.
    #[inline]
    pub fn set_neural_accelerator(&mut self, na: NeuralAccelerator) {
        if let Err(ProfileFullError { .. }) = self.try_set_neural_accelerator(na) {
            return;
        }
    }

    /// Reserve the metadata slot without evicting a measured memory level.
    pub fn try_set_neural_accelerator(&mut self, na: NeuralAccelerator) -> Result<(), ProfileFullError> {
        if usize::from(self.level_count) >= MAX_MEM_LEVELS {
            return Err(ProfileFullError { max_levels: MAX_MEM_LEVELS });
        }
        let slot = self.levels.last_mut().ok_or(ProfileFullError { max_levels: MAX_MEM_LEVELS })?;
        *slot = Some(MemLevel {
            kind: MemKind::NeuralAccelerator,
            capacity_bytes: (u64::from(na.preferred_tile_m) << 32) | u64::from(na.preferred_tile_n),
            bandwidth_gb_s: na.peak_fp16_tflops,
            latency_ns: na.peak_int8_tops,
            bank_count: 0,
            word_bytes: 0,
            coalescing_bytes: 0,
        });
        Ok(())
    }

    /// Returns `self` with `na` attached if there is room.
    #[inline]
    pub fn with_neural_accelerator(mut self, na: NeuralAccelerator) -> Self {
        self.set_neural_accelerator(na);
        self
    }

    /// Returns the attached per-core GPU [`NeuralAccelerator`], if present.
    #[inline]
    pub const fn neural_accelerator(&self) -> Option<NeuralAccelerator> {
        let Some(&Some(MemLevel {
            kind: MemKind::NeuralAccelerator,
            capacity_bytes,
            bandwidth_gb_s,
            latency_ns,
            ..
        })) = self.levels.last() else {
            return None;
        };
        let [n0, n1, n2, n3, m0, m1, m2, m3] = capacity_bytes.to_le_bytes();
        Some(NeuralAccelerator {
            peak_fp16_tflops: bandwidth_gb_s,
            peak_int8_tops: latency_ns,
            preferred_tile_m: u32::from_le_bytes([m0, m1, m2, m3]),
            preferred_tile_n: u32::from_le_bytes([n0, n1, n2, n3]),
        })
    }

    /// Iterates over populated memory levels in hierarchy order.
    pub fn iter_levels(&self) -> impl Iterator<Item = &MemLevel> {
        self.levels.iter()
            .take(usize::from(self.level_count))
            .filter_map(Option::as_ref)
            .filter(|lvl| lvl.kind != MemKind::NeuralAccelerator)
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

    /// Peak compute throughput in GFLOP/s (neural accelerator or matrix unit if present and
    /// faster, else scalar).
    pub fn peak_compute_gflops(&self) -> u64 {
        let scalar = u64::from(self.scalar_peak_gflops);
        let matrix = match self.matrix_unit {
            Some(mu) => mu.peak_gflops(),
            None => 0,
        };
        let neural = match self.neural_accelerator() {
            Some(na) => na.peak_fp16_gflops(),
            None => 0,
        };
        scalar.max(matrix).max(neural)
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
        let ridge = crate::ceil_div(peak_gflops, bw_gb_s);
        u32::try_from(ridge).unwrap_or(u32::MAX)
    }
}
