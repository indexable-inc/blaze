//! Multi-vendor accelerator capability models ([`TargetModel`]), declarative `#![no_std]` kernel
//! schedules ([`Schedule`]), and compile-time/static verification ([`verify_schedule`] →
//! [`VerifiedSchedule`]).
//!
//! Strictly `#![no_std]`, zero heap allocations, and zero `unsafe`.

use crate::layout::{AccessAxis, BankConfig, BankConflict, Layout, Swizzle, check_bank_conflicts};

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

    /// Verified shared-memory layout for the `M × K` operand tile `A`.
    #[inline]
    pub const fn tile_a_layout(&self) -> Layout {
        Layout::row_major(self.schedule.tile_m, self.schedule.tile_k).with_swizzle(self.schedule.swizzle)
    }

    /// Verified shared-memory layout for the K-major `N × K` operand tile `B`.
    #[inline]
    pub const fn tile_b_layout(&self) -> Layout {
        Layout::row_major(self.schedule.tile_n, self.schedule.tile_k).with_swizzle(self.schedule.swizzle)
    }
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
/// 6. Multi-stage SRAM footprint `(tile_m * tile_k + tile_k * tile_n) * elem_bytes * pipeline_stages
///    <= target.shared_mem_bytes`.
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

    let warpgroups = (s.producer_warpgroups as u32).saturating_add(s.consumer_warpgroups as u32);
    let threads_per_warpgroup = target.warp_size.saturating_mul(WARPS_PER_WARPGROUP);
    let total_threads = warpgroups.saturating_mul(threads_per_warpgroup);
    if total_threads > target.max_threads_per_group {
        return Err(ScheduleError::ExceedsMaxThreads {
            requested: total_threads,
            max: target.max_threads_per_group,
        });
    }

    let warp = target.warp_size as u64;
    let mn = (s.tile_m as u64).saturating_mul(s.tile_n as u64);
    let mk = (s.tile_m as u64).saturating_mul(s.tile_k as u64);
    let kn = (s.tile_k as u64).saturating_mul(s.tile_n as u64);
    if !mn.is_multiple_of(warp)
        || !mk.is_multiple_of(warp)
        || !kn.is_multiple_of(warp)
        || !total_threads.is_multiple_of(target.warp_size)
    {
        return Err(ScheduleError::UnalignedToWarp);
    }

    let stage_elems = mk.saturating_add(kn);
    let required = stage_elems
        .saturating_mul(s.elem_bytes as u64)
        .saturating_mul(s.pipeline_stages as u64);
    if required > target.shared_mem_bytes as u64 {
        return Err(ScheduleError::SharedMemExceeded { required, available: target.shared_mem_bytes });
    }

    if target.banks > 0 && (!s.swizzle.is_none() || required > 0) {
        let bank_cfg = target.bank_config();
        let tile_a = Layout::row_major(s.tile_m, s.tile_k).with_swizzle(s.swizzle);
        if let Err(conflict) = check_bank_conflicts(tile_a, s.elem_bytes, AccessAxis::Row, bank_cfg) {
            return Err(ScheduleError::BankConflict(conflict));
        }
        if let Err(conflict) = check_bank_conflicts(tile_a, s.elem_bytes, AccessAxis::Col, bank_cfg) {
            return Err(ScheduleError::BankConflict(conflict));
        }
        let tile_b = Layout::row_major(s.tile_n, s.tile_k).with_swizzle(s.swizzle);
        if let Err(conflict) = check_bank_conflicts(tile_b, s.elem_bytes, AccessAxis::Row, bank_cfg) {
            return Err(ScheduleError::BankConflict(conflict));
        }
        if let Err(conflict) = check_bank_conflicts(tile_b, s.elem_bytes, AccessAxis::Col, bank_cfg) {
            return Err(ScheduleError::BankConflict(conflict));
        }
    }

    Ok(VerifiedSchedule {
        schedule: s,
        target: target.name,
        shared_bytes_used: required as u32,
        total_threads,
    })
}
