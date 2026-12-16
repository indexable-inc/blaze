//! Sans-IO hardware microbenchmark plan and profile calibration core.
//!
//! Host or GPU drivers execute [`standard_probe_plan`] once on an unknown device and feed the
//! collected [`ProbeMeasurement`] slice into [`calibrate_profile`] to derive a general N-level
//! [`HardwareProfile`] without vendor-specific chip tables.

use core::fmt;

use crate::profile::{HardwareProfile, MAX_MEM_LEVELS, MatrixUnit, MemKind, MemLevel};

/// Number of microbenchmark probes in [`standard_probe_plan`].
pub const STANDARD_PROBE_COUNT: usize = 33;

/// Default minimum latency jump ratio (in percent, `150` = 1.5x) that marks a memory hierarchy
/// capacity cliff between adjacent working sets.
pub const DEFAULT_LATENCY_JUMP_RATIO_PCT: u16 = 150;

/// Maximum number of samples accepted per probe category in fixed-capacity `#![no_std]` scratch.
pub const MAX_SAMPLES_PER_KIND: usize = 256;

const KIB: u64 = 1024;
const MIB: u64 = 1024 * 1024;

/// One microbenchmark probe to run on a target device.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProbeKind {
    /// Dependent pointer-chase latency measurement at a specific working set size.
    LatencyLadder { working_set_bytes: u64 },
    /// Streaming bandwidth measurement at a given working set and access stride.
    BandwidthSweep { working_set_bytes: u64, stride_bytes: u32 },
    /// Strided shared-SRAM access across `lanes` lockstep lanes to locate bank-conflict peaks.
    BankStrideSweep { stride_words: u16, lanes: u16 },
    /// Compute-intensity sweep measuring sustained FLOP/s at `flops_per_elem` arithmetic intensity.
    ComputeRoofline { flops_per_elem: u32 },
    /// Empty-kernel / dispatch round-trip latency measurement.
    LaunchOverhead,
}

/// Measured outcome of executing a single [`ProbeKind`] on target hardware.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProbeMeasurement {
    pub kind: ProbeKind,
    pub elapsed_ns: u64,
    pub bytes_moved: u64,
    pub flops_done: u64,
}

/// Full specification of a standard hardware microbenchmark sweep.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProbeSpec {
    pub probes: [ProbeKind; STANDARD_PROBE_COUNT],
    pub latency_jump_ratio_pct: u16,
}

/// Static execution-model metadata queried from a device driver/ISA to pair with dynamic probes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeviceMeta {
    pub warp_lanes: u16,
    pub max_threads_per_group: u16,
    pub max_regs_per_thread: u16,
    pub has_async_dma: bool,
    pub has_warp_spec: bool,
    pub unified_memory: bool,
    pub has_explicit_sram: bool,
    pub sram_word_bytes: u8,
    pub coalescing_bytes: u16,
    pub main_mem_bytes: Option<u64>,
    pub matrix_unit: Option<MatrixUnit>,
}

/// Typed calibration errors (Rule 3: never silently fall back to fabricated hardware numbers).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeError {
    /// No probe measurements were supplied.
    EmptyMeasurements,
    /// No [`ProbeKind::LatencyLadder`] measurements were supplied.
    MissingLatencyMeasurements,
    /// No [`ProbeKind::BandwidthSweep`] measurements were supplied.
    MissingBandwidthMeasurements,
    /// Measurement at `index` had invalid timing (`elapsed_ns == 0`) or zero working set.
    InvalidMeasurement { index: usize },
    /// [`DeviceMeta`] contained zero `warp_lanes`, `max_threads_per_group`, `sram_word_bytes`,
    /// or `coalescing_bytes`.
    InvalidDeviceMeta,
    /// Latency jump threshold must be strictly greater than `100` percent.
    InvalidJumpRatio { ratio_pct: u16 },
    /// More than [`MAX_SAMPLES_PER_KIND`] samples were passed for a single probe category.
    TooManySamples { max: usize },
    /// More than [`MAX_MEM_LEVELS`] distinct memory hierarchy cliffs were detected.
    TooManyMemoryLevels { detected: usize, max: usize },
}

impl fmt::Display for ProbeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyMeasurements => write!(f, "probe calibration failed: no measurements supplied"),
            Self::MissingLatencyMeasurements => {
                write!(f, "probe calibration failed: no LatencyLadder measurements")
            }
            Self::MissingBandwidthMeasurements => {
                write!(f, "probe calibration failed: no BandwidthSweep measurements")
            }
            Self::InvalidMeasurement { index } => {
                write!(f, "probe calibration failed: invalid measurement at index {index}")
            }
            Self::InvalidDeviceMeta => {
                write!(f, "probe calibration failed: invalid zero field in DeviceMeta")
            }
            Self::InvalidJumpRatio { ratio_pct } => {
                write!(f, "probe calibration failed: latency jump ratio {ratio_pct}% must exceed 100%")
            }
            Self::TooManySamples { max } => {
                write!(f, "probe calibration failed: exceeded max {max} samples per probe kind")
            }
            Self::TooManyMemoryLevels { detected, max } => {
                write!(
                    f,
                    "probe calibration failed: detected {detected} memory levels (max {max})"
                )
            }
        }
    }
}

/// Returns the canonical list of microbenchmark probes a host or GPU driver should run once
/// on an unknown chip to calibrate a [`HardwareProfile`].
pub const fn standard_probe_plan() -> [ProbeKind; STANDARD_PROBE_COUNT] {
    [
        // 14-point latency ladder: 4 KiB .. 32 MiB (captures SRAM/L1, L2/SLC, and DRAM/HBM cliffs).
        ProbeKind::LatencyLadder { working_set_bytes: 4 * KIB },
        ProbeKind::LatencyLadder { working_set_bytes: 8 * KIB },
        ProbeKind::LatencyLadder { working_set_bytes: 16 * KIB },
        ProbeKind::LatencyLadder { working_set_bytes: 32 * KIB },
        ProbeKind::LatencyLadder { working_set_bytes: 64 * KIB },
        ProbeKind::LatencyLadder { working_set_bytes: 128 * KIB },
        ProbeKind::LatencyLadder { working_set_bytes: 256 * KIB },
        ProbeKind::LatencyLadder { working_set_bytes: 512 * KIB },
        ProbeKind::LatencyLadder { working_set_bytes: MIB },
        ProbeKind::LatencyLadder { working_set_bytes: 2 * MIB },
        ProbeKind::LatencyLadder { working_set_bytes: 4 * MIB },
        ProbeKind::LatencyLadder { working_set_bytes: 8 * MIB },
        ProbeKind::LatencyLadder { working_set_bytes: 16 * MIB },
        ProbeKind::LatencyLadder { working_set_bytes: 32 * MIB },
        // 6-point streaming bandwidth sweep across hierarchy tiers.
        ProbeKind::BandwidthSweep { working_set_bytes: 16 * KIB, stride_bytes: 64 },
        ProbeKind::BandwidthSweep { working_set_bytes: 64 * KIB, stride_bytes: 64 },
        ProbeKind::BandwidthSweep { working_set_bytes: 256 * KIB, stride_bytes: 64 },
        ProbeKind::BandwidthSweep { working_set_bytes: 2 * MIB, stride_bytes: 64 },
        ProbeKind::BandwidthSweep { working_set_bytes: 8 * MIB, stride_bytes: 64 },
        ProbeKind::BandwidthSweep { working_set_bytes: 32 * MIB, stride_bytes: 64 },
        // 7-point SRAM bank-conflict stride sweep (1..=64 words across 32 lanes).
        ProbeKind::BankStrideSweep { stride_words: 1, lanes: 32 },
        ProbeKind::BankStrideSweep { stride_words: 2, lanes: 32 },
        ProbeKind::BankStrideSweep { stride_words: 4, lanes: 32 },
        ProbeKind::BankStrideSweep { stride_words: 8, lanes: 32 },
        ProbeKind::BankStrideSweep { stride_words: 16, lanes: 32 },
        ProbeKind::BankStrideSweep { stride_words: 32, lanes: 32 },
        ProbeKind::BankStrideSweep { stride_words: 64, lanes: 32 },
        // 5-point arithmetic-intensity roofline sweep.
        ProbeKind::ComputeRoofline { flops_per_elem: 1 },
        ProbeKind::ComputeRoofline { flops_per_elem: 4 },
        ProbeKind::ComputeRoofline { flops_per_elem: 16 },
        ProbeKind::ComputeRoofline { flops_per_elem: 64 },
        ProbeKind::ComputeRoofline { flops_per_elem: 256 },
        // Launch / dispatch overhead.
        ProbeKind::LaunchOverhead,
    ]
}

/// Returns the default [`ProbeSpec`] bundling [`standard_probe_plan`] and the default cliff ratio.
pub const fn standard_probe_spec() -> ProbeSpec {
    ProbeSpec {
        probes: standard_probe_plan(),
        latency_jump_ratio_pct: DEFAULT_LATENCY_JUMP_RATIO_PCT,
    }
}

/// Calibrates a general N-level [`HardwareProfile`] from measured microbenchmark results using
/// [`DEFAULT_LATENCY_JUMP_RATIO_PCT`].
pub fn calibrate_profile(
    measurements: &[ProbeMeasurement],
    meta: DeviceMeta,
) -> Result<HardwareProfile, ProbeError> {
    calibrate_profile_with_threshold(measurements, meta, DEFAULT_LATENCY_JUMP_RATIO_PCT)
}

/// Calibrates a general N-level [`HardwareProfile`] from measured microbenchmark results with
/// an explicit latency cliff threshold (in percent, e.g. `150` = 1.5x jump).
pub fn calibrate_profile_with_threshold(
    measurements: &[ProbeMeasurement],
    meta: DeviceMeta,
    latency_jump_ratio_pct: u16,
) -> Result<HardwareProfile, ProbeError> {
    if measurements.is_empty() {
        return Err(ProbeError::EmptyMeasurements);
    }
    if meta.warp_lanes == 0
        || meta.max_threads_per_group == 0
        || meta.sram_word_bytes == 0
        || meta.coalescing_bytes == 0
    {
        return Err(ProbeError::InvalidDeviceMeta);
    }
    if latency_jump_ratio_pct <= 100 {
        return Err(ProbeError::InvalidJumpRatio { ratio_pct: latency_jump_ratio_pct });
    }

    let mut lat_raw = [(0u64, 0u64); MAX_SAMPLES_PER_KIND];
    let mut lat_len: usize = 0;

    let mut bw_raw = [(0u64, 0u32); MAX_SAMPLES_PER_KIND];
    let mut bw_len: usize = 0;

    let mut bank_raw = [(0u16, 0u64); MAX_SAMPLES_PER_KIND];
    let mut bank_len: usize = 0;

    let mut launch_raw = [0u64; MAX_SAMPLES_PER_KIND];
    let mut launch_len: usize = 0;

    let mut scalar_peak_gflops: u32 = 0;
    let mut compute_len = 0usize;

    for (index, m) in measurements.iter().enumerate() {
        if m.elapsed_ns == 0 {
            return Err(ProbeError::InvalidMeasurement { index });
        }
        match m.kind {
            ProbeKind::LatencyLadder { working_set_bytes } => {
                if working_set_bytes == 0 {
                    return Err(ProbeError::InvalidMeasurement { index });
                }
                if lat_len >= MAX_SAMPLES_PER_KIND {
                    return Err(ProbeError::TooManySamples { max: MAX_SAMPLES_PER_KIND });
                }
                let ps = access_latency_ps(m, 8);
                lat_raw[lat_len] = (working_set_bytes, ps);
                lat_len += 1;
            }
            ProbeKind::BandwidthSweep { working_set_bytes, stride_bytes } => {
                if working_set_bytes == 0 || stride_bytes == 0 || m.bytes_moved == 0 {
                    return Err(ProbeError::InvalidMeasurement { index });
                }
                if bw_len >= MAX_SAMPLES_PER_KIND {
                    return Err(ProbeError::TooManySamples { max: MAX_SAMPLES_PER_KIND });
                }
                let gb_s = measured_gb_s(m.bytes_moved, m.elapsed_ns);
                bw_raw[bw_len] = (working_set_bytes, gb_s);
                bw_len += 1;
            }
            ProbeKind::BankStrideSweep { stride_words, lanes } => {
                if stride_words == 0 || lanes == 0 {
                    return Err(ProbeError::InvalidMeasurement { index });
                }
                if bank_len >= MAX_SAMPLES_PER_KIND {
                    return Err(ProbeError::TooManySamples { max: MAX_SAMPLES_PER_KIND });
                }
                let ps = access_latency_ps(m, u64::from(meta.sram_word_bytes));
                bank_raw[bank_len] = (stride_words, ps);
                bank_len += 1;
            }
            ProbeKind::ComputeRoofline { flops_per_elem } => {
                if compute_len >= MAX_SAMPLES_PER_KIND {
                    return Err(ProbeError::TooManySamples { max: MAX_SAMPLES_PER_KIND });
                }
                if flops_per_elem == 0 || m.flops_done == 0 {
                    return Err(ProbeError::InvalidMeasurement { index });
                }
                compute_len += 1;
                let gflops = measured_gflops(m.flops_done, m.elapsed_ns);
                if gflops > scalar_peak_gflops {
                    scalar_peak_gflops = gflops;
                }
            }
            ProbeKind::LaunchOverhead => {
                if launch_len >= MAX_SAMPLES_PER_KIND {
                    return Err(ProbeError::TooManySamples { max: MAX_SAMPLES_PER_KIND });
                }
                launch_raw[launch_len] = m.elapsed_ns;
                launch_len += 1;
            }
        }
    }

    if lat_len == 0 {
        return Err(ProbeError::MissingLatencyMeasurements);
    }
    if bw_len == 0 {
        return Err(ProbeError::MissingBandwidthMeasurements);
    }

    // Sort and collapse duplicate working sets by minimum observed latency.
    let lat_slice = &mut lat_raw[..lat_len];
    lat_slice.sort_unstable_by_key(|&(ws, ps)| (ws, ps));
    let unique_lat_len = dedup_by_first_min(lat_slice);
    let lat_points = &lat_slice[..unique_lat_len];

    // Detect memory-hierarchy capacity cliffs from latency jumps.
    let (tiers, tier_count) = detect_latency_tiers(lat_points, latency_jump_ratio_pct)?;

    // Detect SRAM bank count from bank-stride latency peak.
    let bank_count = detect_bank_count(&mut bank_raw[..bank_len]);

    // Assign bandwidth measurements to detected tiers.
    let mut tier_bw = [0u32; MAX_MEM_LEVELS];
    for &(ws, gb_s) in &bw_raw[..bw_len] {
        let t = classify_tier_for_ws(ws, &tiers[..tier_count]);
        if gb_s > tier_bw[t] {
            tier_bw[t] = gb_s;
        }
    }
    // For any tier without a direct bandwidth sample inside its window, pick the closest
    // measured bandwidth sample in log working-set distance.
    for (bw_slot, tier) in tier_bw[..tier_count].iter_mut().zip(tiers[..tier_count].iter()) {
        if *bw_slot == 0 {
            let target_ws = tier.max_ws;
            let mut best_hi = u64::MAX;
            let mut best_lo = 1u64;
            let mut best_bw = 0u32;
            for &(ws, gb_s) in &bw_raw[..bw_len] {
                let hi = ws.max(target_ws);
                let lo = ws.min(target_ws);
                let lhs = u128::from(hi) * u128::from(best_lo);
                let rhs = u128::from(best_hi) * u128::from(lo);
                if lhs < rhs || (lhs == rhs && gb_s > best_bw) {
                    best_hi = hi;
                    best_lo = lo;
                    best_bw = gb_s;
                }
            }
            *bw_slot = best_bw;
        }
    }

    // Median launch overhead across LaunchOverhead samples.
    let launch_overhead_ns = if launch_len == 0 {
        0
    } else {
        let slice = &mut launch_raw[..launch_len];
        slice.sort_unstable();
        slice[launch_len / 2]
    };

    // If a matrix unit was declared with `peak_tflops == 0`, populate from measured compute.
    let matrix_unit = meta.matrix_unit.map(|mut mu| {
        if mu.peak_tflops == 0 && scalar_peak_gflops >= 1_000 {
            mu.peak_tflops = scalar_peak_gflops / 1_000;
        }
        mu
    });

    let mut profile = HardwareProfile {
        levels: [None; MAX_MEM_LEVELS],
        level_count: 0,
        warp_lanes: meta.warp_lanes,
        max_threads_per_group: meta.max_threads_per_group,
        max_regs_per_thread: meta.max_regs_per_thread,
        has_async_dma: meta.has_async_dma,
        has_warp_spec: meta.has_warp_spec,
        unified_memory: meta.unified_memory,
        launch_overhead_ns,
        matrix_unit,
        scalar_peak_gflops,
    };

    for (t, tier) in tiers[..tier_count].iter().enumerate() {
        let kind = tier_kind(t, tier_count, meta.has_explicit_sram, meta.unified_memory);
        let is_last = t + 1 == tier_count;
        let capacity_bytes = if is_last {
            meta.main_mem_bytes.unwrap_or(tier.max_ws)
        } else {
            tier.max_ws
        };
        let latency_ns = ps_to_ns_u32(tier.median_ps);
        let level_banks = if kind == MemKind::SharedSram || kind == MemKind::TensorMem {
            bank_count
        } else {
            1
        };
        let level = MemLevel {
            kind,
            capacity_bytes,
            bandwidth_gb_s: tier_bw[t],
            latency_ns,
            bank_count: level_banks,
            word_bytes: meta.sram_word_bytes,
            coalescing_bytes: meta.coalescing_bytes,
        };
        if profile.push_level(level).is_err() {
            return Err(ProbeError::TooManyMemoryLevels {
                detected: tier_count,
                max: MAX_MEM_LEVELS,
            });
        }
    }

    Ok(profile)
}

#[derive(Clone, Copy)]
struct DetectedTier {
    max_ws: u64,
    median_ps: u64,
}

fn detect_latency_tiers(
    points: &[(u64, u64)],
    jump_ratio_pct: u16,
) -> Result<([DetectedTier; MAX_MEM_LEVELS], usize), ProbeError> {
    let mut tiers = [DetectedTier { max_ws: 0, median_ps: 0 }; MAX_MEM_LEVELS];
    let mut tier_count: usize = 0;

    let mut cur_start: usize = 0;
    let mut cur_max_ws: u64 = points[0].0;

    for i in 1..points.len() {
        let (ws, ps) = points[i];
        let baseline_ps = median_ps(&points[cur_start..i]);
        let is_jump = u128::from(ps).saturating_mul(100)
            >= u128::from(baseline_ps).saturating_mul(u128::from(jump_ratio_pct));

        if is_jump {
            // Filter single-point partial-hit transition between adjacent 2x working sets:
            // if the current open tier has only 1 sample that sits strictly between the previous
            // tier's boundary and the next 2x working set (with another jump immediately after),
            // treat that single point as the transition ramp rather than a separate cache level.
            let is_partial_hit_ramp = tier_count > 0
                && (i - cur_start) == 1
                && points[cur_start].0 <= tiers[tier_count - 1].max_ws.saturating_mul(2)
                && ws <= points[cur_start].0.saturating_mul(2)
                && u128::from(points[cur_start].1).saturating_mul(3)
                    < u128::from(ps).saturating_mul(2);

            if is_partial_hit_ramp {
                cur_start = i;
                cur_max_ws = ws;
            } else {
                if tier_count >= MAX_MEM_LEVELS {
                    return Err(ProbeError::TooManyMemoryLevels {
                        detected: tier_count + 1,
                        max: MAX_MEM_LEVELS,
                    });
                }
                tiers[tier_count] = DetectedTier { max_ws: cur_max_ws, median_ps: baseline_ps };
                tier_count += 1;
                cur_start = i;
                cur_max_ws = ws;
            }
        } else {
            cur_max_ws = ws;
        }
    }

    if tier_count >= MAX_MEM_LEVELS {
        return Err(ProbeError::TooManyMemoryLevels {
            detected: tier_count + 1,
            max: MAX_MEM_LEVELS,
        });
    }
    tiers[tier_count] =
        DetectedTier { max_ws: cur_max_ws, median_ps: median_ps(&points[cur_start..]) };
    tier_count += 1;

    Ok((tiers, tier_count))
}

fn tier_kind(
    idx: usize,
    total: usize,
    has_explicit_sram: bool,
    unified_memory: bool,
) -> MemKind {
    let backing = if unified_memory { MemKind::UnifiedDram } else { MemKind::Hbm };
    let fast = if has_explicit_sram { MemKind::SharedSram } else { MemKind::L1Cache };

    if total <= 1 {
        return backing;
    }
    if idx == 0 {
        return fast;
    }
    if idx + 1 == total {
        return backing;
    }
    if total >= 4 && idx == 1 && has_explicit_sram {
        return MemKind::L1Cache;
    }
    MemKind::L2Cache
}

fn detect_bank_count(samples: &mut [(u16, u64)]) -> u16 {
    if samples.is_empty() {
        return 1;
    }
    samples.sort_unstable_by_key(|&(stride, ps)| (stride, ps));
    let unique_len = dedup_by_first_min_u16(samples);
    let pts = &samples[..unique_len];

    let mut min_ps = u64::MAX;
    let mut max_ps = 0u64;
    for &(_, ps) in pts {
        if ps < min_ps {
            min_ps = ps;
        }
        if ps > max_ps {
            max_ps = ps;
        }
    }

    // Flat latency across strides means no lockstep bank serialization (e.g. unbanked CPU cache).
    if u128::from(max_ps).saturating_mul(100) < u128::from(min_ps).saturating_mul(150) {
        return 1;
    }

    // The bank count is the smallest stride reaching >= 90% of peak conflict latency.
    let threshold = u128::from(max_ps).saturating_mul(90);
    for &(stride, ps) in pts {
        if u128::from(ps).saturating_mul(100) >= threshold {
            return stride;
        }
    }
    1
}

fn classify_tier_for_ws(ws: u64, tiers: &[DetectedTier]) -> usize {
    for (idx, tier) in tiers.iter().enumerate() {
        if idx + 1 == tiers.len() || ws <= tier.max_ws {
            return idx;
        }
    }
    tiers.len().saturating_sub(1)
}

fn access_latency_ps(m: &ProbeMeasurement, access_bytes: u64) -> u64 {
    if m.bytes_moved == 0 {
        return m.elapsed_ns.saturating_mul(1_000);
    }
    let num = u128::from(m.elapsed_ns)
        .saturating_mul(u128::from(access_bytes.max(1)))
        .saturating_mul(1_000);
    let ps = num / u128::from(m.bytes_moved);
    if ps == 0 {
        1
    } else if ps > u128::from(u64::MAX) {
        u64::MAX
    } else {
        ps as u64
    }
}

fn measured_gb_s(bytes_moved: u64, elapsed_ns: u64) -> u32 {
    if bytes_moved == 0 || elapsed_ns == 0 {
        return 0;
    }
    // bytes / ns == GB/s (10^9 B/s) directly; round to nearest integer, min 1.
    let num = u128::from(bytes_moved).saturating_add(u128::from(elapsed_ns) / 2);
    let gb_s = (num / u128::from(elapsed_ns)).max(1);
    if gb_s > u128::from(u32::MAX) { u32::MAX } else { gb_s as u32 }
}

fn measured_gflops(flops_done: u64, elapsed_ns: u64) -> u32 {
    if flops_done == 0 || elapsed_ns == 0 {
        return 0;
    }
    // FLOPs / ns == GFLOP/s directly; round to nearest integer, min 1.
    let num = u128::from(flops_done).saturating_add(u128::from(elapsed_ns) / 2);
    let gflops = (num / u128::from(elapsed_ns)).max(1);
    if gflops > u128::from(u32::MAX) { u32::MAX } else { gflops as u32 }
}

fn ps_to_ns_u32(ps: u64) -> u32 {
    let ns = (u128::from(ps).saturating_add(500) / 1_000).max(1);
    if ns > u128::from(u32::MAX) { u32::MAX } else { ns as u32 }
}

fn median_ps(slice: &[(u64, u64)]) -> u64 {
    let mut vals = [0u64; MAX_SAMPLES_PER_KIND];
    let n = slice.len().min(MAX_SAMPLES_PER_KIND);
    for (dst, &(_, ps)) in vals[..n].iter_mut().zip(slice[..n].iter()) {
        *dst = ps;
    }
    vals[..n].sort_unstable();
    if n == 0 {
        1
    } else if n & 1 == 1 {
        vals[n / 2]
    } else {
        vals[n / 2 - 1].midpoint(vals[n / 2])
    }
}

fn dedup_by_first_min(sorted: &mut [(u64, u64)]) -> usize {
    if sorted.is_empty() {
        return 0;
    }
    let mut write = 1usize;
    for read in 1..sorted.len() {
        if sorted[read].0 != sorted[write - 1].0 {
            sorted[write] = sorted[read];
            write += 1;
        }
    }
    write
}

fn dedup_by_first_min_u16(sorted: &mut [(u16, u64)]) -> usize {
    if sorted.is_empty() {
        return 0;
    }
    let mut write = 1usize;
    for read in 1..sorted.len() {
        if sorted[read].0 != sorted[write - 1].0 {
            sorted[write] = sorted[read];
            write += 1;
        }
    }
    write
}

/// Real live CPU microbenchmark runner (test-only, uses `std::time::Instant`) executing a
/// [`ProbeKind`] plan against real in-memory buffers allocated via explicit [`blaze_own::Alloc`].
#[cfg(test)]
pub fn run_live_cpu_probe(plan: &[ProbeKind]) -> blaze_own::cap::Vec<ProbeMeasurement>
using alloc: blaze_own::Alloc<'_> {
    use blaze_own::cap::Vec;
    use core::hint::black_box;
    use std::time::Instant;

    let mut max_ws: u64 = 16 * KIB;
    for &probe in plan {
        match probe {
            ProbeKind::LatencyLadder { working_set_bytes }
            | ProbeKind::BandwidthSweep { working_set_bytes, .. } => {
                if working_set_bytes > max_ws {
                    max_ws = working_set_bytes;
                }
            }
            ProbeKind::BankStrideSweep { .. }
            | ProbeKind::ComputeRoofline { .. }
            | ProbeKind::LaunchOverhead => {}
        }
    }

    // Allocate one reusable u64 buffer backing both pointer-chasing and bandwidth sweeps.
    let buf_words = ((max_ws / 8) as usize).max(2048);
    let mut buf = Vec::<u64>::with_capacity(buf_words);
    for i in 0..buf_words {
        buf.push(i as u64);
    }

    // Separate small scratch buffer for bank-stride simulation.
    let mut small_buf = Vec::<u32>::with_capacity(4096);
    for i in 0..4096u32 {
        small_buf.push(i);
    }

    let mut out = Vec::with_capacity(plan.len());

    for &kind in plan {
        match kind {
            ProbeKind::LatencyLadder { working_set_bytes } => {
                // 128-byte (16-word) stride defeats Apple Silicon spatial prefetching while
                // keeping cyclic-permutation setup fast even in unoptimized debug tests.
                const LINE_WORDS: usize = 16;
                let words = ((working_set_bytes / 8) as usize).min(buf.len());
                let nodes = (words / LINE_WORDS).max(2);

                // Sattolo random single-cycle permutation over `0..nodes`.
                let mut order = Vec::<usize>::with_capacity(nodes);
                for idx in 0..nodes {
                    order.push(idx);
                }
                let mut rng: u64 = 0x9E37_79B9_7F4A_7C15 ^ working_set_bytes;
                for i in (1..nodes).rev() {
                    rng ^= rng << 13;
                    rng ^= rng >> 7;
                    rng ^= rng << 17;
                    let j = (rng as usize) % i;
                    order.swap(i, j);
                }
                for i in 0..nodes {
                    let from = order[i] * LINE_WORDS;
                    let to = order[(i + 1) % nodes] * LINE_WORDS;
                    buf[from] = to as u64;
                }

                order.free();

                // Warm up once, then take the best of two 8x-unrolled pointer chases to filter
                // single-trial OS preemption jitter.
                let mut idx = 0usize;
                for _ in 0..nodes.min(1024) {
                    idx = buf[idx] as usize;
                }
                let iters: usize = 4096; // 4096 * 8 = 32_768 dependent pointer hops
                let mut best_ns = u64::MAX;
                for _ in 0..2 {
                    let start = Instant::now();
                    for _ in 0..iters {
                        idx = buf[idx] as usize;
                        idx = buf[idx] as usize;
                        idx = buf[idx] as usize;
                        idx = buf[idx] as usize;
                        idx = buf[idx] as usize;
                        idx = buf[idx] as usize;
                        idx = buf[idx] as usize;
                        idx = buf[idx] as usize;
                    }
                    let trial_ns = (start.elapsed().as_nanos() as u64).max(1);
                    if trial_ns < best_ns {
                        best_ns = trial_ns;
                    }
                }
                let elapsed_ns = best_ns;
                let _sink = black_box(idx);
                let hops = (iters as u64) * 8;
                out.push(ProbeMeasurement {
                    kind,
                    elapsed_ns,
                    bytes_moved: hops * 8,
                    flops_done: 0,
                });
            }
            ProbeKind::BandwidthSweep { working_set_bytes, stride_bytes } => {
                let words = ((working_set_bytes / 8) as usize).clamp(8, buf.len());
                let step = ((stride_bytes / 8) as usize).max(1);
                let touches_per_pass = words.div_ceil(step).max(1);
                let target_touches: usize = 262_144;
                let passes = target_touches.div_ceil(touches_per_pass).clamp(1, 1024);

                let mut acc: u64 = 0;
                let start = Instant::now();
                for _ in 0..passes {
                    let mut pos = 0usize;
                    while pos < words {
                        acc = acc.wrapping_add(buf[pos]);
                        pos += step;
                    }
                }
                let elapsed_ns = (start.elapsed().as_nanos() as u64).max(1);
                let _sink = black_box(acc);
                // Each touch reads one u64 regardless of the gap between loads.
                let bytes_moved = (passes as u64) * (touches_per_pass as u64) * 8;
                out.push(ProbeMeasurement { kind, elapsed_ns, bytes_moved, flops_done: 0 });
            }
            ProbeKind::BankStrideSweep { stride_words, lanes } => {
                let stride = usize::from(stride_words);
                let lane_count = usize::from(lanes);
                let mask = small_buf.len() - 1;
                let reps: usize = 512;
                let mut acc: u32 = 0;
                let start = Instant::now();
                for _ in 0..reps {
                    for lane in 0..lane_count {
                        let addr = (lane.wrapping_mul(stride)) & mask;
                        acc = acc.wrapping_add(small_buf[addr]);
                    }
                }
                let elapsed_ns = (start.elapsed().as_nanos() as u64).max(1);
                let _sink = black_box(acc);
                let bytes_moved = (reps as u64) * (lane_count as u64) * 4;
                out.push(ProbeMeasurement { kind, elapsed_ns, bytes_moved, flops_done: 0 });
            }
            ProbeKind::ComputeRoofline { flops_per_elem } => {
                let elems: usize = 1024;
                let fma_steps = (flops_per_elem / 2).max(1);
                let a = black_box(1.000_000_1_f64);
                let b = black_box(0.000_000_3_f64);
                let mut sum = 0.0_f64;
                let start = Instant::now();
                for e in 0..elems {
                    let mut x = (e as f64) * 0.001 + 1.0;
                    for _ in 0..fma_steps {
                        x = x * a + b;
                    }
                    sum += x;
                }
                let elapsed_ns = (start.elapsed().as_nanos() as u64).max(1);
                let _sink = black_box(sum);
                let flops_done = (elems as u64) * u64::from(fma_steps) * 2;
                out.push(ProbeMeasurement {
                    kind,
                    elapsed_ns,
                    bytes_moved: (elems as u64) * 8,
                    flops_done,
                });
            }
            ProbeKind::LaunchOverhead => {
                let calls: u64 = 256;
                let start = Instant::now();
                for i in 0..calls {
                    let _sink = black_box(i.wrapping_mul(3));
                }
                let total_ns = (start.elapsed().as_nanos() as u64).max(calls);
                out.push(ProbeMeasurement {
                    kind,
                    elapsed_ns: (total_ns / calls).max(1),
                    bytes_moved: 0,
                    flops_done: 0,
                });
            }
        }
    }

    small_buf.free();
    buf.free();
    out
}
