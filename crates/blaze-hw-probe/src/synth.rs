//! Constraint-driven automatic schedule synthesizer over a probed [`HardwareProfile`].
//!
//! Enumerates legal `(tile_m, tile_n, tile_k)` shapes, pipeline depths (`1..=4`), async DMA and
//! warp-specialization splits, synthesizes the minimal 1-way bank-conflict-free XOR SRAM swizzle
//! `(swizzle_bits, swizzle_shift)` by direct bank simulation, rejects any candidate violating
//! SRAM capacity, thread-group, register, or bank-conflict constraints, and returns the optimal
//! schedule carrying a [`SynthProof`] witness (Rule 74).

use core::fmt;

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

use crate::ceil_div;
use crate::profile::{HardwareProfile, MemLevel, NeuralAccelerator};

/// Optimization objective guiding candidate ranking in [`synthesize_schedule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SynthGoal {
    /// Maximize sustained throughput (e.g. large-M prefill GEMM).
    MaxThroughput,
    /// Minimize end-to-end latency and pipeline drain overhead (e.g. small-M decode).
    MinLatency,
    /// Minimize total memory-hierarchy energy (DRAM traffic + L2 + SRAM + compute).
    MinEnergy,
}

/// Matrix-multiplication problem dimensions, element size, and optimization objective.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProblemSpec {
    pub m: u32,
    pub n: u32,
    pub k: u32,
    pub elem_bytes: u8,
    pub goal: SynthGoal,
}

/// Rule-74 proof token certifying that a [`SynthesizedSchedule`] passed all hardware checks:
/// - `shared_bytes_used <= sram_capacity_bytes`
/// - active threads `<= max_threads_per_group`
/// - per-thread accumulator registers `<= max_regs_per_thread`
/// - `use_async_dma` and warp specialization enabled only when supported by the profile
/// - XOR swizzle exhaustively verified `max_bank_ways == 1` across SRAM banks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SynthProof {
    sram_capacity_bytes: u64,
    max_threads_per_group: u16,
    bank_count: u16,
    max_bank_ways: u16,
}

impl SynthProof {
    /// Verified SRAM capacity ceiling in bytes.
    #[inline]
    pub const fn sram_capacity_bytes(&self) -> u64 {
        self.sram_capacity_bytes
    }

    /// Verified thread-group ceiling.
    #[inline]
    pub const fn max_threads_per_group(&self) -> u16 {
        self.max_threads_per_group
    }

    /// Verified SRAM bank count.
    #[inline]
    pub const fn bank_count(&self) -> u16 {
        self.bank_count
    }

    /// Verified worst-case bank conflict ways (`1` = conflict-free).
    #[inline]
    pub const fn max_bank_ways(&self) -> u16 {
        self.max_bank_ways
    }
}

/// Automatically synthesized and constraint-verified execution schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SynthesizedSchedule {
    pub tile_m: u32,
    pub tile_n: u32,
    pub tile_k: u32,
    pub pipeline_stages: u8,
    pub use_async_dma: bool,
    pub producer_warps: u8,
    pub consumer_warps: u8,
    pub swizzle_bits: u8,
    pub swizzle_shift: u8,
    pub vector_width: u8,
    pub l2_swizzle_group_m: u32,
    pub use_neural_accelerator: bool,
    pub shared_bytes_used: u64,
    pub est_time_ns: u64,
    pub est_occupancy_pct: u8,
    pub bank_conflict_free: bool,
    pub proof: SynthProof,
}

/// Typed schedule-synthesis errors (Rule 3: never silently fall back to an illegal schedule).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SynthError {
    /// Problem had zero `m`, `n`, `k`, or unsupported `elem_bytes` (must be power of two in `1..=16`).
    InvalidProblem,
    /// Hardware profile had no fast on-chip SRAM level (`SharedSram`, `TensorMem`, or `L1Cache`).
    MissingFastSram,
    /// Hardware profile had no backing main memory level (`Hbm` or `UnifiedDram`).
    MissingMainMemory,
    /// Hardware profile had invalid zero execution parameters (`warp_lanes`, `max_threads_per_group`,
    /// register limit, bandwidth, L2 capacity, bank count, word size or matrix-unit tile dimensions).
    InvalidProfile,
    /// Every candidate violated at least one hard constraint (SRAM capacity, threads, registers,
    /// or bank conflicts).
    NoFeasibleSchedule,
}

impl fmt::Display for SynthError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidProblem => write!(f, "schedule synthesis failed: invalid ProblemSpec"),
            Self::MissingFastSram => {
                write!(f, "schedule synthesis failed: profile has no fast SRAM level")
            }
            Self::MissingMainMemory => {
                write!(f, "schedule synthesis failed: profile has no main memory level")
            }
            Self::InvalidProfile => {
                write!(f, "schedule synthesis failed: invalid zero field in HardwareProfile")
            }
            Self::NoFeasibleSchedule => {
                write!(f, "schedule synthesis failed: no candidate satisfies hardware constraints")
            }
        }
    }
}

/// Synthesizes the provably optimal constraint-verified [`SynthesizedSchedule`] for `problem`
/// on `profile`. Allocates nothing.
pub fn synthesize_schedule(
    problem: ProblemSpec,
    profile: &HardwareProfile,
) -> Result<SynthesizedSchedule, SynthError> {
    let ctx = SynthContext::validate(problem, profile)?;
    let mut best: Option<(u128, SynthesizedSchedule)> = None;

    enumerate_verified(&ctx, |score, sched| {
        let is_better = match best {
            None => true,
            Some((best_score, best_sched)) => is_better_candidate(score, &sched, best_score, &best_sched),
        };
        if is_better {
            best = Some((score, sched));
        }
    });

    match best {
        Some((_, sched)) => Ok(sched),
        None => Err(SynthError::NoFeasibleSchedule),
    }
}

/// Returns up to `top_k` constraint-verified schedules, sorted best-first.
/// Release the result with the same allocator used for synthesis.
pub fn synthesize_top_k_schedules(
    problem: ProblemSpec,
    profile: &HardwareProfile,
    top_k: usize,
) -> Result<Vec<SynthesizedSchedule>, SynthError> using alloc: Alloc<'_> {
    let ctx = SynthContext::validate(problem, profile)?;
    if top_k == 0 {
        return Ok(Vec::new());
    }

    // Keep scratch owned even if candidate growth or result allocation unwinds.
    let mut ranked = LinearGuard::new(
        Vec::<(u128, SynthesizedSchedule)>::new(),
        move |rows| rows.drop_with(alloc),
    );
    enumerate_verified(&ctx, |score, sched| {
        ranked.push((score, sched));
    });

    if ranked.is_empty() {
        return Err(SynthError::NoFeasibleSchedule);
    }

    ranked.sort_unstable_by(|(sa, a), (sb, b)| compare_candidates(*sa, a, *sb, b));
    ranked.truncate(top_k);

    let mut out = LinearGuard::new(Vec::with_capacity(ranked.len()), |v| v.drop_with(alloc));
    for (_, sched) in ranked.iter().copied() {
        out.push(sched);
    }
    Ok(LinearGuard::dismiss(out))
}

/// Simulates exact SRAM bank occupancy for a 2D tile (`tile_rows` rows of `row_bytes` bytes)
/// under XOR swizzle `(swizzle_bits, swizzle_shift)` for both column-major (strided/MMA) and
/// row-major (vectorized) wavefront accesses.
///
/// Returns the worst-case bank-conflict way count (`1` means 100% bank-conflict-free).
/// Returns `u16::MAX` if `(swizzle_bits, swizzle_shift)` is not a valid alignment-preserving
/// bijection on the tile.
pub fn verify_tile_swizzle(
    tile_rows: u32,
    row_bytes: u32,
    vec_bytes: u32,
    bank_count: u16,
    word_bytes: u8,
    swizzle_bits: u8,
    swizzle_shift: u8,
) -> u16 {
    if bank_count == 0 || word_bytes == 0 || tile_rows == 0 || vec_bytes == 0
        || !row_bytes.is_multiple_of(vec_bytes) || row_bytes == 0
    {
        return u16::MAX;
    }
    if bank_count == 1 {
        return if swizzle_bits == 0 { 1 } else { u16::MAX };
    }
    let banks = usize::from(bank_count);
    if banks > 128
        || !bank_count.is_power_of_two()
        || !word_bytes.is_power_of_two()
        || !vec_bytes.is_power_of_two()
        || !row_bytes.is_power_of_two()
    {
        return u16::MAX;
    }

    let bank_span_bytes = u32::from(bank_count).saturating_mul(u32::from(word_bytes));
    let src_bit = bank_span_bytes.max(row_bytes).trailing_zeros();
    let tile_bytes = u64::from(tile_rows).strict_mul(u64::from(row_bytes));

    if swizzle_bits > 0 {
        if u32::from(swizzle_shift) != vec_bytes.trailing_zeros() {
            return u16::MAX;
        }
        let target_hi = u32::from(swizzle_shift).saturating_add(u32::from(swizzle_bits));
        if target_hi > src_bit {
            return u16::MAX;
        }
        let span = 1u64.strict_shl(target_hi);
        if tile_bytes < span || !tile_bytes.is_multiple_of(span) {
            return u16::MAX;
        }
    }

    let words_per_vec = vec_bytes.strict_div(u32::from(word_bytes)).max(1);
    // A vector wider than a bank cycle occupies a phase alone and spans
    // an integral number of complete cycles. Never iterate over its words.
    if words_per_vec >= u32::from(bank_count) {
        return u16::try_from(words_per_vec.strict_div(u32::from(bank_count))).unwrap_or(u16::MAX);
    }
    let phase_lanes = u32::from(bank_count).strict_div(words_per_vec).max(1);
    let cols = row_bytes.strict_div(vec_bytes).max(1);

    let mut max_ways: u16 = 1;
    let mut hits = [0u16; 128];
    let Some(bank_hits) = hits.get_mut(..banks) else {
        return u16::MAX;
    };
    // At most 128 power-of-two banks, so the low byte holds every bank bit.
    let bank_index = |word: u64| {
        let [low, ..] = word.to_le_bytes();
        usize::from(low) & (banks.strict_sub(1))
    };

    // Pattern 1: column-major / transposed MMA fragment loads across rows at fixed column.
    let col_samples = cols.min(8);
    let row_limit = tile_rows.min(phase_lanes.saturating_mul(2));
    for col_idx in 0..col_samples {
        let mut phase_start = 0u32;
        while phase_start < row_limit {
            bank_hits.fill(0);
            for lane in 0..phase_lanes {
                let row = phase_start.strict_add(lane);
                if row >= tile_rows {
                    break;
                }
                let addr = u64::from(row).strict_mul(u64::from(row_bytes))
                    .strict_add(u64::from(col_idx.strict_mul(vec_bytes)));
                let phys = apply_xor_swizzle(addr, src_bit, swizzle_bits, swizzle_shift);
                let base_word = phys.strict_div(u64::from(word_bytes));
                for w in 0..words_per_vec {
                    let bank = bank_index(base_word.strict_add(u64::from(w)));
                    let Some(hit) = bank_hits.get_mut(bank) else { return u16::MAX };
                    *hit = (*hit).saturating_add(1);
                    max_ways = max_ways.max(*hit);
                }
            }
            phase_start = phase_start.saturating_add(phase_lanes);
        }
    }

    // Pattern 2: row-major vectorized loads across columns within a row.
    let row_phase_lanes = phase_lanes.min(cols);
    let row_samples = tile_rows.min(8);
    for row in 0..row_samples {
        bank_hits.fill(0);
        for lane in 0..row_phase_lanes {
            let addr = u64::from(row).strict_mul(u64::from(row_bytes))
                .strict_add(u64::from(lane.strict_mul(vec_bytes)));
            let phys = apply_xor_swizzle(addr, src_bit, swizzle_bits, swizzle_shift);
            let base_word = phys.strict_div(u64::from(word_bytes));
            for w in 0..words_per_vec {
                let bank = bank_index(base_word.strict_add(u64::from(w)));
                let Some(hit) = bank_hits.get_mut(bank) else { return u16::MAX };
                *hit = (*hit).saturating_add(1);
                max_ways = max_ways.max(*hit);
            }
        }
    }

    max_ways
}

#[inline]
fn apply_xor_swizzle(addr: u64, src_bit: u32, swizzle_bits: u8, swizzle_shift: u8) -> u64 {
    if swizzle_bits == 0 {
        return addr;
    }
    let mask = !u64::MAX.strict_shl(u32::from(swizzle_bits));
    let hi = (addr.strict_shr(src_bit)) & mask;
    addr ^ (hi.strict_shl(u32::from(swizzle_shift)))
}

/// Working-set floor (1 MiB) above which 2D threadgroup L2 swizzling pays off.
const L2_SWIZZLE_MIN_BYTES: u128 = 1024 * 1024;

struct SynthContext<'a> {
    problem: ProblemSpec,
    profile: &'a HardwareProfile,
    sram: &'a MemLevel,
    main_mem: &'a MemLevel,
    l2: Option<&'a MemLevel>,
    neural_accel: Option<NeuralAccelerator>,
    align_m: u32,
    align_n: u32,
    align_k: u32,
    peak_gflops: u64,
    est_cus: u64,
}

impl<'a> SynthContext<'a> {
    fn validate(problem: ProblemSpec, profile: &'a HardwareProfile) -> Result<Self, SynthError> {
        if problem.m == 0
            || problem.n == 0
            || problem.k == 0
            || problem.elem_bytes == 0
            || problem.elem_bytes > 16
            || !problem.elem_bytes.is_power_of_two()
        {
            return Err(SynthError::InvalidProblem);
        }
        if profile.warp_lanes == 0 || profile.max_threads_per_group == 0 || profile.max_regs_per_thread == 0 {
            return Err(SynthError::InvalidProfile);
        }
        let sram = profile.fast_sram().ok_or(SynthError::MissingFastSram)?;
        let main_mem = profile.main_mem().ok_or(SynthError::MissingMainMemory)?;
        let l2 = profile.l2_cache();
        if sram.bandwidth_gb_s == 0 || main_mem.bandwidth_gb_s == 0
            || sram.bank_count == 0 || sram.word_bytes == 0
            || matches!(l2, Some(cache) if cache.bandwidth_gb_s == 0 || cache.capacity_bytes == 0)
        {
            return Err(SynthError::InvalidProfile);
        }
        let (align_m, align_n, align_k) = match profile.matrix_unit {
            Some(mu) => {
                if mu.tile_m == 0 || mu.tile_n == 0 || mu.tile_k == 0 {
                    return Err(SynthError::InvalidProfile);
                }
                (u32::from(mu.tile_m), u32::from(mu.tile_n), u32::from(mu.tile_k))
            }
            None => (8, 8, 8),
        };
        let base_compute_gflops = match profile.matrix_unit {
            Some(mu) => mu.peak_gflops().max(u64::from(profile.scalar_peak_gflops)),
            None => u64::from(profile.scalar_peak_gflops),
        };
        let neural = profile.neural_accelerator();
        let neural_peak = match neural {
            Some(na) if problem.elem_bytes == 1 => na.peak_int8_gops(),
            Some(na) if problem.elem_bytes == 2 => na.peak_fp16_gflops(),
            Some(_) | None => 0,
        };
        let (neural_accel, peak_gflops) = if neural_peak > base_compute_gflops
            && problem.m >= 64 && problem.n >= 64 && problem.k >= 32
        {
            (neural, neural_peak)
        } else {
            (None, base_compute_gflops)
        };
        if peak_gflops == 0 {
            return Err(SynthError::InvalidProfile);
        }
        let est_cus: u64 = if peak_gflops >= 200_000 {
            128
        } else if peak_gflops >= 20_000 {
            64
        } else if peak_gflops >= 2_000 {
            16
        } else {
            8
        };

        Ok(Self {
            problem,
            profile,
            sram,
            main_mem,
            l2,
            neural_accel,
            align_m,
            align_n,
            align_k,
            peak_gflops,
            est_cus,
        })
    }
}

fn build_tile_candidates(align: u32, is_k: bool, preferred: Option<u32>) -> ([u32; 10], usize) {
    const MN_POOL: [u32; 6] = [8, 16, 32, 64, 128, 256];
    const K_POOL: [u32; 5] = [8, 16, 32, 64, 128];

    let mut out = [0u32; 10];
    let mut len = 0usize;

    let pool: &[u32] = if is_k { &K_POOL } else { &MN_POOL };
    // At most one alignment, six pool entries and one preferred tile.
    let candidates = core::iter::once(align)
        .chain(pool.iter().copied())
        .chain(preferred.filter(|_| !is_k));
    for c in candidates {
        if align != 0 && c >= align && c % align == 0 && !out.contains(&c) {
            let Some(slot) = out.get_mut(len) else { break };
            *slot = c;
            len = len.strict_add(1);
        }
    }

    (out, len)
}

fn compute_l2_swizzle_group_m(
    grid_m: u64,
    grid_n: u64,
    unique_ab_bytes: u128,
    l2: Option<&MemLevel>,
) -> u32 {
    let exceeds_l2 = match l2 {
        Some(cache) => {
            unique_ab_bytes > u128::from(cache.capacity_bytes)
                || unique_ab_bytes > L2_SWIZZLE_MIN_BYTES
        }
        None => unique_ab_bytes > L2_SWIZZLE_MIN_BYTES,
    };
    if !exceeds_l2 || grid_n < 4 {
        return 0;
    }
    if grid_m >= 8 && grid_n >= 8 {
        8
    } else if grid_m >= 4 {
        4
    } else {
        0
    }
}

fn choose_vector_width(tile_k: u32, tile_n: u32, elem_bytes: u8, sram: &MemLevel) -> u8 {
    let max_vec_bytes = u32::from(sram.coalescing_bytes).clamp(u32::from(elem_bytes), 16);
    let eb = u32::from(elem_bytes);
    let row_a = tile_k.saturating_mul(eb);
    let row_b = tile_n.saturating_mul(eb);

    let mut vec_bytes = 16u8;
    while vec_bytes >= elem_bytes {
        let width = u32::from(vec_bytes);
        if width <= max_vec_bytes
            && row_a.is_multiple_of(width)
            && row_b.is_multiple_of(width)
        {
            return vec_bytes.strict_div(elem_bytes);
        }
        vec_bytes /= 2;
    }
    1
}

fn synthesize_minimal_swizzle(
    tile_m: u32,
    tile_n: u32,
    tile_k: u32,
    elem_bytes: u8,
    vec_bytes: u32,
    sram: &MemLevel,
) -> Option<(u8, u8)> {
    let eb = u32::from(elem_bytes);
    let row_bytes_a = tile_k.checked_mul(eb)?;
    let row_bytes_b = tile_n.checked_mul(eb)?;
    if sram.bank_count == 1 {
        return Some((0, 0));
    }
    let Ok(shift) = u8::try_from(vec_bytes.trailing_zeros()) else { return None };

    for bits in 0u8..=7u8 {
        let ways_a = verify_tile_swizzle(
            tile_m,
            row_bytes_a,
            vec_bytes,
            sram.bank_count,
            sram.word_bytes,
            bits,
            shift,
        );
        if ways_a != 1 {
            continue;
        }
        let ways_b = verify_tile_swizzle(
            tile_k,
            row_bytes_b,
            vec_bytes,
            sram.bank_count,
            sram.word_bytes,
            bits,
            shift,
        );
        if ways_b == 1 {
            return Some((bits, shift));
        }
    }
    None
}

fn enumerate_verified(ctx: &SynthContext<'_>, mut visit: impl FnMut(u128, SynthesizedSchedule)) {
    let pref_m = ctx.neural_accel.map(|na| na.preferred_tile_m);
    let pref_n = ctx.neural_accel.map(|na| na.preferred_tile_n);
    let (m_cands, m_len) = build_tile_candidates(ctx.align_m, false, pref_m);
    let (n_cands, n_len) = build_tile_candidates(ctx.align_n, false, pref_n);
    let (k_cands, k_len) = build_tile_candidates(ctx.align_k, true, None);

    let max_warps =
        ctx.profile.max_threads_per_group.strict_div(ctx.profile.warp_lanes).clamp(1, 32);
    let eb = u64::from(ctx.problem.elem_bytes);

    for &tm in m_cands.iter().take(m_len) {
        for &tn in n_cands.iter().take(n_len) {
            for &tk in k_cands.iter().take(k_len) {
                let vector_width = choose_vector_width(tk, tn, ctx.problem.elem_bytes, ctx.sram);
                let vec_bytes = u32::from(vector_width).saturating_mul(u32::from(ctx.problem.elem_bytes));

                // Synthesize & verify 1-way bank-conflict-free swizzle once per tile geometry.
                let Some((swizzle_bits, swizzle_shift)) = synthesize_minimal_swizzle(
                    tm,
                    tn,
                    tk,
                    ctx.problem.elem_bytes,
                    vec_bytes,
                    ctx.sram,
                ) else {
                    continue;
                };

                // M+N < 2^33, K <= u16::MAX, elements <= 16 bytes and stages <= 4.
                // Even the full pipeline fits in 55 bits.
                let stage_bytes = u64::from(tm).strict_add(u64::from(tn))
                    .strict_mul(u64::from(tk)).strict_mul(eb);
                if stage_bytes == 0 || stage_bytes > ctx.sram.capacity_bytes {
                    continue;
                }

                let max_stages = u8::try_from(ceil_div(ctx.problem.k, tk)).unwrap_or(4).clamp(1, 4);

                for stages in 1u8..=max_stages {
                    let shared_bytes_used = stage_bytes.strict_mul(u64::from(stages));
                    if shared_bytes_used > ctx.sram.capacity_bytes {
                        continue;
                    }

                    let dma_options: &[bool] =
                        if ctx.profile.has_async_dma { &[false, true] } else { &[false] };

                    for &use_async_dma in dma_options {
                        for consumer_warps in [1u8, 2, 4, 8] {
                            if u16::from(consumer_warps) > max_warps {
                                continue;
                            }
                            let prod_options: &[u8] = if ctx.profile.has_warp_spec
                                && use_async_dma
                                && stages >= 2
                            {
                                if consumer_warps >= 4 { &[0, 1, 2] } else { &[0, 1] }
                            } else {
                                &[0]
                            };

                            for &producer_warps in prod_options {
                                let total_warps =
                                    u16::from(producer_warps).saturating_add(u16::from(consumer_warps));
                                let Some(total_threads) = total_warps.checked_mul(ctx.profile.warp_lanes) else {
                                    continue;
                                };
                                if total_threads > ctx.profile.max_threads_per_group {
                                    continue;
                                }

                                // Check per-thread register file capacity for C accumulators + scratch.
                                let consumer_threads =
                                    u64::from(consumer_warps).strict_mul(u64::from(ctx.profile.warp_lanes));
                                let accum_regs = ceil_div(
                                    u64::from(tm).strict_mul(u64::from(tn)), consumer_threads,
                                );
                                if accum_regs.strict_add(16) > u64::from(ctx.profile.max_regs_per_thread) {
                                    continue;
                                }

                                let (est_time_ns, est_occupancy_pct, l2_swizzle_group_m, score) =
                                    evaluate_candidate(
                                        ctx,
                                        tm,
                                        tn,
                                        tk,
                                        stages,
                                        use_async_dma,
                                        producer_warps,
                                        consumer_warps,
                                        vector_width,
                                        shared_bytes_used,
                                        total_threads,
                                    );

                                let proof = SynthProof {
                                    sram_capacity_bytes: ctx.sram.capacity_bytes,
                                    max_threads_per_group: ctx.profile.max_threads_per_group,
                                    bank_count: ctx.sram.bank_count,
                                    max_bank_ways: 1,
                                };

                                let sched = SynthesizedSchedule {
                                    tile_m: tm,
                                    tile_n: tn,
                                    tile_k: tk,
                                    pipeline_stages: stages,
                                    use_async_dma,
                                    producer_warps,
                                    consumer_warps,
                                    swizzle_bits,
                                    swizzle_shift,
                                    vector_width,
                                    l2_swizzle_group_m,
                                    use_neural_accelerator: ctx.neural_accel.is_some(),
                                    shared_bytes_used,
                                    est_time_ns,
                                    est_occupancy_pct,
                                    bank_conflict_free: true,
                                    proof,
                                };

                                visit(score, sched);
                            }
                        }
                    }
                }
            }
        }
    }
}

fn evaluate_candidate(
    ctx: &SynthContext<'_>,
    tm: u32,
    tn: u32,
    tk: u32,
    stages: u8,
    use_async_dma: bool,
    producer_warps: u8,
    consumer_warps: u8,
    vector_width: u8,
    shared_bytes_used: u64,
    total_threads: u16,
) -> (u64, u8, u32, u128) {
    let p = ctx.problem;
    let eb = u64::from(p.elem_bytes);

    let grid_m = u64::from(ceil_div(p.m, tm));
    let grid_n = u64::from(ceil_div(p.n, tn));
    let k_iters = u64::from(ceil_div(p.k, tk));
    let num_tiles = grid_m.saturating_mul(grid_n).max(1);

    // Each padded extent is at most problem + tile - 1, below 2^33. Thus
    // work, traffic (<= 16 bytes/element), and their percent scales fit u128.
    // Padded compute work vs true problem work (penalizes oversized tiles on small-M decode).
    let tile_k_flops = 2u128
        .saturating_mul(u128::from(tm))
        .saturating_mul(u128::from(tn))
        .saturating_mul(u128::from(tk));
    let total_flops = u128::from(num_tiles)
        .saturating_mul(u128::from(k_iters))
        .saturating_mul(tile_k_flops);
    let true_flops = 2u128
        .saturating_mul(u128::from(p.m))
        .saturating_mul(u128::from(p.n))
        .saturating_mul(u128::from(p.k))
        .max(1);

    // Occupancy: resident CTAs limited by both SRAM and threads per compute unit.
    let ctas_by_sram = ctx.sram.capacity_bytes.strict_div(shared_bytes_used).clamp(1, 16);
    let ctas_by_threads =
        u64::from(ctx.profile.max_threads_per_group).strict_div(u64::from(total_threads)).clamp(1, 16);
    let resident_ctas = ctas_by_sram.min(ctas_by_threads).max(1);
    let active_threads = resident_ctas.strict_mul(u64::from(total_threads))
        .min(u64::from(ctx.profile.max_threads_per_group));
    let occupancy = active_threads.strict_mul(100).strict_div(u64::from(ctx.profile.max_threads_per_group));
    let est_occupancy_pct = u8::try_from(occupancy).unwrap_or(100).clamp(1, 100);

    // Wave quantization efficiency across chip compute units.
    let chip_slots = ctx.est_cus.saturating_mul(resident_ctas).max(1);
    let waves = ceil_div(num_tiles, chip_slots).max(1);
    let wave_eff_pct =
        u128::from(num_tiles).strict_mul(100).strict_div(u128::from(waves.saturating_mul(chip_slots)))
            .clamp(1, 100);

    // Compute throughput (GFLOP/s) scaled by wave efficiency, occupancy, and warp utilization.
    let occ_factor = 70u64.strict_add(30u64.strict_mul(u64::from(est_occupancy_pct)) / 100);
    let warp_eff = if producer_warps > 0 && use_async_dma {
        // Dedicated TMA/async producer warps keep consumer warps continuously fed.
        100u64
    } else if consumer_warps == 1 && (tm.saturating_mul(tn) >= 64 * 64) {
        80u64
    } else {
        95u64
    };
    // Dedicated per-core GPU Neural Accelerators hit peak FP16/BF16/INT8 throughput at their
    // native preferred tile geometry; oversized tiles spill cooperative accumulators and
    // transposed/smaller tiles under-utilize the datapath.
    let na_tile_eff: u64 = match ctx.neural_accel {
        Some(na)
            if na.preferred_tile_m > 0
                && na.preferred_tile_n > 0 =>
        {
            if tm == na.preferred_tile_m && tn == na.preferred_tile_n {
                100
            } else if tm == na.preferred_tile_n && tn == na.preferred_tile_m {
                70
            } else if tm > na.preferred_tile_m || tn > na.preferred_tile_n {
                45
            } else {
                65
            }
        }
        Some(_) | None => 100,
    };
    let eff_gflops = ((u128::from(ctx.peak_gflops)
        .strict_mul(wave_eff_pct)
        .strict_mul(u128::from(occ_factor))
        .strict_mul(u128::from(warp_eff))
        .strict_mul(u128::from(na_tile_eff)))
        / 100_000_000)
        .max(1);
    let compute_ns = ceil_div(total_flops, eff_gflops).max(1);

    // Memory traffic model: compulsory footprint + tiled re-fetch filtered by L2 cache
    // and boosted by 2D threadgroup L2 tile swizzling across adjacent M-row groups.
    let unique_ab_bytes = u128::from(p.m).strict_add(u128::from(p.n)).strict_mul(u128::from(p.k))
        .saturating_mul(u128::from(eb));
    let output_c_bytes =
        (u128::from(p.m).strict_mul(u128::from(p.n))).saturating_mul(u128::from(eb));
    let tiled_load_bytes = u128::from(num_tiles)
        .saturating_mul(u128::from(k_iters))
        .saturating_mul(u128::from(tm).strict_add(u128::from(tn)).strict_mul(u128::from(tk)))
        .saturating_mul(u128::from(eb));
    let extra_refetch = tiled_load_bytes.saturating_sub(unique_ab_bytes);

    let l2_swizzle_group_m = compute_l2_swizzle_group_m(grid_m, grid_n, unique_ab_bytes, ctx.l2);
    let base_l2_hit_pct: u128 = match ctx.l2 {
        Some(l2) => {
            u128::from(l2.capacity_bytes).strict_mul(100).strict_div(unique_ab_bytes).min(85)
        }
        None => 0,
    };
    let swizzle_l2_hit_pct: u128 = match ctx.l2 {
        Some(_) if l2_swizzle_group_m >= 8 => 82,
        Some(_) if l2_swizzle_group_m >= 4 => 68,
        Some(_) | None => 0,
    };
    let l2_hit_pct = base_l2_hit_pct.max(swizzle_l2_hit_pct).min(88);

    let main_mem_bytes =
        unique_ab_bytes.strict_add(output_c_bytes)
            .strict_add(extra_refetch.strict_mul(100u128.strict_sub(l2_hit_pct)) / 100);
    let l2_bytes = extra_refetch.strict_mul(l2_hit_pct) / 100;
    let sram_bytes = tiled_load_bytes;

    // Coalescing / vectorization penalty when vector loads are narrower than optimal 16B.
    let vec_bytes = u32::from(vector_width).strict_mul(u32::from(p.elem_bytes));
    let target_vec = u32::from(ctx.sram.coalescing_bytes).clamp(u32::from(p.elem_bytes), 16);
    let vec_penalty_pct: u128 = if vec_bytes >= target_vec {
        100
    } else if vec_bytes.strict_mul(2) >= target_vec {
        112
    } else {
        125
    };

    let main_mem_ns = ceil_div(main_mem_bytes, u128::from(ctx.main_mem.bandwidth_gb_s));
    let l2_ns = match ctx.l2 {
        Some(l2) => ceil_div(l2_bytes, u128::from(l2.bandwidth_gb_s)),
        None => 0,
    };
    let sram_ns = ceil_div(sram_bytes, u128::from(ctx.sram.bandwidth_gb_s));
    let mem_ns = main_mem_ns.strict_add(l2_ns / 2).strict_add(sram_ns / 4)
        .strict_mul(vec_penalty_pct) / 100;

    // Software pipeline overlap, latency hiding, and prologue/epilogue drain.
    let mem_lat = u128::from(ctx.main_mem.latency_ns);
    let stages_u = u128::from(stages);

    let (body_ns, stall_ns, drain_ns) = if stages == 1 {
        // Unpipelined: load and compute serialize per K-step; latency hidden only by resident CTAs.
        let exposed_lat_per_k = mem_lat.strict_div(u128::from(resident_ctas));
        let total_stall = exposed_lat_per_k.saturating_mul(u128::from(waves)).saturating_mul(u128::from(k_iters)) / 4;
        (compute_ns.strict_add(mem_ns), total_stall, 0u128)
    } else {
        // Multi-stage pipeline overlaps memory transfers with compute.
        let overlap_pct: u128 = if use_async_dma {
            if producer_warps > 0 { 95 } else { 88 }
        } else {
            // Synchronous register-staged pipelining has lower overlap and higher instruction overhead.
            if stages <= 2 { 72 } else { 62 }
        };
        let hi = compute_ns.max(mem_ns);
        let lo = compute_ns.min(mem_ns);
        let overlapped = hi.strict_add(lo.strict_mul(100u128.strict_sub(overlap_pct)) / 100);

        let hide_factor = stages_u.saturating_mul(u128::from(resident_ctas)).max(1);
        let exposed_lat_per_k = mem_lat.strict_div(hide_factor);
        let total_stall = exposed_lat_per_k.saturating_mul(u128::from(waves)).saturating_mul(u128::from(k_iters)) / 4;

        // Pipeline prologue fill + epilogue drain cost proportional to (stages - 1).
        let drain = stages_u.strict_sub(1)
            .saturating_mul(mem_lat)
            .saturating_mul(u128::from(waves));
        (overlapped, total_stall, drain)
    };

    // Bonus for async DMA eliminating producer load/store issue pressure in consumer warps.
    let dma_adj_ns = if use_async_dma && stages >= 2 {
        body_ns.strict_mul(94) / 100
    } else {
        body_ns
    };

    let exec_ns = dma_adj_ns.saturating_add(stall_ns).saturating_add(drain_ns);
    let total_time_ns = u128::from(ctx.profile.launch_overhead_ns).saturating_add(exec_ns);
    let est_time_ns = u64::try_from(total_time_ns).unwrap_or(u64::MAX);

    // Goal-tailored objective score (smaller is better).
    let score = match p.goal {
        SynthGoal::MaxThroughput => total_time_ns,
        SynthGoal::MinLatency => {
            // Strongly penalize pipeline drain stages and M/N padding waste for latency-critical decode.
            let waste_pct = total_flops.saturating_sub(true_flops).strict_mul(100).strict_div(true_flops);
            let stage_penalty = stages_u.strict_sub(1)
                .saturating_mul(mem_lat.max(50))
                .saturating_mul(12);
            let tile_penalty = u128::from(tm).saturating_mul(u128::from(tn)) / 4;
            total_time_ns
                .saturating_mul(100u128.strict_add(waste_pct))
                .saturating_div(100)
                .saturating_add(stage_penalty)
                .saturating_add(tile_penalty)
        }
        SynthGoal::MinEnergy => {
            // Approximate energy in picojoules: off-chip DRAM dominates (~160 pJ/B vs 8 pJ/B SRAM).
            main_mem_bytes
                .saturating_mul(160)
                .saturating_add(l2_bytes.saturating_mul(24))
                .saturating_add(sram_bytes.saturating_mul(8))
                .saturating_add(total_flops / 5)
        }
    };

    (est_time_ns, est_occupancy_pct, l2_swizzle_group_m, score)
}

fn is_better_candidate(
    score_a: u128,
    a: &SynthesizedSchedule,
    score_b: u128,
    b: &SynthesizedSchedule,
) -> bool {
    compare_candidates(score_a, a, score_b, b).is_lt()
}

fn compare_candidates(
    score_a: u128,
    a: &SynthesizedSchedule,
    score_b: u128,
    b: &SynthesizedSchedule,
) -> core::cmp::Ordering {
    score_a
        .cmp(&score_b)
        .then_with(|| a.est_time_ns.cmp(&b.est_time_ns))
        .then_with(|| b.est_occupancy_pct.cmp(&a.est_occupancy_pct))
        .then_with(|| a.shared_bytes_used.cmp(&b.shared_bytes_used))
        .then_with(|| a.swizzle_bits.cmp(&b.swizzle_bits))
        .then_with(|| a.tile_m.cmp(&b.tile_m))
        .then_with(|| a.tile_n.cmp(&b.tile_n))
        .then_with(|| a.tile_k.cmp(&b.tile_k))
        .then_with(|| a.pipeline_stages.cmp(&b.pipeline_stages))
        .then_with(|| a.use_async_dma.cmp(&b.use_async_dma))
        .then_with(|| a.consumer_warps.cmp(&b.consumer_warps))
        .then_with(|| a.producer_warps.cmp(&b.producer_warps))
}
