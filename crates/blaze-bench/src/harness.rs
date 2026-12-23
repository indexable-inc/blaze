//! Paired randomized interleaved A/B microbenchmark harness (`InterleavedBench`, `PairSchedule`).
//!
//! Runs baseline `A` and candidate `B` microseconds apart in counterbalanced randomized `AB`/`BA`
//! pairs so shared thermal throttling, turbo boost transitions, cache contention, and cloud-VM
//! neighbor steal spikes cancel identically within every pair.
//!
//! Includes:
//! - Deterministic seeded counterbalanced `PairSchedule` (`blaze_rng::SplitMix64`, `|AB - BA| <= 1`).
//! - Adaptive warmup with rolling dispersion convergence check + `core::hint::black_box` barriers.
//! - Auto-batching that scales inner loop iterations so each sample exceeds `>= 50x` clock
//!   resolution, eliminating timer-quantization bias.
//! - Pluggable sans-IO [`ClockSource`] trait (native Linux/macOS/Windows via `blaze-sys`, or
//!   synthetic/noisy-VM clocks in deterministic tests).

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::hint::black_box;

use blaze_rng::SplitMix64;

use crate::clock::{ClockError, ClockSource};
use crate::math::{fabs, median_sorted, sort_f64, u64_to_f64};
use crate::silicon::{SiliconCost, SiliconError};
use crate::stats::{
    GatePolicy, MAX_PAIRS, PairOrder, PairedSample, PairedStats, StatsError, analyze_paired_scaled,
};

/// Number of `u64` words required to store one order bit per pair up to [`MAX_PAIRS`].
const SCHEDULE_WORDS: usize = MAX_PAIRS / 64;

/// Default deterministic seed for reproducible pair schedules and bootstrap intervals.
pub const DEFAULT_SEED: u64 = 0xB1A2_E000_2040_0001;

/// Configuration for [`InterleavedBench`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct BenchConfig {
    /// Deterministic RNG seed for `PairSchedule` and paired bootstrap resampling.
    pub seed: u64,
    /// Number of interleaved `A`/`B` pairs to measure (`1..=MAX_PAIRS`, default `128`).
    pub pairs: usize,
    /// Minimum warmup iterations run on each side before checking convergence (default `64`).
    pub min_warmup_iters: u64,
    /// Hard cap on adaptive warmup iterations per side (default `16_384`).
    pub max_warmup_iters: u64,
    /// Relative MAD-to-median threshold (%) at which adaptive warmup terminates early (default `5.0`).
    pub warmup_stability_pct: f64,
    /// Auto-batching floor: each sample's measured duration must exceed
    /// `min_resolution_multiple * clock.resolution_ns()` (default `50`).
    pub min_resolution_multiple: u64,
    /// Hard upper bound on auto-batched inner loop iterations per sample (default `1_000_000`).
    pub max_batch_iters: u64,
    /// Statistical and silicon-cost decision policy.
    pub policy: GatePolicy,
}

impl BenchConfig {
    /// Production default configuration (`128` pairs, `>= 50x` clock resolution auto-batching,
    /// adaptive warmup, strict `p <= 0.001` / 99% CI / non-worse silicon policy).
    pub const fn standard(seed: u64) -> Self {
        Self {
            seed,
            pairs: 128,
            min_warmup_iters: 64,
            max_warmup_iters: 16_384,
            warmup_stability_pct: 5.0,
            min_resolution_multiple: 50,
            max_batch_iters: 1_000_000,
            policy: GatePolicy::strict(),
        }
    }

    /// Validates configuration invariants before running any workload.
    pub fn validate(&self) -> Result<(), BenchError> {
        if self.pairs == 0 || self.pairs > MAX_PAIRS {
            return Err(BenchError::InvalidConfig { reason: "pairs must lie in [1, MAX_PAIRS]" });
        }
        if self.min_warmup_iters > self.max_warmup_iters {
            return Err(BenchError::InvalidConfig {
                reason: "min_warmup_iters must be <= max_warmup_iters",
            });
        }
        if !self.warmup_stability_pct.is_finite() || self.warmup_stability_pct <= 0.0 {
            return Err(BenchError::InvalidConfig {
                reason: "warmup_stability_pct must be finite and > 0",
            });
        }
        if self.min_resolution_multiple == 0 {
            return Err(BenchError::InvalidConfig {
                reason: "min_resolution_multiple must be >= 1",
            });
        }
        if self.max_batch_iters == 0 {
            return Err(BenchError::InvalidConfig { reason: "max_batch_iters must be >= 1" });
        }
        self.policy.validate().map_err(BenchError::Stats)
    }
}

/// Typed failure returned by [`InterleavedBench`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BenchError {
    /// Configuration or gate policy failed upfront validation.
    InvalidConfig { reason: &'static str },
    /// Underlying [`ClockSource`] returned an OS/target error.
    Clock(ClockError),
    /// Clock moved backwards or failed to advance at the required batch size.
    ClockFrozen { batch_iters: u64, clock_name: &'static str },
    /// Baseline and candidate silicon costs did not match the same microarchitecture.
    Silicon(SiliconError),
    /// Statistical analysis failed (e.g. zero duration or invalid sample count).
    Stats(StatsError),
}

/// Counterbalanced randomized `AB`/`BA` pair schedule backed by a compact inline bitset
/// (zero heap allocation, exact `|ab_count - ba_count| <= 1`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PairSchedule {
    len: usize,
    bits: [u64; SCHEDULE_WORDS],
}

impl PairSchedule {
    /// Builds a deterministic counterbalanced schedule of `pairs` interleaved trials from `seed`.
    ///
    /// Pairs are generated in randomized counterbalanced 2-pair blocks (one `Ab` and one `Ba` in
    /// random order per block, plus one random trailing bit when `pairs` is odd), ensuring
    /// local temporal balance AND unpredictable per-pair order throughout the run.
    pub fn new(pairs: usize, seed: u64) -> Self {
        let len = pairs.min(MAX_PAIRS);
        let mut bits = [0u64; SCHEDULE_WORDS];
        let mut rng = SplitMix64::new(seed ^ 0x9e37_79b9_7f4a_7c15);

        let paired = len & !1;
        for i in (0..paired).step_by(2) {
            let first_ba = (rng.next_u64() & 1) == 1;
            if first_ba {
                set_bit(&mut bits, i);
            } else {
                set_bit(&mut bits, i | 1);
            }
        }
        if paired < len && (rng.next_u64() & 1) == 1 {
            set_bit(&mut bits, paired);
        }

        Self { len, bits }
    }

    /// Number of pairs in this schedule.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if this schedule contains zero pairs.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the execution order (`Ab` or `Ba`) for 0-based `index`, or `None` if out of bounds.
    #[inline]
    pub const fn order_at(&self, index: usize) -> Option<PairOrder> {
        if index >= self.len {
            return None;
        }
        let Some((_, [word, ..])) = self.bits.split_at_checked(index / 64) else {
            return None;
        };
        let bit = index % 64;
        if ((*word >> bit) & 1) == 1 {
            Some(PairOrder::Ba)
        } else {
            Some(PairOrder::Ab)
        }
    }

    /// Counts `(ab_count, ba_count)` across the schedule.
    pub const fn balance_counts(&self) -> (usize, usize) {
        let mut ab = 0usize;
        let mut ba = 0usize;
        let mut i = 0usize;
        while i < self.len {
            match self.order_at(i) {
                Some(PairOrder::Ab) => ab = ab.strict_add(1),
                Some(PairOrder::Ba) => ba = ba.strict_add(1),
                None => {}
            }
            i += 1;
        }
        (ab, ba)
    }
}

#[inline]
fn set_bit(bits: &mut [u64; SCHEDULE_WORDS], index: usize) {
    let word = index / 64;
    let bit = index % 64;
    if let Some(slot) = bits.get_mut(word) {
        *slot |= 1u64 << bit;
    }
}

/// Complete output of one [`InterleavedBench::run`] execution.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct BenchRunResult {
    /// Auto-selected inner loop iteration count per timed sample.
    pub batch_iters: u64,
    /// Total adaptive warmup iterations executed per side before measurement.
    pub warmup_iters_done: u64,
    /// Name of the [`ClockSource`] that timed this run.
    pub clock_name: &'static str,
    /// Nominal resolution of the [`ClockSource`] in nanoseconds.
    pub clock_resolution_ns: u64,
    /// Full non-parametric paired statistics and final gate verdict.
    pub stats: PairedStats,
}

/// Stateful interleaved A/B microbenchmark runner (zero allocation, pluggable [`ClockSource`]).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct InterleavedBench {
    config: BenchConfig,
}

impl InterleavedBench {
    /// Constructs a validated benchmark runner from `config`.
    pub fn new(config: BenchConfig) -> Result<Self, BenchError> {
        config.validate()?;
        Ok(Self { config })
    }

    /// Accesses the validated [`BenchConfig`].
    #[inline]
    pub const fn config(&self) -> &BenchConfig {
        &self.config
    }

    /// Executes adaptive warmup, auto-batching, counterbalanced randomized `AB/BA` measurement,
    /// and paired statistical + deterministic silicon-cost analysis.
    ///
    /// Both `baseline` and `candidate` closures receive `&mut C` (or ignore it via a thin wrapper
    /// when timing real code) so deterministic synthetic clocks can advance virtual time inside
    /// pure `#![no_std]` tests without a single OS sleep.
    pub fn run_with_clock<C, A, B, OA, OB>(
        &self,
        clock: &mut C,
        mut baseline: A,
        mut candidate: B,
        baseline_silicon: Option<SiliconCost>,
        candidate_silicon: Option<SiliconCost>,
    ) -> Result<BenchRunResult, BenchError>
    where
        C: ClockSource,
        A: FnMut(&mut C) -> OA,
        B: FnMut(&mut C) -> OB,
    {
        let res_ns = clock.resolution_ns().max(1);
        let target_sample_ns = res_ns.checked_mul(self.config.min_resolution_multiple)
            .ok_or(BenchError::InvalidConfig {
                reason: "minimum sample duration exceeds u64 nanoseconds",
            })?;

        // Phase 1: Auto-batching calibration so every timed sample exceeds >= 50x timer resolution.
        let mut batch_iters = 1u64;
        loop {
            let dt_a = measure_batch(clock, &mut baseline, batch_iters)?;
            let dt_b = measure_batch(clock, &mut candidate, batch_iters)?;
            let min_dt = if dt_a < dt_b { dt_a } else { dt_b };
            if min_dt >= target_sample_ns {
                break;
            }
            if batch_iters >= self.config.max_batch_iters {
                if min_dt == 0 {
                    return Err(BenchError::ClockFrozen {
                        batch_iters,
                        clock_name: clock.name(),
                    });
                }
                // Quantized timings below the requested floor can hide real regressions.
                return Err(BenchError::InvalidConfig {
                    reason: "max_batch_iters reached below the configured timer resolution multiple",
                });
            }
            if min_dt == 0 {
                batch_iters = batch_iters.saturating_mul(4).min(self.config.max_batch_iters);
            } else {
                // Scale proportionally with 25% safety headroom, always at least doubling.
                // Here 0 < min_dt < target_sample_ns, so both operands are positive.
                let needed = u128::from(target_sample_ns).strict_mul(5)
                    .div_ceil(u128::from(min_dt).strict_mul(4));
                let factor = u64::try_from(needed).unwrap_or(u64::MAX).max(2);
                batch_iters = batch_iters.saturating_mul(factor).min(self.config.max_batch_iters);
            }
        }

        // Phase 2: Adaptive interleaved warmup until rolling window stabilizes or cap is reached.
        let warmup_iters_done = self.run_adaptive_warmup(
            clock,
            &mut baseline,
            &mut candidate,
            batch_iters,
        )?;

        // Phase 3: Counterbalanced randomized AB/BA paired measurement.
        let schedule = PairSchedule::new(self.config.pairs, self.config.seed);
        let mut samples = [PairedSample {
            baseline_ns: 1,
            candidate_ns: 1,
            order: PairOrder::Ab,
        }; MAX_PAIRS];

        let samples = samples.get_mut(..schedule.len()).ok_or(BenchError::InvalidConfig {
            reason: "schedule exceeds sample capacity",
        })?;
        for (i, sample) in samples.iter_mut().enumerate() {
            let order = schedule.order_at(i).ok_or(BenchError::InvalidConfig {
                reason: "missing pair order in schedule",
            })?;
            let (baseline_ns, candidate_ns) = match order {
                PairOrder::Ab => {
                    let a = measure_batch(clock, &mut baseline, batch_iters)?;
                    let b = measure_batch(clock, &mut candidate, batch_iters)?;
                    (a, b)
                }
                PairOrder::Ba => {
                    let b = measure_batch(clock, &mut candidate, batch_iters)?;
                    let a = measure_batch(clock, &mut baseline, batch_iters)?;
                    (a, b)
                }
            };
            // Never fabricate timings when a clock stalls to 0 ns (Rule 3: fail loud).
            if baseline_ns == 0 || candidate_ns == 0 {
                return Err(BenchError::ClockFrozen {
                    batch_iters,
                    clock_name: clock.name(),
                });
            }
            *sample = PairedSample {
                baseline_ns,
                candidate_ns,
                order,
            };
        }

        let silicon_delta = match (baseline_silicon, candidate_silicon) {
            (Some(base_s), Some(cand_s)) => {
                Some(SiliconCost::diff(&base_s, &cand_s).map_err(BenchError::Silicon)?)
            }
            (None, None) | (Some(_), None) | (None, Some(_)) => None,
        };

        let stats = analyze_paired_scaled(
            samples,
            batch_iters,
            self.config.seed,
            &self.config.policy,
            silicon_delta,
        )
        .map_err(BenchError::Stats)?;

        Ok(BenchRunResult {
            batch_iters,
            warmup_iters_done,
            clock_name: clock.name(),
            clock_resolution_ns: res_ns,
            stats,
        })
    }

    /// Standard convenience entry point for real closures that do not touch the clock directly.
    pub fn run<C, A, B, OA, OB>(
        &self,
        clock: &mut C,
        mut baseline: A,
        mut candidate: B,
        baseline_silicon: Option<SiliconCost>,
        candidate_silicon: Option<SiliconCost>,
    ) -> Result<BenchRunResult, BenchError>
    where
        C: ClockSource,
        A: FnMut() -> OA,
        B: FnMut() -> OB,
    {
        self.run_with_clock(
            clock,
            |_clk| baseline(),
            |_clk| candidate(),
            baseline_silicon,
            candidate_silicon,
        )
    }

    fn run_adaptive_warmup<C, A, B, OA, OB>(
        &self,
        clock: &mut C,
        baseline: &mut A,
        candidate: &mut B,
        batch_iters: u64,
    ) -> Result<u64, BenchError>
    where
        C: ClockSource,
        A: FnMut(&mut C) -> OA,
        B: FnMut(&mut C) -> OB,
    {
        if self.config.max_warmup_iters == 0 {
            return Ok(0);
        }
        const WINDOW: usize = 8;
        let mut window_ratios = [0.0f64; WINDOW];
        let mut window_fill = 0usize;
        let mut window_pos = 0usize;
        let mut done = 0u64;
        let step_iters = batch_iters.min(self.config.max_warmup_iters).max(1);

        while done < self.config.max_warmup_iters {
            let remaining = self.config.max_warmup_iters - done;
            let iters = step_iters.min(remaining);
            let dt_a = measure_batch(clock, baseline, iters)?;
            let dt_b = measure_batch(clock, candidate, iters)?;
            done = done.saturating_add(iters);

            if dt_a > 0 && dt_b > 0 {
                let slot = window_ratios.get_mut(window_pos).ok_or(BenchError::InvalidConfig {
                    reason: "warmup position exceeds window",
                })?;
                *slot = u64_to_f64(dt_b) / u64_to_f64(dt_a);
                window_pos = window_pos.strict_add(1) % WINDOW;
                if window_fill < WINDOW {
                    window_fill += 1;
                }
            }

            if done >= self.config.min_warmup_iters && window_fill == WINDOW {
                let mut sorted = window_ratios;
                sort_f64(&mut sorted);
                let med = median_sorted(&sorted);
                if med > 0.0 {
                    let mut devs = sorted.map(|value| fabs(value - med));
                    sort_f64(&mut devs);
                    let rel_mad_pct = (median_sorted(&devs) / med) * 100.0;
                    if rel_mad_pct <= self.config.warmup_stability_pct {
                        break;
                    }
                }
            }
        }
        Ok(done)
    }
}

/// Measures `batch_iters` consecutive invocations of `f` surrounded by `black_box` barriers.
#[inline]
fn measure_batch<C, F, O>(
    clock: &mut C,
    f: &mut F,
    batch_iters: u64,
) -> Result<u64, BenchError>
where
    C: ClockSource,
    F: FnMut(&mut C) -> O,
{
    let start = clock.now_ns().map_err(BenchError::Clock)?;
    let mut i = 0u64;
    while i < batch_iters {
        drop(black_box(f(clock)));
        i += 1;
    }
    let end = clock.now_ns().map_err(BenchError::Clock)?;
    end.checked_sub(start).ok_or_else(|| BenchError::ClockFrozen {
        batch_iters,
        clock_name: clock.name(),
    })
}
