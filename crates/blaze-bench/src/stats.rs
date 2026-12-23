//! Pure `#![no_std]` non-parametric paired statistics engine for interleaved A/B microbenchmarks.
//!
//! Computes:
//! - Paired log-ratios `d_i = ln(candidate_i / baseline_i)` (scale-invariant, cancels shared
//!   multiplicative thermal throttling, turbo boost, and hypervisor steal spikes).
//! - **Hodges-Lehmann median estimator** of Walsh averages `(d_i + d_j) / 2` for `i <= j` via
//!   exact `O(N log(1/eps))` bisection + two-pointer counting (zero `O(N^2)` buffers!).
//! - **Wilcoxon signed-rank test** with exact mid-rank tie handling, tie-corrected variance,
//!   continuity-corrected z-score, and two-sided p-value (`erfc(|z| / sqrt(2))`).
//! - **Deterministic seeded paired bootstrap confidence interval** (default 2,000 resamples, 99%
//!   CI) using `blaze_rng::SplitMix64`.
//! - **MAD** (median absolute deviation) and **IQR** (interquartile range) dispersion.
//! - Typed [`BenchVerdict`] evaluated against [`GatePolicy`] and optional [`SiliconDelta`].

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_rng::SplitMix64;

use crate::math::{
    exp, f64_to_i64_round, fabs, ln, median_sorted, midpoint, normal_two_sided_p,
    quantile_sorted, sort_f64, sqrt, u64_to_f64, usize_to_f64,
};
use crate::silicon::SiliconDelta;

/// Maximum paired samples supported in zero-allocation stack storage.
pub const MAX_PAIRS: usize = 2048;

/// Maximum bootstrap resamples supported in zero-allocation stack storage.
pub const MAX_BOOTSTRAP_RESAMPLES: usize = 4096;

/// Default paired bootstrap resamples for 99% CI estimation.
pub const DEFAULT_BOOTSTRAP_RESAMPLES: usize = 2000;

/// Execution order within a single interleaved A/B pair.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PairOrder {
    /// Baseline (`A`) executed immediately before Candidate (`B`).
    Ab,
    /// Candidate (`B`) executed immediately before Baseline (`A`).
    Ba,
}

/// One paired timing observation collected microseconds apart on the same CPU core.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PairedSample {
    /// Elapsed nanoseconds for `batch_iters` iterations of baseline `A`.
    pub baseline_ns: u64,
    /// Elapsed nanoseconds for `batch_iters` iterations of candidate `B`.
    pub candidate_ns: u64,
    /// Which side ran first in this pair.
    pub order: PairOrder,
}

/// Typed statistical analysis failure (zero panics, zero silent coercion).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StatsError {
    /// No samples were supplied.
    EmptySamples,
    /// Sample count exceeded [`MAX_PAIRS`].
    TooManySamples { count: usize, max: usize },
    /// A sample had a zero baseline or candidate duration (`ln(b / a)` undefined).
    ZeroDuration { index: usize, baseline_ns: u64, candidate_ns: u64 },
    /// Batch iteration divisor was zero.
    ZeroBatchIters,
    /// Gate policy contained invalid bounds or out-of-range parameters.
    InvalidPolicy { reason: &'static str },
}

/// Decision thresholds for turning paired statistics + silicon cost into a [`BenchVerdict`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct GatePolicy {
    /// Maximum two-sided Wilcoxon p-value to declare a statistically significant speedup or
    /// regression (default `0.001`).
    pub max_p_value: f64,
    /// Minimum speedup in basis points (`100` = `+1.00%`) required for [`BenchVerdict::Faster`].
    pub min_speedup_bps: i64,
    /// Maximum allowed slowdown in basis points (`100` = `-1.00%`) before [`BenchVerdict::Slower`].
    pub max_regression_bps: i64,
    /// Bootstrap confidence interval level in basis points (`9900` = 99% CI, `9500` = 95% CI).
    pub confidence_level_bps: u32,
    /// Number of deterministic seeded bootstrap resamples (default `2000`, max `4096`).
    pub bootstrap_resamples: usize,
    /// Minimum number of paired samples required before declaring `Faster` or `Equivalent`.
    pub min_pairs: usize,
    /// When `true` and [`SiliconDelta`] is provided, any static silicon cost / critical-path /
    /// code-byte regression beyond `max_code_bytes_regression` fails the gate as
    /// [`BenchVerdict::Slower`].
    pub require_non_worse_silicon_cost: bool,
    /// Maximum permitted machine-code byte growth when `require_non_worse_silicon_cost` is `true`
    /// (default `0`).
    pub max_code_bytes_regression: i64,
}

impl GatePolicy {
    /// Strict production gate policy for verified-optimizer auto-merge:
    /// `p <= 0.001`, 99% CI (2,000 bootstrap resamples), `>= +1.00%` speedup for `Faster`,
    /// `> -1.00%` slowdown for `Slower`, non-worse deterministic silicon cost & zero byte bloat.
    pub const fn strict() -> Self {
        Self {
            max_p_value: 0.001,
            min_speedup_bps: 100,
            max_regression_bps: 100,
            confidence_level_bps: 9900,
            bootstrap_resamples: DEFAULT_BOOTSTRAP_RESAMPLES,
            min_pairs: 32,
            require_non_worse_silicon_cost: true,
            max_code_bytes_regression: 0,
        }
    }

    /// Validates all policy thresholds before analysis.
    pub fn validate(&self) -> Result<(), StatsError> {
        if !self.max_p_value.is_finite() || self.max_p_value <= 0.0 || self.max_p_value >= 1.0 {
            return Err(StatsError::InvalidPolicy { reason: "max_p_value must lie in (0, 1)" });
        }
        if self.min_speedup_bps < 0 {
            return Err(StatsError::InvalidPolicy { reason: "min_speedup_bps must be >= 0" });
        }
        if self.max_regression_bps < 0 {
            return Err(StatsError::InvalidPolicy { reason: "max_regression_bps must be >= 0" });
        }
        if self.confidence_level_bps < 5000 || self.confidence_level_bps >= 10_000 {
            return Err(StatsError::InvalidPolicy {
                reason: "confidence_level_bps must lie in [5000, 9999]",
            });
        }
        if self.bootstrap_resamples < 64 || self.bootstrap_resamples > MAX_BOOTSTRAP_RESAMPLES {
            return Err(StatsError::InvalidPolicy {
                reason: "bootstrap_resamples must lie in [64, 4096]",
            });
        }
        if self.min_pairs == 0 || self.min_pairs > MAX_PAIRS {
            return Err(StatsError::InvalidPolicy { reason: "min_pairs must lie in [1, 2048]" });
        }
        Ok(())
    }
}

/// Final benchmark gate decision.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BenchVerdict {
    /// Statistically significant speedup meeting policy + silicon gates.
    Faster,
    /// Statistically indistinguishable from baseline within equivalence bounds + passes silicon.
    Equivalent,
    /// Statistically significant runtime regression or static silicon / code-size regression.
    Slower,
    /// Insufficient statistical power, excessive variance, or too few pairs to decide safely.
    Inconclusive,
}

impl BenchVerdict {
    /// Stable identifier for `blaze-tab` output.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            BenchVerdict::Faster => "Faster",
            BenchVerdict::Equivalent => "Equivalent",
            BenchVerdict::Slower => "Slower",
            BenchVerdict::Inconclusive => "Inconclusive",
        }
    }

    /// True if the candidate is safe to admit (`Faster` or `Equivalent`).
    #[inline]
    pub const fn is_non_regressing(self) -> bool {
        match self {
            BenchVerdict::Faster | BenchVerdict::Equivalent => true,
            BenchVerdict::Slower | BenchVerdict::Inconclusive => false,
        }
    }
}

/// Result of the two-sided Wilcoxon signed-rank test on paired log-ratios `d_i = ln(b_i / a_i)`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct WilcoxonResult {
    /// Sum of ranks for positive differences (`candidate > baseline`, i.e. slower).
    pub w_plus: f64,
    /// Sum of ranks for negative differences (`candidate < baseline`, i.e. faster).
    pub w_minus: f64,
    /// Count of non-zero paired differences included in ranking.
    pub non_zero_n: usize,
    /// Continuity- and tie-corrected normal approximation z-score (negative = faster).
    pub z_score: f64,
    /// Two-sided p-value in `[0.0, 1.0]`.
    pub two_sided_p: f64,
}

/// Paired bootstrap confidence interval on the paired log-ratio and corresponding speedup %.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct ConfidenceInterval {
    /// Lower bound on `ln(candidate / baseline)` (more negative = faster).
    pub lower_log_ratio: f64,
    /// Upper bound on `ln(candidate / baseline)`.
    pub upper_log_ratio: f64,
    /// Conservative (lower) speedup % = `(1 - exp(upper_log_ratio)) * 100`.
    pub lower_speedup_pct: f64,
    /// Optimistic (upper) speedup % = `(1 - exp(lower_log_ratio)) * 100`.
    pub upper_speedup_pct: f64,
    /// Confidence level in basis points (e.g. `9900` = 99%).
    pub confidence_level_bps: u32,
}

/// Complete non-parametric paired statistical summary for an interleaved A/B benchmark run.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PairedStats {
    pub pair_count: usize,
    pub ab_order_count: usize,
    pub ba_order_count: usize,
    pub baseline_median_ns: f64,
    pub candidate_median_ns: f64,
    pub baseline_mad_ns: f64,
    pub candidate_mad_ns: f64,
    pub baseline_iqr_ns: f64,
    pub candidate_iqr_ns: f64,
    pub median_log_ratio: f64,
    pub hodges_lehmann_log_ratio: f64,
    /// Speedup percentage from Hodges-Lehmann estimator: positive = candidate faster than baseline.
    pub speedup_pct: f64,
    /// Rounded speedup in basis points (`+500` = `+5.00%` faster, `-300` = `-3.00%` slower).
    pub speedup_bps: i64,
    pub log_ratio_mad: f64,
    pub log_ratio_iqr: f64,
    pub wilcoxon: WilcoxonResult,
    pub ci: ConfidenceInterval,
    pub silicon_delta: Option<SiliconDelta>,
    pub verdict: BenchVerdict,
}

/// Naive unpaired summary for comparing unpaired runs against paired `AB/BA` on the same trace.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct UnpairedStats {
    pub baseline_median_ns: f64,
    pub candidate_median_ns: f64,
    pub baseline_iqr_ns: f64,
    pub candidate_iqr_ns: f64,
    /// Unpaired median speedup percentage: `(1 - cand_med / base_med) * 100`.
    pub speedup_pct: f64,
    /// Welch t-statistic on unpaired log-timings (negative = candidate faster).
    /// A singleton on either side gives no variance estimate (t = 0, p = 1).
    /// Distinct constant groups with repeated samples saturate at ±f64::MAX.
    pub welch_t: f64,
    /// Two-sided normal-approximated p-value from Welch's t-statistic.
    pub two_sided_p: f64,
}

/// Converts a log-ratio `d = ln(candidate / baseline)` to speedup % `(1 - exp(d)) * 100`.
/// Saturates unrepresentable slowdowns. NaN remains undefined.
#[inline]
pub fn log_ratio_to_speedup_pct(log_ratio: f64) -> f64 {
    if log_ratio.is_nan() {
        return f64::NAN;
    }
    // Avoid cancellation when exp(d) rounds to unity.
    if fabs(log_ratio) < 1.0e-8 {
        return -100.0 * log_ratio * (1.0 + 0.5 * log_ratio);
    }
    let ratio = exp(log_ratio);
    if ratio >= f64::MAX / 100.0 {
        return -f64::MAX;
    }
    (1.0 - ratio) * 100.0
}

/// Converts a speedup threshold in basis points (`bps > 0` means faster) into the corresponding
/// negative log-ratio threshold `ln(1 - bps / 10_000)`.
#[inline]
fn speedup_bps_to_log_ratio(bps: i64) -> f64 {
    // Preserve the finite equivalence margin when Faster is disabled.
    if bps >= 10_000 {
        return ln(1.0 - 0.999_999);
    }
    ln(u64_to_f64(10_000i64.abs_diff(bps)) / 10_000.0)
}

/// Converts a slowdown threshold in basis points (`bps > 0` means slower) into the corresponding
/// positive log-ratio threshold `ln(1 + bps / 10_000)`.
#[inline]
fn regression_bps_to_log_ratio(bps: i64) -> f64 {
    // Compare against the same single division used for the measured ratio.
    // The validated nonnegative i64 plus 10_000 always fits in u64.
    ln(u64_to_f64(10_000u64.strict_add(bps.unsigned_abs())) / 10_000.0)
}

/// Computes MAD and IQR of an already-sorted slice using a caller-provided scratch buffer of equal
/// length.
fn mad_and_iqr_sorted(sorted: &[f64], scratch: &mut [f64]) -> (f64, f64) {
    let n = sorted.len();
    if n == 0 {
        return (0.0, 0.0);
    }
    let med = median_sorted(sorted);
    for (slot, &value) in scratch.iter_mut().zip(sorted) {
        *slot = fabs(value - med);
    }
    sort_f64(scratch);
    let mad = median_sorted(scratch);
    let q1 = quantile_sorted(sorted, 0.25);
    let q3 = quantile_sorted(sorted, 0.75);
    (mad, (q3 - q1).max(0.0))
}

/// Counts pairs `(i, j)` with `0 <= i <= j < sorted.len()` such that
/// their average is at most `target` in `O(N)` time using a monotone two-pointer walk.
fn count_walsh_le(sorted: &[f64], target: f64) -> Result<u128, core::num::TryFromIntError> {
    let mut count = 0u128;
    let mut remaining = sorted;
    while let Some((&left, tail)) = remaining.split_first() {
        remaining = tail;
        while let Some((&right, shorter)) = remaining.split_last() {
            if midpoint(left, right) <= target {
                break;
            }
            remaining = shorter;
        }
        if remaining.is_empty() && midpoint(left, left) > target {
            break;
        }
        count = count.strict_add(u128::try_from(remaining.len())?.strict_add(1));
    }
    Ok(count)
}

/// Finds the 1-indexed `rank`-th smallest Walsh average
/// via 64 iterations of bisection in `O(N)` memoryless steps.
fn select_walsh_average(sorted: &[f64], rank: u128) -> f64 {
    let (Some(&first), Some(&last)) = (sorted.first(), sorted.last()) else {
        return 0.0;
    };
    if first == last {
        return first;
    }
    // Bisect representable values. Arithmetic bisection can leave a nonzero
    // residual at an exact zero median, changing a strict gate decision.
    const SIGN: u64 = 1 << 63;
    let key = |x: f64| {
        let bits = x.to_bits();
        if bits & SIGN == 0 { bits ^ SIGN } else { !bits }
    };
    let value = |k: u64| f64::from_bits(if k & SIGN == 0 { !k } else { k ^ SIGN });
    let mut lo = key(first);
    let mut hi = key(last);
    while lo < hi {
        let mid = lo.midpoint(hi);
        match count_walsh_le(sorted, value(mid)) {
            Ok(count) if count >= rank => hi = mid,
            Ok(_) => lo = mid.strict_add(1),
            Err(_) => return f64::NAN,
        }
    }
    value(lo)
}

/// Exact Hodges-Lehmann location estimator (median of all `N*(N+1)/2` Walsh averages
/// `(d_i + d_j) / 2`, `i <= j`) over a sorted slice `sorted`.
/// Returns NaN if any Walsh average is undefined or a rank cannot be represented.
pub fn hodges_lehmann_sorted(sorted: &[f64]) -> f64 {
    let n = sorted.len();
    let (Some(&first), Some(&last)) = (sorted.first(), sorted.last()) else {
        return 0.0;
    };
    if n == 1 {
        return first;
    }
    // In total order NaNs sort at the ends. Opposite infinities also give
    // an unordered average, which invalidates the monotone rank predicate.
    if midpoint(first, last).is_nan() {
        return f64::NAN;
    }
    // Widen before multiplying. Even a 2^32-element slice overflows u64 here.
    let len = match u128::try_from(n) {
        Ok(len) => len,
        Err(_) => return f64::NAN,
    };
    let total_pairs = len.strict_mul(len.strict_add(1)) / 2;
    if total_pairs % 2 == 1 {
        select_walsh_average(sorted, (total_pairs / 2).strict_add(1))
    } else {
        let a = select_walsh_average(sorted, total_pairs / 2);
        let b = select_walsh_average(sorted, (total_pairs / 2).strict_add(1));
        midpoint(a, b)
    }
}

/// Computes the two-sided Wilcoxon signed-rank test on paired differences `diffs` (negative =
/// candidate faster, positive = candidate slower).
///
/// Uses exact mid-ranks for ties, tie-corrected variance `n(n+1)(2n+1)/24 - sum(t^3 - t)/48`,
/// and a `0.5` continuity correction on the normal z-score.
pub fn wilcoxon_signed_rank(diffs: &[f64]) -> WilcoxonResult {
    // Keep the sign with each magnitude so sorting needs no parallel index table.
    let mut storage = [0.0f64; MAX_PAIRS];
    let mut non_zero_n = 0usize;
    for (slot, &d) in storage.iter_mut().zip(
        diffs.iter().take(MAX_PAIRS).filter(|&&d| d.is_finite() && d != 0.0),
    ) {
        *slot = d;
        non_zero_n = non_zero_n.strict_add(1);
    }
    let Some(values) = storage.get_mut(..non_zero_n).filter(|v| !v.is_empty()) else {
        return WilcoxonResult {
            w_plus: 0.0,
            w_minus: 0.0,
            non_zero_n: 0,
            z_score: 0.0,
            two_sided_p: 1.0,
        };
    };
    values.sort_unstable_by(|a, b| fabs(*a).total_cmp(&fabs(*b)));

    let mut w_plus = 0.0f64;
    let mut w_minus = 0.0f64;
    let mut tie_correction = 0.0f64;
    // Twice the mid-rank is integral even for an even-sized tie group.
    let mut doubled_ranks = [0usize; 16];
    let mut idx = 0usize;
    let mut ranks = values.iter().peekable();
    while let Some(&d) = ranks.next() {
        let mut positives = usize::from(d > 0.0);
        let first_rank = idx.strict_add(1);
        let mut end = first_rank;
        while let Some(&tied) = ranks.next_if(|&&next| fabs(next) == fabs(d)) {
            positives = positives.strict_add(usize::from(tied > 0.0));
            end = end.strict_add(1);
        }
        let doubled = first_rank.strict_add(end);
        if let Some(group) = doubled_ranks.get_mut(idx..end) {
            group.fill(doubled);
        }
        let avg_rank = 0.5 * usize_to_f64(doubled);
        let tie_len = end.strict_sub(idx);
        if tie_len > 1 {
            let t = usize_to_f64(tie_len);
            tie_correction += (t * t * t - t) / 48.0;
        }
        w_plus += avg_rank * usize_to_f64(positives);
        w_minus += avg_rank * usize_to_f64(tie_len.strict_sub(positives));
        idx = end;
    }

    let nf = usize_to_f64(non_zero_n);
    let mean = nf * (nf + 1.0) / 4.0;
    let variance = (nf * (nf + 1.0) * (2.0 * nf + 1.0) / 24.0) - tie_correction;
    if variance <= 0.0 {
        return WilcoxonResult {
            w_plus,
            w_minus,
            non_zero_n,
            z_score: 0.0,
            two_sided_p: 1.0,
        };
    }
    let sd = sqrt(variance);
    let diff = w_plus - mean;
    // Signed continuity correction toward 0: negative z means candidate faster (w_plus < mean).
    let corrected = if diff > 0.5 {
        diff - 0.5
    } else if diff < -0.5 {
        diff + 0.5
    } else {
        0.0
    };
    let z_score = corrected / sd;
    let two_sided_p = if let Some(ranks) = doubled_ranks.get(..non_zero_n) {
        exact_wilcoxon_two_sided_p(ranks, 2.0 * w_plus.min(w_minus))
    } else {
        normal_two_sided_p(z_score)
    };
    WilcoxonResult { w_plus, w_minus, non_zero_n, z_score, two_sided_p }
}

/// Exact sign permutation distribution for up to 16 observations, including ties.
fn exact_wilcoxon_two_sided_p(doubled_ranks: &[usize], doubled_min: f64) -> f64 {
    const MAX_EXACT_SUM: usize = 16 * 17;
    let mut ways = [0u64; MAX_EXACT_SUM + 1];
    let [initial, ..] = &mut ways;
    *initial = 1;
    let mut total = 1u64;
    for &r in doubled_ranks {
        total = total.strict_mul(2);
        let previous = ways;
        for (sum, addend) in ways.iter_mut().skip(r).zip(previous.iter()) {
            *sum = sum.strict_add(*addend);
        }
    }
    let mut tail = 0u64;
    for (sum, &count) in ways.iter().enumerate() {
        if usize_to_f64(sum) > doubled_min {
            break;
        }
        tail = tail.strict_add(count);
    }
    (2.0 * u64_to_f64(tail) / u64_to_f64(total)).clamp(0.0, 1.0)
}

/// Deterministic seeded paired bootstrap percentile confidence interval over paired log-ratios.
///
/// Resamples `diffs` with replacement `resamples` times using `SplitMix64`, computing the exact
/// Hodges-Lehmann location estimator on each resample. On skewed data the ordinary sample
/// median can converge to a different value and conceal a regression.
fn paired_bootstrap_ci(
    diffs: &[f64],
    sample_buf: &mut [f64],
    seed: u64,
    resamples: usize,
    confidence_level_bps: u32,
) -> Result<ConfidenceInterval, StatsError> {
    let n = diffs.len();
    let count = resamples.clamp(64, MAX_BOOTSTRAP_RESAMPLES);
    let mut rng = SplitMix64::new(seed ^ 0x517c_c1b7_2722_0a95);
    let mut estimates = [0.0f64; MAX_BOOTSTRAP_RESAMPLES];

    let estimates = estimates.get_mut(..count).ok_or(StatsError::InvalidPolicy {
        reason: "bootstrap resamples exceed storage",
    })?;
    for estimate in estimates.iter_mut() {
        for slot in sample_buf.iter_mut() {
            *slot = *diffs.get(rng.index(n)).ok_or(StatsError::EmptySamples)?;
        }
        sort_f64(sample_buf);
        *estimate = hodges_lehmann_sorted(sample_buf);
    }

    sort_f64(estimates);
    let alpha = 1.0 - (f64::from(confidence_level_bps) / 10_000.0);
    let lo_q = (0.5 * alpha).clamp(0.0, 0.5);
    let hi_q = (1.0 - 0.5 * alpha).clamp(0.5, 1.0);
    let lower_log_ratio = quantile_sorted(estimates, lo_q);
    let upper_log_ratio = quantile_sorted(estimates, hi_q);

    Ok(ConfidenceInterval {
        lower_log_ratio,
        upper_log_ratio,
        lower_speedup_pct: log_ratio_to_speedup_pct(upper_log_ratio),
        upper_speedup_pct: log_ratio_to_speedup_pct(lower_log_ratio),
        confidence_level_bps,
    })
}

/// Evaluates the final [`BenchVerdict`] from paired stats, policy, and optional silicon delta.
fn classify_verdict(
    pair_count: usize,
    hl_log_ratio: f64,
    wilcoxon: &WilcoxonResult,
    ci: &ConfidenceInterval,
    policy: &GatePolicy,
    silicon_delta: Option<SiliconDelta>,
) -> BenchVerdict {
    if policy.require_non_worse_silicon_cost {
        if let Some(delta) = silicon_delta {
            if !delta.is_non_worse(policy.max_code_bytes_regression) {
                return BenchVerdict::Slower;
            }
        }
    }

    if pair_count < policy.min_pairs {
        return BenchVerdict::Inconclusive;
    }

    let min_speedup_lr = speedup_bps_to_log_ratio(policy.min_speedup_bps);
    let max_regression_lr = regression_bps_to_log_ratio(policy.max_regression_bps);

    // Statistically significant regression: candidate slower, p <= max_p_value, and CI strictly > 0.
    if wilcoxon.two_sided_p <= policy.max_p_value
        && ci.lower_log_ratio > 0.0
        && hl_log_ratio >= max_regression_lr
    {
        return BenchVerdict::Slower;
    }

    // Statistically significant speedup: candidate faster, p <= max_p_value, CI strictly < 0, and
    // point estimate beats min_speedup_bps.
    if policy.min_speedup_bps < 10_000
        && wilcoxon.two_sided_p <= policy.max_p_value
        && ci.upper_log_ratio < 0.0
        && hl_log_ratio <= min_speedup_lr
    {
        return BenchVerdict::Faster;
    }

    // Equivalence: BOTH the Hodges-Lehmann point estimate AND the entire confidence interval must
    // stay inside the equivalence margin so `Equivalent` can never coexist with an out-of-bounds
    // point estimate.
    let equiv_margin = max_regression_lr.max(fabs(min_speedup_lr)).max(0.015);
    if hl_log_ratio <= max_regression_lr
        && hl_log_ratio >= -equiv_margin
        && ci.upper_log_ratio <= max_regression_lr
        && ci.lower_log_ratio >= -equiv_margin
    {
        return BenchVerdict::Equivalent;
    }

    // Even if p > max_p_value, if the entire CI is strictly above regression threshold, fail closed.
    if ci.lower_log_ratio > max_regression_lr {
        return BenchVerdict::Slower;
    }

    BenchVerdict::Inconclusive
}

/// Analyzes paired samples where each sample records the total nanoseconds for `batch_iters`
/// iterations.
pub fn analyze_paired_scaled(
    samples: &[PairedSample],
    batch_iters: u64,
    seed: u64,
    policy: &GatePolicy,
    silicon_delta: Option<SiliconDelta>,
) -> Result<PairedStats, StatsError> {
    policy.validate()?;
    if batch_iters == 0 {
        return Err(StatsError::ZeroBatchIters);
    }
    let n = samples.len();
    if n == 0 {
        return Err(StatsError::EmptySamples);
    }
    let batch_f = u64_to_f64(batch_iters);
    let mut base_ns = [0.0f64; MAX_PAIRS];
    let mut cand_ns = [0.0f64; MAX_PAIRS];
    let mut diffs = [0.0f64; MAX_PAIRS];
    let mut scratch = [0.0f64; MAX_PAIRS];
    let too_many = StatsError::TooManySamples { count: n, max: MAX_PAIRS };
    let base_ns = base_ns.get_mut(..n).ok_or(too_many)?;
    let cand_ns = cand_ns.get_mut(..n).ok_or(too_many)?;
    let diffs = diffs.get_mut(..n).ok_or(too_many)?;
    let scratch = scratch.get_mut(..n).ok_or(too_many)?;
    let mut ab_order_count = 0usize;
    let mut ba_order_count = 0usize;

    let slots = base_ns.iter_mut().zip(cand_ns.iter_mut()).zip(diffs.iter_mut());
    for (i, (s, ((base, cand), diff))) in samples.iter().zip(slots).enumerate() {
        if s.baseline_ns == 0 || s.candidate_ns == 0 {
            return Err(StatsError::ZeroDuration {
                index: i,
                baseline_ns: s.baseline_ns,
                candidate_ns: s.candidate_ns,
            });
        }
        match s.order {
            PairOrder::Ab => ab_order_count = ab_order_count.strict_add(1),
            PairOrder::Ba => ba_order_count = ba_order_count.strict_add(1),
        }
        let a = u64_to_f64(s.baseline_ns);
        let b = u64_to_f64(s.candidate_ns);
        *base = a / batch_f;
        *cand = b / batch_f;
        // Form the integer delta before conversion. Neighboring u64 timings
        // can become the same double, incorrectly dropping a signed rank.
        let relative = u64_to_f64(s.candidate_ns.abs_diff(s.baseline_ns)) / a;
        *diff = if relative < 1.0e-8 {
            let x = if s.candidate_ns < s.baseline_ns { -relative } else { relative };
            x * (1.0 - 0.5 * x)
        } else {
            ln(b / a)
        };
    }

    // Sort baseline & candidate per-iteration distributions for medians/MAD/IQR.
    sort_f64(base_ns);
    sort_f64(cand_ns);
    let baseline_median_ns = median_sorted(base_ns);
    let candidate_median_ns = median_sorted(cand_ns);
    let (baseline_mad_ns, baseline_iqr_ns) = mad_and_iqr_sorted(base_ns, scratch);
    let (candidate_mad_ns, candidate_iqr_ns) = mad_and_iqr_sorted(cand_ns, scratch);

    // Wilcoxon & bootstrap run on paired log-ratios.
    let wilcoxon = wilcoxon_signed_rank(diffs);
    let ci = paired_bootstrap_ci(
        diffs,
        scratch,
        seed,
        policy.bootstrap_resamples,
        policy.confidence_level_bps,
    )?;

    // Sort diffs for median, Hodges-Lehmann, MAD, and IQR.
    sort_f64(diffs);
    let median_log_ratio = median_sorted(diffs);
    let hodges_lehmann_log_ratio = hodges_lehmann_sorted(diffs);
    let (log_ratio_mad, log_ratio_iqr) = mad_and_iqr_sorted(diffs, scratch);

    let speedup_pct = log_ratio_to_speedup_pct(hodges_lehmann_log_ratio);
    let speedup_bps = f64_to_i64_round(speedup_pct * 100.0);
    let verdict = classify_verdict(
        n,
        hodges_lehmann_log_ratio,
        &wilcoxon,
        &ci,
        policy,
        silicon_delta,
    );

    Ok(PairedStats {
        pair_count: n,
        ab_order_count,
        ba_order_count,
        baseline_median_ns,
        candidate_median_ns,
        baseline_mad_ns,
        candidate_mad_ns,
        baseline_iqr_ns,
        candidate_iqr_ns,
        median_log_ratio,
        hodges_lehmann_log_ratio,
        speedup_pct,
        speedup_bps,
        log_ratio_mad,
        log_ratio_iqr,
        wilcoxon,
        ci,
        silicon_delta,
        verdict,
    })
}

/// Convenience wrapper for `batch_iters == 1`.
pub fn analyze_paired(
    samples: &[PairedSample],
    seed: u64,
    policy: &GatePolicy,
    silicon_delta: Option<SiliconDelta>,
) -> Result<PairedStats, StatsError> {
    analyze_paired_scaled(samples, 1, seed, policy, silicon_delta)
}

/// Reuse the sorted timing buffer after quantiles. A shared reference keeps small
/// differences near zero, and sorted accumulation makes permutations identical.
fn centered_log_moments(values: &mut [f64], reference: f64, offset: f64) -> (f64, f64) {
    let mut mean = 0.0;
    for (i, value) in values.iter_mut().enumerate() {
        *value = if offset > 0.0 {
            let x = *value / offset;
            x * (1.0 - 0.5 * x)
        } else {
            ln(*value / reference)
        };
        mean += (*value - mean) / usize_to_f64(i.strict_add(1));
    }
    let mut sum_sq = 0.0;
    for &value in values.iter() {
        let deviation = value - mean;
        sum_sq += deviation * deviation;
    }
    // Restore the common log scale only after computing within-group variance.
    if offset > 0.0 && offset != reference {
        mean += ln(offset / reference);
    }
    (mean, sum_sq / usize_to_f64(values.len().strict_sub(1)))
}

/// Computes a naive unpaired comparison over separate baseline and candidate timing arrays.
///
/// Exposed primarily to demonstrate and test why naive unpaired benchmarking fails under thermal
/// throttling and shared-VM drift while paired `AB/BA` succeeds.
pub fn analyze_unpaired(
    baseline_ns: &[u64],
    candidate_ns: &[u64],
) -> Result<UnpairedStats, StatsError> {
    let na = baseline_ns.len();
    let nb = candidate_ns.len();
    let &first_a = baseline_ns.first().ok_or(StatsError::EmptySamples)?;
    let &first_b = candidate_ns.first().ok_or(StatsError::EmptySamples)?;
    let mut a_vals = [0.0f64; MAX_PAIRS];
    let mut b_vals = [0.0f64; MAX_PAIRS];
    let a_vals = a_vals.get_mut(..na).ok_or(StatsError::TooManySamples {
        count: na,
        max: MAX_PAIRS,
    })?;
    let b_vals = b_vals.get_mut(..nb).ok_or(StatsError::TooManySamples {
        count: nb,
        max: MAX_PAIRS,
    })?;
    // Timings clustered within 2^-27 of their minimum can lose all variance
    // when individually rounded. Keep exact offsets until computing log1p.
    let bounds = |values: &[u64], first: u64| {
        values.iter().fold((first, first), |(low, high), &v| (low.min(v), high.max(v)))
    };
    let (min_a, max_a) = bounds(baseline_ns, first_a);
    let (min_b, max_b) = bounds(candidate_ns, first_b);
    let low = min_a.min(min_b);
    // Prefer one origin for adjacent medians. Far-apart groups can still
    // have sub-ULP dispersion independently.
    let origin = |min: u64, max: u64| {
        if max.abs_diff(low) <= low >> 27 {
            low
        } else if max.abs_diff(min) <= min >> 27 {
            min
        } else {
            0
        }
    };
    let origin_a = origin(min_a, max_a);
    let origin_b = origin(min_b, max_b);
    let offset_a = u64_to_f64(origin_a);
    let offset_b = u64_to_f64(origin_b);
    for (index, (slot, &ns)) in a_vals.iter_mut().zip(baseline_ns).enumerate() {
        if ns == 0 {
            return Err(StatsError::ZeroDuration { index, baseline_ns: 0, candidate_ns: 1 });
        }
        *slot = u64_to_f64(ns.abs_diff(origin_a));
    }
    for (index, (slot, &ns)) in b_vals.iter_mut().zip(candidate_ns).enumerate() {
        if ns == 0 {
            return Err(StatsError::ZeroDuration { index, baseline_ns: 1, candidate_ns: 0 });
        }
        *slot = u64_to_f64(ns.abs_diff(origin_b));
    }

    sort_f64(a_vals);
    sort_f64(b_vals);
    let a_mid = median_sorted(a_vals);
    let b_mid = median_sorted(b_vals);
    let baseline_median_ns = offset_a + a_mid;
    let candidate_median_ns = offset_b + b_mid;
    let baseline_iqr_ns =
        (quantile_sorted(a_vals, 0.75) - quantile_sorted(a_vals, 0.25)).max(0.0);
    let candidate_iqr_ns =
        (quantile_sorted(b_vals, 0.75) - quantile_sorted(b_vals, 0.25)).max(0.0);
    let (welch_t, two_sided_p) = if na < 2 || nb < 2 {
        (0.0, 1.0)
    } else if min_a == max_a && min_b == max_b {
        // Adjacent u64 timings can round to the same f64.
        match first_b.cmp(&first_a) {
            core::cmp::Ordering::Greater => (f64::MAX, 0.0),
            core::cmp::Ordering::Less => (-f64::MAX, 0.0),
            core::cmp::Ordering::Equal => (0.0, 1.0),
        }
    } else {
        let reference = u64_to_f64(low);
        let (mean_a, var_a) = centered_log_moments(a_vals, reference, offset_a);
        let (mean_b, var_b) = centered_log_moments(b_vals, reference, offset_b);
        let se = sqrt(var_a / usize_to_f64(na) + var_b / usize_to_f64(nb));
        if mean_a == mean_b {
            (0.0, 1.0)
        } else if se > 0.0 {
            let t = (mean_b - mean_a) / se;
            (t, normal_two_sided_p(t))
        } else if mean_b > mean_a {
            (f64::MAX, 0.0)
        } else {
            (-f64::MAX, 0.0)
        }
    };
    let delta = if origin_a == origin_b {
        a_mid - b_mid
    } else {
        baseline_median_ns - candidate_median_ns
    };
    let speedup_pct = delta / baseline_median_ns * 100.0;

    Ok(UnpairedStats {
        baseline_median_ns,
        candidate_median_ns,
        baseline_iqr_ns,
        candidate_iqr_ns,
        speedup_pct,
        welch_t,
        two_sided_p,
    })
}
