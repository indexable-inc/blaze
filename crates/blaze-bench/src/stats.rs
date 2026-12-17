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
    exp, f64_to_i64_round, fabs, i64_to_f64, ln, median_sorted, midpoint, normal_two_sided_p,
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
#[inline]
pub fn log_ratio_to_speedup_pct(log_ratio: f64) -> f64 {
    (1.0 - exp(log_ratio)) * 100.0
}

/// Converts a speedup threshold in basis points (`bps > 0` means faster) into the corresponding
/// negative log-ratio threshold `ln(1 - bps / 10_000)`.
#[inline]
fn speedup_bps_to_log_ratio(bps: i64) -> f64 {
    // Preserve the finite equivalence margin when Faster is disabled.
    if bps >= 10_000 {
        return ln(1.0 - 0.999_999);
    }
    ln(i64_to_f64(10_000 - bps) / 10_000.0)
}

/// Converts a slowdown threshold in basis points (`bps > 0` means slower) into the corresponding
/// positive log-ratio threshold `ln(1 + bps / 10_000)`.
#[inline]
fn regression_bps_to_log_ratio(bps: i64) -> f64 {
    // Compare against the same single division used for the measured ratio.
    // The validated nonnegative i64 plus 10_000 always fits in u64.
    ln(u64_to_f64(10_000 + bps.unsigned_abs()) / 10_000.0)
}

/// Computes MAD and IQR of an already-sorted slice using a caller-provided scratch buffer of equal
/// length.
fn mad_and_iqr_sorted(sorted: &[f64], scratch: &mut [f64]) -> (f64, f64) {
    let n = sorted.len();
    if n == 0 {
        return (0.0, 0.0);
    }
    let med = median_sorted(sorted);
    let mut i = 0usize;
    while i < n {
        scratch[i] = fabs(sorted[i] - med);
        i += 1;
    }
    sort_f64(&mut scratch[..n]);
    let mad = median_sorted(&scratch[..n]);
    let q1 = quantile_sorted(sorted, 0.25);
    let q3 = quantile_sorted(sorted, 0.75);
    (mad, (q3 - q1).max(0.0))
}

/// Counts pairs `(i, j)` with `0 <= i <= j < sorted.len()` such that
/// their average is at most `target` in `O(N)` time using a monotone two-pointer walk.
fn count_walsh_le(sorted: &[f64], target: f64) -> Result<u128, core::num::TryFromIntError> {
    let n = sorted.len();
    if n == 0 {
        return Ok(0);
    }
    let mut count = 0u128;
    let mut j = n - 1;
    let mut i = 0usize;
    while i <= j {
        while j > i && midpoint(sorted[i], sorted[j]) > target {
            j -= 1;
        }
        if midpoint(sorted[i], sorted[j]) <= target {
            let span = (j - i) + 1;
            count += u128::try_from(span)?;
        } else {
            break;
        }
        i += 1;
    }
    Ok(count)
}

/// Finds the 1-indexed `rank`-th smallest Walsh average `0.5 * (sorted[i] + sorted[j])` (`i <= j`)
/// via 64 iterations of bisection in `O(N)` memoryless steps.
fn select_walsh_average(sorted: &[f64], rank: u128) -> f64 {
    let n = sorted.len();
    if n == 0 {
        return 0.0;
    }
    if sorted[0] == sorted[n - 1] {
        return sorted[0];
    }
    // Bisect representable values. Arithmetic bisection can leave a nonzero
    // residual at an exact zero median, changing a strict gate decision.
    const SIGN: u64 = 1 << 63;
    let key = |x: f64| {
        let bits = x.to_bits();
        if bits & SIGN == 0 { bits ^ SIGN } else { !bits }
    };
    let value = |k: u64| f64::from_bits(if k & SIGN == 0 { !k } else { k ^ SIGN });
    let mut lo = key(sorted[0]);
    let mut hi = key(sorted[n - 1]);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match count_walsh_le(sorted, value(mid)) {
            Ok(count) if count >= rank => hi = mid,
            Ok(_) => lo = mid + 1,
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
    if n == 0 {
        return 0.0;
    }
    if n == 1 {
        return sorted[0];
    }
    // In total order NaNs sort at the ends. Opposite infinities also give
    // an unordered average, which invalidates the monotone rank predicate.
    if midpoint(sorted[0], sorted[n - 1]).is_nan() {
        return f64::NAN;
    }
    // Widen before multiplying. Even a 2^32-element slice overflows u64 here.
    let len = match u128::try_from(n) {
        Ok(len) => len,
        Err(_) => return f64::NAN,
    };
    let total_pairs = len * (len + 1) / 2;
    if total_pairs % 2 == 1 {
        select_walsh_average(sorted, total_pairs / 2 + 1)
    } else {
        let a = select_walsh_average(sorted, total_pairs / 2);
        let b = select_walsh_average(sorted, total_pairs / 2 + 1);
        midpoint(a, b)
    }
}

/// Computes the two-sided Wilcoxon signed-rank test on paired differences `diffs` (negative =
/// candidate faster, positive = candidate slower).
///
/// Uses exact mid-ranks for ties, tie-corrected variance `n(n+1)(2n+1)/24 - sum(t^3 - t)/48`,
/// and a `0.5` continuity correction on the normal z-score.
pub fn wilcoxon_signed_rank(diffs: &[f64]) -> WilcoxonResult {
    let mut abs_vals = [0.0f64; MAX_PAIRS];
    let mut signs = [0i8; MAX_PAIRS];
    let mut order = [0u16; MAX_PAIRS];
    let mut non_zero_n = 0usize;

    let limit = diffs.len().min(MAX_PAIRS);
    let mut i = 0usize;
    while i < limit {
        let d = diffs[i];
        let ad = fabs(d);
        if ad > 0.0 && d.is_finite() {
            abs_vals[non_zero_n] = ad;
            signs[non_zero_n] = if d > 0.0 { 1 } else { -1 };
            order[non_zero_n] = match u16::try_from(non_zero_n) {
                Ok(v) => v,
                Err(_) => break,
            };
            non_zero_n += 1;
        }
        i += 1;
    }

    if non_zero_n == 0 {
        return WilcoxonResult {
            w_plus: 0.0,
            w_minus: 0.0,
            non_zero_n: 0,
            z_score: 0.0,
            two_sided_p: 1.0,
        };
    }

    // Iterative heapsort on `order[..non_zero_n]` keyed by `abs_vals[idx]`.
    sort_indices_by_f64(&mut order[..non_zero_n], &abs_vals);

    let mut w_plus = 0.0f64;
    let mut w_minus = 0.0f64;
    let mut tie_correction = 0.0f64;

    let mut idx = 0usize;
    while idx < non_zero_n {
        let val = abs_vals[usize::from(order[idx])];
        let mut end = idx + 1;
        while end < non_zero_n && abs_vals[usize::from(order[end])] == val {
            end += 1;
        }
        // Ranks are 1-based: (idx + 1) ..= end; average rank is 0.5 * ((idx + 1) + end).
        let avg_rank = 0.5 * usize_to_f64(idx + 1 + end);
        let tie_len = end - idx;
        if tie_len > 1 {
            let t = usize_to_f64(tie_len);
            tie_correction += (t * t * t - t) / 48.0;
        }
        let mut k = idx;
        while k < end {
            if signs[usize::from(order[k])] > 0 {
                w_plus += avg_rank;
            } else {
                w_minus += avg_rank;
            }
            k += 1;
        }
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
    // Use exact signed-rank permutation distribution for small untied samples (`n <= 16`) so
    // small-sample p-values are exact (e.g. n=4 all-positive => p = 0.125, never anti-conservative).
    let two_sided_p = if non_zero_n <= 16 && tie_correction == 0.0 {
        let w_min_f = if w_plus < w_minus { w_plus } else { w_minus };
        let w_min = match usize::try_from(f64_to_i64_round(w_min_f)) {
            Ok(v) => v,
            Err(_) => 0,
        };
        exact_wilcoxon_two_sided_p(non_zero_n, w_min)
    } else {
        normal_two_sided_p(z_score)
    };
    WilcoxonResult { w_plus, w_minus, non_zero_n, z_score, two_sided_p }
}

/// Exact two-sided Wilcoxon signed-rank p-value for untied `n <= 16` via subset-sum DP.
fn exact_wilcoxon_two_sided_p(n: usize, w_min: usize) -> f64 {
    const MAX_EXACT_SUM: usize = 16 * 17 / 2; // 136
    let max_sum = (n * (n + 1) / 2).min(MAX_EXACT_SUM);
    let mut ways = [0u64; MAX_EXACT_SUM + 1];
    ways[0] = 1;
    let mut r = 1usize;
    while r <= n {
        let mut s = max_sum;
        while s >= r {
            ways[s] = ways[s].saturating_add(ways[s - r]);
            s -= 1;
        }
        r += 1;
    }
    let limit = w_min.min(max_sum);
    let mut tail = 0u64;
    let mut s = 0usize;
    while s <= limit {
        tail = tail.saturating_add(ways[s]);
        s += 1;
    }
    let total = 1u64 << n;
    (2.0 * u64_to_f64(tail) / u64_to_f64(total)).clamp(0.0, 1.0)
}

/// Iterative in-place heapsort over index slice `order` ordered by `keys[idx]`.
fn sort_indices_by_f64(order: &mut [u16], keys: &[f64]) {
    let len = order.len();
    if len <= 1 {
        return;
    }
    let mut start = len / 2;
    while start > 0 {
        start -= 1;
        sift_down_indices(order, keys, start, len);
    }
    let mut end = len;
    while end > 1 {
        end -= 1;
        order.swap(0, end);
        sift_down_indices(order, keys, 0, end);
    }
}

#[inline]
fn sift_down_indices(order: &mut [u16], keys: &[f64], mut root: usize, end: usize) {
    loop {
        let left = root * 2 + 1;
        if left >= end {
            break;
        }
        let mut largest = root;
        if keys[usize::from(order[largest])].total_cmp(&keys[usize::from(order[left])])
            == core::cmp::Ordering::Less
        {
            largest = left;
        }
        let right = left + 1;
        if right < end
            && keys[usize::from(order[largest])].total_cmp(&keys[usize::from(order[right])])
                == core::cmp::Ordering::Less
        {
            largest = right;
        }
        if largest == root {
            break;
        }
        order.swap(root, largest);
        root = largest;
    }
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
) -> ConfidenceInterval {
    let n = diffs.len();
    let count = resamples.clamp(64, MAX_BOOTSTRAP_RESAMPLES);
    let mut rng = SplitMix64::new(seed ^ 0x517c_c1b7_2722_0a95);
    let mut estimates = [0.0f64; MAX_BOOTSTRAP_RESAMPLES];

    let mut r = 0usize;
    while r < count {
        let mut i = 0usize;
        while i < n {
            let pick = rng.index(n);
            sample_buf[i] = diffs[pick];
            i += 1;
        }
        sort_f64(&mut sample_buf[..n]);
        estimates[r] = hodges_lehmann_sorted(&sample_buf[..n]);
        r += 1;
    }

    sort_f64(&mut estimates[..count]);
    let alpha = 1.0 - (f64::from(confidence_level_bps) / 10_000.0);
    let lo_q = (0.5 * alpha).clamp(0.0, 0.5);
    let hi_q = (1.0 - 0.5 * alpha).clamp(0.5, 1.0);
    let lower_log_ratio = quantile_sorted(&estimates[..count], lo_q);
    let upper_log_ratio = quantile_sorted(&estimates[..count], hi_q);

    ConfidenceInterval {
        lower_log_ratio,
        upper_log_ratio,
        lower_speedup_pct: log_ratio_to_speedup_pct(upper_log_ratio),
        upper_speedup_pct: log_ratio_to_speedup_pct(lower_log_ratio),
        confidence_level_bps,
    }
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
    if n > MAX_PAIRS {
        return Err(StatsError::TooManySamples { count: n, max: MAX_PAIRS });
    }

    let batch_f = u64_to_f64(batch_iters);
    let mut base_ns = [0.0f64; MAX_PAIRS];
    let mut cand_ns = [0.0f64; MAX_PAIRS];
    let mut diffs = [0.0f64; MAX_PAIRS];
    let mut scratch = [0.0f64; MAX_PAIRS];
    let mut ab_order_count = 0usize;
    let mut ba_order_count = 0usize;

    let mut i = 0usize;
    while i < n {
        let s = samples[i];
        if s.baseline_ns == 0 || s.candidate_ns == 0 {
            return Err(StatsError::ZeroDuration {
                index: i,
                baseline_ns: s.baseline_ns,
                candidate_ns: s.candidate_ns,
            });
        }
        match s.order {
            PairOrder::Ab => ab_order_count += 1,
            PairOrder::Ba => ba_order_count += 1,
        }
        let a = u64_to_f64(s.baseline_ns);
        let b = u64_to_f64(s.candidate_ns);
        base_ns[i] = a / batch_f;
        cand_ns[i] = b / batch_f;
        diffs[i] = ln(b / a);
        i += 1;
    }

    // Sort baseline & candidate per-iteration distributions for medians/MAD/IQR.
    sort_f64(&mut base_ns[..n]);
    sort_f64(&mut cand_ns[..n]);
    let baseline_median_ns = median_sorted(&base_ns[..n]);
    let candidate_median_ns = median_sorted(&cand_ns[..n]);
    let (baseline_mad_ns, baseline_iqr_ns) = mad_and_iqr_sorted(&base_ns[..n], &mut scratch[..n]);
    let (candidate_mad_ns, candidate_iqr_ns) =
        mad_and_iqr_sorted(&cand_ns[..n], &mut scratch[..n]);

    // Wilcoxon & bootstrap run on paired log-ratios.
    let wilcoxon = wilcoxon_signed_rank(&diffs[..n]);
    let ci = paired_bootstrap_ci(
        &diffs[..n],
        &mut scratch[..n],
        seed,
        policy.bootstrap_resamples,
        policy.confidence_level_bps,
    );

    // Sort diffs for median, Hodges-Lehmann, MAD, and IQR.
    sort_f64(&mut diffs[..n]);
    let median_log_ratio = median_sorted(&diffs[..n]);
    let hodges_lehmann_log_ratio = hodges_lehmann_sorted(&diffs[..n]);
    let (log_ratio_mad, log_ratio_iqr) = mad_and_iqr_sorted(&diffs[..n], &mut scratch[..n]);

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
fn centered_log_moments(values: &mut [f64], reference: f64) -> (f64, f64) {
    let mut mean = 0.0;
    for (i, value) in values.iter_mut().enumerate() {
        *value = ln(*value / reference);
        mean += (*value - mean) / usize_to_f64(i + 1);
    }
    let mut sum_sq = 0.0;
    for &value in values.iter() {
        let deviation = value - mean;
        sum_sq += deviation * deviation;
    }
    (mean, sum_sq / usize_to_f64(values.len() - 1))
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
    if na == 0 || nb == 0 {
        return Err(StatsError::EmptySamples);
    }
    if na > MAX_PAIRS {
        return Err(StatsError::TooManySamples { count: na, max: MAX_PAIRS });
    }
    if nb > MAX_PAIRS {
        return Err(StatsError::TooManySamples { count: nb, max: MAX_PAIRS });
    }

    let mut a_vals = [0.0f64; MAX_PAIRS];
    let mut b_vals = [0.0f64; MAX_PAIRS];
    let mut i = 0usize;
    while i < na {
        if baseline_ns[i] == 0 {
            return Err(StatsError::ZeroDuration {
                index: i,
                baseline_ns: 0,
                candidate_ns: 1,
            });
        }
        a_vals[i] = u64_to_f64(baseline_ns[i]);
        i += 1;
    }

    let mut j = 0usize;
    while j < nb {
        if candidate_ns[j] == 0 {
            return Err(StatsError::ZeroDuration {
                index: j,
                baseline_ns: 1,
                candidate_ns: 0,
            });
        }
        b_vals[j] = u64_to_f64(candidate_ns[j]);
        j += 1;
    }

    sort_f64(&mut a_vals[..na]);
    sort_f64(&mut b_vals[..nb]);
    let baseline_median_ns = median_sorted(&a_vals[..na]);
    let candidate_median_ns = median_sorted(&b_vals[..nb]);
    let baseline_iqr_ns =
        (quantile_sorted(&a_vals[..na], 0.75) - quantile_sorted(&a_vals[..na], 0.25)).max(0.0);
    let candidate_iqr_ns =
        (quantile_sorted(&b_vals[..nb], 0.75) - quantile_sorted(&b_vals[..nb], 0.25)).max(0.0);
    let (welch_t, two_sided_p) = if na < 2 || nb < 2 {
        (0.0, 1.0)
    } else if baseline_ns.iter().all(|&x| x == baseline_ns[0])
        && candidate_ns.iter().all(|&x| x == candidate_ns[0])
    {
        // Adjacent u64 timings can round to the same f64.
        match candidate_ns[0].cmp(&baseline_ns[0]) {
            core::cmp::Ordering::Greater => (f64::MAX, 0.0),
            core::cmp::Ordering::Less => (-f64::MAX, 0.0),
            core::cmp::Ordering::Equal => (0.0, 1.0),
        }
    } else {
        let reference = a_vals[0].min(b_vals[0]);
        let (mean_a, var_a) = centered_log_moments(&mut a_vals[..na], reference);
        let (mean_b, var_b) = centered_log_moments(&mut b_vals[..nb], reference);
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
    let speedup_pct = if baseline_median_ns > 0.0 {
        (1.0 - candidate_median_ns / baseline_median_ns) * 100.0
    } else {
        0.0
    };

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
