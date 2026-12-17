//! Pure `#![blaze::sans_io]` statistical & empirical algorithmic-complexity engine for `perfladder`.
//!
//! No I/O, ambient RNG or panics:
//! - [`fit_scaling`]: Theil-Sen robust median log-log slope with tie-adjusted Sen 95% CI,
//!   MAD outlier masking, AICc/BIC model selection across `O(1)`..`O(N^3)` + power-law `O(N^α)`,
//!   `N = 100_000` wall-time extrapolation, and `SUPER-LINEAR TRAP` detection.
//! - [`fit_amdahl`]: Log-space nonlinear least-squares Amdahl fitter (`T(p) = T(1)*(s + (1-s)/p)`)
//!   with grid + golden-section refinement, Amdahl ceiling `1/s`, effective parallelism, and
//!   `>50% SERIAL BOTTLENECK` alerting.
//! - [`compare_ab`]: Thermal-safe interleaved paired A/B engine with `p50/p95/p99/min/MAD`,
//!   bimodality/outlier flags, paired Hodges-Lehmann speedup ratio, deterministic seeded BCa
//!   bootstrap 95% CI (2,000 resamples), exact/normal Mann-Whitney U and paired Wilcoxon
//!   signed-rank p-values, Rouder JZS paired Bayes Factor `BF10`, and sequential stopping.
#![blaze::sans_io]

use std::f64::consts::{FRAC_1_SQRT_2, PI};

use super::MAX_QUADRATIC_SAMPLES;
use blaze_own::Int;
use blaze_script::json::{self, Value};

const Z_975: f64 = 1.959_963_984_540_054;
const BOOTSTRAP_RESAMPLES: usize = 2_000;
const EXTRAPOLATION_N: f64 = 100_000.0;
pub(super) const SUPERLINEAR_ALPHA_THRESHOLD: f64 = 1.35;
const JZS_CAUCHY_SCALE: f64 = FRAC_1_SQRT_2;
const BF10_STRONG_H1: f64 = 10.0;
const BF10_STRONG_H0: f64 = 0.1;

/// Both halves and the power-of-two scaling are exact. Only the addition rounds.
pub(super) fn u64_to_f64(value: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    let lo = u32::from_le_bytes([a, b, c, d]);
    let hi = u32::from_le_bytes([e, f, g, h]);
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

fn u128_to_f64(value: u128) -> f64 {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = value.to_le_bytes();
    let lo = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
    let hi = u64::from_le_bytes([i, j, k, l, m, n, o, p]);
    u64_to_f64(hi) * 18_446_744_073_709_551_616.0 + u64_to_f64(lo)
}

pub(super) fn count_f64(count: usize) -> f64 {
    u64_to_f64(count.widen_to::<u64>())
}

/// Sanitizes non-finite floats so JSON serialization (`blaze-json`) and tabular reports never fail.
pub(super) fn finite_or(x: f64, fallback: f64) -> f64 {
    if x.is_finite() { x } else { fallback }
}

/// Deterministic SplitMix64 PRNG (zero ambient randomness).
#[derive(Clone, Copy, Debug)]
pub(super) struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub(super) const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub(super) fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(super) fn next_usize(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        // The remainder is below a usize bound even on 32-bit hosts.
        (self.next_u64() % bound.widen_to::<u64>()).truncate_to::<usize>()
    }

    /// Uniform in `(0.0, 1.0)` for deterministic synthetic noise in `selftest`.
    pub(super) fn next_unit_f64(&mut self) -> f64 {
        let bits = (self.next_u64() >> 11) | 1;
        u64_to_f64(bits) / u64_to_f64(1_u64 << 53)
    }
}

/// Balanced randomized interleaved schedule (`true` = AB, `false` = BA) in counterbalanced
/// 2-pair blocks so linear thermal drift cancels exactly across every pair of blocks.
pub(super) fn interleaved_schedule(max_pairs: usize, seed: u64) -> Vec<bool> {
    let mut rng = SplitMix64::new(seed);
    let mut out = Vec::with_capacity(max_pairs.min(MAX_QUADRATIC_SAMPLES));
    let mut idx = 0;
    while idx < max_pairs {
        let first_ab = (rng.next_u64() & 1) == 0;
        out.push(first_ab);
        idx += 1;
        if idx < max_pairs {
            out.push(!first_ab);
            idx += 1;
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Distribution summaries & helpers
// ---------------------------------------------------------------------------

/// Return twice the median in nanoseconds and the nearest-rank p99 observation.
/// Widen before addition to preserve half nanoseconds across the full u64 range.
pub(super) fn exact_percentiles_ns<T: Copy>(
    samples: &mut [T],
    ns: impl Fn(T) -> u64,
) -> Option<(u128, T)> {
    samples.sort_by_key(|&sample| ns(sample));
    let lower = samples.len().checked_sub(1)? / 2;
    let upper = samples.len() / 2;
    let twice_median = u128::from(ns(*samples.get(lower)?)) + u128::from(ns(*samples.get(upper)?));
    Some((twice_median, nearest_rank_p99(samples)?))
}

pub(super) fn nearest_rank_p99<T: Copy>(sorted: &[T]) -> Option<T> {
    // Nearest rank ceil(0.99 * n) is floor(n / 100) positions below the maximum.
    sorted.iter().nth_back(sorted.len() / 100).copied()
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct SampleSummary {
    pub(super) n: usize,
    pub(super) min: f64,
    pub(super) p50: f64,
    pub(super) p95: f64,
    pub(super) p99: f64,
    pub(super) mad: f64,
    pub(super) outlier_fraction: f64,
    pub(super) p95_over_p50: f64,
    pub(super) bimodal_or_noisy: bool,
}

impl SampleSummary {
    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("n", json::of(&self.n)),
            ("min", json::of(&finite_or(self.min, 0.0))),
            ("p50", json::of(&finite_or(self.p50, 0.0))),
            ("p95", json::of(&finite_or(self.p95, 0.0))),
            ("p99", json::of(&finite_or(self.p99, 0.0))),
            ("mad", json::of(&finite_or(self.mad, 0.0))),
            ("outlier_fraction", json::of(&finite_or(self.outlier_fraction, 0.0))),
            ("p95_over_p50", json::of(&finite_or(self.p95_over_p50, 1.0))),
            ("bimodal_or_noisy", json::of(&self.bimodal_or_noisy)),
        ])
    }
}

pub(super) fn summarize_samples(xs: &[f64]) -> SampleSummary {
    let sorted = sorted_finite(xs);
    let n = sorted.len();
    let Some(&min) = sorted.first() else {
        return SampleSummary {
            n: 0,
            min: 0.0,
            p50: 0.0,
            p95: 0.0,
            p99: 0.0,
            mad: 0.0,
            outlier_fraction: 0.0,
            p95_over_p50: 1.0,
            bimodal_or_noisy: false,
        };
    };
    let p50 = percentile_sorted(&sorted, 0.50);
    let p95 = percentile_sorted(&sorted, 0.95);
    let p99 = nearest_rank_p99(&sorted).unwrap_or(f64::NAN);
    let q1 = percentile_sorted(&sorted, 0.25);
    let q3 = percentile_sorted(&sorted, 0.75);
    let iqr = (q3 - q1).max(0.0);

    let mut abs_devs: Vec<f64> = sorted.iter().map(|&x| (x - p50).abs().min(f64::MAX)).collect();
    abs_devs.sort_by(f64::total_cmp);
    let mad = (1.4826 * median_sorted(&abs_devs)).min(f64::MAX);

    let lo_fence = q1 - 1.5 * iqr;
    let hi_fence = q3 + 1.5 * iqr;
    let outliers = sorted.iter().filter(|&&x| x < lo_fence || x > hi_fence).count();
    let outlier_fraction = count_f64(outliers) / count_f64(n);
    let p95_over_p50 = if p50 > 0.0 { (p95 / p50).min(f64::MAX) } else { 1.0 };
    let bimodal_or_noisy = p95_over_p50 > 1.5 || outlier_fraction > 0.15;

    SampleSummary { n, min, p50, p95, p99, mad, outlier_fraction, p95_over_p50, bimodal_or_noisy }
}

fn sorted_finite(xs: &[f64]) -> Vec<f64> {
    let mut out: Vec<f64> = xs.iter().copied().filter(|x| x.is_finite()).collect();
    out.sort_by(f64::total_cmp);
    out
}

/// Convert a rank only after rounding and bounding it to an existing sample index.
/// The upper bound is a slice index, exact-test count or quadrature step limit.
fn bounded_rank(rank: f64, max: usize) -> usize {
    if rank.is_nan() || rank < 1.0 {
        return 0;
    }
    if rank >= count_f64(max) {
        return max;
    }
    // 1 <= rank < 2^64, so the unbiased exponent is in 0..=63.
    // Moving the binary point to the units place discards the fraction.
    let bits = rank.to_bits();
    let exponent = (bits >> 52) - 1023;
    let significand = (bits & ((1_u64 << 52) - 1)) | (1_u64 << 52);
    let whole =
        if exponent < 52 { significand >> (52 - exponent) } else { significand << (exponent - 52) };
    usize::try_from(whole).unwrap_or(max)
}

fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    let n = sorted.len();
    if n == 0 {
        return 0.0;
    }
    if let &[only] = sorted {
        return only;
    }
    let pos = p.clamp(0.0, 1.0) * count_f64(n - 1);
    let lo_f = pos.floor();
    let lo = bounded_rank(lo_f, n - 1);
    let hi = (lo + 1).min(n - 1);
    let frac = pos - lo_f;
    let (Some(&a), Some(&b)) = (sorted.get(lo), sorted.get(hi)) else {
        return f64::NAN;
    };
    if a < 0.0 && b > 0.0 {
        // Opposite signs can overflow b - a.
        a * (1.0 - frac) + b * frac
    } else if frac <= 0.5 {
        a + (b - a) * frac
    } else {
        b - (b - a) * (1.0 - frac)
    }
}

fn median_sorted(sorted: &[f64]) -> f64 {
    percentile_sorted(sorted, 0.5)
}

// ---------------------------------------------------------------------------
// 1. Empirical Big-O Scaling Detector (`fit_scaling`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct ScalingPoint {
    pub(super) n: f64,
    pub(super) wall_ms: f64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ComplexityClass {
    Constant,
    LogN,
    Linear,
    NLogN,
    Quadratic,
    Cubic,
    PowerLaw,
}

impl ComplexityClass {
    pub(super) const ALL: [Self; 7] = [
        Self::Constant,
        Self::LogN,
        Self::Linear,
        Self::NLogN,
        Self::Quadratic,
        Self::Cubic,
        Self::PowerLaw,
    ];

    pub(super) fn label(self) -> &'static str {
        match self {
            Self::Constant => "O(1)",
            Self::LogN => "O(log N)",
            Self::Linear => "O(N)",
            Self::NLogN => "O(N log N)",
            Self::Quadratic => "O(N^2)",
            Self::Cubic => "O(N^3)",
            Self::PowerLaw => "O(N^alpha)",
        }
    }

    fn basis(self, n: f64) -> f64 {
        match self {
            Self::Constant => 1.0,
            Self::LogN => n.ln().max(1e-9),
            Self::Linear | Self::PowerLaw => n,
            Self::NLogN => n * n.ln().max(1e-9),
            Self::Quadratic => n * n,
            Self::Cubic => n * n * n,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ModelFit {
    pub(super) class: ComplexityClass,
    // Power laws use c0 = ln(n_ref) and c1 = T(n_ref) to avoid underflow at n = 1.
    pub(super) c0: f64,
    pub(super) c1: f64,
    pub(super) exponent: f64,
    pub(super) k_params: usize,
    pub(super) rss_log: f64,
    pub(super) r_squared: f64,
    pub(super) aicc: Option<f64>,
    pub(super) bic: f64,
}

impl ModelFit {
    fn preferred_to(&self, other: &Self, use_aicc: bool) -> bool {
        if use_aicc
            && let (Some(a), Some(b)) = (self.aicc, other.aicc)
            && (a - b).abs() > 1e-9
        {
            return a < b;
        }
        self.bic + 1e-9 < other.bic
    }

    pub(super) fn predict(&self, n: f64) -> f64 {
        let n_pos = n.max(1.0);
        let raw = match self.class {
            ComplexityClass::Constant => self.c0,
            ComplexityClass::LogN
            | ComplexityClass::Linear
            | ComplexityClass::NLogN
            | ComplexityClass::Quadratic
            | ComplexityClass::Cubic => self.c0 + self.c1 * self.class.basis(n_pos),
            ComplexityClass::PowerLaw => {
                (self.c1.ln() + self.exponent * (n_pos.ln() - self.c0)).exp()
            }
        };
        finite_or(raw.max(0.0), 1e18).min(1e18)
    }

    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("class", json::text(self.class.label())),
            ("c0", json::of(&finite_or(self.c0, 0.0))),
            ("c1", json::of(&finite_or(self.c1, 0.0))),
            ("exponent", json::of(&finite_or(self.exponent, 0.0))),
            ("k_params", json::of(&self.k_params)),
            ("rss_log", json::of(&finite_or(self.rss_log, 0.0))),
            ("r_squared", json::of(&finite_or(self.r_squared, 0.0))),
            ("aicc", json::of(&self.aicc)),
            ("bic", json::of(&finite_or(self.bic, 0.0))),
        ])
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ScalingReport {
    pub(super) n_points: usize,
    pub(super) outlier_count: usize,
    pub(super) alpha_theil_sen: f64,
    pub(super) alpha_ci_low: f64,
    pub(super) alpha_ci_high: f64,
    pub(super) best_class: ComplexityClass,
    pub(super) best_r_squared: f64,
    pub(super) best_aicc: Option<f64>,
    pub(super) best_bic: f64,
    pub(super) extrapolated_100k_ms: f64,
    pub(super) superlinear_trap: bool,
    pub(super) residual_warning: Option<String>,
    pub(super) candidates: Vec<ModelFit>,
}

impl ScalingReport {
    pub(super) fn alert_text(&self) -> &'static str {
        if self.superlinear_trap { "🚨 SUPER-LINEAR TRAP" } else { "ok" }
    }

    pub(super) fn snapshot(&self) -> Value {
        let warning = self.residual_warning.as_deref().map_or(Value::Null, json::text);
        json::object([
            ("n_points", json::of(&self.n_points)),
            ("outlier_count", json::of(&self.outlier_count)),
            ("alpha_theil_sen", json::of(&finite_or(self.alpha_theil_sen, 0.0))),
            ("alpha_ci_low", json::of(&finite_or(self.alpha_ci_low, 0.0))),
            ("alpha_ci_high", json::of(&finite_or(self.alpha_ci_high, 0.0))),
            ("best_class", json::text(self.best_class.label())),
            ("best_r_squared", json::of(&finite_or(self.best_r_squared, 0.0))),
            ("best_aicc", json::of(&self.best_aicc)),
            ("best_bic", json::of(&finite_or(self.best_bic, 0.0))),
            ("extrapolated_100k_ms", json::of(&finite_or(self.extrapolated_100k_ms, 0.0))),
            ("superlinear_trap", json::of(&self.superlinear_trap)),
            ("residual_warning", warning),
            ("candidates", json::list(self.candidates.iter().map(ModelFit::snapshot))),
        ])
    }
}

pub(super) fn fit_scaling(points: &[ScalingPoint]) -> Result<ScalingReport, String> {
    if points.len() < 3 {
        return Err(format!("fit_scaling requires at least 3 measurements, got {}", points.len()));
    }
    let mut pts: Vec<ScalingPoint> = Vec::with_capacity(points.len().min(MAX_QUADRATIC_SAMPLES));
    for (idx, pt) in points.iter().enumerate() {
        if !pt.n.is_finite() || pt.n <= 1.0 {
            return Err(format!("fit_scaling point {idx}: n must be finite and > 1, got {}", pt.n));
        }
        if !pt.wall_ms.is_finite() || pt.wall_ms <= 0.0 {
            return Err(format!(
                "fit_scaling point {idx}: wall_ms must be finite and > 0, got {}",
                pt.wall_ms
            ));
        }
        pts.push(*pt);
    }
    pts.sort_by(|a, b| a.n.total_cmp(&b.n).then_with(|| a.wall_ms.total_cmp(&b.wall_ms)));

    let distinct_n = count_distinct_sorted(&pts, |p| p.n);
    if distinct_n < 3 {
        return Err(format!("fit_scaling requires at least 3 distinct sizes, got {distinct_n}"));
    }

    // 1. Theil-Sen robust median slope on (log2 N, log2 T(N)) + tie-adjusted Sen 95% CI.
    let log2_pts: Vec<(f64, f64)> = pts.iter().map(|p| (p.n.log2(), p.wall_ms.log2())).collect();
    let mut slopes: Vec<f64> = Vec::new();
    let mut remaining = log2_pts.iter();
    while let Some(&(x_i, y_i)) = remaining.next() {
        let tail = remaining.as_slice();
        let tied = tail.partition_point(|&(x, _)| x - x_i <= 1e-12);
        let distinct = tail.get(tied..).ok_or("fit_scaling: invalid tie boundary")?;
        slopes
            .try_reserve(distinct.len())
            .map_err(|err| format!("fit_scaling: cannot allocate slope pairs: {err}"))?;
        for &(x_j, y_j) in distinct {
            slopes.push((y_j - y_i) / (x_j - x_i));
        }
    }
    if slopes.is_empty() {
        return Err("fit_scaling could not form any distinct-size slope pairs".to_owned());
    }
    slopes.sort_unstable_by(f64::total_cmp);
    let alpha_theil_sen = median_sorted(&slopes);

    let n_f = count_f64(pts.len());
    let (x_corr, x_pairs, x_triples) = tie_variance_correction(&log2_pts, |p| p.0);
    let mut y_sorted: Vec<f64> = log2_pts.iter().map(|p| p.1).collect();
    y_sorted.sort_by(f64::total_cmp);
    let (y_corr, y_pairs, y_triples) = tie_variance_correction(&y_sorted, |&y| y);
    // Kendall's S needs both cross terms when sizes and times both have ties.
    let pairs = n_f * (n_f - 1.0);
    let var_s = ((pairs * (2.0 * n_f + 5.0) - x_corr - y_corr) / 18.0
        + x_pairs * y_pairs / (2.0 * pairs)
        + x_triples * y_triples / (9.0 * pairs * (n_f - 2.0)))
        .max(0.0);
    let c_alpha = Z_975 * var_s.sqrt();
    let m = slopes.len();
    let lo_idx = bounded_rank((count_f64(m) - c_alpha) * 0.5, (m - 1) / 2);
    let hi_idx = (m - 1).saturating_sub(lo_idx);
    let &alpha_ci_low = slopes.get(lo_idx).ok_or("fit_scaling: invalid lower rank")?;
    let &alpha_ci_high = slopes.get(hi_idx).ok_or("fit_scaling: invalid upper rank")?;

    // 2. Robust residual MAD outlier filter so 10% GC/OS spikes do not poison AICc/BIC.
    let mut intercepts: Vec<f64> =
        log2_pts.iter().map(|&(lx, ly)| ly - alpha_theil_sen * lx).collect();
    intercepts.sort_by(f64::total_cmp);
    let b_hat = median_sorted(&intercepts);

    let residuals: Vec<f64> =
        log2_pts.iter().map(|&(lx, ly)| ly - (b_hat + alpha_theil_sen * lx)).collect();
    let mut sorted_res = residuals.clone();
    sorted_res.sort_by(f64::total_cmp);
    let med_res = median_sorted(&sorted_res);
    let mut abs_dev: Vec<f64> = residuals.iter().map(|&r| (r - med_res).abs()).collect();
    abs_dev.sort_by(f64::total_cmp);
    let mad_res = 1.4826 * median_sorted(&abs_dev);
    let outlier_thr = (3.5 * mad_res).max(0.35);

    let mut inliers: Vec<ScalingPoint> = Vec::with_capacity(pts.len().min(MAX_QUADRATIC_SAMPLES));
    for (pt, &res) in pts.iter().zip(&residuals) {
        if (res - med_res).abs() <= outlier_thr {
            inliers.push(*pt);
        }
    }
    let fit_pts: &[ScalingPoint] =
        if inliers.len() >= 3 && count_distinct_sorted(&inliers, |p| p.n) >= 3 {
            &inliers
        } else {
            &pts
        };
    let outlier_count = pts.len().saturating_sub(fit_pts.len());

    // 3. AICc / BIC model selection across all 7 candidate complexity classes.
    let mut candidates = Vec::with_capacity(ComplexityClass::ALL.len());
    for class in ComplexityClass::ALL {
        let fit = fit_candidate_class(class, fit_pts);
        if !fit.c0.is_finite()
            || !fit.c1.is_finite()
            || !fit.rss_log.is_finite()
            || (class != ComplexityClass::Constant && fit.c1 <= 0.0)
        {
            return Err(format!("fit_scaling: {} model outside numeric range", class.label()));
        }
        candidates.push(fit);
    }

    // Rank the entire set on one scale, even when only the larger models lack AICc.
    let use_aicc = candidates.iter().all(|fit| fit.aicc.is_some());
    let (mut best, rest) = candidates.split_first().ok_or("fit_scaling: no candidate models")?;
    for cand in rest {
        if cand.preferred_to(best, use_aicc) {
            best = cand;
        }
    }
    let best_class = best.class;
    let best_r_squared = best.r_squared;
    let best_aicc = best.aicc;
    let best_bic = best.bic;
    let extrapolated_100k_ms = best.predict(EXTRAPOLATION_N);
    let superlinear_trap = alpha_theil_sen > SUPERLINEAR_ALPHA_THRESHOLD;

    let mut warnings: Vec<String> = Vec::new();
    if outlier_count > 0 {
        warnings.push(format!(
            "{outlier_count}/{} outlier spike(s) masked via Theil-Sen MAD",
            pts.len()
        ));
    }
    if best_r_squared < 0.90 {
        warnings.push(format!("weak log-space fit R^2={best_r_squared:.3}"));
    }
    if !superlinear_trap
        && matches!(best_class, ComplexityClass::Quadratic | ComplexityClass::Cubic)
    {
        let criterion = if use_aicc { "AICc" } else { "BIC" };
        warnings.push(format!(
            "{criterion} favors {} (fixed startup overhead may mask small-N slope alpha={alpha_theil_sen:.2})",
            best_class.label()
        ));
    }
    let residual_warning = if warnings.is_empty() { None } else { Some(warnings.join("; ")) };

    Ok(ScalingReport {
        n_points: pts.len(),
        outlier_count,
        alpha_theil_sen,
        alpha_ci_low,
        alpha_ci_high,
        best_class,
        best_r_squared,
        best_aicc,
        best_bic,
        extrapolated_100k_ms,
        superlinear_trap,
        residual_warning,
        candidates,
    })
}

fn count_distinct_sorted<T>(items: &[T], key: impl Fn(&T) -> f64) -> usize {
    let mut count = 0;
    let mut prev: Option<f64> = None;
    for item in items {
        let v = key(item);
        let distinct = match prev {
            Some(p) => (v - p).abs() > 1e-12,
            None => true,
        };
        if distinct {
            count += 1;
            prev = Some(v);
        }
    }
    count
}

fn tie_variance_correction<T>(sorted: &[T], key: impl Fn(&T) -> f64) -> (f64, f64, f64) {
    let mut corr = 0.0;
    let mut pairs = 0.0;
    let mut triples = 0.0;
    let mut items = sorted.iter().peekable();
    while let Some(first) = items.next() {
        let v = key(first);
        let mut t = 1.0_f64;
        while items.next_if(|x| (key(x) - v).abs() <= 1e-12).is_some() {
            t += 1.0;
        }
        if t > 1.0 {
            corr += t * (t - 1.0) * (2.0 * t + 5.0);
            pairs += t * (t - 1.0);
            triples += t * (t - 1.0) * (t - 2.0);
        }
    }
    (corr, pairs, triples)
}

fn fit_candidate_class(class: ComplexityClass, pts: &[ScalingPoint]) -> ModelFit {
    let m = pts.len();
    let m_f = count_f64(m);
    let log_y: Vec<f64> = pts.iter().map(|p| p.wall_ms.ln()).collect();
    let mean_y = log_y.iter().sum::<f64>() / m_f;
    let tss = log_y.iter().map(|&y| (y - mean_y) * (y - mean_y)).sum::<f64>();

    match class {
        ComplexityClass::Constant => {
            let c0 = mean_y.exp();
            let rss = tss;
            let (aicc, bic) = info_criteria(m, 2, rss);
            let r2 = if tss <= 1e-15 { 1.0 } else { 0.0 };
            ModelFit {
                class,
                c0,
                c1: 0.0,
                exponent: 0.0,
                k_params: 2,
                rss_log: rss,
                r_squared: r2,
                aicc,
                bic,
            }
        }
        ComplexityClass::PowerLaw => {
            let log_n: Vec<f64> = pts.iter().map(|p| p.n.ln()).collect();
            let mean_x = log_n.iter().sum::<f64>() / m_f;
            let mut sxx = 0.0;
            let mut sxy = 0.0;
            for (&x, &y) in log_n.iter().zip(&log_y) {
                let dx = x - mean_x;
                sxx += dx * dx;
                sxy += dx * (y - mean_y);
            }
            let alpha = if sxx > 1e-15 { sxy / sxx } else { 0.0 };
            let rss: f64 = log_n
                .iter()
                .zip(&log_y)
                .map(|(&x, &y)| {
                    let err = y - (mean_y + alpha * (x - mean_x));
                    err * err
                })
                .sum();
            let (aicc, bic) = info_criteria(m, 3, rss);
            let r2 = r_squared_from(rss, tss);
            ModelFit {
                class,
                c0: mean_x,
                c1: mean_y.exp(),
                exponent: alpha,
                k_params: 3,
                rss_log: rss,
                r_squared: r2,
                aicc,
                bic,
            }
        }
        ComplexityClass::LogN
        | ComplexityClass::Linear
        | ComplexityClass::NLogN
        | ComplexityClass::Quadratic
        | ComplexityClass::Cubic => {
            let basis: Vec<f64> = pts.iter().map(|p| class.basis(p.n)).collect();
            let exp_nom = match class {
                ComplexityClass::Constant | ComplexityClass::LogN | ComplexityClass::PowerLaw => {
                    0.0
                }
                ComplexityClass::Linear | ComplexityClass::NLogN => 1.0,
                ComplexityClass::Quadratic => 2.0,
                ComplexityClass::Cubic => 3.0,
            };
            // Pure scaling model: T(N) = c1 * f(N) (k = 2 including sigma^2).
            let (pure_c1, pure_rss) = fit_basis_with_lambda(&basis, &log_y, 0.0);
            let (pure_aicc, pure_bic) = info_criteria(m, 2, pure_rss);
            let pure_fit = ModelFit {
                class,
                c0: 0.0,
                c1: pure_c1,
                exponent: exp_nom,
                k_params: 2,
                rss_log: pure_rss,
                r_squared: r_squared_from(pure_rss, tss),
                aicc: pure_aicc,
                bic: pure_bic,
            };

            // Affine scaling model: T(N) = c1 * (lambda + f(N)), lambda = c0 / c1 >= 0 (k = 3).
            let max_f = basis.iter().copied().fold(1.0_f64, f64::max);
            let min_f = basis.iter().copied().fold(f64::INFINITY, f64::min).max(1e-9);
            let (best_lambda, aff_c1, aff_rss) =
                optimize_lambda(&basis, &log_y, min_f * 1e-4, max_f * 10.0);
            let (aff_aicc, aff_bic) = info_criteria(m, 3, aff_rss);
            let aff_fit = ModelFit {
                class,
                c0: aff_c1 * best_lambda,
                c1: aff_c1,
                exponent: exp_nom,
                k_params: 3,
                rss_log: aff_rss,
                r_squared: r_squared_from(aff_rss, tss),
                aicc: aff_aicc,
                bic: aff_bic,
            };

            if aff_fit.preferred_to(&pure_fit, aff_aicc.is_some()) { aff_fit } else { pure_fit }
        }
    }
}

fn fit_basis_with_lambda(basis: &[f64], log_y: &[f64], lambda: f64) -> (f64, f64) {
    let m_f = count_f64(basis.len().max(1));
    let mut sum_diff = 0.0;
    for (&f, &y) in basis.iter().zip(log_y) {
        sum_diff += y - (lambda + f).max(1e-18).ln();
    }
    let ln_c1 = sum_diff / m_f;
    let mut rss = 0.0;
    for (&f, &y) in basis.iter().zip(log_y) {
        let pred = ln_c1 + (lambda + f).max(1e-18).ln();
        let err = y - pred;
        rss += err * err;
    }
    (ln_c1.exp(), rss)
}

fn optimize_lambda(basis: &[f64], log_y: &[f64], lo_pos: f64, hi_pos: f64) -> (f64, f64, f64) {
    let steps = 48_usize;
    let lo_ln = lo_pos.max(1e-12).ln();
    let hi_ln = hi_pos.max(lo_pos * 2.0).ln();

    let mut best_k = 0_usize;
    let mut best_val = f64::INFINITY;
    for k in 0..=steps {
        let t = count_f64(k) / count_f64(steps);
        let lam = (lo_ln + t * (hi_ln - lo_ln)).exp();
        let (_, rss) = fit_basis_with_lambda(basis, log_y, lam);
        if rss < best_val {
            best_val = rss;
            best_k = k;
        }
    }
    let left_t = count_f64(best_k.saturating_sub(1)) / count_f64(steps);
    let right_t = count_f64((best_k + 1).min(steps)) / count_f64(steps);
    let mut a = lo_ln + left_t * (hi_ln - lo_ln);
    let mut b = lo_ln + right_t * (hi_ln - lo_ln);
    let inv_phi = 0.618_033_988_749_894_9;

    let mut c = b - inv_phi * (b - a);
    let mut d = a + inv_phi * (b - a);
    let mut fc = fit_basis_with_lambda(basis, log_y, c.exp()).1;
    let mut fd = fit_basis_with_lambda(basis, log_y, d.exp()).1;
    for _ in 0..48 {
        if fc < fd {
            b = d;
            d = c;
            fd = fc;
            c = b - inv_phi * (b - a);
            fc = fit_basis_with_lambda(basis, log_y, c.exp()).1;
        } else {
            a = c;
            c = d;
            fc = fd;
            d = a + inv_phi * (b - a);
            fd = fit_basis_with_lambda(basis, log_y, d.exp()).1;
        }
    }
    let best_lam = (0.5 * (a + b)).exp();
    let (c1, rss) = fit_basis_with_lambda(basis, log_y, best_lam);
    (best_lam, c1, rss)
}

fn info_criteria(m: usize, k: usize, rss: f64) -> (Option<f64>, f64) {
    let m_f = count_f64(m.max(1));
    let k_f = count_f64(k);
    let sigma2 = (rss / m_f).max(1e-12);
    let ll_term = m_f * sigma2.ln();
    let aic = ll_term + 2.0 * k_f;
    let aicc =
        if m > k + 1 { Some(aic + (2.0 * k_f * (k_f + 1.0)) / (m_f - k_f - 1.0)) } else { None };
    let bic = ll_term + k_f * m_f.ln();
    (aicc, bic)
}

fn r_squared_from(rss: f64, tss: f64) -> f64 {
    if tss <= 1e-15 { if rss <= 1e-12 { 1.0 } else { 0.0 } } else { (1.0 - rss / tss).min(1.0) }
}

// ---------------------------------------------------------------------------
// 2. Empirical Amdahl Law & Core-Scaling Fitter (`fit_amdahl`)
// ---------------------------------------------------------------------------

/// Single-run estimate using observed concurrency as effective speedup.
pub(super) fn estimate_amdahl_serial_fraction(avg_cores: f64, effective_cores: u32) -> Option<f64> {
    if effective_cores <= 1 || avg_cores <= 0.0 || !avg_cores.is_finite() {
        return None;
    }
    let p = f64::from(effective_cores);
    let s_eff = avg_cores.clamp(1.0, p);
    Some(((1.0 / s_eff - 1.0 / p) / (1.0 - 1.0 / p)).clamp(0.0, 1.0))
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct CorePoint {
    pub(super) cores: u32,
    pub(super) wall_ms: f64,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct AmdahlReport {
    pub(super) n_points: usize,
    pub(super) max_cores: u32,
    pub(super) t1_ms: f64,
    pub(super) serial_fraction: f64,
    pub(super) amdahl_ceiling: Option<f64>,
    pub(super) effective_parallelism: f64,
    pub(super) parallel_efficiency: f64,
    pub(super) serial_wall_share_at_max: f64,
    pub(super) serial_bottleneck: bool,
    pub(super) r_squared: f64,
}

impl AmdahlReport {
    pub(super) fn alert_text(&self) -> &'static str {
        if self.serial_bottleneck { "🚨 >50% SERIAL BOTTLENECK" } else { "ok" }
    }

    pub(super) fn snapshot(&self) -> Value {
        let ceiling = self.amdahl_ceiling.map_or(Value::Null, |v| json::of(&finite_or(v, 0.0)));
        json::object([
            ("n_points", json::of(&self.n_points)),
            ("max_cores", json::of(&self.max_cores)),
            ("t1_ms", json::of(&finite_or(self.t1_ms, 0.0))),
            ("serial_fraction", json::of(&finite_or(self.serial_fraction, 0.0))),
            ("amdahl_ceiling", ceiling),
            ("effective_parallelism", json::of(&finite_or(self.effective_parallelism, 1.0))),
            ("parallel_efficiency", json::of(&finite_or(self.parallel_efficiency, 0.0))),
            ("serial_wall_share_at_max", json::of(&finite_or(self.serial_wall_share_at_max, 0.0))),
            ("serial_bottleneck", json::of(&self.serial_bottleneck)),
            ("r_squared", json::of(&finite_or(self.r_squared, 0.0))),
        ])
    }
}

pub(super) fn fit_amdahl(points: &[CorePoint]) -> Result<AmdahlReport, String> {
    if points.len() < 2 {
        return Err(format!("fit_amdahl requires at least 2 measurements, got {}", points.len()));
    }
    let mut pts: Vec<CorePoint> = Vec::with_capacity(points.len().min(MAX_QUADRATIC_SAMPLES));
    for (idx, pt) in points.iter().enumerate() {
        if pt.cores == 0 {
            return Err(format!("fit_amdahl point {idx}: cores must be >= 1"));
        }
        if !pt.wall_ms.is_finite() || pt.wall_ms <= 0.0 {
            return Err(format!(
                "fit_amdahl point {idx}: wall_ms must be finite and > 0, got {}",
                pt.wall_ms
            ));
        }
        pts.push(*pt);
    }
    pts.sort_by_key(|p| p.cores);
    let distinct = count_distinct_sorted(&pts, |p| f64::from(p.cores));
    if distinct < 2 {
        return Err("fit_amdahl requires at least 2 distinct core counts".to_owned());
    }

    let log_y: Vec<f64> = pts.iter().map(|p| p.wall_ms.ln()).collect();
    let cores_f: Vec<f64> = pts.iter().map(|p| f64::from(p.cores)).collect();
    let m_f = count_f64(pts.len());
    let mean_y = log_y.iter().sum::<f64>() / m_f;
    let tss = log_y.iter().map(|&y| (y - mean_y) * (y - mean_y)).sum::<f64>();

    let eval_s = |s: f64| -> (f64, f64) {
        let s_clamped = s.clamp(0.0, 1.0);
        let mut sum_diff = 0.0;
        for (&p, &y) in cores_f.iter().zip(&log_y) {
            let g = (s_clamped + (1.0 - s_clamped) / p).max(1e-12);
            sum_diff += y - g.ln();
        }
        let ln_t1 = sum_diff / m_f;
        let mut rss = 0.0;
        for (&p, &y) in cores_f.iter().zip(&log_y) {
            let g = (s_clamped + (1.0 - s_clamped) / p).max(1e-12);
            let err = y - (ln_t1 + g.ln());
            rss += err * err;
        }
        (ln_t1.exp(), rss)
    };

    // Grid scan over [0, 1] followed by 64-step golden-section refinement.
    let grid = 200_usize;
    let mut best_k = 0_usize;
    let mut best_rss = f64::INFINITY;
    for k in 0..=grid {
        let s = count_f64(k) / count_f64(grid);
        let (_, rss) = eval_s(s);
        if rss < best_rss {
            best_rss = rss;
            best_k = k;
        }
    }
    let mut a = count_f64(best_k.saturating_sub(1)) / count_f64(grid);
    let mut b = count_f64((best_k + 1).min(grid)) / count_f64(grid);
    let inv_phi = 0.618_033_988_749_894_9;
    let mut c = b - inv_phi * (b - a);
    let mut d = a + inv_phi * (b - a);
    let mut fc = eval_s(c).1;
    let mut fd = eval_s(d).1;
    for _ in 0..64 {
        if fc < fd {
            b = d;
            d = c;
            fd = fc;
            c = b - inv_phi * (b - a);
            fc = eval_s(c).1;
        } else {
            a = c;
            c = d;
            fc = fd;
            d = a + inv_phi * (b - a);
            fd = eval_s(d).1;
        }
    }
    let mut serial_fraction = (0.5 * (a + b)).clamp(0.0, 1.0);
    let (mut t1_ms, mut rss) = eval_s(serial_fraction);
    for boundary in [0.0_f64, 1.0_f64] {
        let (bt1, brss) = eval_s(boundary);
        if brss < rss {
            serial_fraction = boundary;
            t1_ms = bt1;
            rss = brss;
        }
    }

    if !t1_ms.is_finite() || t1_ms <= 0.0 {
        return Err("fit_amdahl: inferred single-core time outside numeric range".to_owned());
    }
    let max_cores = pts.last().map_or(1, |p| p.cores);
    let max_p_f = f64::from(max_cores);
    let factor_at_max = (serial_fraction + (1.0 - serial_fraction) / max_p_f).max(1e-12);
    let effective_parallelism = 1.0 / factor_at_max;
    let parallel_efficiency = effective_parallelism / max_p_f;
    let serial_wall_share_at_max = (serial_fraction / factor_at_max).clamp(0.0, 1.0);
    let amdahl_ceiling = if serial_fraction > 1e-6 { Some(1.0 / serial_fraction) } else { None };
    let serial_bottleneck = serial_wall_share_at_max > 0.50 || serial_fraction > 0.50;
    let r_squared = r_squared_from(rss, tss);

    Ok(AmdahlReport {
        n_points: pts.len(),
        max_cores,
        t1_ms,
        serial_fraction,
        amdahl_ceiling,
        effective_parallelism,
        parallel_efficiency,
        serial_wall_share_at_max,
        serial_bottleneck,
        r_squared,
    })
}

// ---------------------------------------------------------------------------
// 3. Thermal-Safe Interleaved Randomized A/B Engine (`compare_ab`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct AbPair {
    pub(super) pair_index: usize,
    pub(super) order_ab: bool,
    pub(super) baseline_ms: f64,
    pub(super) candidate_ms: f64,
    exact_ns: Option<(u64, u64)>,
}

impl AbPair {
    pub(super) fn from_ns(
        pair_index: usize,
        order_ab: bool,
        baseline_ns: u64,
        candidate_ns: u64,
    ) -> Self {
        Self {
            pair_index,
            order_ab,
            baseline_ms: u64_to_f64(baseline_ns) / 1_000_000.0,
            candidate_ms: u64_to_f64(candidate_ns) / 1_000_000.0,
            exact_ns: Some((baseline_ns, candidate_ns)),
        }
    }

    pub(super) fn from_ms(
        pair_index: usize,
        order_ab: bool,
        baseline_ms: f64,
        candidate_ms: f64,
    ) -> Self {
        Self { pair_index, order_ab, baseline_ms, candidate_ms, exact_ns: None }
    }

    fn log_delta(&self) -> f64 {
        let (a, b) = match self.exact_ns {
            Some((a, b)) => (u64_to_f64(a), u64_to_f64(b)),
            None => (self.baseline_ms, self.candidate_ms),
        };
        let quotient = a / b;
        if quotient.is_normal() { quotient.ln() } else { a.ln() - b.ln() }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StopDecision {
    StopFaster,
    StopSlower,
    StopEquivalent,
    Continue,
}

impl StopDecision {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::StopFaster => "stop_faster",
            Self::StopSlower => "stop_slower",
            Self::StopEquivalent => "stop_equivalent",
            Self::Continue => "continue",
        }
    }

    pub(super) fn should_stop(self) -> bool {
        !matches!(self, Self::Continue)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct AbReport {
    pub(super) pairs: usize,
    pub(super) baseline: SampleSummary,
    pub(super) candidate: SampleSummary,
    pub(super) speedup_hl: f64,
    pub(super) speedup_ci_low: f64,
    pub(super) speedup_ci_high: f64,
    pub(super) mann_whitney_p: f64,
    pub(super) wilcoxon_p: f64,
    pub(super) bf10: f64,
    pub(super) decision: StopDecision,
}

impl AbReport {
    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("pairs", json::of(&self.pairs)),
            ("baseline", self.baseline.snapshot()),
            ("candidate", self.candidate.snapshot()),
            ("speedup_hl", json::of(&finite_or(self.speedup_hl, 1.0))),
            ("speedup_ci_low", json::of(&finite_or(self.speedup_ci_low, 1.0))),
            ("speedup_ci_high", json::of(&finite_or(self.speedup_ci_high, 1.0))),
            ("mann_whitney_p", json::of(&finite_or(self.mann_whitney_p, 1.0))),
            ("wilcoxon_p", json::of(&finite_or(self.wilcoxon_p, 1.0))),
            ("bf10", json::of(&finite_or(self.bf10, 1.0))),
            ("decision", json::text(self.decision.as_str())),
        ])
    }
}

pub(super) fn compare_ab(
    pairs: &[AbPair],
    min_pairs: usize,
    seed: u64,
) -> Result<AbReport, String> {
    let Some((first, rest)) = pairs.split_first() else {
        return Err("compare_ab requires at least 1 pair".to_owned());
    };
    // Conversion to f64 can round even exact nanoseconds above 2^53.
    let common_delta = first
        .exact_ns
        .filter(|&(a, b)| {
            a > 0
                && b > 0
                && rest.iter().all(|p| {
                    p.exact_ns.is_some_and(|(x, y)| {
                        x > 0
                            && y > 0
                            && u128::from(x) * u128::from(b) == u128::from(a) * u128::from(y)
                    })
                })
        })
        .map(|_| first.log_delta());
    let mut a_vals = Vec::with_capacity(pairs.len().min(MAX_QUADRATIC_SAMPLES));
    let mut b_vals = Vec::with_capacity(pairs.len().min(MAX_QUADRATIC_SAMPLES));
    let mut deltas = Vec::with_capacity(pairs.len().min(MAX_QUADRATIC_SAMPLES));
    for (idx, p) in pairs.iter().enumerate() {
        if !p.baseline_ms.is_finite() || p.baseline_ms <= 0.0 {
            return Err(format!("compare_ab pair {idx}: invalid baseline_ms {}", p.baseline_ms));
        }
        if !p.candidate_ms.is_finite() || p.candidate_ms <= 0.0 {
            return Err(format!("compare_ab pair {idx}: invalid candidate_ms {}", p.candidate_ms));
        }
        a_vals.push(p.baseline_ms);
        b_vals.push(p.candidate_ms);
        deltas.push(common_delta.unwrap_or_else(|| p.log_delta()));
    }

    let baseline = summarize_samples(&a_vals);
    let candidate = summarize_samples(&b_vals);
    // All bootstrap and leave-one-out samples have at most this many Walsh averages.
    let n = deltas.len();
    let capacity = n
        .checked_add(1)
        .and_then(|next| n.checked_mul(next))
        .ok_or_else(|| format!("compare_ab: Walsh pair count overflow for {n} samples"))?
        / 2;
    let mut walsh = Vec::new();
    walsh
        .try_reserve_exact(capacity)
        .map_err(|err| format!("compare_ab: cannot allocate Walsh averages: {err}"))?;
    let hl_delta = walsh_median(&deltas, &mut walsh);
    let speedup_hl = hl_delta.exp();
    let (ci_lo_delta, ci_hi_delta) = bca_bootstrap_ci(&deltas, hl_delta, seed, &mut walsh)?;
    let speedup_ci_low = ci_lo_delta.exp();
    let speedup_ci_high = ci_hi_delta.exp();
    if [speedup_hl, speedup_ci_low, speedup_ci_high].iter().any(|&x| !x.is_finite() || x <= 0.0) {
        return Err("compare_ab: speedup or confidence limits outside numeric range".to_owned());
    }
    let mann_whitney_p = mann_whitney_u_p_value(&a_vals, &b_vals);
    let wilcoxon_p = wilcoxon_signed_rank_p_value(&deltas);
    let bf10 = if common_delta.is_some() {
        1.0
    } else if let Some((a0, b0)) = first.exact_ns
        && pairs.iter().all(|p| p.exact_ns.is_some_and(|(a, b)| a > 0 && b > 0))
    {
        // Subtract before rounding: distinct raw ratios can have identical f64 logs.
        // Wilcoxon was the last consumer of the uncentered deltas.
        let delta0 = first.log_delta();
        for (delta, (a, b)) in deltas.iter_mut().zip(pairs.iter().filter_map(|p| p.exact_ns)) {
            let lhs = u128::from(a) * u128::from(b0);
            let rhs = u128::from(a0) * u128::from(b);
            let magnitude = u128_to_f64(lhs.abs_diff(rhs)) / u128_to_f64(rhs);
            let eps = if lhs >= rhs { magnitude } else { -magnitude };
            *delta = if eps > -1.0 && eps.is_finite() { eps.ln_1p() } else { *delta - delta0 };
        }
        jzs_centered_bf10(delta0, deltas.iter().copied())
    } else {
        jzs_paired_bf10(&deltas)
    };

    let min_req = min_pairs.max(2);
    let decision = if pairs.len() >= min_req && speedup_ci_low > 1.0 && bf10 > BF10_STRONG_H1 {
        StopDecision::StopFaster
    } else if pairs.len() >= min_req && speedup_ci_high < 1.0 && bf10 > BF10_STRONG_H1 {
        StopDecision::StopSlower
    } else if pairs.len() >= min_req
        && bf10 < BF10_STRONG_H0
        && speedup_ci_low <= 1.0
        && speedup_ci_high >= 1.0
    {
        StopDecision::StopEquivalent
    } else {
        StopDecision::Continue
    };

    Ok(AbReport {
        pairs: pairs.len(),
        baseline,
        candidate,
        speedup_hl,
        speedup_ci_low,
        speedup_ci_high,
        mann_whitney_p,
        wilcoxon_p,
        bf10,
        decision,
    })
}

/// One-sample Hodges-Lehmann estimator (median of Walsh pairwise averages `(x_i + x_j) / 2`).
fn walsh_median(xs: &[f64], walsh: &mut Vec<f64>) -> f64 {
    walsh.clear();
    if xs.is_empty() {
        return 0.0;
    }
    for (i, &xi) in xs.iter().enumerate() {
        for &xj in xs.iter().skip(i) {
            walsh.push(0.5 * (xi + xj));
        }
    }
    let len = walsh.len();
    let (left, upper, _) = walsh.select_nth_unstable_by(len / 2, f64::total_cmp);
    if len & 1 == 0 {
        let lower = left.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        median_sorted(&[lower, *upper])
    } else {
        *upper
    }
}

/// Deterministic BCa (bias-corrected & accelerated) bootstrap 95% CI with percentile fallback.
fn bca_bootstrap_ci(
    deltas: &[f64],
    theta_hat: f64,
    seed: u64,
    walsh: &mut Vec<f64>,
) -> Result<(f64, f64), String> {
    let n = deltas.len();
    if n <= 1 {
        return Ok((theta_hat, theta_hat));
    }
    let mut rng = SplitMix64::new(seed ^ 0xa5a5_5a5a_d3c3_b4a4);
    let mut sample = vec![0.0_f64; n];
    let mut boot = Vec::with_capacity(BOOTSTRAP_RESAMPLES);
    for _ in 0..BOOTSTRAP_RESAMPLES {
        for slot in &mut sample {
            *slot = *deltas.get(rng.next_usize(n)).ok_or("compare_ab: invalid bootstrap index")?;
        }
        boot.push(walsh_median(&sample, walsh));
    }
    boot.sort_by(f64::total_cmp);

    let (&first, &last) = boot.first().zip(boot.last()).ok_or("compare_ab: no resamples")?;
    if (last - first).abs() <= 1e-12 || n < 4 {
        return Ok((percentile_sorted(&boot, 0.025), percentile_sorted(&boot, 0.975)));
    }

    let less = boot.iter().filter(|&&b| b < theta_hat - 1e-12).count();
    let equal = boot.iter().filter(|&&b| (b - theta_hat).abs() <= 1e-12).count();
    let resamples = count_f64(BOOTSTRAP_RESAMPLES);
    let prop = (count_f64(less) + 0.5 * count_f64(equal)) / resamples;
    let prop_clamped = prop.clamp(0.5 / resamples, 1.0 - 0.5 / resamples);
    let z0 = normal_inv_cdf(prop_clamped);

    // Jackknife leave-one-out acceleration.
    let mut loo = Vec::with_capacity(n.min(MAX_QUADRATIC_SAMPLES));
    let mut sub = Vec::with_capacity((n - 1).min(MAX_QUADRATIC_SAMPLES));
    for skip in 0..n {
        sub.clear();
        for (idx, &v) in deltas.iter().enumerate() {
            if idx != skip {
                sub.push(v);
            }
        }
        loo.push(walsh_median(&sub, walsh));
    }
    let mean_loo = loo.iter().sum::<f64>() / count_f64(n);
    let mut num = 0.0;
    let mut den = 0.0;
    for &th in &loo {
        let diff = mean_loo - th;
        num += diff * diff * diff;
        den += diff * diff;
    }
    let accel = if den > 1e-18 { num / (6.0 * den.powf(1.5)) } else { 0.0 };

    let bca_alpha = |z: f64, fallback: f64| -> f64 {
        let denom = 1.0 - accel * (z0 + z);
        if denom <= 0.05 || !denom.is_finite() {
            return fallback;
        }
        let adj = z0 + (z0 + z) / denom;
        if !adj.is_finite() {
            return fallback;
        }
        normal_cdf(adj).clamp(0.001, 0.999)
    };
    let a_lo = bca_alpha(-Z_975, 0.025);
    let a_hi = bca_alpha(Z_975, 0.975);
    let (p_lo, p_hi) = if a_lo <= a_hi { (a_lo, a_hi) } else { (0.025, 0.975) };
    Ok((percentile_sorted(&boot, p_lo), percentile_sorted(&boot, p_hi)))
}

/// Sum ranks for marked samples, averaging each group tied with its first value.
fn rank_sum(sorted: &[(f64, bool)]) -> (f64, f64, bool) {
    let mut sum = 0.0;
    let mut tie_term = 0.0;
    let mut items = sorted.iter().enumerate().peekable();
    while let Some((i, &(value, marked))) = items.next() {
        let mut count = 1_usize;
        let mut selected = usize::from(marked);
        while let Some((_, &(_, marked))) =
            items.next_if(|(_, item)| (item.0 - value).abs() <= 1e-12)
        {
            count += 1;
            selected += usize::from(marked);
        }
        let t = count_f64(count);
        tie_term += t * t * t - t;
        let avg_rank = count_f64(i) + 0.5 * (1.0 + t);
        sum += count_f64(selected) * avg_rank;
    }
    (sum, tie_term, tie_term > 0.0)
}

/// Two-sided Mann-Whitney U p-value: exact DP when `n1 * n2 <= 400` without ties,
/// tie-adjusted continuity-corrected normal approximation otherwise.
fn mann_whitney_u_p_value(a: &[f64], b: &[f64]) -> f64 {
    let n1 = a.len();
    let n2 = b.len();
    if n1 == 0 || n2 == 0 {
        return 1.0;
    }
    let total_n = n1 + n2;
    let mut combined: Vec<(f64, bool)> = Vec::with_capacity(total_n.min(MAX_QUADRATIC_SAMPLES));
    for &x in a {
        combined.push((x, true));
    }
    for &y in b {
        combined.push((y, false));
    }
    combined.sort_by(|x, y| x.0.total_cmp(&y.0));

    let (r1, tie_term, has_ties) = rank_sum(&combined);

    let n1_f = count_f64(n1);
    let n2_f = count_f64(n2);
    let u1 = r1 - 0.5 * n1_f * (n1_f + 1.0);
    let u2 = n1_f * n2_f - u1;
    let u_min = u1.min(u2).max(0.0);

    if !has_ties && n1.saturating_mul(n2) <= 400 {
        let u_int = bounded_rank(u_min.round(), n1 * n2);
        return mann_whitney_exact_two_sided(n1, n2, u_int);
    }

    let n_tot = count_f64(total_n).max(2.0);
    let mean_u = 0.5 * n1_f * n2_f;
    let tie_factor = (1.0 - tie_term / (n_tot * (n_tot * n_tot - 1.0))).max(0.0);
    let var_u = (n1_f * n2_f * (n_tot + 1.0) / 12.0) * tie_factor;
    if var_u <= 1e-15 {
        return 1.0;
    }
    let z = ((mean_u - u_min) - 0.5).max(0.0) / var_u.sqrt();
    (2.0 * (1.0 - normal_cdf(z))).clamp(0.0, 1.0)
}

fn mann_whitney_exact_two_sided(n1: usize, n2: usize, u_obs: usize) -> f64 {
    let max_u = n1 * n2;
    let limit = u_obs.min(max_u);
    let base: Vec<f64> = (0..=limit).map(|u| if u == 0 { 1.0 } else { 0.0 }).collect();
    let mut scratch = base.clone();
    let mut dp = vec![base.clone(); n2];
    for _ in 1..=n1 {
        let mut previous = &base;
        for (j, row) in (1..=n2).zip(&mut dp) {
            scratch.copy_from_slice(previous);
            for (cell, &from_a) in scratch.iter_mut().skip(j).zip(row.iter()) {
                *cell += from_a;
            }
            std::mem::swap(row, &mut scratch);
            previous = row;
        }
    }
    let tail_ways: f64 = dp.last().unwrap_or(&base).iter().sum();
    let total_ways = binomial_f64(n1 + n2, n1);
    if total_ways <= 0.0 {
        return 1.0;
    }
    (2.0 * tail_ways / total_ways).clamp(0.0, 1.0)
}

fn binomial_f64(n: usize, k: usize) -> f64 {
    let k = k.min(n.saturating_sub(k));
    let mut acc = 1.0_f64;
    for i in 1..=k {
        acc *= count_f64(n - k + i) / count_f64(i);
    }
    acc
}

/// Two-sided paired Wilcoxon signed-rank p-value (exact DP for `m <= 20` without ties,
/// normal approximation otherwise).
fn wilcoxon_signed_rank_p_value(deltas: &[f64]) -> f64 {
    let mut non_zero: Vec<(f64, bool)> =
        deltas.iter().copied().filter(|d| d.abs() > 1e-12).map(|d| (d.abs(), d > 0.0)).collect();
    let m = non_zero.len();
    if m == 0 {
        return 1.0;
    }
    non_zero.sort_by(|a, b| a.0.total_cmp(&b.0));

    let (w_plus, tie_term, has_ties) = rank_sum(&non_zero);
    let m_f = count_f64(m);
    let w_total = 0.5 * m_f * (m_f + 1.0);
    let w_min = w_plus.min(w_total - w_plus).max(0.0);

    if !has_ties && m <= 20 {
        let limit = bounded_rank(w_min.round(), m * (m + 1) / 2);
        let mut ways: Vec<f64> = (0..=limit).map(|s| if s == 0 { 1.0 } else { 0.0 }).collect();
        let mut prior = ways.clone();
        for rank in 1..=m {
            prior.copy_from_slice(&ways);
            for (cell, &add) in ways.iter_mut().skip(rank).zip(&prior) {
                *cell += add;
            }
        }
        let tail: f64 = ways.iter().sum();
        let total = 2.0_f64.powi(i32::try_from(m).unwrap_or(20));
        return (2.0 * tail / total).clamp(0.0, 1.0);
    }

    let mean_w = 0.5 * w_total;
    let var_w = ((m_f * (m_f + 1.0) * (2.0 * m_f + 1.0)) / 24.0 - tie_term / 48.0).max(0.0);
    if var_w <= 1e-15 {
        return 1.0;
    }
    let z = ((mean_w - w_min) - 0.5).max(0.0) / var_w.sqrt();
    (2.0 * (1.0 - normal_cdf(z))).clamp(0.0, 1.0)
}

/// Rouder et al. (2009) exact JZS one-sample paired t-test Bayes Factor `BF10`
/// (Cauchy prior scale `r = sqrt(2)/2`), evaluated via composite Simpson quadrature
/// in log-sum-exp space so large `|t|` never overflows.
fn jzs_paired_bf10(deltas: &[f64]) -> f64 {
    let Some(&first) = deltas.first() else {
        return 1.0;
    };
    jzs_centered_bf10(first, deltas.iter().map(|&d| d - first))
}

fn jzs_centered_bf10(delta0: f64, residuals: impl ExactSizeIterator<Item = f64> + Clone) -> f64 {
    if residuals.len() < 2 {
        return 1.0;
    }
    let n_f = count_f64(residuals.len());
    let nu = n_f - 1.0;
    let mean_res = residuals.clone().sum::<f64>() / n_f;
    let mean = delta0 + mean_res;
    let var = residuals
        .map(|d| {
            let diff = d - mean_res;
            diff * diff
        })
        .sum::<f64>()
        / nu;
    let sd = var.sqrt();
    if sd == 0.0 || !sd.is_finite() {
        // An undefined t-statistic supplies no evidence for either hypothesis.
        return 1.0;
    }
    let t_stat = (mean / sd) * n_f.sqrt();
    // Write the likelihood ratio as (1 + ng / (1 + (1 + ng) * nu/t²))^(n/2).
    // Keep both nested sums in log space so neither t² nor ng needs to fit in f64.
    let log_abs_t = t_stat.abs().ln();
    let log_nu_over_t2 = nu.ln() - 2.0 * log_abs_t;
    let r2 = JZS_CAUCHY_SCALE * JZS_CAUCHY_SCALE;
    let log_nr2 = (n_f * r2).ln();

    // Resolve the mass near zero at large |t| with u = r / sqrt(g) = exp(z).
    // The Jacobian du = exp(z) dz contributes z to the log integrand.
    let z_min = (-log_abs_t - 30.0).clamp(-700.0, -30.0);
    let z_max = 2.5_f64;
    // Each pair of Simpson panels spans at most 0.25 over a width of at most 702.5.
    let steps = 2 * bounded_rank(((z_max - z_min) / 0.25).ceil(), 2810).max(128);
    let h = (z_max - z_min) / count_f64(steps);
    let mut log_terms = Vec::with_capacity(steps + 1);
    let mut max_log = f64::NEG_INFINITY;

    for i in 0..=steps {
        let z = z_min + count_f64(i) * h;
        let w = if i == 0 || i == steps {
            1.0
        } else if i & 1 != 0 {
            4.0
        } else {
            2.0
        };
        let log_ng = log_nr2 - 2.0 * z;
        let log_one_plus_ng = softplus(log_ng);
        let log_denom = softplus(log_one_plus_ng + log_nu_over_t2);
        let log_ratio = 0.5 * n_f * softplus(log_ng - log_denom);
        let log_f = -0.5 * log_one_plus_ng + log_ratio - 0.5 * (2.0 * z).exp() + z;
        let log_term = (w * h / 3.0).ln() + log_f;
        if log_term > max_log {
            max_log = log_term;
        }
        log_terms.push(log_term);
    }

    let sum_exp: f64 = log_terms.iter().map(|&lt| (lt - max_log).exp()).sum();
    let log_bf = 0.5 * (2.0 / PI).ln() + max_log + sum_exp.max(1e-300).ln();
    log_bf.clamp(-300.0, 300.0).exp()
}

/// ln(1 + exp(x)) without overflow or cancellation in the tails.
fn softplus(x: f64) -> f64 {
    if x > 40.0 {
        x
    } else if x < -40.0 {
        x.exp()
    } else {
        x.exp().ln_1p()
    }
}

// ---------------------------------------------------------------------------
// Standard Normal CDF & Inverse CDF (Abramowitz-Stegun + Acklam)
// ---------------------------------------------------------------------------

fn normal_cdf(x: f64) -> f64 {
    0.5 * (1.0 + erf_approx(x / std::f64::consts::SQRT_2))
}

fn erf_approx(x: f64) -> f64 {
    // Abramowitz & Stegun 7.1.26 (max error 1.5e-7).
    let sign = if x < 0.0 { -1.0 } else { 1.0 };
    let ax = x.abs();
    let t = 1.0 / (1.0 + 0.327_591_1 * ax);
    let poly = t
        * (0.254_829_592
            + t * (-0.284_496_736
                + t * (1.421_413_741 + t * (-1.453_152_027 + t * 1.061_405_429))));
    sign * (1.0 - poly * (-ax * ax).exp())
}

/// Acklam's rational approximation for the standard normal quantile (error < 1.15e-9).
fn normal_inv_cdf(p: f64) -> f64 {
    const A: [f64; 6] = [
        -3.969_683_028_665_376e1,
        2.209_460_984_245_205e2,
        -2.759_285_104_469_687e2,
        1.383_577_518_672_690e2,
        -3.066_479_806_614_716e1,
        2.506_628_277_459_239e0,
    ];
    const B: [f64; 5] = [
        -5.447_609_879_822_406e1,
        1.615_858_368_580_409e2,
        -1.556_989_798_598_866e2,
        6.680_131_188_771_972e1,
        -1.328_068_155_288_572e1,
    ];
    const C: [f64; 6] = [
        -7.784_894_002_430_293e-3,
        -3.223_964_580_411_365e-1,
        -2.400_758_277_161_838e0,
        -2.549_732_539_343_734e0,
        4.374_664_141_464_968e0,
        2.938_163_982_698_783e0,
    ];
    const D: [f64; 4] = [
        7.784_695_709_041_462e-3,
        3.224_671_290_700_398e-1,
        2.445_134_137_142_996e0,
        3.754_408_661_907_416e0,
    ];

    let [a0, a1, a2, a3, a4, a5] = A;
    let [b0, b1, b2, b3, b4] = B;
    let [c0, c1, c2, c3, c4, c5] = C;
    let [d0, d1, d2, d3] = D;
    let p = p.clamp(1e-12, 1.0 - 1e-12);
    let p_low = 0.024_25;
    let p_high = 1.0 - p_low;
    if p < p_low {
        let q = (-2.0 * p.ln()).sqrt();
        (((((c0 * q + c1) * q + c2) * q + c3) * q + c4) * q + c5)
            / ((((d0 * q + d1) * q + d2) * q + d3) * q + 1.0)
    } else if p <= p_high {
        let q = p - 0.5;
        let r = q * q;
        (((((a0 * r + a1) * r + a2) * r + a3) * r + a4) * r + a5) * q
            / (((((b0 * r + b1) * r + b2) * r + b3) * r + b4) * r + 1.0)
    } else {
        let q = (-2.0 * (1.0 - p).ln()).sqrt();
        -(((((c0 * q + c1) * q + c2) * q + c3) * q + c4) * q + c5)
            / ((((d0 * q + d1) * q + d2) * q + d3) * q + 1.0)
    }
}

// ---------------------------------------------------------------------------
// 4. Built-in Statistical Control Suite (`run_stats_selftest`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub(super) struct SelftestCase {
    pub(super) name: &'static str,
    pub(super) passed: bool,
    pub(super) detail: String,
}

impl SelftestCase {
    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("name", json::text(self.name)),
            ("passed", json::of(&self.passed)),
            ("detail", json::text(&self.detail)),
        ])
    }
}

pub(super) fn run_stats_selftest() -> Vec<SelftestCase> {
    let mut cases = Vec::new();
    let sizes: [f64; 10] = [32.0, 48.0, 64.0, 96.0, 128.0, 192.0, 256.0, 384.0, 512.0, 1024.0];

    // 1. O(N) with 10% outlier spike (1 of 10 points spiked 12x).
    {
        let mut rng = SplitMix64::new(101);
        let pts: Vec<ScalingPoint> = sizes
            .iter()
            .enumerate()
            .map(|(i, &n)| {
                let jitter = 1.0 + 0.015 * (rng.next_unit_f64() - 0.5);
                let spike = if i == 4 { 12.0 } else { 1.0 };
                ScalingPoint { n, wall_ms: 0.4 * n * jitter * spike }
            })
            .collect();
        let res = fit_scaling(&pts);
        let (ok, detail) = match res {
            Ok(r) => {
                let pass = (0.95..=1.05).contains(&r.alpha_theil_sen)
                    && r.best_class == ComplexityClass::Linear
                    && !r.superlinear_trap
                    && r.outlier_count >= 1;
                (
                    pass,
                    format!(
                        "alpha={:.3} ci=[{:.3},{:.3}] class={} outliers={} trap={}",
                        r.alpha_theil_sen,
                        r.alpha_ci_low,
                        r.alpha_ci_high,
                        r.best_class.label(),
                        r.outlier_count,
                        r.superlinear_trap
                    ),
                )
            }
            Err(err) => (false, err),
        };
        cases.push(SelftestCase { name: "scaling_linear_with_outlier", passed: ok, detail });
    }

    // 2. O(N log N) with 10% outlier spike.
    {
        let mut rng = SplitMix64::new(202);
        let pts: Vec<ScalingPoint> = sizes
            .iter()
            .enumerate()
            .map(|(i, &n)| {
                let jitter = 1.0 + 0.01 * (rng.next_unit_f64() - 0.5);
                let spike = if i == 6 { 10.0 } else { 1.0 };
                ScalingPoint { n, wall_ms: 0.08 * n * n.ln() * jitter * spike }
            })
            .collect();
        let res = fit_scaling(&pts);
        let (ok, detail) = match res {
            Ok(r) => {
                let pass = r.best_class == ComplexityClass::NLogN
                    && (1.05..=1.30).contains(&r.alpha_theil_sen)
                    && !r.superlinear_trap
                    && r.outlier_count >= 1;
                (
                    pass,
                    format!(
                        "alpha={:.3} ci=[{:.3},{:.3}] class={} outliers={}",
                        r.alpha_theil_sen,
                        r.alpha_ci_low,
                        r.alpha_ci_high,
                        r.best_class.label(),
                        r.outlier_count
                    ),
                )
            }
            Err(err) => (false, err),
        };
        cases.push(SelftestCase { name: "scaling_nlogn_with_outlier", passed: ok, detail });
    }

    // 3. O(N^2) with 10% outlier spike -> must recover alpha in [1.95, 2.05] & SUPER-LINEAR TRAP.
    {
        let mut rng = SplitMix64::new(303);
        let pts: Vec<ScalingPoint> = sizes
            .iter()
            .enumerate()
            .map(|(i, &n)| {
                let jitter = 1.0 + 0.015 * (rng.next_unit_f64() - 0.5);
                let spike = if i == 3 { 15.0 } else { 1.0 };
                ScalingPoint { n, wall_ms: 0.002 * n * n * jitter * spike }
            })
            .collect();
        let res = fit_scaling(&pts);
        let (ok, detail) = match res {
            Ok(r) => {
                let pass = (1.95..=2.05).contains(&r.alpha_theil_sen)
                    && r.best_class == ComplexityClass::Quadratic
                    && r.superlinear_trap
                    && r.outlier_count >= 1;
                (
                    pass,
                    format!(
                        "alpha={:.3} ci=[{:.3},{:.3}] class={} trap={} extrap_100k={:.0}ms",
                        r.alpha_theil_sen,
                        r.alpha_ci_low,
                        r.alpha_ci_high,
                        r.best_class.label(),
                        r.superlinear_trap,
                        r.extrapolated_100k_ms
                    ),
                )
            }
            Err(err) => (false, err),
        };
        cases.push(SelftestCase {
            name: "scaling_quadratic_trap_with_outlier",
            passed: ok,
            detail,
        });
    }

    // 4. O(N^3) with 10% outlier spike -> must recover alpha in [2.95, 3.05] & SUPER-LINEAR TRAP.
    {
        let mut rng = SplitMix64::new(404);
        let pts: Vec<ScalingPoint> = sizes
            .iter()
            .enumerate()
            .map(|(i, &n)| {
                let jitter = 1.0 + 0.015 * (rng.next_unit_f64() - 0.5);
                let spike = if i == 5 { 9.0 } else { 1.0 };
                ScalingPoint { n, wall_ms: 1e-5 * n * n * n * jitter * spike }
            })
            .collect();
        let res = fit_scaling(&pts);
        let (ok, detail) = match res {
            Ok(r) => {
                let pass = (2.95..=3.05).contains(&r.alpha_theil_sen)
                    && r.best_class == ComplexityClass::Cubic
                    && r.superlinear_trap
                    && r.outlier_count >= 1;
                (
                    pass,
                    format!(
                        "alpha={:.3} ci=[{:.3},{:.3}] class={} trap={}",
                        r.alpha_theil_sen,
                        r.alpha_ci_low,
                        r.alpha_ci_high,
                        r.best_class.label(),
                        r.superlinear_trap
                    ),
                )
            }
            Err(err) => (false, err),
        };
        cases.push(SelftestCase { name: "scaling_cubic_trap_with_outlier", passed: ok, detail });
    }

    // 5. Amdahl fitter recovers s = 0.25 within +/- 0.02 from 1/2/4/8 cores + flags >50% serial.
    {
        let true_s = 0.25_f64;
        let t1 = 1000.0_f64;
        let pts = [1_u32, 2, 4, 8]
            .into_iter()
            .enumerate()
            .map(|(i, c)| {
                let noise = if i & 1 == 0 { 1.005 } else { 0.995 };
                let wall = t1 * (true_s + (1.0 - true_s) / f64::from(c)) * noise;
                CorePoint { cores: c, wall_ms: wall }
            })
            .collect::<Vec<_>>();
        let res = fit_amdahl(&pts);
        let (ok, detail) = match res {
            Ok(r) => {
                let pass = (r.serial_fraction - true_s).abs() <= 0.02
                    && r.serial_bottleneck
                    && r.amdahl_ceiling.is_some_and(|ceil| (ceil - 4.0).abs() <= 0.35);
                (
                    pass,
                    format!(
                        "s={:.4} ceiling={:.2}x serial_share_at_8={:.1}% bottleneck={}",
                        r.serial_fraction,
                        r.amdahl_ceiling.unwrap_or(0.0),
                        r.serial_wall_share_at_max * 100.0,
                        r.serial_bottleneck
                    ),
                )
            }
            Err(err) => (false, err),
        };
        cases.push(SelftestCase { name: "amdahl_recovers_s_025", passed: ok, detail });
    }

    // 6. Interleaved A/B detects true 1.35x speedup under heavy linear thermal drift
    //    (where naive sequential AAA BBB would falsely conclude candidate is slower!).
    {
        let schedule = interleaved_schedule(12, 777);
        let mut rng = SplitMix64::new(505);
        let mut pairs = Vec::with_capacity(schedule.len());
        let mut step = 0_usize;
        let drift_per_run = 0.04_f64; // +4% multiplicative thermal throttling per run
        let mut naive_a_sum = 0.0;
        let mut naive_b_sum = 0.0;
        for (idx, &order_ab) in schedule.iter().enumerate() {
            let eps_a = 1.0 + 0.015 * (rng.next_unit_f64() - 0.5);
            let eps_b = 1.0 + 0.015 * (rng.next_unit_f64() - 0.5);
            let (a_ms, b_ms) = if order_ab {
                let a = 135.0 * (1.0 + drift_per_run * count_f64(step)) * eps_a;
                step += 1;
                let b = 100.0 * (1.0 + drift_per_run * count_f64(step)) * eps_b;
                step += 1;
                (a, b)
            } else {
                let b = 100.0 * (1.0 + drift_per_run * count_f64(step)) * eps_b;
                step += 1;
                let a = 135.0 * (1.0 + drift_per_run * count_f64(step)) * eps_a;
                step += 1;
                (a, b)
            };
            pairs.push(AbPair::from_ms(idx, order_ab, a_ms, b_ms));
            naive_a_sum += 135.0 * (1.0 + drift_per_run * count_f64(idx));
            naive_b_sum += 100.0 * (1.0 + drift_per_run * count_f64(idx + schedule.len()));
        }
        let naive_fooled = naive_b_sum > naive_a_sum;
        let res = compare_ab(&pairs, 3, 42);
        let (ok, detail) = match res {
            Ok(r) => {
                let pass = naive_fooled
                    && r.bf10 > 10.0
                    && r.speedup_ci_low > 1.0
                    && (1.30..=1.40).contains(&r.speedup_hl)
                    && r.decision == StopDecision::StopFaster;
                (
                    pass,
                    format!(
                        "hl={:.3}x ci=[{:.3},{:.3}] bf10={:.1} wilcoxon_p={:.4} decision={} naive_fooled={naive_fooled}",
                        r.speedup_hl,
                        r.speedup_ci_low,
                        r.speedup_ci_high,
                        r.bf10,
                        r.wilcoxon_p,
                        r.decision.as_str()
                    ),
                )
            }
            Err(err) => (false, err),
        };
        cases.push(SelftestCase { name: "ab_135x_under_thermal_drift", passed: ok, detail });
    }

    // 7. Interleaved A/B rejects a 0% null diff (BF10 < 1.0, CI spans 1.0).
    {
        let schedule = interleaved_schedule(12, 888);
        let mut pairs = Vec::with_capacity(schedule.len());
        let mut step = 0_usize;
        for (idx, &order_ab) in schedule.iter().enumerate() {
            // Symmetric paired noise (+/- delta) under linear thermal drift: exact null effect.
            let mag = 0.012 + 0.004 * count_f64((idx / 2) % 3);
            let eps = if idx & 1 == 0 { mag } else { -mag };
            let drift = 1.0 + 0.02 * count_f64(step);
            let a_ms = 100.0 * drift * (1.0 + eps);
            let b_ms = 100.0 * drift * (1.0 - eps);
            step += 2;
            pairs.push(AbPair::from_ms(idx, order_ab, a_ms, b_ms));
        }
        let res = compare_ab(&pairs, 3, 42);
        let (ok, detail) = match res {
            Ok(r) => {
                let pass = r.bf10 < 1.0 && r.speedup_ci_low <= 1.0 && r.speedup_ci_high >= 1.0;
                (
                    pass,
                    format!(
                        "hl={:.3}x ci=[{:.3},{:.3}] bf10={:.3} decision={}",
                        r.speedup_hl,
                        r.speedup_ci_low,
                        r.speedup_ci_high,
                        r.bf10,
                        r.decision.as_str()
                    ),
                )
            }
            Err(err) => (false, err),
        };
        cases.push(SelftestCase { name: "ab_rejects_null_diff", passed: ok, detail });
    }

    // 8. Bimodality / outlier detector flags GC pause spikes (p95/p50 > 1.5).
    {
        let summary = summarize_samples(&[
            100.0, 101.0, 99.0, 100.5, 102.0, 98.5, 100.0, 101.5, 220.0, 240.0,
        ]);
        let pass = summary.bimodal_or_noisy && summary.p95_over_p50 > 1.5;
        cases.push(SelftestCase {
            name: "bimodal_outlier_detector",
            passed: pass,
            detail: format!(
                "p50={:.1} p95={:.1} p95/p50={:.2} outliers={:.0}% flagged={}",
                summary.p50,
                summary.p95,
                summary.p95_over_p50,
                summary.outlier_fraction * 100.0,
                summary.bimodal_or_noisy
            ),
        });
    }

    cases
}

#[cfg(test)]
mod tests {
    use super::{
        AbPair, ComplexityClass, ScalingPoint, StopDecision, bounded_rank, compare_ab,
        exact_percentiles_ns, fit_scaling, info_criteria, jzs_paired_bf10, summarize_samples,
        u64_to_f64,
    };

    #[test]
    fn p99_uses_the_nearest_observed_rank() {
        assert_eq!(summarize_samples(&[10.0, 10.0, 100.0]).p99, 100.0);
        let samples = (1..=100).map(f64::from).collect::<Vec<_>>();
        assert_eq!(summarize_samples(&samples).p99, 99.0);
        let mut nanos = (1..=100).rev().collect::<Vec<_>>();
        assert_eq!(exact_percentiles_ns(&mut nanos, |ns| ns), Some((101, 99)));
        assert_eq!(
            exact_percentiles_ns(&mut [u64::MAX], |ns| ns),
            Some((2 * u128::from(u64::MAX), u64::MAX))
        );
        assert_eq!(exact_percentiles_ns(&mut [], |ns| ns), None);
    }

    #[test]
    fn nearly_identical_positive_log_ratios_resolve_the_jzs_tail() {
        let bf10 = jzs_paired_bf10(&[0.299999, 0.300001]);
        assert!((10.419..=10.420).contains(&bf10), "BF10 = {bf10}");
    }

    #[test]
    fn extreme_t_resolves_the_three_pair_jzs_asymptote() {
        let [a, b, c] = [1.5, 1.5, 1.500000000000002].map(f64::ln);
        let bf10 = jzs_paired_bf10(&[a, b, c]);
        // For n=3, scaling u by sqrt(3*r²*nu)/|t| leaves the limiting integral
        // of x/(1+x²)^(3/2) over [0, infinity), which equals one.
        let abs_t = (a + b + c) / (c - a);
        let expected = (1.5 / std::f64::consts::PI).sqrt() * abs_t;
        assert!(bf10.is_finite() && (bf10 / expected - 1.0).abs() < 0.02, "{bf10} vs {expected}");
    }

    #[test]
    fn distinct_raw_ratios_that_round_to_the_same_float_stop_faster() -> Result<(), String> {
        let pairs = [
            AbPair::from_ns(0, true, 1_500_000_001, 1_000_000_000),
            AbPair::from_ns(1, false, 1_500_000_004, 1_000_000_002),
            AbPair::from_ns(2, true, 1_500_000_007, 1_000_000_004),
        ];
        let report = compare_ab(&pairs, 3, 42)?;
        assert!(report.bf10.is_finite() && report.bf10 > 10.0, "BF10 = {}", report.bf10);
        assert_eq!(report.decision, StopDecision::StopFaster);
        Ok(())
    }

    #[test]
    fn distinct_nanosecond_pairs_retain_small_log_ratio_variance() -> Result<(), String> {
        let pairs = [(0, 1_333_333, 1_000_000), (1, 1_333_337, 1_000_003)].map(
            |(pair_index, baseline_ns, candidate_ns)| {
                AbPair::from_ns(pair_index, pair_index == 0, baseline_ns, candidate_ns)
            },
        );
        let report = compare_ab(&pairs, 2, 42)?;
        assert!(report.bf10.is_finite() && report.bf10 > 1.0, "BF10 = {}", report.bf10);
        Ok(())
    }

    #[test]
    fn exact_three_to_two_speedups_are_inconclusive() -> Result<(), String> {
        let pairs = [
            AbPair::from_ns(0, true, 3_000_000, 2_000_000),
            AbPair::from_ns(1, false, 300_000, 200_000),
            AbPair::from_ns(2, true, 6_000_000, 4_000_000),
        ];
        let report = compare_ab(&pairs, 3, 42)?;
        assert_eq!(report.bf10, 1.0);
        assert_eq!(report.decision, StopDecision::Continue);

        // Scaling by 2^53 + 1 defeats even a direct f64 nanosecond quotient.
        let scale = (1_u64 << 53) + 1;
        let mut extended = pairs.to_vec();
        extended.push(AbPair::from_ns(3, false, 3 * scale, 2 * scale));
        let report = compare_ab(&extended, 3, 42)?;
        assert_eq!(report.bf10, 1.0);
        assert_eq!(report.decision, StopDecision::Continue);
        Ok(())
    }

    #[test]
    fn equal_speedups_at_different_scales_are_inconclusive() -> Result<(), String> {
        let pairs = [(0, 2.0, 1.0), (1, 8.0, 4.0), (2, 10.0, 5.0)].map(
            |(pair_index, baseline_ms, candidate_ms)| {
                AbPair::from_ms(pair_index, pair_index.is_multiple_of(2), baseline_ms, candidate_ms)
            },
        );
        let report = compare_ab(&pairs, 3, 42)?;
        assert!(report.speedup_hl > 1.0);
        assert_eq!(report.bf10, 1.0);
        assert_eq!(report.decision, StopDecision::Continue);
        Ok(())
    }

    #[test]
    fn zero_variance_is_inconclusive() -> Result<(), String> {
        assert_eq!(jzs_paired_bf10(&[0.3, 0.3]), 1.0);
        assert_eq!(jzs_paired_bf10(&[0.1; 3]), 1.0);
        let pairs = [0, 1]
            .map(|pair_index| AbPair::from_ms(pair_index, pair_index == 0, 0.3_f64.exp(), 1.0));
        let report = compare_ab(&pairs, 2, 42)?;
        assert_eq!(report.bf10, 1.0);
        assert_eq!(report.decision, StopDecision::Continue);
        Ok(())
    }

    #[test]
    fn poor_linear_fit_reports_r_squared_below_negative_one() -> Result<(), String> {
        let points = [(2.0, 1.002), (4.0, 1.001), (8.0, 1.000)]
            .map(|(n, wall_ms)| ScalingPoint { n, wall_ms });
        let report = fit_scaling(&points)?;
        let linear = report
            .candidates
            .iter()
            .find(|fit| fit.class == ComplexityClass::Linear)
            .ok_or("missing linear model")?;
        assert!(linear.r_squared.is_finite() && linear.r_squared < -1.0);
        Ok(())
    }

    #[test]
    fn small_samples_rank_by_bic_and_serialize_undefined_aicc_as_null() -> Result<(), String> {
        assert_eq!(info_criteria(3, 3, 1.0).0, None);
        assert_eq!(info_criteria(4, 3, 1.0).0, None);
        assert!(info_criteria(5, 3, 1.0).0.is_some());

        let points = [2.0, 4.0, 8.0, 16.0].map(|n| ScalingPoint { n, wall_ms: 10.0 + n });
        let three = fit_scaling(points.first_chunk::<3>().ok_or("missing three points")?)?;
        assert!(three.candidates.iter().all(|fit| fit.aicc.is_none()));
        assert!(three.candidates.iter().all(|fit| fit.bic >= three.best_bic));

        let report = fit_scaling(&points)?;
        assert_eq!(report.outlier_count, 0);
        assert!(report.candidates.iter().any(|fit| fit.aicc.is_some()));
        assert!(report.candidates.iter().all(|fit| fit.bic >= report.best_bic));
        assert_eq!(report.best_class, ComplexityClass::Linear);
        assert_eq!(report.best_aicc, None);
        assert!(report.snapshot().get("best_aicc").is_some_and(|v| v.is_null()));
        let linear = report
            .candidates
            .iter()
            .find(|fit| fit.class == ComplexityClass::Linear)
            .ok_or("missing linear model")?;
        assert_eq!(linear.k_params, 3);
        assert!(linear.snapshot().get("aicc").is_some_and(|v| v.is_null()));
        Ok(())
    }

    #[test]
    fn steep_power_law_stays_centered_on_observed_sizes() -> Result<(), String> {
        let points = [
            ScalingPoint { n: 1000.0, wall_ms: 1.0 },
            ScalingPoint { n: 1001.0, wall_ms: 2.0 },
            ScalingPoint { n: 1002.0, wall_ms: 4.0 },
        ];
        let report = fit_scaling(&points)?;
        let fit = report
            .candidates
            .iter()
            .find(|fit| fit.class == ComplexityClass::PowerLaw)
            .ok_or("missing power-law model")?;
        assert!(fit.c1.is_finite() && fit.c1 > 0.0);
        assert!((fit.c1 - 2.0).abs() < 1e-12);
        for point in points {
            let predicted = fit.predict(point.n);
            assert!(
                (predicted / point.wall_ms - 1.0).abs() < 1e-3,
                "{point:?} predicted {predicted}"
            );
        }
        Ok(())
    }

    #[test]
    fn superlinear_slope_trips_even_with_linear_lower_bound() -> Result<(), String> {
        let report = fit_scaling(&[
            ScalingPoint { n: 2.0, wall_ms: 1.0 },
            ScalingPoint { n: 4.0, wall_ms: 2.0 },
            ScalingPoint { n: 8.0, wall_ms: 8.0 },
        ])?;
        assert_eq!(report.alpha_ci_low, 1.0);
        assert_eq!(report.alpha_theil_sen, 1.5);
        assert!(report.superlinear_trap);
        Ok(())
    }

    #[test]
    fn counters_round_once_and_ranks_truncate_within_bounds() {
        assert_eq!(u64_to_f64((1_u64 << 32) + 1), 4_294_967_297.0);
        assert_eq!(u64_to_f64((1_u64 << 53) + 1), 9_007_199_254_740_992.0);
        assert_eq!(u64_to_f64(u64::MAX), 18_446_744_073_709_551_616.0);
        assert_eq!(bounded_rank(f64::NAN, 7), 0);
        assert_eq!(bounded_rank(0.99, 7), 0);
        assert_eq!(bounded_rank(6.99, 7), 6);
        assert_eq!(bounded_rank(f64::INFINITY, 7), 7);
        if let Ok(wide) = usize::try_from(1_u64 << 60) {
            assert_eq!(bounded_rank(u64_to_f64(1_u64 << 60), usize::MAX), wide);
        }
    }
}
